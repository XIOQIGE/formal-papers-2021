/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00718.BoundedTreewidthRounding
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bounded-Treewidth PTAS for Public Goods Games (`arXiv:2106.00718`, Section 6)

This module formalizes Section 6 of Papadimitriou and Peng (`arXiv:2106.00718`), giving a
bottom-up dynamic programming algorithm over nice tree decompositions of the underlying undirected
graph for both indivisible max public goods games (via threshold games) and divisible summation
public goods games:

* **Definition 6.1**: underlying undirected graph `underlyingGraph G` and
  its treewidth `digraphTreewidth G := (underlyingGraph G).treewidth`, reusing
  `SimpleGraph.TreeDecomposition` and `SimpleGraph.NiceTreeDecomposition` from `CslibFrontier`.
* **Lemma 6.4**: executable bottom-up push-DP `dpBottomUp` / `dpSolve` over
  `SimpleGraph.NiceTree V` with soundness, completeness, and explicit step-count bound
  `dpSteps N.tree K ≤ N.size * (N.width + 2) * (K + 1) ^ (3 * (N.width + 1))`.
* **Theorem 6.2**: combining `TreeDecomposition.exists_niceTreeDecomposition`,
  Lemma 6.3 (`exists_discretized_thresholdEq`), Lemma 6.4 (`dpSolve`), and Lemma 4.4(2) Sharp
  Repair A (`thresholdToPublic_isApproxMaxWSNE`), plus the asymptotic bound
  `(Real.log n) ^ (3 * (w + 1)) ≤ n ^ (3 * c) * (Real.log n) ^ 3` when
  `w ≤ c * Real.log n / Real.log (Real.log n)`.
* **Theorem 6.5**: the corresponding PTAS for approximate pure Nash
  equilibria of divisible summation public goods games.

## Main definitions

* `Papers.arxiv_2106_00718.underlyingGraph`, `digraphTreewidth`: Definition 6.1.
* `Papers.arxiv_2106_00718.dpBottomUp`, `dpSolve`, `dpSteps`: executable nice-tree DP and its
  exact step count.
* `Papers.arxiv_2106_00718.thresholdCheck`, `divisibleSumCheck`: local equilibrium checks.

## Main results

* `Papers.arxiv_2106_00718.exists_niceTreeDecomposition_of_treewidth`: nice tree decomposition
  of width `≤ digraphTreewidth G` and size `≤ (3 * digraphTreewidth G + 5) * (|V| + 1)`.
* `Papers.arxiv_2106_00718.dpSolve_sound`, `dpSolve_complete`, `dpSteps_le`: generic nice-tree
  DP soundness, completeness, and complexity bound.
* `Papers.arxiv_2106_00718.dpSolve_thresholdEq`: **Lemma 6.4**.
* `Papers.arxiv_2106_00718.log_pow_le_poly_of_treewidth_bound`: asymptotic
  `O(log n / log log n)` treewidth collapse.
* `Papers.arxiv_2106_00718.boundedTreewidth_maxPublicGoods_ptas`:
  **Theorem 6.2**.
* `Papers.arxiv_2106_00718.boundedTreewidth_divisibleSum_ptas`:
  **Theorem 6.5**.

## References

* Christos Papadimitriou and Binghui Peng, *Public Goods Games in Directed Networks*,
  arXiv:2106.00718 (EC '21), Section 6.
-/

public section

namespace Papers.arxiv_2106_00718

open SimpleGraph

/-! ### Definition 6.1: Underlying Undirected Graph and Treewidth (`main.tex:911-921`) -/

section TreewidthDefs

variable {V : Type*}

/-- **Definition 6.1 (`\label{def:treewidth}`, `main.tex:914`)**: the underlying undirected simple
graph obtained from a directed network `G` by ignoring edge directions (and removing self-loops). -/
@[expose] def underlyingGraph (G : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ G.Adj v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Treewidth of a directed network `G`, defined as the treewidth of its underlying undirected
graph (`main.tex:920`). -/
@[expose] noncomputable def digraphTreewidth (G : Digraph V) : ℕ :=
  (underlyingGraph G).treewidth

theorem underlyingGraph_adj_of_mem_inNeighbors [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {u v : V} (hu : u ∈ inNeighbors G v) :
    (underlyingGraph G).Adj u v := by
  have h := mem_inNeighbors.mp hu
  exact ⟨h.1, Or.inl h.2⟩

/-- Every finite directed network admits a nice tree decomposition of its underlying undirected
graph of width at most `digraphTreewidth G` and at most
`(3 * digraphTreewidth G + 5) * (|V| + 1)` nodes (`main.tex:997`). -/
theorem exists_niceTreeDecomposition_of_treewidth [Fintype V] [DecidableEq V] (G : Digraph V) :
    ∃ N : (underlyingGraph G).NiceTreeDecomposition,
      N.width ≤ digraphTreewidth G ∧
      N.size ≤ (3 * digraphTreewidth G + 5) * (Fintype.card V + 1) := by
  obtain ⟨m, D, hD⟩ := SimpleGraph.exists_width_eq_treewidth (G := underlyingGraph G)
  obtain ⟨N, hw, hs⟩ := D.exists_niceTreeDecomposition
  rw [hD] at hw hs
  exact ⟨N, hw, hs⟩

end TreewidthDefs

/-! ### Nice-Tree Separation Lemmas -/

section Separation

variable {V : Type*} [DecidableEq V]

/-- Subtree edge-coverage invariant: every graph edge incident to a forgotten vertex
`v ∈ T.subtreeVerts \ T.bag` is covered by some bag inside `T`. -/
private def SubtreeCoversEdges (H : SimpleGraph V) (T : NiceTree V) : Prop :=
  ∀ ⦃u v : V⦄, H.Adj u v → v ∈ T.subtreeVerts \ T.bag → T.CoversFinset {u, v}

private theorem subtreeCoversEdges_of_decomp {H : SimpleGraph V}
    (N : H.NiceTreeDecomposition) : SubtreeCoversEdges H N.tree :=
  fun _ _ huv _ ↦ N.exists_adj_mem_bag huv

private theorem SubtreeCoversEdges.introduce {H : SimpleGraph V} {w : V} {C : NiceTree V}
    (h : SubtreeCoversEdges H (.introduce w C)) (hw : w ∉ C.subtreeVerts) :
    SubtreeCoversEdges H C := by
  intro u v huv hv
  rw [Finset.mem_sdiff] at hv
  have hvw : v ≠ w := fun heq ↦ hw (heq ▸ hv.1)
  have hv_parent : v ∈ (NiceTree.introduce w C).subtreeVerts \ (NiceTree.introduce w C).bag := by
    simp [NiceTree.subtreeVerts, NiceTree.bag, hv.1, hv.2, hvw]
  have hcov := h huv hv_parent
  rcases hcov with hbag | hchild
  · exfalso
    have hv_in : v ∈ insert w C.bag := hbag (by simp)
    rcases Finset.mem_insert.mp hv_in with rfl | hvb
    · exact hvw rfl
    · exact hv.2 hvb
  · exact hchild

private theorem SubtreeCoversEdges.forget {H : SimpleGraph V} {w : V} {C : NiceTree V}
    (h : SubtreeCoversEdges H (.forget w C)) : SubtreeCoversEdges H C := by
  intro u v huv hv
  rw [Finset.mem_sdiff] at hv
  have hv_parent : v ∈ (NiceTree.forget w C).subtreeVerts \ (NiceTree.forget w C).bag := by
    simp [NiceTree.subtreeVerts, NiceTree.bag, hv.1, hv.2]
  have hcov := h huv hv_parent
  rcases hcov with hbag | hchild
  · exfalso
    have hv_in : v ∈ C.bag.erase w := hbag (by simp)
    exact hv.2 (Finset.mem_of_mem_erase hv_in)
  · exact hchild

private theorem SubtreeCoversEdges.join_left {H : SimpleGraph V} {L R : NiceTree V}
    (h : SubtreeCoversEdges H (.join L R))
    (hdisj : Disjoint (L.subtreeVerts \ L.bag) R.subtreeVerts) :
    SubtreeCoversEdges H L := by
  intro u v huv hv
  have hv_sdiff := Finset.mem_sdiff.mp hv
  have hv_parent : v ∈ (NiceTree.join L R).subtreeVerts \ (NiceTree.join L R).bag := by
    simp [NiceTree.subtreeVerts, NiceTree.bag, hv_sdiff.1, hv_sdiff.2]
  rcases h huv hv_parent with hbag | hL | hR
  · exfalso
    exact hv_sdiff.2 (hbag (by simp))
  · exact hL
  · exfalso
    have hvR : v ∈ R.subtreeVerts := NiceTree.coversFinset_subset_subtreeVerts hR (by simp)
    exact Finset.disjoint_left.mp hdisj hv hvR

private theorem SubtreeCoversEdges.join_right {H : SimpleGraph V} {L R : NiceTree V}
    (h : SubtreeCoversEdges H (.join L R)) (hbag_eq : L.bag = R.bag)
    (hdisj : Disjoint (L.subtreeVerts \ L.bag) R.subtreeVerts) :
    SubtreeCoversEdges H R := by
  intro u v huv hv
  have hv_sdiff := Finset.mem_sdiff.mp hv
  have hv_parent : v ∈ (NiceTree.join L R).subtreeVerts \ (NiceTree.join L R).bag := by
    simp [NiceTree.subtreeVerts, NiceTree.bag, hbag_eq, hv_sdiff.1, hv_sdiff.2]
  rcases h huv hv_parent with hbag | hL | hR
  · exfalso
    rw [hbag_eq] at hbag
    exact hv_sdiff.2 (hbag (by simp))
  · exfalso
    have hvL : v ∈ L.subtreeVerts := NiceTree.coversFinset_subset_subtreeVerts hL (by simp)
    have hdisjR := NiceTree.disjoint_join_right hbag_eq hdisj
    exact Finset.disjoint_left.mp hdisjR hv hvL
  · exact hR

private theorem mem_subtreeVerts_of_inNeighbor [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {T : NiceTree V} (hcov : SubtreeCoversEdges (underlyingGraph G) T)
    {u v : V} (hv : v ∈ T.subtreeVerts \ T.bag) (hu : u ∈ inNeighbors G v) :
    u ∈ T.subtreeVerts :=
  NiceTree.coversFinset_subset_subtreeVerts
    (hcov (underlyingGraph_adj_of_mem_inNeighbors G hu) hv) (by simp)

end Separation

/-! ### Executable Bottom-Up Push-DP Engine over Nice Tree Decompositions (Lemma 6.4) -/

section DPEngine

/-- Enumerates all functions `V → Fin (K + 1)` supported on the list `xs` (vanishing outside
`xs`), with exact length `(K + 1) ^ xs.length`. -/
@[expose] def enumAssign {V : Type*} [DecidableEq V] (K : ℕ) : List V → List (V → Fin (K + 1))
  | [] => [fun _ ↦ 0]
  | x :: xs =>
    (List.finRange (K + 1)).flatMap fun val ↦
      (enumAssign K xs).map fun f ↦ Function.update f x val

private theorem length_enumAssign {V : Type*} [DecidableEq V] (K : ℕ) (xs : List V) :
    (enumAssign K xs).length = (K + 1) ^ xs.length := by
  induction xs with
  | nil => simp [enumAssign]
  | cons x xs ih =>
    simp [enumAssign, List.length_flatMap, List.map_const', ih, pow_succ']

private theorem mem_enumAssign_zero_outside {V : Type*} [DecidableEq V] {K : ℕ} {xs : List V}
    {f : V → Fin (K + 1)} (hf : f ∈ enumAssign K xs) {u : V} (hu : u ∉ xs) : f u = 0 := by
  induction xs generalizing f with
  | nil =>
    simp only [enumAssign, List.mem_singleton] at hf
    subst hf; rfl
  | cons x xs ih =>
    simp only [enumAssign, List.mem_flatMap, List.mem_map] at hf
    rcases hf with ⟨val, _, g, hg, rfl⟩
    have hne : u ≠ x := fun h ↦ hu (h ▸ List.mem_cons_self)
    have huxs : u ∉ xs := fun h ↦ hu (List.mem_cons_of_mem x h)
    rw [Function.update_of_ne hne]
    exact ih hg huxs

private theorem mem_enumAssign_of_zero_outside {V : Type*} [DecidableEq V] {K : ℕ} {xs : List V}
    (hnd : xs.Nodup) {f : V → Fin (K + 1)} (hzero : ∀ u ∉ xs, f u = 0) :
    f ∈ enumAssign K xs := by
  induction xs generalizing f with
  | nil =>
    simp only [enumAssign, List.mem_singleton]
    funext u; exact hzero u List.not_mem_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [enumAssign, List.mem_flatMap, List.mem_map]
    let g : V → Fin (K + 1) := Function.update f x 0
    refine ⟨f x, List.mem_finRange _, g, ?_, ?_⟩
    · refine ih hnd.2 fun u hu ↦ ?_
      by_cases hux : u = x
      · subst hux; simp [g]
      · simp only [g, Function.update_of_ne hux]
        exact hzero u (by simp [hux, hu])
    · funext u
      by_cases hux : u = x
      · subst hux; simp
      · simp [g, Function.update_of_ne hux]

/-- Single insertion step for `foldInsertOpt`. -/
@[expose] def foldStep {α β γ : Type*} [DecidableEq β]
    (f : α → Option (β × γ)) (tbl : β → Option γ) (a : α) : β → Option γ :=
  match f a with
  | none => tbl
  | some (k, v) => fun k' ↦ if k' = k then some v else tbl k'

/-- Generic table builder that folds a list of optional `(key, value)` insertions into an
initially empty lookup table. -/
@[expose] def foldInsertOpt {α β γ : Type*} [DecidableEq β]
    (f : α → Option (β × γ)) (xs : List α) : β → Option γ :=
  xs.foldl (foldStep f) (fun _ ↦ none)

private theorem foldInsertOpt_sound {α β γ : Type*} [DecidableEq β]
    {f : α → Option (β × γ)} {xs : List α} {k : β} {v : γ}
    (h : foldInsertOpt f xs k = some v) :
    ∃ a ∈ xs, f a = some (k, v) := by
  have hgen : ∀ (init : β → Option γ),
      (xs.foldl (foldStep f) init) k = some v →
      init k = some v ∨ ∃ a ∈ xs, f a = some (k, v) := by
    clear h
    induction xs with
    | nil => intro init h0; exact Or.inl h0
    | cons x xs ih =>
      intro init h0
      simp only [List.foldl_cons] at h0
      rcases ih _ h0 with hstep | ⟨a, ha, hfa⟩
      · unfold foldStep at hstep
        cases hfx : f x with
        | none => rw [hfx] at hstep; exact Or.inl hstep
        | some kv =>
          rcases kv with ⟨k₀, v₀⟩
          rw [hfx] at hstep
          by_cases hk : k = k₀
          · subst hk
            simp only [↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            exact Or.inr ⟨x, List.mem_cons_self, hfx⟩
          · simp only [hk, ↓reduceIte] at hstep
            exact Or.inl hstep
      · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, hfa⟩
  rcases hgen (fun _ ↦ none) h with hnone | hex
  · simp at hnone
  · exact hex

private theorem foldInsertOpt_complete {α β γ : Type*} [DecidableEq β]
    {f : α → Option (β × γ)} {xs : List α} {a : α} {k : β} {v : γ}
    (ha : a ∈ xs) (hfa : f a = some (k, v)) :
    (foldInsertOpt f xs k).isSome = true := by
  have hgen : ∀ (init : β → Option γ),
      ((init k).isSome = true ∨ ∃ a ∈ xs, ∃ v, f a = some (k, v)) →
      ((xs.foldl (foldStep f) init) k).isSome = true := by
    clear ha hfa a v
    induction xs with
    | nil =>
      rintro init (h0 | ⟨_, hnil, _⟩)
      · exact h0
      · exact absurd hnil List.not_mem_nil
    | cons x xs ih =>
      intro init hcond
      simp only [List.foldl_cons]
      refine ih _ ?_
      rcases hcond with h0 | ⟨b, hb, vb, hfb⟩
      · left
        unfold foldStep
        cases hfx : f x with
        | none => exact h0
        | some kv =>
          rcases kv with ⟨k₀, v₀⟩
          by_cases hk : k = k₀
          · simp [hk]
          · simp [hk, h0]
      · rcases List.mem_cons.mp hb with rfl | hb'
        · left; unfold foldStep; rw [hfb]; simp
        · right; exact ⟨b, hb', vb, hfb⟩
  exact hgen (fun _ ↦ none) (Or.inr ⟨a, ha, v, hfa⟩)

/-- Canonical capped addition in `Fin (K + 1)`: `min (a + b) K`. -/
@[expose] def capAddFin (K : ℕ) (a b : ℕ) : Fin (K + 1) :=
  ⟨min (a + b) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Local capped-sum invariance for a vertex equilibrium predicate `check`. -/
@[expose] def CheckCapInvariant {V : Type*} (K : ℕ) (check : V → Fin (K + 1) → ℕ → Bool) : Prop :=
  ∀ v s a, check v s (min a K) = check v s a

private theorem min_min_add_eq (a b K : ℕ) :
    min (min a K + b) K = min (a + b) K := by
  omega

/-- Exact work counter (number of table-transition operations executed by `dpBottomUp`) on a
nice tree `T` with grid size `K`. -/
@[expose] def dpSteps {V : Type*} [DecidableEq V] (T : NiceTree V) (K : ℕ) : ℕ :=
  match T with
  | .leaf => 1
  | .introduce _ child =>
    dpSteps child K + (K + 1) ^ (2 * child.bag.card + 1)
  | .forget _ child =>
    dpSteps child K + (child.bag.card + 1) * (K + 1) ^ (2 * child.bag.card)
  | .join left right =>
    dpSteps left K + dpSteps right K + (left.bag.card + 1) * (K + 1) ^ (3 * left.bag.card)

/-- **Complexity bound of Lemma 6.4 (`main.tex:1044`)**:
`dpSteps T K ≤ T.size * (T.width + 2) * (K + 1) ^ (3 * (T.width + 1))`. -/
theorem dpSteps_le {V : Type*} [DecidableEq V] (T : NiceTree V) (K : ℕ) :
    dpSteps T K ≤ T.size * (T.width + 2) * (K + 1) ^ (3 * (T.width + 1)) := by
  have hgen : ∀ (M : ℕ), T.maxBagCard ≤ M →
      dpSteps T K ≤ T.size * (M + 1) * (K + 1) ^ (3 * M) := by
    induction T with
    | leaf =>
      intro M _
      simp only [dpSteps, NiceTree.size_leaf, one_mul]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos K))
    | introduce v child ih =>
      intro M hM
      have hM_c : child.maxBagCard ≤ M := le_trans (le_max_right _ _) hM
      have hbc : child.bag.card ≤ M := le_trans child.card_bag_le_maxBagCard hM_c
      have hih := ih M hM_c
      have hpow : (K + 1) ^ (2 * child.bag.card + 1) ≤ (K + 1) ^ (3 * M) := by
        apply Nat.pow_le_pow_right (Nat.succ_pos K)
        have hbag_le : (insert v child.bag).card ≤ M := le_trans (le_max_left _ _) hM
        have hcard_pos : 1 ≤ M := by
          have : 1 ≤ (insert v child.bag).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v child.bag⟩
          omega
        omega
      have hterm : (K + 1) ^ (2 * child.bag.card + 1) ≤ (M + 1) * (K + 1) ^ (3 * M) :=
        le_trans hpow (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
      simp only [dpSteps, NiceTree.size_introduce, Nat.add_mul, one_mul]
      omega
    | forget v child ih =>
      intro M hM
      have hM_c : child.maxBagCard ≤ M := le_trans (le_max_right _ _) hM
      have hbc : child.bag.card ≤ M := le_trans child.card_bag_le_maxBagCard hM_c
      have hih := ih M hM_c
      have hpow : (K + 1) ^ (2 * child.bag.card) ≤ (K + 1) ^ (3 * M) :=
        Nat.pow_le_pow_right (Nat.succ_pos K) (by omega)
      have hterm : (child.bag.card + 1) * (K + 1) ^ (2 * child.bag.card) ≤
          (M + 1) * (K + 1) ^ (3 * M) :=
        Nat.mul_le_mul (by omega) hpow
      simp only [dpSteps, NiceTree.size_forget, Nat.add_mul, one_mul]
      linarith
    | join left right ihL ihR =>
      intro M hM
      have hML : left.maxBagCard ≤ M :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
      have hMR : right.maxBagCard ≤ M :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
      have hbL : left.bag.card ≤ M := le_trans left.card_bag_le_maxBagCard hML
      have hihL := ihL M hML
      have hihR := ihR M hMR
      have hpow : (K + 1) ^ (3 * left.bag.card) ≤ (K + 1) ^ (3 * M) :=
        Nat.pow_le_pow_right (Nat.succ_pos K) (by omega)
      have hterm : (left.bag.card + 1) * (K + 1) ^ (3 * left.bag.card) ≤
          (M + 1) * (K + 1) ^ (3 * M) :=
        Nat.mul_le_mul (by omega) hpow
      simp only [dpSteps, NiceTree.size_join, Nat.add_mul, one_mul]
      linarith
  have hmax : T.maxBagCard ≤ T.width + 1 := by unfold NiceTree.width; omega
  exact hgen (T.width + 1) hmax

end DPEngine

section OrderedDP

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Bottom-up push-DP table builder over a nice tree decomposition (`main.tex:1047-1080`).
Returns a lookup table mapping zero-padded bag configurations `(s, c)` to a feasible subtree
strategy profile `p : V → Fin (K + 1)` together with the exact step count `dpSteps T K`. -/
@[expose] def dpBottomUp (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (check : V → Fin (K + 1) → ℕ → Bool) :
    NiceTree V → ((V → Fin (K + 1)) × (V → Fin (K + 1)) → Option (V → Fin (K + 1)))
  | .leaf => fun sc ↦
    if sc = (fun _ ↦ 0, fun _ ↦ 0) then some (fun _ ↦ 0) else none
  | .introduce v child =>
    let tblC := dpBottomUp G K check child
    let bagList := child.bag.sort (· ≤ ·)
    let assigns := enumAssign K bagList
    let items := assigns.flatMap fun s ↦ assigns.flatMap fun c ↦
      (List.finRange (K + 1)).map fun sv ↦ (s, c, sv)
    foldInsertOpt (fun (s, c, sv) ↦
      (tblC (s, c)).map fun p ↦
        ((Function.update s v sv, Function.update c v 0), Function.update p v sv)) items
  | .forget v child =>
    let tblC := dpBottomUp G K check child
    let bagList := child.bag.sort (· ≤ ·)
    let assigns := enumAssign K bagList
    let items := assigns.flatMap fun s ↦ assigns.map fun c ↦ (s, c)
    foldInsertOpt (fun (s, c) ↦
      match tblC (s, c) with
      | none => none
      | some p =>
        let bagInSum : ℕ :=
          ∑ j ∈ child.bag.erase v, if G.Adj j v then (s j).val else 0
        let totV : ℕ := min ((c v).val + bagInSum) K
        if check v (s v) totV then
          let s' : V → Fin (K + 1) := Function.update s v 0
          let c' : V → Fin (K + 1) := fun u ↦
            if u ∈ child.bag.erase v then
              capAddFin K (c u).val (if G.Adj v u then (s v).val else 0)
            else 0
          some ((s', c'), p)
        else none) items
  | .join left right =>
    let tblL := dpBottomUp G K check left
    let tblR := dpBottomUp G K check right
    let bagList := left.bag.sort (· ≤ ·)
    let assigns := enumAssign K bagList
    let items := assigns.flatMap fun s ↦ assigns.flatMap fun c₁ ↦
      assigns.map fun c₂ ↦ (s, c₁, c₂)
    foldInsertOpt (fun (s, c₁, c₂) ↦
      match tblL (s, c₁), tblR (s, c₂) with
      | some p₁, some p₂ =>
        let c' : V → Fin (K + 1) := fun u ↦
          if u ∈ left.bag then capAddFin K (c₁ u).val (c₂ u).val else 0
        let p' : V → Fin (K + 1) := fun u ↦
          if u ∈ left.subtreeVerts then p₁ u else p₂ u
        some ((s, c'), p')
      | _, _ => none) items

/-- Top-level nice-tree DP solver evaluating `dpBottomUp` at the empty root bag `(0, 0)`. -/
@[expose] def dpSolve (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (check : V → Fin (K + 1) → ℕ → Bool) (T : NiceTree V) : Option (V → Fin (K + 1)) :=
  dpBottomUp G K check T (fun _ ↦ 0, fun _ ↦ 0)

/-- Exact DP table invariant at node `T`:
1. `s` and `c` vanish outside `T.bag`;
2. `p` agrees with `s` on `T.bag`;
3. `c u` records the capped sum of `p j` over `j ∈ inNeighbors G u ∩ (T.subtreeVerts \ T.bag)`;
4. every forgotten vertex `v ∈ T.subtreeVerts \ T.bag` satisfies `check` on its total
   `T.subtreeVerts` in-neighbor sum. -/
private def DPValidEntry (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (check : V → Fin (K + 1) → ℕ → Bool) (T : NiceTree V)
    (s c p : V → Fin (K + 1)) : Prop :=
  (∀ u ∉ T.bag, s u = 0 ∧ c u = 0) ∧
  (∀ u ∈ T.bag, p u = s u) ∧
  (∀ u ∈ T.bag,
    (c u).val = min (∑ j ∈ inNeighbors G u ∩ (T.subtreeVerts \ T.bag), (p j).val) K) ∧
  (∀ v ∈ T.subtreeVerts \ T.bag,
    check v (p v) (min (∑ j ∈ inNeighbors G v ∩ T.subtreeVerts, (p j).val) K) = true)

private theorem dpBottomUp_sound (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (check : V → Fin (K + 1) → ℕ → Bool) :
    ∀ (T : NiceTree V), T.LocalValid → SubtreeCoversEdges (underlyingGraph G) T →
      ∀ s c p, dpBottomUp G K check T (s, c) = some p → DPValidEntry G K check T s c p := by
  intro T
  induction T with
  | leaf =>
    intro _ _ s c p h
    simp only [dpBottomUp] at h
    split_ifs at h with hsc
    injection h with hp
    rcases Prod.mk.inj hsc with ⟨rfl, rfl⟩
    subst hp
    refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ hu ↦ absurd hu (Finset.notMem_empty _),
      fun _ hu ↦ absurd hu (Finset.notMem_empty _),
      fun _ hv ↦ by simp [NiceTree.subtreeVerts, NiceTree.bag] at hv⟩
  | introduce v child ih =>
    intro hloc hcov s c p h
    obtain ⟨hv_sub, hlocC⟩ := hloc
    have hcovC := hcov.introduce hv_sub
    have hv_bag : v ∉ child.bag := fun hb ↦ hv_sub (child.bag_subset_subtreeVerts hb)
    simp only [dpBottomUp] at h
    obtain ⟨⟨s₀, c₀, sv⟩, hmem, hopt⟩ := foldInsertOpt_sound h
    cases htbl : dpBottomUp G K check child (s₀, c₀) with
    | none => simp [htbl] at hopt
    | some p₀ =>
      rw [htbl, Option.map_some, Option.some.injEq] at hopt
      rcases Prod.mk.inj hopt with ⟨hsc, rfl⟩
      rcases Prod.mk.inj hsc with ⟨rfl, rfl⟩
      obtain ⟨hzero₀, hbag₀, hcap₀, hchk₀⟩ := ih hlocC hcovC s₀ c₀ p₀ htbl
      have hsdiff_eq : (NiceTree.introduce v child).subtreeVerts \
          (NiceTree.introduce v child).bag = child.subtreeVerts \ child.bag := by
        ext u
        simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hu, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hu, fun h ↦ hnot (Or.inr h)⟩
        · rintro ⟨hu, hnot⟩
          exact ⟨Or.inr hu, fun | Or.inl h => hv_sub (h ▸ hu) | Or.inr h => hnot h⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u hu
        simp only [NiceTree.bag, Finset.mem_insert, not_or] at hu
        rw [Function.update_of_ne hu.1, Function.update_of_ne hu.1]
        exact hzero₀ u hu.2
      · intro u hu
        simp only [NiceTree.bag, Finset.mem_insert] at hu
        rcases hu with rfl | huc
        · simp
        · have hne : u ≠ v := fun heq ↦ hv_bag (heq ▸ huc)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact hbag₀ u huc
      · intro u hu
        rw [hsdiff_eq]
        simp only [NiceTree.bag, Finset.mem_insert] at hu
        rcases hu with huv | huc
        · subst huv
          simp only [Function.update_self, Fin.val_zero]
          have hempty : inNeighbors G u ∩ (child.subtreeVerts \ child.bag) = ∅ := by
            ext j
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hj hj_sdiff
            have hsym : (underlyingGraph G).Adj u j :=
              (underlyingGraph_adj_of_mem_inNeighbors G hj).symm
            exact hv_sub (NiceTree.coversFinset_subset_subtreeVerts (hcovC hsym hj_sdiff) (by simp))
          rw [hempty, Finset.sum_empty]; simp
        · have hne : u ≠ v := fun heq ↦ hv_bag (heq ▸ huc)
          rw [Function.update_of_ne hne]
          rw [hcap₀ u huc]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjv : j ≠ v := fun heq ↦
            hv_sub (heq ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).2).1)
          rw [Function.update_of_ne hjv]
      · intro u hu
        rw [hsdiff_eq] at hu
        have huv : u ≠ v := fun heq ↦ hv_sub (heq ▸ (Finset.mem_sdiff.mp hu).1)
        rw [Function.update_of_ne huv]
        have hinter : inNeighbors G u ∩ (NiceTree.introduce v child).subtreeVerts =
            inNeighbors G u ∩ child.subtreeVerts := by
          ext j
          simp only [NiceTree.subtreeVerts, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hj, rfl | hjc⟩
            · exact absurd (mem_subtreeVerts_of_inNeighbor G hcovC hu hj) hv_sub
            · exact ⟨hj, hjc⟩
          · rintro ⟨hj, hjc⟩
            exact ⟨hj, Or.inr hjc⟩
        rw [hinter]
        have hsum_eq : ∑ j ∈ inNeighbors G u ∩ child.subtreeVerts,
            (Function.update p₀ v sv j).val =
            ∑ j ∈ inNeighbors G u ∩ child.subtreeVerts, (p₀ j).val := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjv : j ≠ v := fun heq ↦ hv_sub (heq ▸ (Finset.mem_inter.mp hj).2)
          rw [Function.update_of_ne hjv]
        rw [hsum_eq]
        exact hchk₀ u hu
  | forget v child ih =>
    intro hloc hcov s c p h
    obtain ⟨hv_bag, hlocC⟩ := hloc
    have hcovC := hcov.forget
    simp only [dpBottomUp] at h
    obtain ⟨⟨s₀, c₀⟩, hmem, hopt⟩ := foldInsertOpt_sound h
    cases htbl : dpBottomUp G K check child (s₀, c₀) with
    | none => simp [htbl] at hopt
    | some p₀ =>
      rw [htbl] at hopt
      dsimp only at hopt
      split_ifs at hopt with hchkV
      injection hopt with hpair
      rcases Prod.mk.inj hpair with ⟨hsc, rfl⟩
      rcases Prod.mk.inj hsc with ⟨rfl, rfl⟩
      obtain ⟨hzero₀, hbag₀, hcap₀, hchk₀⟩ := ih hlocC hcovC s₀ c₀ p₀ htbl
      have hv_sdiff : v ∈ (NiceTree.forget v child).subtreeVerts \
          (NiceTree.forget v child).bag := by
        simp [NiceTree.subtreeVerts, NiceTree.bag, child.bag_subset_subtreeVerts hv_bag]
      have hsub_sdiff : (NiceTree.forget v child).subtreeVerts \
          (NiceTree.forget v child).bag = insert v (child.subtreeVerts \ child.bag) := by
        ext u
        simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert]
        constructor
        · rintro ⟨hu, hnot⟩
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨hu, fun h ↦ hnot ⟨huv, h⟩⟩
        · rintro (rfl | ⟨hu, hnot⟩)
          · exact ⟨child.bag_subset_subtreeVerts hv_bag, fun h ↦ h.1 rfl⟩
          · exact ⟨hu, fun h ↦ hnot h.2⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u hu
        simp only [NiceTree.bag] at hu
        refine ⟨?_, by simp [hu]⟩
        by_cases huv : u = v
        · subst huv; simp
        · rw [Function.update_of_ne huv]
          have huc : u ∉ child.bag := fun hb ↦ hu (Finset.mem_erase.mpr ⟨huv, hb⟩)
          exact (hzero₀ u huc).1
      · intro u hu
        simp only [NiceTree.bag, Finset.mem_erase] at hu
        rw [Function.update_of_ne hu.1]
        exact hbag₀ u hu.2
      · intro u hu
        simp only [NiceTree.bag] at hu
        simp only [hu, ↓reduceIte, capAddFin]
        have hu_bag : u ∈ child.bag := Finset.mem_of_mem_erase hu
        have huv : u ≠ v := (Finset.mem_erase.mp hu).1
        rw [hsub_sdiff, hcap₀ u hu_bag]
        have hdisj_v : v ∉ child.subtreeVerts \ child.bag := by simp [hv_bag]
        have hsplit : ∑ j ∈ inNeighbors G u ∩ insert v (child.subtreeVerts \ child.bag),
            (p₀ j).val =
            (∑ j ∈ inNeighbors G u ∩ (child.subtreeVerts \ child.bag), (p₀ j).val) +
              (if G.Adj v u then (s₀ v).val else 0) := by
          by_cases hadj : G.Adj v u
          · have hv_in : v ∈ inNeighbors G u := mem_inNeighbors.mpr ⟨huv.symm, hadj⟩
            have heq : inNeighbors G u ∩ insert v (child.subtreeVerts \ child.bag) =
                insert v (inNeighbors G u ∩ (child.subtreeVerts \ child.bag)) := by
              ext j; simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun | ⟨_, Or.inl h⟩ => Or.inl h | ⟨hj, Or.inr h⟩ => Or.inr ⟨hj, h⟩,
                fun | Or.inl h => ⟨h ▸ hv_in, Or.inl h⟩ | Or.inr ⟨hj, h⟩ => ⟨hj, Or.inr h⟩⟩
            rw [heq, Finset.sum_insert (by simp [hv_bag]), hbag₀ v hv_bag, add_comm]
            simp [hadj]
          · have hv_notin : v ∉ inNeighbors G u := fun h ↦ hadj (mem_inNeighbors.mp h).2
            have heq : inNeighbors G u ∩ insert v (child.subtreeVerts \ child.bag) =
                inNeighbors G u ∩ (child.subtreeVerts \ child.bag) := by
              ext j; simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun | ⟨hj, Or.inl h⟩ => absurd (h ▸ hj) hv_notin | ⟨hj, Or.inr h⟩ => ⟨hj, h⟩,
                fun ⟨hj, h⟩ ↦ ⟨hj, Or.inr h⟩⟩
            rw [heq]; simp [hadj]
        rw [hsplit, min_min_add_eq]
      · intro u hu
        rw [hsub_sdiff, Finset.mem_insert] at hu
        rcases hu with huv | hu_old
        · subst huv
          simp only [NiceTree.subtreeVerts]
          have hpart : inNeighbors G u ∩ child.subtreeVerts =
              (inNeighbors G u ∩ (child.subtreeVerts \ child.bag)) ∪
                (inNeighbors G u ∩ child.bag.erase u) := by
            ext j
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · rintro ⟨hj, hjc⟩
              by_cases hjb : j ∈ child.bag
              · exact Or.inr ⟨hj, (mem_inNeighbors.mp hj).1, hjb⟩
              · exact Or.inl ⟨hj, hjc, hjb⟩
            · rintro (⟨hj, hjc, _⟩ | ⟨hj, _, hjb⟩)
              · exact ⟨hj, hjc⟩
              · exact ⟨hj, child.bag_subset_subtreeVerts hjb⟩
          have hdisj_p : Disjoint (inNeighbors G u ∩ (child.subtreeVerts \ child.bag))
              (inNeighbors G u ∩ child.bag.erase u) := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
              (Finset.mem_of_mem_erase (Finset.mem_inter.mp h2).2)
          have hbag_sum : ∑ j ∈ inNeighbors G u ∩ child.bag.erase u, (p₀ j).val =
              ∑ j ∈ child.bag.erase u, if G.Adj j u then (s₀ j).val else 0 := by
            rw [← Finset.sum_filter]
            have hfilt : (child.bag.erase u).filter (fun j ↦ G.Adj j u) =
                inNeighbors G u ∩ child.bag.erase u := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, mem_inNeighbors]
              tauto
            rw [hfilt]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hbag₀ j (Finset.mem_of_mem_erase (Finset.mem_inter.mp hj).2)]
          rw [hpart, Finset.sum_union hdisj_p, hbag_sum, hbag₀ u hv_bag]
          rw [← min_min_add_eq, ← hcap₀ u hv_bag]
          exact hchkV
        · exact hchk₀ u hu_old
  | join left right ihL ihR =>
    intro hloc hcov s c p h
    obtain ⟨hbag_eq, hdisj, hlocL, hlocR⟩ := hloc
    have hcovL := hcov.join_left hdisj
    have hcovR := hcov.join_right hbag_eq hdisj
    have hdisjR := NiceTree.disjoint_join_right hbag_eq hdisj
    simp only [dpBottomUp] at h
    obtain ⟨⟨s₀, c₁, c₂⟩, _, hopt⟩ := foldInsertOpt_sound h
    cases hL : dpBottomUp G K check left (s₀, c₁) with
    | none => simp [hL] at hopt
    | some p₁ =>
      cases hR : dpBottomUp G K check right (s₀, c₂) with
      | none => simp [hL, hR] at hopt
      | some p₂ =>
        rw [hL, hR] at hopt
        injection hopt with hpair
        rcases Prod.mk.inj hpair with ⟨hsc, rfl⟩
        rcases Prod.mk.inj hsc with ⟨rfl, rfl⟩
        obtain ⟨hzeroL, hbagL, hcapL, hchkL⟩ := ihL hlocL hcovL s₀ c₁ p₁ hL
        obtain ⟨hzeroR, hbagR, hcapR, hchkR⟩ := ihR hlocR hcovR s₀ c₂ p₂ hR
        have hsdiff_union : (NiceTree.join left right).subtreeVerts \
            (NiceTree.join left right).bag =
            (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) := by
          ext u
          simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union,
            hbag_eq]
          tauto
        have hsdiff_disj : Disjoint (left.subtreeVerts \ left.bag)
            (right.subtreeVerts \ right.bag) :=
          Disjoint.mono_right Finset.sdiff_subset hdisj
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u hu
          simp only [NiceTree.bag] at hu
          exact ⟨(hzeroL u hu).1, by simp [hu]⟩
        · intro u hu
          simp only [NiceTree.bag] at hu
          simp only [left.bag_subset_subtreeVerts hu, ↓reduceIte]
          exact hbagL u hu
        · intro u hu
          simp only [NiceTree.bag] at hu
          simp only [hu, ↓reduceIte, capAddFin]
          rw [hsdiff_union, Finset.inter_union_distrib_left,
            Finset.sum_union (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
              hsdiff_disj)]
          have hsumL : ∑ j ∈ inNeighbors G u ∩ (left.subtreeVerts \ left.bag),
              (if j ∈ left.subtreeVerts then p₁ j else p₂ j).val =
              ∑ j ∈ inNeighbors G u ∩ (left.subtreeVerts \ left.bag), (p₁ j).val := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).2).1]
          have hsumR : ∑ j ∈ inNeighbors G u ∩ (right.subtreeVerts \ right.bag),
              (if j ∈ left.subtreeVerts then p₁ j else p₂ j).val =
              ∑ j ∈ inNeighbors G u ∩ (right.subtreeVerts \ right.bag), (p₂ j).val := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_notL : j ∉ left.subtreeVerts :=
              Finset.disjoint_left.mp hdisjR (Finset.mem_inter.mp hj).2
            simp [hj_notL]
          rw [hsumL, hsumR, hcapL u hu, hcapR u (hbag_eq ▸ hu)]
          omega
        · intro v hv
          rw [hsdiff_union, Finset.mem_union] at hv
          rcases hv with hvL | hvR
          · have hv_inL : v ∈ left.subtreeVerts := (Finset.mem_sdiff.mp hvL).1
            simp only [hv_inL, ↓reduceIte]
            have hinter : inNeighbors G v ∩ (NiceTree.join left right).subtreeVerts =
                inNeighbors G v ∩ left.subtreeVerts := by
              ext j
              simp only [NiceTree.subtreeVerts, Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hj, _⟩; exact ⟨hj, mem_subtreeVerts_of_inNeighbor G hcovL hvL hj⟩
              · rintro ⟨hj, hjL⟩; exact ⟨hj, Or.inl hjL⟩
            rw [hinter]
            have hsum_eq : ∑ j ∈ inNeighbors G v ∩ left.subtreeVerts,
                (if j ∈ left.subtreeVerts then p₁ j else p₂ j).val =
                ∑ j ∈ inNeighbors G v ∩ left.subtreeVerts, (p₁ j).val :=
              Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_inter.mp hj).2]
            rw [hsum_eq]
            exact hchkL v hvL
          · have hv_notL : v ∉ left.subtreeVerts := Finset.disjoint_left.mp hdisjR hvR
            simp only [hv_notL, ↓reduceIte]
            have hinter : inNeighbors G v ∩ (NiceTree.join left right).subtreeVerts =
                inNeighbors G v ∩ right.subtreeVerts := by
              ext j
              simp only [NiceTree.subtreeVerts, Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hj, _⟩; exact ⟨hj, mem_subtreeVerts_of_inNeighbor G hcovR hvR hj⟩
              · rintro ⟨hj, hjR⟩; exact ⟨hj, Or.inr hjR⟩
            rw [hinter]
            have hsum_eq : ∑ j ∈ inNeighbors G v ∩ right.subtreeVerts,
                (if j ∈ left.subtreeVerts then p₁ j else p₂ j).val =
                ∑ j ∈ inNeighbors G v ∩ right.subtreeVerts, (p₂ j).val := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              by_cases hjL : j ∈ left.subtreeVerts
              · have hjb : j ∈ right.bag := by
                  by_contra hjnb
                  exact Finset.disjoint_left.mp hdisjR
                    (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hj).2, hjnb⟩) hjL
                simp only [hjL, ↓reduceIte]
                rw [hbagL j (hbag_eq.symm ▸ hjb), hbagR j hjb]
              · simp [hjL]
            rw [hsum_eq]
            exact hchkR v hvR

/-- Canonical bag restriction `(s_T(p), c_T(p))` induced by a profile `p : V → Fin (K + 1)`. -/
private def projS (K : ℕ) (B : Finset V) (p : V → Fin (K + 1)) : V → Fin (K + 1) :=
  fun u ↦ if u ∈ B then p u else 0

private def projC (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (T : NiceTree V) (p : V → Fin (K + 1)) : V → Fin (K + 1) :=
  fun u ↦ if u ∈ T.bag then
    ⟨min (∑ j ∈ inNeighbors G u ∩ (T.subtreeVerts \ T.bag), (p j).val) K,
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  else 0

private theorem projS_mem_enumAssign {W : Type*} [LinearOrder W] (K : ℕ) (B : Finset W)
    (p : W → Fin (K + 1)) :
    projS K B p ∈ enumAssign K (B.sort (· ≤ ·)) := by
  refine mem_enumAssign_of_zero_outside (B.sort_nodup (· ≤ ·)) fun u hu ↦ ?_
  rw [Finset.mem_sort] at hu
  simp [projS, hu]

private theorem projC_mem_enumAssign (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (T : NiceTree V) (p : V → Fin (K + 1)) :
    projC G K T p ∈ enumAssign K (T.bag.sort (· ≤ ·)) := by
  refine mem_enumAssign_of_zero_outside (T.bag.sort_nodup (· ≤ ·)) fun u hu ↦ ?_
  rw [Finset.mem_sort] at hu
  simp [projC, hu]

private theorem dpBottomUp_complete (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (check : V → Fin (K + 1) → ℕ → Bool) (p : V → Fin (K + 1)) :
    ∀ (T : NiceTree V), T.LocalValid → SubtreeCoversEdges (underlyingGraph G) T →
      (∀ v ∈ T.subtreeVerts \ T.bag,
        check v (p v) (min (∑ j ∈ inNeighbors G v ∩ T.subtreeVerts, (p j).val) K) = true) →
      (dpBottomUp G K check T (projS K T.bag p, projC G K T p)).isSome = true := by
  intro T
  induction T with
  | leaf =>
    intro _ _ _
    have hs : projS K NiceTree.leaf.bag p = fun _ ↦ 0 := by
      funext u; simp [projS, NiceTree.bag]
    have hc : projC G K NiceTree.leaf p = fun _ ↦ 0 := by
      funext u; simp [projC, NiceTree.bag]
    simp [dpBottomUp, hs, hc]
  | introduce v child ih =>
    intro hloc hcov hchk
    obtain ⟨hv_sub, hlocC⟩ := hloc
    have hcovC := hcov.introduce hv_sub
    have hv_bag : v ∉ child.bag := fun hb ↦ hv_sub (child.bag_subset_subtreeVerts hb)
    have hsdiff_eq : (NiceTree.introduce v child).subtreeVerts \
        (NiceTree.introduce v child).bag = child.subtreeVerts \ child.bag := by
      ext u
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact ⟨hu, fun h ↦ hnot (Or.inr h)⟩
      · rintro ⟨hu, hnot⟩
        exact ⟨Or.inr hu, fun | Or.inl h => hv_sub (h ▸ hu) | Or.inr h => hnot h⟩
    have hchkC : ∀ u ∈ child.subtreeVerts \ child.bag,
        check u (p u) (min (∑ j ∈ inNeighbors G u ∩ child.subtreeVerts, (p j).val) K) = true := by
      intro u hu
      have h1 := hchk u (hsdiff_eq.symm ▸ hu)
      have hinter : inNeighbors G u ∩ (NiceTree.introduce v child).subtreeVerts =
          inNeighbors G u ∩ child.subtreeVerts := by
        ext j
        simp only [NiceTree.subtreeVerts, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hj, rfl | hjc⟩
          · exact absurd (mem_subtreeVerts_of_inNeighbor G hcovC hu hj) hv_sub
          · exact ⟨hj, hjc⟩
        · rintro ⟨hj, hjc⟩; exact ⟨hj, Or.inr hjc⟩
      rwa [hinter] at h1
    have hC_some := ih hlocC hcovC hchkC
    obtain ⟨p₀, hp₀⟩ := Option.isSome_iff_exists.mp hC_some
    simp only [dpBottomUp]
    refine foldInsertOpt_complete (a := (projS K child.bag p, projC G K child p, p v))
      (v := Function.update p₀ v (p v)) ?_ ?_
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨projS K child.bag p, projS_mem_enumAssign K child.bag p,
        projC G K child p, projC_mem_enumAssign G K child p,
        p v, List.mem_finRange _, rfl⟩
    · rw [hp₀, Option.map_some]
      congr 1; refine Prod.ext (Prod.ext ?_ ?_) rfl
      · funext u
        by_cases huv : u = v
        · subst huv; simp [projS, NiceTree.bag]
        · simp [projS, NiceTree.bag, huv]
      · funext u
        by_cases huv : u = v
        · subst huv
          simp only [Function.update_self, projC, NiceTree.bag, Finset.mem_insert_self, ↓reduceIte]
          apply Fin.ext
          change 0 = min (∑ j ∈ inNeighbors G u ∩ ((NiceTree.introduce u child).subtreeVerts \
            (NiceTree.introduce u child).bag), (p j).val) K
          rw [hsdiff_eq]
          have hempty : inNeighbors G u ∩ (child.subtreeVerts \ child.bag) = ∅ := by
            ext j
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hj hj_sdiff
            have hsym : (underlyingGraph G).Adj u j :=
              (underlyingGraph_adj_of_mem_inNeighbors G hj).symm
            exact hv_sub (NiceTree.coversFinset_subset_subtreeVerts (hcovC hsym hj_sdiff) (by simp))
          simp [hempty]
        · dsimp only
          rw [Function.update_of_ne huv]
          by_cases hu : u ∈ child.bag
          · have hu' : u ∈ (NiceTree.introduce v child).bag := Finset.mem_insert_of_mem hu
            simp only [projC, hu, hu', ↓reduceIte]
            apply Fin.ext
            change min (∑ j ∈ inNeighbors G u ∩ (child.subtreeVerts \ child.bag), (p j).val) K =
              min (∑ j ∈ inNeighbors G u ∩ ((NiceTree.introduce v child).subtreeVerts \
                (NiceTree.introduce v child).bag), (p j).val) K
            rw [hsdiff_eq]
          · have hu' : u ∉ (NiceTree.introduce v child).bag := by
              simp [NiceTree.bag, huv, hu]
            simp [projC, hu, hu']
  | forget v child ih =>
    intro hloc hcov hchk
    obtain ⟨hv_bag, hlocC⟩ := hloc
    have hcovC := hcov.forget
    have hsub_sdiff : (NiceTree.forget v child).subtreeVerts \
        (NiceTree.forget v child).bag = insert v (child.subtreeVerts \ child.bag) := by
      ext u
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_insert]
      constructor
      · rintro ⟨hu, hnot⟩
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨hu, fun h ↦ hnot ⟨huv, h⟩⟩
      · rintro (rfl | ⟨hu, hnot⟩)
        · exact ⟨child.bag_subset_subtreeVerts hv_bag, fun h ↦ h.1 rfl⟩
        · exact ⟨hu, fun h ↦ hnot h.2⟩
    have hchkC : ∀ u ∈ child.subtreeVerts \ child.bag,
        check u (p u) (min (∑ j ∈ inNeighbors G u ∩ child.subtreeVerts, (p j).val) K) = true :=
      fun u hu ↦ hchk u (hsub_sdiff.symm ▸ Finset.mem_insert_of_mem hu)
    have hC_some := ih hlocC hcovC hchkC
    obtain ⟨p₀, hp₀⟩ := Option.isSome_iff_exists.mp hC_some
    have hchkV : check v (projS K child.bag p v)
        (min ((projC G K child p v).val +
          ∑ j ∈ child.bag.erase v, if G.Adj j v then (projS K child.bag p j).val else 0) K) =
        true := by
      have hv_orig := hchk v (hsub_sdiff.symm ▸ Finset.mem_insert_self v _)
      simp only [NiceTree.subtreeVerts] at hv_orig
      have hpart : inNeighbors G v ∩ child.subtreeVerts =
          (inNeighbors G v ∩ (child.subtreeVerts \ child.bag)) ∪
            (inNeighbors G v ∩ child.bag.erase v) := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hj, hjc⟩
          by_cases hjb : j ∈ child.bag
          · exact Or.inr ⟨hj, (mem_inNeighbors.mp hj).1, hjb⟩
          · exact Or.inl ⟨hj, hjc, hjb⟩
        · rintro (⟨hj, hjc, _⟩ | ⟨hj, _, hjb⟩)
          · exact ⟨hj, hjc⟩
          · exact ⟨hj, child.bag_subset_subtreeVerts hjb⟩
      have hdisj_p : Disjoint (inNeighbors G v ∩ (child.subtreeVerts \ child.bag))
          (inNeighbors G v ∩ child.bag.erase v) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
          (Finset.mem_of_mem_erase (Finset.mem_inter.mp h2).2)
      have hbag_sum : ∑ j ∈ inNeighbors G v ∩ child.bag.erase v, (p j).val =
          ∑ j ∈ child.bag.erase v, if G.Adj j v then (projS K child.bag p j).val else 0 := by
        rw [← Finset.sum_filter]
        have hfilt : (child.bag.erase v).filter (fun j ↦ G.Adj j v) =
            inNeighbors G v ∩ child.bag.erase v := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, mem_inNeighbors]
          tauto
        rw [hfilt]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [projS, Finset.mem_of_mem_erase (Finset.mem_inter.mp hj).2]
      rw [hpart, Finset.sum_union hdisj_p, hbag_sum] at hv_orig
      simp only [projS, projC, hv_bag, ↓reduceIte]
      rwa [min_min_add_eq]
    simp only [dpBottomUp]
    refine foldInsertOpt_complete (a := (projS K child.bag p, projC G K child p)) (v := p₀) ?_ ?_
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨projS K child.bag p, projS_mem_enumAssign K child.bag p,
        projC G K child p, projC_mem_enumAssign G K child p, rfl⟩
    · rw [hp₀]; dsimp only
      simp only [hchkV, ↓reduceIte]
      congr 1; refine Prod.ext (Prod.ext ?_ ?_) rfl
      · funext u
        by_cases huv : u = v
        · subst huv; simp [projS, NiceTree.bag]
        · simp [projS, NiceTree.bag, huv]
      · funext u
        by_cases hu : u ∈ child.bag.erase v
        · have hu_bag : u ∈ child.bag := Finset.mem_of_mem_erase hu
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          have hu_par : u ∈ (NiceTree.forget v child).bag := hu
          simp only [hu, hu_par, ↓reduceIte, projC, capAddFin, projS, hv_bag, hu_bag]
          apply Fin.ext
          change min (min (∑ j ∈ inNeighbors G u ∩ (child.subtreeVerts \ child.bag), (p j).val) K +
              if G.Adj v u then (p v).val else 0) K =
            min (∑ j ∈ inNeighbors G u ∩ ((NiceTree.forget v child).subtreeVerts \
              (NiceTree.forget v child).bag), (p j).val) K
          rw [hsub_sdiff]
          have hsplit : ∑ j ∈ inNeighbors G u ∩ insert v (child.subtreeVerts \ child.bag),
              (p j).val =
              (∑ j ∈ inNeighbors G u ∩ (child.subtreeVerts \ child.bag), (p j).val) +
                (if G.Adj v u then (p v).val else 0) := by
            by_cases hadj : G.Adj v u
            · have hv_in : v ∈ inNeighbors G u := mem_inNeighbors.mpr ⟨huv.symm, hadj⟩
              have heq : inNeighbors G u ∩ insert v (child.subtreeVerts \ child.bag) =
                  insert v (inNeighbors G u ∩ (child.subtreeVerts \ child.bag)) := by
                ext j; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun | ⟨_, Or.inl h⟩ => Or.inl h | ⟨hj, Or.inr h⟩ => Or.inr ⟨hj, h⟩,
                  fun | Or.inl h => ⟨h ▸ hv_in, Or.inl h⟩ | Or.inr ⟨hj, h⟩ => ⟨hj, Or.inr h⟩⟩
              rw [heq, Finset.sum_insert (by simp [hv_bag]), add_comm]
              simp [hadj]
            · have hv_notin : v ∉ inNeighbors G u := fun h ↦ hadj (mem_inNeighbors.mp h).2
              have heq : inNeighbors G u ∩ insert v (child.subtreeVerts \ child.bag) =
                  inNeighbors G u ∩ (child.subtreeVerts \ child.bag) := by
                ext j; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun | ⟨hj, Or.inl h⟩ => absurd (h ▸ hj) hv_notin | ⟨hj, Or.inr h⟩ => ⟨hj, h⟩,
                  fun ⟨hj, h⟩ ↦ ⟨hj, Or.inr h⟩⟩
              rw [heq]; simp [hadj]
          rw [hsplit, min_min_add_eq]
        · simp [hu, projC, NiceTree.bag]
  | join left right ihL ihR =>
    intro hloc hcov hchk
    obtain ⟨hbag_eq, hdisj, hlocL, hlocR⟩ := hloc
    have hcovL := hcov.join_left hdisj
    have hcovR := hcov.join_right hbag_eq hdisj
    have hdisjR := NiceTree.disjoint_join_right hbag_eq hdisj
    have hsdiff_union : (NiceTree.join left right).subtreeVerts \
        (NiceTree.join left right).bag =
        (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) := by
      ext u
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union, hbag_eq]
      tauto
    have hsdiff_disj : Disjoint (left.subtreeVerts \ left.bag) (right.subtreeVerts \ right.bag) :=
      Disjoint.mono_right Finset.sdiff_subset hdisj
    have hchkL : ∀ v ∈ left.subtreeVerts \ left.bag,
        check v (p v) (min (∑ j ∈ inNeighbors G v ∩ left.subtreeVerts, (p j).val) K) = true := by
      intro v hv
      have h1 := hchk v (hsdiff_union.symm ▸ Finset.mem_union_left _ hv)
      have hinter : inNeighbors G v ∩ (NiceTree.join left right).subtreeVerts =
          inNeighbors G v ∩ left.subtreeVerts := by
        ext j
        simp only [NiceTree.subtreeVerts, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hj, _⟩; exact ⟨hj, mem_subtreeVerts_of_inNeighbor G hcovL hv hj⟩
        · rintro ⟨hj, hjL⟩; exact ⟨hj, Or.inl hjL⟩
      rwa [hinter] at h1
    have hchkR : ∀ v ∈ right.subtreeVerts \ right.bag,
        check v (p v) (min (∑ j ∈ inNeighbors G v ∩ right.subtreeVerts, (p j).val) K) = true := by
      intro v hv
      have h1 := hchk v (hsdiff_union.symm ▸ Finset.mem_union_right _ hv)
      have hinter : inNeighbors G v ∩ (NiceTree.join left right).subtreeVerts =
          inNeighbors G v ∩ right.subtreeVerts := by
        ext j
        simp only [NiceTree.subtreeVerts, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hj, _⟩; exact ⟨hj, mem_subtreeVerts_of_inNeighbor G hcovR hv hj⟩
        · rintro ⟨hj, hjR⟩; exact ⟨hj, Or.inr hjR⟩
      rwa [hinter] at h1
    obtain ⟨pL, hpL⟩ := Option.isSome_iff_exists.mp (ihL hlocL hcovL hchkL)
    obtain ⟨pR, hpR⟩ := Option.isSome_iff_exists.mp (ihR hlocR hcovR hchkR)
    have hs_eq : projS K left.bag p = projS K right.bag p := by rw [hbag_eq]
    simp only [dpBottomUp]
    refine foldInsertOpt_complete
      (a := (projS K left.bag p, projC G K left p, projC G K right p))
      (v := fun u ↦ if u ∈ left.subtreeVerts then pL u else pR u) ?_ ?_
    · simp only [List.mem_flatMap, List.mem_map]
      refine ⟨projS K left.bag p, projS_mem_enumAssign K left.bag p,
        projC G K left p, projC_mem_enumAssign G K left p,
        projC G K right p, ?_, rfl⟩
      rw [hbag_eq]; exact projC_mem_enumAssign G K right p
    · rw [hpL, hs_eq, hpR]; dsimp only
      congr 1; refine Prod.ext (Prod.ext ?_ ?_) rfl
      · exact hs_eq.symm
      · funext u
        by_cases hu : u ∈ left.bag
        · have hu_par : u ∈ (NiceTree.join left right).bag := hu
          have hu_r : u ∈ right.bag := hbag_eq ▸ hu
          simp only [hu, hu_par, hu_r, ↓reduceIte, capAddFin, projC]
          apply Fin.ext
          change min (min (∑ j ∈ inNeighbors G u ∩ (left.subtreeVerts \ left.bag), (p j).val) K +
              min (∑ j ∈ inNeighbors G u ∩ (right.subtreeVerts \ right.bag), (p j).val) K) K =
            min (∑ j ∈ inNeighbors G u ∩ ((NiceTree.join left right).subtreeVerts \
              (NiceTree.join left right).bag), (p j).val) K
          rw [hsdiff_union, Finset.inter_union_distrib_left,
            Finset.sum_union (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
              hsdiff_disj)]
          omega
        · simp [hu, projC, NiceTree.bag]

/-- **Generic soundness of `dpSolve`**: any profile returned by `dpSolve G K check N.tree`
satisfies `check v (p v) (∑_{j ∈ N_v} p_j) = true` at every vertex `v : V`. -/
theorem dpSolve_sound (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (check : V → Fin (K + 1) → ℕ → Bool) (hcap : CheckCapInvariant K check)
    (N : (underlyingGraph G).NiceTreeDecomposition) {p : V → Fin (K + 1)}
    (hp : dpSolve G K check N.tree = some p) :
    ∀ v : V, check v (p v) (∑ j ∈ inNeighbors G v, (p j).val) = true := by
  obtain ⟨_, _, _, hchk⟩ :=
    dpBottomUp_sound G K check N.tree N.localValid (subtreeCoversEdges_of_decomp N)
      (fun _ ↦ 0) (fun _ ↦ 0) p hp
  intro v
  have hv_mem : v ∈ N.tree.subtreeVerts \ N.tree.bag := by
    rw [N.bag_root, Finset.sdiff_empty]; exact N.exists_mem_bag v
  have hinter : inNeighbors G v ∩ N.tree.subtreeVerts = inNeighbors G v := by
    ext j; simp [N.exists_mem_bag j]
  have h1 := hchk v hv_mem
  rw [hinter, hcap] at h1
  exact h1

/-- **Generic completeness of `dpSolve`**: whenever any discrete profile `p : V → Fin (K + 1)`
satisfies `check` at every vertex `v : V`, `dpSolve G K check N.tree` succeeds (`isSome = true`). -/
theorem dpSolve_complete (G : Digraph V) [DecidableRel G.Adj] (K : ℕ)
    (check : V → Fin (K + 1) → ℕ → Bool) (hcap : CheckCapInvariant K check)
    (N : (underlyingGraph G).NiceTreeDecomposition)
    {p : V → Fin (K + 1)}
    (hp : ∀ v : V, check v (p v) (∑ j ∈ inNeighbors G v, (p j).val) = true) :
    (dpSolve G K check N.tree).isSome = true := by
  have h1 := dpBottomUp_complete G K check p N.tree N.localValid
    (subtreeCoversEdges_of_decomp N) (fun v _ ↦ by
      have hinter : inNeighbors G v ∩ N.tree.subtreeVerts = inNeighbors G v := by
        ext j; simp [N.exists_mem_bag j]
      rw [hinter, hcap]; exact hp v)
  have hs0 : projS K N.tree.bag p = fun _ ↦ 0 := by funext u; simp [projS, N.bag_root]
  have hc0 : projC G K N.tree p = fun _ ↦ 0 := by funext u; simp [projC, N.bag_root]
  rw [hs0, hc0] at h1
  exact h1

end OrderedDP

/-! ### Instantiating Lemma 6.4 for Threshold Games & Divisible Summation Games -/

section ConcreteChecks

/-- Local capped-sum equilibrium check for well-supported `ε`-approximate threshold equilibria
with threshold `1 / 2` on grid `{0, 1/K, ..., 1}`. -/
@[expose] def thresholdCheck {V : Type*} (K : ℕ) (ε : ℚ) (_ : V) (s : Fin (K + 1))
    (sumVal : ℕ) : Bool :=
  if (1 / 2 + ε : ℚ) < (sumVal : ℚ) / (K : ℚ) then decide (s.val = 0)
  else if (sumVal : ℚ) / (K : ℚ) < (1 / 2 - ε : ℚ) then decide (s.val = K)
  else true

theorem thresholdCheck_capInvariant {V : Type*} {K : ℕ} (hK : 1 ≤ K) {ε : ℚ} (hε : ε < 1 / 2) :
    CheckCapInvariant (V := V) K (thresholdCheck K ε) := by
  intro v s a
  unfold thresholdCheck
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  rcases le_or_gt a K with hle | hgt
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hgt.le, div_self hKpos.ne']
    have hgt1 : (1 : ℚ) < (a : ℚ) / (K : ℚ) := by
      rw [one_lt_div hKpos]; exact_mod_cast hgt
    have h1 : (1 / 2 + ε : ℚ) < 1 := by linarith
    have h2 : (1 / 2 + ε : ℚ) < (a : ℚ) / (K : ℚ) := lt_trans h1 hgt1
    simp only [h1, h2, ↓reduceIte]

theorem thresholdCheck_iff {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (hK : 1 ≤ K)
    {ε : ℚ} (hε0 : 0 < ε) (G : Digraph V) [DecidableRel G.Adj] (p : V → Fin (K + 1)) :
    (∀ v : V, thresholdCheck K ε v (p v) (∑ j ∈ inNeighbors G v, (p j).val) = true) ↔
      IsWellSupportedApproxThresholdEq G (1 / 2) (ε : ℝ) (fun v ↦ gridVal K (p v)) := by
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_cast : ∀ v : V,
      ((((∑ j ∈ inNeighbors G v, (p j).val : ℕ) : ℚ) / (K : ℚ) : ℚ) : ℝ) =
        inNeighborSum G (fun u ↦ gridVal K (p u)) v := fun v ↦ by
    rw [inNeighborSum_eq_sum]
    simp only [gridVal_eq_div]
    push_cast
    rw [Finset.sum_div]
  constructor
  · intro hall
    refine ⟨fun v ↦ gridVal_mem_Icc hK (p v), fun i ↦ ?_⟩
    have hi := hall i
    unfold thresholdCheck at hi
    constructor
    · intro hgt
      have hgtQ : (1 / 2 + ε : ℚ) < ((∑ j ∈ inNeighbors G i, (p j).val : ℕ) : ℚ) / (K : ℚ) := by
        rw [← Rat.cast_lt (K := ℝ), hsum_cast i]
        push_cast; linarith
      simp only [hgtQ, ↓reduceIte, decide_eq_true_eq] at hi
      exact (gridVal_eq_zero_iff hK (p i)).mpr hi
    · intro hlt
      have hltQ : ((∑ j ∈ inNeighbors G i, (p j).val : ℕ) : ℚ) / (K : ℚ) < (1 / 2 - ε : ℚ) := by
        rw [← Rat.cast_lt (K := ℝ), hsum_cast i]
        push_cast; linarith
      have hnotgt : ¬ ((1 / 2 + ε : ℚ) <
          ((∑ j ∈ inNeighbors G i, (p j).val : ℕ) : ℚ) / (K : ℚ)) := by linarith
      simp only [hnotgt, hltQ, ↓reduceIte, decide_eq_true_eq] at hi
      exact (gridVal_eq_one_iff hK (p i)).mpr hi
  · rintro ⟨_, hne⟩ i
    unfold thresholdCheck
    split_ifs with hgt hlt
    · have hgtR : 1 / 2 + (ε : ℝ) < inNeighborSum G (fun u ↦ gridVal K (p u)) i := by
        have h1 := (Rat.cast_lt (K := ℝ)).mpr hgt
        rw [hsum_cast i] at h1
        push_cast at h1; linarith
      have hval : (p i).val = 0 := (gridVal_eq_zero_iff hK (p i)).mp ((hne i).1 hgtR)
      simp [hval]
    · have hltR : inNeighborSum G (fun u ↦ gridVal K (p u)) i < 1 / 2 - (ε : ℝ) := by
        have h1 := (Rat.cast_lt (K := ℝ)).mpr hlt
        rw [hsum_cast i] at h1
        push_cast at h1; linarith
      have hval : (p i).val = K := (gridVal_eq_one_iff hK (p i)).mp ((hne i).2 hltR)
      simp [hval]
    · rfl

/-- Local capped-sum equilibrium check for `ε`-approximate pure Nash equilibria of the divisible
summation public goods game on grid `{0, 1/K, ..., 1}`. -/
@[expose] def divisibleSumCheck {V : Type*} (K : ℕ) (ε : ℚ) (_ : V) (s : Fin (K + 1))
    (sumVal : ℕ) : Bool :=
  decide (|(s.val : ℚ) / (K : ℚ) - max (1 - (sumVal : ℚ) / (K : ℚ)) 0| ≤ ε)

theorem divisibleSumCheck_capInvariant {V : Type*} {K : ℕ} (hK : 1 ≤ K) (ε : ℚ) :
    CheckCapInvariant (V := V) K (divisibleSumCheck K ε) := by
  intro v s a
  unfold divisibleSumCheck
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  rcases le_or_gt a K with hle | hgt
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hgt.le, div_self hKpos.ne', sub_self, max_self]
    have hge1 : (1 : ℚ) ≤ (a : ℚ) / (K : ℚ) := by
      rw [one_le_div hKpos]; exact_mod_cast hgt.le
    rw [max_eq_right (by linarith)]

theorem divisibleSumCheck_iff {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (hK : 1 ≤ K) (ε : ℚ)
    (G : Digraph V) [DecidableRel G.Adj] (p : V → Fin (K + 1)) :
    (∀ v : V, divisibleSumCheck K ε v (p v) (∑ j ∈ inNeighbors G v, (p j).val) = true) ↔
      IsApproxDivisibleSumPureNE G (ε : ℝ) (fun v ↦ gridVal K (p v)) := by
  have hsum_cast : ∀ v : V,
      ((∑ j ∈ inNeighbors G v, (p j).val : ℕ) : ℝ) / (K : ℝ) =
        inNeighborSum G (fun u ↦ gridVal K (p u)) v := fun v ↦ by
    rw [inNeighborSum_eq_sum]
    simp only [gridVal_eq_div]
    push_cast
    rw [Finset.sum_div]
  have hpt : ∀ i : V,
      divisibleSumCheck K ε i (p i) (∑ j ∈ inNeighbors G i, (p j).val) = true ↔
      |gridVal K (p i) - divisibleSumBestResponse G (fun u ↦ gridVal K (p u)) i| ≤ (ε : ℝ) := by
    intro i
    unfold divisibleSumCheck
    rw [divisibleSumBestResponse_eq_max, gridVal_eq_div]
    rw [decide_eq_true_eq, ← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_max,
      Rat.cast_one, Rat.cast_zero]
    rw [hsum_cast i]
  constructor
  · intro hall
    exact ⟨fun v ↦ (gridVal_mem_Icc hK (p v)).1, fun i ↦ (hpt i).mp (hall i)⟩
  · rintro ⟨_, hne⟩ i
    exact (hpt i).mpr (hne i)

/-- **Lemma 6.4 (`\label{lem:dp-nash}`, `main.tex:1042-1081`)**:
Given a directed network `G`, grid size `K ≥ 1`, rational accuracy `0 < ε < 1/2`, and a nice tree
decomposition `N` of `underlyingGraph G`, the bottom-up DP `dpSolve G K (thresholdCheck K ε) N.tree`
runs in at most `N.size * (N.width + 2) * (K + 1) ^ (3 * (N.width + 1))` steps, returns a
well-supported `ε`-approximate threshold equilibrium whenever it succeeds, and is guaranteed to
succeed whenever one exists on `{0, 1/K, ..., 1}^V`. -/
theorem dpSolve_thresholdEq {V : Type*} [Fintype V] [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] {K : ℕ} (hK : 1 ≤ K) {ε : ℚ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (N : (underlyingGraph G).NiceTreeDecomposition) :
    dpSteps N.tree K ≤ N.size * (N.width + 2) * (K + 1) ^ (3 * (N.width + 1)) ∧
    (∀ p, dpSolve G K (thresholdCheck K ε) N.tree = some p →
      IsWellSupportedApproxThresholdEq G (1 / 2) (ε : ℝ) (fun v ↦ gridVal K (p v))) ∧
    ((∃ p : V → Fin (K + 1),
        IsWellSupportedApproxThresholdEq G (1 / 2) (ε : ℝ) (fun v ↦ gridVal K (p v))) →
      (dpSolve G K (thresholdCheck K ε) N.tree).isSome = true) := by
  have hcap := thresholdCheck_capInvariant (V := V) hK hε_half
  refine ⟨dpSteps_le N.tree K, fun p hp ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · exact (thresholdCheck_iff hK hε0 G p).mp
      (dpSolve_sound G K (thresholdCheck K ε) hcap N hp)
  · exact dpSolve_complete G K (thresholdCheck K ε) hcap N
      ((thresholdCheck_iff hK hε0 G p).mpr hp)

end ConcreteChecks

/-! ### Asymptotic `O(log n / log log n)` Treewidth Bound and Main Theorems 6.2 & 6.5 -/

section MainPTAS

/-- **Asymptotic collapse for treewidth `w = O(log n / log log n)` (`main.tex:930, 1089`)**:
For `n ≥ 3`, `c > 0`, and `w ≤ c * log n / log (log n)`, we have
`(log n) ^ (3 * (w + 1)) ≤ n ^ (3 * c) * (log n) ^ 3`, reducing `(log n / ε^2)^{O(w)}` to
`poly(n) * (1 / ε)^{O(w)}`. -/
theorem log_pow_le_poly_of_treewidth_bound {n w : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hw : (w : ℝ) ≤ c * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :
    (Real.log (n : ℝ)) ^ (3 * (w + 1)) ≤ (n : ℝ) ^ (3 * c) * (Real.log (n : ℝ)) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  have hmul : (w : ℝ) * Real.log (Real.log (n : ℝ)) ≤ c * Real.log (n : ℝ) :=
    (le_div_iff₀ hll_pos).mp hw
  have hpow_eq : (Real.log (n : ℝ)) ^ (3 * (w + 1)) =
      (Real.log (n : ℝ)) ^ (3 * w) * (Real.log (n : ℝ)) ^ 3 := by
    rw [mul_add, pow_add]
  rw [hpow_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hlhs : (Real.log (n : ℝ)) ^ (3 * w) =
      Real.exp ((3 * (w : ℝ)) * Real.log (Real.log (n : ℝ))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  have hrhs : (n : ℝ) ^ (3 * c) = Real.exp ((3 * c) * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  rw [hlhs, hrhs]
  apply Real.exp_le_exp.mpr
  linarith

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Theorem 6.2 (`\label{thm:ptas}`, `main.tex:927-931`)**:
For any directed network `G` of treewidth `w = digraphTreewidth G`, any good price `p ∈ (0, 1)`,
and any rational accuracy `0 < ε ≤ 1 / 2`, setting `M = max 2 ⌈-2 log p⌉`, `ε_thr = ε / (2 * M)`,
and `K = thresholdGridSize G ε_thr` (matching `min {⌈d / (2 ε_thr)⌉, ⌈32 log n / ε_thr^2⌉}`),
there is a nice tree decomposition `N` of width `≤ w` and size `≤ (3w + 5)(n + 1)` on which the
bottom-up DP `dpSolve G K (thresholdCheck K ε_thr) N.tree` outputs a discrete profile `k` whose
image `thresholdToPublic p ε_thr (gridVal K ∘ k)` is an `ε`-WSNE (and hence `ε`-mixed Nash
equilibrium) of the indivisible max public goods game, using at most
`(3 * w + 5) * (|V| + 1) * (w + 2) * (K + 1) ^ (3 * (w + 1))` DP operations. -/
theorem boundedTreewidth_maxPublicGoods_ptas (G : Digraph V) [DecidableRel G.Adj]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℚ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let w := digraphTreewidth G
    let M : ℕ := max 2 (Nat.ceil (-2 * Real.log p))
    let εThr : ℚ := ε / (2 * (M : ℚ))
    let K := thresholdGridSize G (εThr : ℝ)
    ∃ (N : (underlyingGraph G).NiceTreeDecomposition) (k : V → Fin (K + 1)),
      N.width ≤ w ∧
      dpSteps N.tree K ≤ (3 * w + 5) * (Fintype.card V + 1) * (w + 2) * (K + 1) ^ (3 * (w + 1)) ∧
      dpSolve G K (thresholdCheck K εThr) N.tree = some k ∧
      IsApproxMaxWSNE G p (ε : ℝ)
        (thresholdToPublic p (εThr : ℝ) (fun v ↦ gridVal K (k v))) ∧
      IsApproxMaxMixedNash G p (ε : ℝ)
        (thresholdToPublic p (εThr : ℝ) (fun v ↦ gridVal K (k v))) := by
  intro w M εThr K
  obtain ⟨N, hNw, hNs⟩ := exists_niceTreeDecomposition_of_treewidth G
  have hK : 1 ≤ K := thresholdGridSize_pos G (εThr : ℝ)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_posQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge2Q : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM2
  have hM_ge_log : -2 * Real.log p ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hlog_neg : Real.log p < 0 := Real.log_neg hp0 hp1
  have hεThr_posQ : (0 : ℚ) < εThr := div_pos hε0 (by positivity)
  have hεThr_lt14Q : εThr < 1 / 4 := by
    dsimp only [εThr]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hεThr_posR : (0 : ℝ) < (εThr : ℝ) := by exact_mod_cast hεThr_posQ
  have hεThr_lt14R : (εThr : ℝ) < 1 / 4 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hεThr_lt14Q
    simpa using this
  have hεThr_cast : (εThr : ℝ) = (ε : ℝ) / (2 * (M : ℝ)) := by
    dsimp only [εThr]; push_cast; rfl
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hεR_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
  have hεR_half : (ε : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hε_half; simpa using this
  have hprod_le : -2 * Real.log p * (εThr : ℝ) ≤ (ε : ℝ) / 2 := by
    rw [hεThr_cast]
    have h1 : -2 * Real.log p * ((ε : ℝ) / (2 * (M : ℝ))) ≤
        (M : ℝ) * ((ε : ℝ) / (2 * (M : ℝ))) :=
      mul_le_mul_of_nonneg_right hM_ge_log (by positivity)
    have h2 : (M : ℝ) * ((ε : ℝ) / (2 * (M : ℝ))) = (ε : ℝ) / 2 := by
      field_simp [hM_posR.ne']
    linarith
  have hbound : -2 * Real.log p * (εThr : ℝ) ≤ 1 := by linarith
  obtain ⟨hsteps, hsound, hcomp⟩ :=
    dpSolve_thresholdEq G hK hεThr_posQ (by linarith : εThr < 1 / 2) N
  have hex_disc := exists_discretized_thresholdEq G hεThr_posR (by linarith : (εThr : ℝ) ≤ 1 / 2)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hcomp hex_disc)
  have hthr : IsWellSupportedApproxThresholdEq G (1 / 2) (εThr : ℝ)
      (fun v ↦ gridVal K (k v)) := hsound k hk
  have hws_raw := thresholdToPublic_isApproxMaxWSNE G hp0 hp1 hεThr_posR.le hεThr_lt14R hbound hthr
  have hε_mono : -4 * p * Real.log p * (εThr : ℝ) ≤ (ε : ℝ) := by
    have heq : -4 * p * Real.log p * (εThr : ℝ) = 2 * p * (-2 * Real.log p * (εThr : ℝ)) := by ring
    rw [heq]
    have hnn : 0 ≤ -2 * Real.log p * (εThr : ℝ) := by nlinarith
    nlinarith
  have hws : IsApproxMaxWSNE G p (ε : ℝ)
      (thresholdToPublic p (εThr : ℝ) (fun v ↦ gridVal K (k v))) := by
    refine ⟨hws_raw.1, fun i ↦ ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩⟩
    · linarith [(hws_raw.2 i).1 hpos]
    · linarith [(hws_raw.2 i).2 hlt]
  have hmix : IsApproxMaxMixedNash G p (ε : ℝ)
      (thresholdToPublic p (εThr : ℝ) (fun v ↦ gridVal K (k v))) :=
    hws.isApproxMaxMixedNash hεR_pos.le
  have hsteps_w : dpSteps N.tree K ≤
      (3 * w + 5) * (Fintype.card V + 1) * (w + 2) * (K + 1) ^ (3 * (w + 1)) := by
    calc dpSteps N.tree K
        ≤ N.size * (N.width + 2) * (K + 1) ^ (3 * (N.width + 1)) := hsteps
      _ ≤ ((3 * w + 5) * (Fintype.card V + 1)) * (w + 2) * (K + 1) ^ (3 * (w + 1)) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul hNs (by omega))
          exact Nat.pow_le_pow_right (Nat.succ_pos K) (by omega)
  exact ⟨N, k, hNw, hsteps_w, hk, hws, hmix⟩

/-- **Theorem 6.5 (`\label{thm:ptas-sum2}`, `main.tex:1086-1090`)**:
For any directed network `G` of treewidth `w = digraphTreewidth G` and rational accuracy
`0 < ε ≤ 1`, taking `K = divisibleSumGridSize G ε` (matching
`min {⌈(d + 1) / (2 ε)⌉, ⌈128 log n / ε^2⌉}`) and a nice tree decomposition `N` of width `≤ w`
and size `≤ (3w + 5)(n + 1)`, the bottom-up DP `dpSolve G K (divisibleSumCheck K ε) N.tree`
outputs a discrete profile `k` whose grid evaluation `gridVal K ∘ k` is an `ε`-approximate pure
Nash equilibrium of the divisible summation public goods game, using at most
`(3 * w + 5) * (|V| + 1) * (w + 2) * (K + 1) ^ (3 * (w + 1))` DP operations. -/
theorem boundedTreewidth_divisibleSum_ptas (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let w := digraphTreewidth G
    let K := divisibleSumGridSize G (ε : ℝ)
    ∃ (N : (underlyingGraph G).NiceTreeDecomposition) (k : V → Fin (K + 1)),
      N.width ≤ w ∧
      dpSteps N.tree K ≤ (3 * w + 5) * (Fintype.card V + 1) * (w + 2) * (K + 1) ^ (3 * (w + 1)) ∧
      dpSolve G K (divisibleSumCheck K ε) N.tree = some k ∧
      IsApproxDivisibleSumPureNE G (ε : ℝ) (fun v ↦ gridVal K (k v)) := by
  intro w K
  obtain ⟨N, hNw, hNs⟩ := exists_niceTreeDecomposition_of_treewidth G
  have hK : 1 ≤ K := divisibleSumGridSize_pos G (ε : ℝ)
  have hε0R : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
  have hε1R : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  have hcap := divisibleSumCheck_capInvariant (V := V) hK ε
  obtain ⟨p₀, hp₀⟩ := exists_discretized_divisibleSumPureNE G hε0R hε1R
  have hcomp := dpSolve_complete G K (divisibleSumCheck K ε) hcap N
    ((divisibleSumCheck_iff hK ε G p₀).mpr hp₀)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hcomp
  have hne := (divisibleSumCheck_iff hK ε G k).mp
    (dpSolve_sound G K (divisibleSumCheck K ε) hcap N hk)
  have hsteps_w : dpSteps N.tree K ≤
      (3 * w + 5) * (Fintype.card V + 1) * (w + 2) * (K + 1) ^ (3 * (w + 1)) := by
    calc dpSteps N.tree K
        ≤ N.size * (N.width + 2) * (K + 1) ^ (3 * (N.width + 1)) := dpSteps_le N.tree K
      _ ≤ ((3 * w + 5) * (Fintype.card V + 1)) * (w + 2) * (K + 1) ^ (3 * (w + 1)) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul hNs (by omega))
          exact Nat.pow_le_pow_right (Nat.succ_pos K) (by omega)
  exact ⟨N, k, hNw, hsteps_w, hk, hne⟩

end MainPTAS

end Papers.arxiv_2106_00718

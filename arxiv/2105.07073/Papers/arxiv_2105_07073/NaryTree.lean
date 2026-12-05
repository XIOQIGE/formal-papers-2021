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

public import CslibFrontier.Algorithms.Lean.Huffman.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N-ary Code Trees, Weighted Path Length, and Placeholder Leaf Count

This module formalizes full `n`-ary code trees (`NaryTree n α`), their weighted path length
(Equation (1) of Section 1 of `arXiv:2105.07073`), the placeholder leaf count formula `N_pl`
(Equation (2) of Section 2.1 of `arXiv:2105.07073`), and the canonical equivalence between
`NaryTree 2 α` and `Cslib.Algorithms.Lean.Huffman.CodeTree α`.

## Main definitions

* `Papers.arxiv_2105_07073.NaryTree`: full `n`-ary tree with leaves in `α` and internal nodes
  branching over `Fin n`.
* `NaryTree.leaves`, `NaryTree.leafDepths`, `NaryTree.internalNodeCount`, `NaryTree.maxDepth`:
  structural measurements of an `n`-ary tree.
* `NaryTree.weight`, `NaryTree.weightedPathLength`: total leaf weight and weighted path length
  (Section 1, Equation (1)).
* `optWeight`, `NaryTree.symbolLeaves`, `NaryTree.placeholderLeafCount`, `NaryTree.symbolDepths`:
  zero-weight placeholder handling for `NaryTree n (Option α)`.
* `placeholderCount`: Equation (2) placeholder count
  `N_pl = (n - 2) - ((S_dst + (n - 3)) % (n - 1))` for `n > 2` (and `0` for `n ≤ 2`).
* `NaryTree.equivCodeTree`: canonical equivalence `NaryTree 2 α ≃ CodeTree α`.

## Main results

* `NaryTree.length_leaves_eq_one_add_mul_internalNodeCount`: exact leaf-count identity
  `L = 1 + (n - 1) * I` for every full `n`-ary tree (`1 ≤ n`).
* `NaryTree.weightedPathLength_eq_sum_leafDepths`: Equation (1) external-path-length identity
  `WPL(T) = ∑ (a, d) ∈ T.leafDepths, d • w a`.
* `NaryTree.weightedPathLength_optWeight_eq_sum_symbolDepths`: placeholder leaves contribute zero
  to `WPL`.
* `placeholderCount_unique`, `dvd_add_placeholderCount_sub_one`,
  `exists_naryTree_length_leaves_iff`: uniqueness and necessity/sufficiency of Equation (2) for
  forming a full `n`-ary tree.
* `NaryTree.weightedPathLength_toCodeTree`: exact WPL preservation under
  `NaryTree 2 α ≃ CodeTree α`.
-/

public section

namespace Papers.arxiv_2105_07073

open Cslib.Algorithms.Lean.Huffman

/-- A full `n`-ary code tree with leaf labels in `α`, where every internal node has exactly `n`
children indexed by `Fin n`. -/
inductive NaryTree (n : ℕ) (α : Type*) : Type _
  | leaf (sym : α) : NaryTree n α
  | node (children : Fin n → NaryTree n α) : NaryTree n α

namespace NaryTree

section Structure

variable {n : ℕ} {α β : Type*}

/-- Whether a tree is a single leaf. -/
@[expose] def isLeaf : NaryTree n α → Bool
  | .leaf _ => true
  | .node _ => false

/-- Left-to-right list of leaf labels in `T`. -/
@[expose] def leaves : NaryTree n α → List α
  | .leaf a => [a]
  | .node ch => (List.finRange n).flatMap fun i ↦ (ch i).leaves

/-- Number of internal nodes in `T`. -/
@[expose] def internalNodeCount : NaryTree n α → ℕ
  | .leaf _ => 0
  | .node ch => 1 + ∑ i : Fin n, (ch i).internalNodeCount

/-- Pairs `(a, d)` of each leaf label `a` together with its root-to-leaf depth `d`. -/
@[expose] def leafDepths : NaryTree n α → List (α × ℕ)
  | .leaf a => [(a, 0)]
  | .node ch =>
    (List.finRange n).flatMap fun i ↦ (ch i).leafDepths.map fun p ↦ (p.1, p.2 + 1)

/-- Maximum root-to-leaf depth of `T`. -/
@[expose] def maxDepth : NaryTree n α → ℕ
  | .leaf _ => 0
  | .node ch => (Finset.univ.sup fun i : Fin n ↦ (ch i).maxDepth) + 1

/-- Functorial map on leaf labels. -/
@[expose] def map (f : α → β) : NaryTree n α → NaryTree n β
  | .leaf a => .leaf (f a)
  | .node ch => .node fun i ↦ (ch i).map f

/-- Graft a skeleton `NaryTree n (NaryTree n α)` of subtrees into a single `NaryTree n α`. -/
@[expose] def join : NaryTree n (NaryTree n α) → NaryTree n α
  | .leaf t => t
  | .node ch => .node fun i ↦ (ch i).join

@[simp] theorem leaves_leaf (a : α) : (leaf (n := n) a).leaves = [a] := rfl

@[simp] theorem leaves_node (ch : Fin n → NaryTree n α) :
    (node ch).leaves = (List.finRange n).flatMap fun i ↦ (ch i).leaves := rfl

@[simp] theorem internalNodeCount_leaf (a : α) :
    (leaf (n := n) a).internalNodeCount = 0 := rfl

@[simp] theorem internalNodeCount_node (ch : Fin n → NaryTree n α) :
    (node ch).internalNodeCount = 1 + ∑ i : Fin n, (ch i).internalNodeCount := rfl

@[simp] theorem leafDepths_leaf (a : α) : (leaf (n := n) a).leafDepths = [(a, 0)] := rfl

@[simp] theorem leafDepths_node (ch : Fin n → NaryTree n α) :
    (node ch).leafDepths =
      (List.finRange n).flatMap fun i ↦ (ch i).leafDepths.map fun p ↦ (p.1, p.2 + 1) := rfl

@[simp] theorem maxDepth_leaf (a : α) : (leaf (n := n) a).maxDepth = 0 := rfl

@[simp] theorem maxDepth_node (ch : Fin n → NaryTree n α) :
    (node ch).maxDepth = (Finset.univ.sup fun i : Fin n ↦ (ch i).maxDepth) + 1 := rfl

@[simp] theorem map_leaf (f : α → β) (a : α) : (leaf (n := n) a).map f = leaf (f a) := rfl

@[simp] theorem map_node (f : α → β) (ch : Fin n → NaryTree n α) :
    (node ch).map f = node fun i ↦ (ch i).map f := rfl

@[simp] theorem join_leaf (t : NaryTree n α) : (leaf (n := n) t).join = t := rfl

@[simp] theorem join_node (ch : Fin n → NaryTree n (NaryTree n α)) :
    (node ch).join = node fun i ↦ (ch i).join := rfl

private theorem sum_map_finRange {γ : Type*} [AddCommMonoid γ] (f : Fin n → γ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h1 : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [Finset.sum, h1, Multiset.map_coe, Multiset.sum_coe]

private theorem flatten_flatMap {γ δ : Type*} (l : List γ) (f : γ → List (List δ)) :
    (l.flatMap f).flatten = l.flatMap fun a ↦ (f a).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatten_append, ih]

private theorem sum_flatMap {γ δ : Type*} [AddCommMonoid δ] (l : List γ) (f : γ → List δ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The number of leaves in `node ch` is the sum of its children's leaf counts. -/
theorem length_leaves_node (ch : Fin n → NaryTree n α) :
    (node ch).leaves.length = ∑ i : Fin n, (ch i).leaves.length := by
  rw [leaves_node, List.length_flatMap, sum_map_finRange]

/-- Every full `n`-ary tree (`1 ≤ n`) has at least one leaf. -/
theorem one_le_length_leaves (hn : 1 ≤ n) (T : NaryTree n α) : 1 ≤ T.leaves.length := by
  induction T with
  | leaf _ => simp
  | node ch ih =>
    rw [length_leaves_node]
    have h0 : 1 ≤ (ch ⟨0, by omega⟩).leaves.length := ih ⟨0, by omega⟩
    exact h0.trans (Finset.single_le_sum (f := fun i ↦ (ch i).leaves.length)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))

/-- Every full `n`-ary tree (`1 ≤ n`) has a nonempty leaf list. -/
theorem leaves_ne_nil (hn : 1 ≤ n) (T : NaryTree n α) : T.leaves ≠ [] :=
  List.ne_nil_of_length_pos (T.one_le_length_leaves hn)

/-- Exact leaf-count identity for full `n`-ary trees (`1 ≤ n`): a tree with `I` internal nodes has
`1 + (n - 1) * I` leaves. -/
theorem length_leaves_eq_one_add_mul_internalNodeCount (hn : 1 ≤ n) (T : NaryTree n α) :
    T.leaves.length = 1 + (n - 1) * T.internalNodeCount := by
  induction T with
  | leaf _ => simp
  | node ch ih =>
    rw [length_leaves_node, internalNodeCount_node]
    have hsum : ∑ i : Fin n, (ch i).leaves.length =
        ∑ i : Fin n, (1 + (n - 1) * (ch i).internalNodeCount) :=
      Finset.sum_congr rfl fun i _ ↦ ih i
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hdecomp : n = 1 + (n - 1) := by omega
    calc n + (n - 1) * ∑ i : Fin n, (ch i).internalNodeCount
        = 1 + (n - 1) + (n - 1) * ∑ i : Fin n, (ch i).internalNodeCount := by rw [← hdecomp]
      _ = 1 + (n - 1) * (1 + ∑ i : Fin n, (ch i).internalNodeCount) := by ring

/-- Every full `n`-ary tree (`1 ≤ n`) has leaf count congruent to `1` modulo `n - 1`. -/
theorem dvd_length_leaves_sub_one (hn : 1 ≤ n) (T : NaryTree n α) :
    n - 1 ∣ T.leaves.length - 1 := by
  rw [T.length_leaves_eq_one_add_mul_internalNodeCount hn, Nat.add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- Every non-leaf full `n`-ary tree (`2 ≤ n`) has at least `n` leaves. -/
theorem degree_le_length_leaves_of_node (hn : 1 ≤ n) (ch : Fin n → NaryTree n α) :
    n ≤ (node ch).leaves.length := by
  rw [length_leaves_node]
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, (ch i).leaves.length :=
      Finset.sum_le_sum fun i _ ↦ (ch i).one_le_length_leaves hn

/-- For `2 ≤ n`, any full `n`-ary tree with a single leaf is `leaf a`. -/
theorem eq_leaf_of_leaves_perm_singleton (hn : 2 ≤ n) {T : NaryTree n α} {a : α}
    (h : T.leaves.Perm [a]) : T = leaf a := by
  cases T with
  | leaf b => exact congrArg leaf (List.singleton_inj.mp h.eq_singleton)
  | node ch =>
    have hlen := h.length_eq
    have hdeg := degree_le_length_leaves_of_node (by omega) ch
    simp only [List.length_singleton] at hlen
    omega

/-- Mapping `f` over leaves distributes over `NaryTree.leaves`. -/
@[simp] theorem leaves_map (f : α → β) (T : NaryTree n α) :
    (T.map f).leaves = T.leaves.map f := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [map_node, leaves_node, List.map_flatMap]
    exact List.flatMap_congr fun i _ ↦ ih i

/-- Grafting `T.map leaf` recovers `T`. -/
@[simp] theorem join_map_leaf (T : NaryTree n α) : (T.map leaf).join = T := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [map_node, join_node]
    exact congrArg node (funext ih)

/-- Leaves of a grafted tree equal the flattened leaves of the skeleton's subtrees. -/
theorem leaves_join (S : NaryTree n (NaryTree n α)) :
    S.join.leaves = (S.leaves.map leaves).flatten := by
  induction S with
  | leaf t => simp
  | node ch ih =>
    simp only [join_node, leaves_node, List.map_flatMap, flatten_flatMap]
    exact List.flatMap_congr fun i _ ↦ ih i

/-- The first projections of `leafDepths` recover `leaves` in exact order. -/
@[simp] theorem map_fst_leafDepths (T : NaryTree n α) :
    T.leafDepths.map Prod.fst = T.leaves := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [leafDepths, leaves_node, List.map_flatMap]
    refine List.flatMap_congr fun i _ ↦ ?_
    simpa [List.map_map, Function.comp_def] using ih i

/-- Every leaf depth is bounded by `T.maxDepth`. -/
theorem snd_le_maxDepth_of_mem_leafDepths {T : NaryTree n α} {p : α × ℕ}
    (hp : p ∈ T.leafDepths) : p.2 ≤ T.maxDepth := by
  induction T generalizing p with
  | leaf a =>
    simp only [leafDepths_leaf, List.mem_singleton] at hp
    subst hp
    exact le_rfl
  | node ch ih =>
    simp only [leafDepths, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨i, _, q, hq, rfl⟩
    rw [maxDepth_node]
    exact Nat.succ_le_succ ((ih i hq).trans (Finset.le_sup (f := fun j ↦ (ch j).maxDepth)
      (Finset.mem_univ i)))

/-- Permuting children of an internal node by `e : Fin n ≃ Fin n` preserves `leaves` up to
permutation. -/
theorem leaves_node_comp_perm (ch : Fin n → NaryTree n α) (e : Fin n ≃ Fin n) :
    (node (ch ∘ e)).leaves.Perm (node ch).leaves := by
  simp only [leaves_node]
  have hperm : ((List.finRange n).map e).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.injective)
      (List.nodup_finRange n)).mpr fun i ↦ ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨e.symm i, e.apply_symm_apply i⟩
  simpa [List.flatMap_map, Function.comp_def] using
    hperm.flatMap (f := fun i ↦ (ch i).leaves) (g := fun i ↦ (ch i).leaves)
      (fun _ _ ↦ List.Perm.refl _)

end Structure

/-! ## Subtree weight and weighted path length (Section 1, Equation (1)) -/

section Weights

variable {n : ℕ} {α β : Type*}

/-- Total weight of all leaves in `T` under symbol weight function `w`. -/
@[expose] def weight [AddCommMonoid β] (w : α → β) : NaryTree n α → β
  | .leaf a => w a
  | .node ch => ∑ i : Fin n, (ch i).weight w

/-- Weighted external path length of an `n`-ary tree `T` (Section 1, Equation (1) of
`arXiv:2105.07073`): `0` at a leaf, and `∑ i, (ch i).weightedPathLength w + ∑ i, (ch i).weight w`
at an internal node. -/
@[expose] def weightedPathLength [AddCommMonoid β] (w : α → β) : NaryTree n α → β
  | .leaf _ => 0
  | .node ch => (∑ i : Fin n, (ch i).weightedPathLength w) + ∑ i : Fin n, (ch i).weight w

@[simp] theorem weight_leaf [AddCommMonoid β] (w : α → β) (a : α) :
    (leaf (n := n) a).weight w = w a := rfl

@[simp] theorem weight_node [AddCommMonoid β] (w : α → β) (ch : Fin n → NaryTree n α) :
    (node ch).weight w = ∑ i : Fin n, (ch i).weight w := rfl

@[simp] theorem weightedPathLength_leaf [AddCommMonoid β] (w : α → β) (a : α) :
    (leaf (n := n) a).weightedPathLength w = 0 := rfl

@[simp] theorem weightedPathLength_node [AddCommMonoid β] (w : α → β)
    (ch : Fin n → NaryTree n α) :
    (node ch).weightedPathLength w =
      (∑ i : Fin n, (ch i).weightedPathLength w) + ∑ i : Fin n, (ch i).weight w := rfl

/-- Weight is invariant under relabeling when weights agree on images. -/
theorem weight_map {γ : Type*} [AddCommMonoid β] {w₁ : α → β} {w₂ : γ → β} {f : α → γ}
    (T : NaryTree n α) (hw : ∀ a, w₂ (f a) = w₁ a) :
    (T.map f).weight w₂ = T.weight w₁ := by
  induction T with
  | leaf a => exact hw a
  | node ch ih =>
    simp only [map_node, weight_node]
    exact Finset.sum_congr rfl fun i _ ↦ ih i

/-- Total tree weight equals the sum of leaf weights. -/
theorem weight_eq_sum_leaves [AddCommMonoid β] (w : α → β) (T : NaryTree n α) :
    T.weight w = (T.leaves.map w).sum := by
  induction T with
  | leaf a => simp
  | node ch ih =>
    simp only [weight_node, leaves_node, List.map_flatMap, sum_flatMap]
    rw [← sum_map_finRange]
    exact congrArg List.sum (List.map_congr_left fun i _ ↦ ih i)

/-- Trees with permuted leaf multisets have equal total weight. -/
theorem weight_eq_of_leaves_perm [AddCommMonoid β] (w : α → β) {T₁ T₂ : NaryTree n α}
    (h : T₁.leaves.Perm T₂.leaves) : T₁.weight w = T₂.weight w := by
  rw [weight_eq_sum_leaves, weight_eq_sum_leaves]
  exact (h.map w).sum_eq

/-- If all leaves of `T` have nonnegative weight, then `0 ≤ T.weight w`. -/
theorem weight_nonneg [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {T : NaryTree n α} (hw : ∀ a ∈ T.leaves, 0 ≤ w a) :
    0 ≤ T.weight w := by
  rw [weight_eq_sum_leaves]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact hw a ha

/-- **Section 1, Equation (1) (`WPL(T) = ∑ w_i * d_i`)**: the recursive weighted path length equals
the sum over all leaves of `depth • weight`. -/
theorem weightedPathLength_eq_sum_leafDepths [AddCommMonoid β] (w : α → β) (T : NaryTree n α) :
    T.weightedPathLength w = (T.leafDepths.map fun p ↦ p.2 • w p.1).sum := by
  induction T with
  | leaf a => simp
  | node ch ih =>
    have hshift (U : NaryTree n α) :
        ((U.leafDepths.map fun p ↦ (p.1, p.2 + 1)).map fun p ↦ p.2 • w p.1).sum =
          (U.leafDepths.map fun p ↦ p.2 • w p.1).sum + U.weight w := by
      rw [weight_eq_sum_leaves, ← map_fst_leafDepths U, List.map_map, List.map_map]
      simp only [Function.comp_def, succ_nsmul, List.sum_map_add]
    simp only [weightedPathLength_node, leafDepths, List.map_flatMap, sum_flatMap]
    rw [← Finset.sum_add_distrib, ← sum_map_finRange]
    exact congrArg List.sum (List.map_congr_left fun i _ ↦ by rw [ih i, ← hshift (ch i)])

/-- Weight of a grafted tree equals skeleton weight under subtree weights. -/
theorem weight_join [AddCommMonoid β] (w : α → β) (S : NaryTree n (NaryTree n α)) :
    S.join.weight w = S.weight (fun t ↦ t.weight w) := by
  induction S with
  | leaf _ => rfl
  | node ch ih =>
    simp only [join_node, weight_node]
    exact Finset.sum_congr rfl fun i _ ↦ ih i

/-- Compositional path-length identity for grafting subtrees onto an `n`-ary skeleton. -/
theorem weightedPathLength_join [AddCommMonoid β] (w : α → β) (S : NaryTree n (NaryTree n α)) :
    S.join.weightedPathLength w =
      S.weightedPathLength (fun t ↦ t.weight w) +
        (S.leaves.map fun t ↦ t.weightedPathLength w).sum := by
  induction S with
  | leaf t => simp
  | node ch ih =>
    simp only [join_node, weightedPathLength_node, leaves_node, List.map_flatMap, sum_flatMap]
    have hchild : ∑ i : Fin n, (ch i).join.weightedPathLength w =
        (∑ i : Fin n, (ch i).weightedPathLength (fun t ↦ t.weight w)) +
          ∑ i : Fin n, ((ch i).leaves.map fun t ↦ t.weightedPathLength w).sum := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ ih i
    have hwt : ∑ i : Fin n, (ch i).join.weight w =
        ∑ i : Fin n, (ch i).weight (fun t ↦ t.weight w) :=
      Finset.sum_congr rfl fun i _ ↦ weight_join w (ch i)
    rw [hchild, hwt, sum_map_finRange]
    ac_rfl

/-- Permuting children of an internal node leaves `weightedPathLength` unchanged. -/
theorem weightedPathLength_node_comp [AddCommMonoid β] (w : α → β)
    (ch : Fin n → NaryTree n α) (e : Fin n ≃ Fin n) :
    (node (ch ∘ e)).weightedPathLength w = (node ch).weightedPathLength w := by
  simp only [weightedPathLength_node, Function.comp_apply]
  rw [Equiv.sum_comp e (fun i ↦ (ch i).weightedPathLength w),
    Equiv.sum_comp e (fun i ↦ (ch i).weight w)]

end Weights

/-! ## Placeholder leaves (zero-weight `none` leaves) -/

section Placeholders

variable {n : ℕ} {α β : Type*}

/-- Lift a symbol weight function `w : α → β` to `Option α` by giving placeholder leaves (`none`)
weight `0` (Section 2.1 of `arXiv:2105.07073`). -/
@[expose] def optWeight [Zero β] (w : α → β) : Option α → β
  | some a => w a
  | none => 0

@[simp] theorem optWeight_some [Zero β] (w : α → β) (a : α) : optWeight w (some a) = w a := rfl

@[simp] theorem optWeight_none [Zero β] (w : α → β) : optWeight w none = 0 := rfl

/-- Non-placeholder symbol leaves of `T : NaryTree n (Option α)` in left-to-right order. -/
@[expose] def symbolLeaves (T : NaryTree n (Option α)) : List α :=
  T.leaves.filterMap id

/-- Number of placeholder (`none`) leaves in `T : NaryTree n (Option α)`. -/
@[expose] def placeholderLeafCount (T : NaryTree n (Option α)) : ℕ :=
  (T.leaves.filter Option.isNone).length

/-- `(symbol, depth)` pairs for non-placeholder leaves of `T : NaryTree n (Option α)`. -/
@[expose] def symbolDepths (T : NaryTree n (Option α)) : List (α × ℕ) :=
  T.leafDepths.filterMap fun p ↦ p.1.map fun a ↦ (a, p.2)

/-- Equation lemma characterizing `symbolLeaves` via `List.filterMap id`. -/
theorem symbolLeaves_eq_filterMap (T : NaryTree n (Option α)) :
    T.symbolLeaves = T.leaves.filterMap id := rfl

@[simp] theorem symbolLeaves_leaf_some (a : α) :
    (leaf (n := n) (some a)).symbolLeaves = [a] := rfl

@[simp] theorem symbolLeaves_leaf_none :
    (leaf (n := n) (none : Option α)).symbolLeaves = [] := rfl

/-- `symbolLeaves` distributes over internal nodes. -/
theorem symbolLeaves_node (ch : Fin n → NaryTree n (Option α)) :
    (node ch).symbolLeaves = (List.finRange n).flatMap fun i ↦ (ch i).symbolLeaves := by
  simp [symbolLeaves, List.filterMap_flatMap]

/-- Equation lemma characterizing `placeholderLeafCount` via `List.filter Option.isNone`. -/
theorem placeholderLeafCount_eq_length_filter (T : NaryTree n (Option α)) :
    T.placeholderLeafCount = (T.leaves.filter Option.isNone).length := rfl

/-- Equation lemma characterizing `symbolDepths` via `List.filterMap`. -/
theorem symbolDepths_eq_filterMap (T : NaryTree n (Option α)) :
    T.symbolDepths = T.leafDepths.filterMap fun p ↦ p.1.map fun a ↦ (a, p.2) := rfl

/-- The total leaf count equals the sum of symbol leaves and placeholder leaves (Section 2.1,
`N_pl + S_dst`). -/
theorem length_leaves_eq_symbol_add_placeholder (T : NaryTree n (Option α)) :
    T.leaves.length = T.symbolLeaves.length + T.placeholderLeafCount := by
  unfold symbolLeaves placeholderLeafCount
  induction T.leaves with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp only [List.length_cons, List.filterMap_cons, id_eq, Option.isNone_none,
        List.filter_cons_of_pos, ih]; omega
    | some a => simp only [List.length_cons, List.filterMap_cons, id_eq, Option.isNone_some,
        Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, ih]; omega

/-- Placeholder (`none`) leaves have weight `0` and contribute nothing to weighted path length. -/
theorem weightedPathLength_optWeight_eq_sum_symbolDepths [AddCommMonoid β] (w : α → β)
    (T : NaryTree n (Option α)) :
    T.weightedPathLength (optWeight w) = (T.symbolDepths.map fun p ↦ p.2 • w p.1).sum := by
  rw [weightedPathLength_eq_sum_leafDepths]
  unfold symbolDepths
  induction T.leafDepths with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, d⟩
    cases x with
    | none =>
      simp only [List.map_cons, List.sum_cons, optWeight_none, nsmul_zero, zero_add,
        List.filterMap_cons, Option.map_none]
      exact ih
    | some a =>
      simp only [List.map_cons, List.sum_cons, optWeight_some, List.filterMap_cons,
        Option.map_some, ih]

/-- First projections of `symbolDepths` recover `symbolLeaves`. -/
@[simp] theorem map_fst_symbolDepths (T : NaryTree n (Option α)) :
    T.symbolDepths.map Prod.fst = T.symbolLeaves := by
  unfold symbolDepths symbolLeaves
  rw [← map_fst_leafDepths T]
  induction T.leafDepths with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, d⟩
    cases x <;> simp [ih]

end Placeholders

/-! ## Placeholder leaf formula (Section 2.1, Equation (2)) -/

/-- **Section 2.1, Equation (2)**: number `N_pl` of zero-probability placeholder leaf nodes needed
for an `n`-ary Huffman tree over `s` distinct symbols to form a full `n`-ary tree:
`N_pl = (n - 2) - ((s + (n - 3)) % (n - 1))` for `n > 2`, and `0` for `n ≤ 2`. -/
@[expose] def placeholderCount (n s : ℕ) : ℕ :=
  if n ≤ 2 then 0 else (n - 2) - ((s + (n - 3)) % (n - 1))

/-- For `n > 2`, `placeholderCount n s` matches Equation (2) verbatim. -/
theorem placeholderCount_of_gt_two {n : ℕ} (hn : 2 < n) (s : ℕ) :
    placeholderCount n s = (n - 2) - ((s + (n - 3)) % (n - 1)) := by
  simp [placeholderCount, Nat.not_le.mpr hn]

/-- For binary (`n = 2`) Huffman trees, zero placeholder nodes are needed. -/
@[simp] theorem placeholderCount_two (s : ℕ) : placeholderCount 2 s = 0 := rfl

/-- The placeholder count is strictly less than `n - 1` whenever `2 ≤ n`. -/
theorem placeholderCount_lt {n : ℕ} (hn : 2 ≤ n) (s : ℕ) : placeholderCount n s < n - 1 := by
  unfold placeholderCount
  split_ifs with h
  · omega
  · omega

/-- For `2 ≤ n` and `1 ≤ s`, adding `placeholderCount n s` leaves makes the total leaf count
congruent to `1` modulo `n - 1` (i.e., `n - 1 ∣ s + placeholderCount n s - 1`). -/
theorem dvd_add_placeholderCount_sub_one {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) :
    n - 1 ∣ s + placeholderCount n s - 1 := by
  unfold placeholderCount
  split_ifs with h
  · have : n - 1 = 1 := by omega
    rw [this]
    exact one_dvd _
  · have hm : 0 < n - 1 := by omega
    set r := (s + (n - 3)) % (n - 1)
    set q := (s + (n - 3)) / (n - 1)
    have hrem_lt : r < n - 1 := Nat.mod_lt _ hm
    have hdiv : (n - 1) * q + r = s + (n - 3) := Nat.div_add_mod (s + (n - 3)) (n - 1)
    refine ⟨q, ?_⟩
    omega

/-- **Uniqueness of Equation (2)**: for `2 ≤ n` and `1 ≤ s`, `placeholderCount n s` is the unique
natural number `p < n - 1` such that `n - 1 ∣ s + p - 1`. -/
theorem placeholderCount_unique {n s p : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    (hp : p < n - 1) (hdvd : n - 1 ∣ s + p - 1) : p = placeholderCount n s := by
  have hdvd₀ := dvd_add_placeholderCount_sub_one hn hs
  have hlt₀ := placeholderCount_lt hn s
  rcases hdvd with ⟨k₁, hk₁⟩
  rcases hdvd₀ with ⟨k₂, hk₂⟩
  have hdiff : (n - 1) * k₁ + 1 = s + p := by omega
  have hdiff₀ : (n - 1) * k₂ + 1 = s + placeholderCount n s := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : k₁ < k₂ := by nlinarith
    have : k₁ + 1 ≤ k₂ := this
    nlinarith
  · have : k₂ < k₁ := by nlinarith
    have : k₂ + 1 ≤ k₁ := this
    nlinarith

/-- Whenever `2 ≤ n` and there are at least `2` distinct symbols, the padded leaf count
`s + placeholderCount n s` is at least `n`, guaranteeing at least one merge step. -/
theorem degree_le_add_placeholderCount {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) :
    n ≤ s + placeholderCount n s := by
  rcases dvd_add_placeholderCount_sub_one (s := s) hn (by omega) with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hle : n - 1 ≤ (n - 1) * k := by simpa using Nat.mul_le_mul_left (n - 1) hk_pos
  omega

/-- A full `n`-ary tree (`2 ≤ n`) with `L ≥ 1` leaves exists if and only if `n - 1 ∣ L - 1`. -/
theorem exists_naryTree_length_leaves_iff {n L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L) :
    (∃ T : NaryTree n Unit, T.leaves.length = L) ↔ n - 1 ∣ L - 1 := by
  constructor
  · rintro ⟨T, rfl⟩
    exact T.dvd_length_leaves_sub_one (by omega)
  · rintro ⟨k, hk⟩
    have hL_eq : L = 1 + (n - 1) * k := by omega
    subst hL_eq
    induction k with
    | zero => exact ⟨.leaf (), rfl⟩
    | succ k ih =>
      rcases ih (by omega) (by omega) with ⟨T, hT⟩
      let ch : Fin n → NaryTree n Unit := fun i ↦ if i.val = 0 then T else .leaf ()
      refine ⟨.node ch, ?_⟩
      rw [length_leaves_node]
      have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      have hrest : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (ch i).leaves.length = n - 1 := by
        have hconst : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            (ch i).leaves.length = 1 := by
          intro i hi
          have hne : i.val ≠ 0 := by
            intro hv
            exact (Finset.mem_erase.mp hi).1 (Fin.ext hv)
          simp [ch, hne]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h0,
          Finset.card_univ, Fintype.card_fin]
        simp
      have hhead : (ch ⟨0, by omega⟩).leaves.length = 1 + (n - 1) * k := by
        simpa [ch] using hT
      rw [hhead, hrest]
      ring

/-- Equation (2) instantiated on Section 2.3.1 (`n = 16`, `S_dst = 9`): `7` placeholders. -/
theorem placeholderCount_sixteen_nine : placeholderCount 16 9 = 7 := by decide

/-! ## Canonical equivalence between `NaryTree 2 α` and `CodeTree α` -/

section BinaryEquiv

variable {α β : Type*}

/-- Convert a full 2-ary `NaryTree 2 α` to `Cslib.Algorithms.Lean.Huffman.CodeTree α`. -/
@[expose] def toCodeTree : NaryTree 2 α → CodeTree α
  | .leaf a => .leaf a
  | .node ch => .branch (toCodeTree (ch 0)) (toCodeTree (ch 1))

/-- Convert `Cslib.Algorithms.Lean.Huffman.CodeTree α` to a full 2-ary `NaryTree 2 α`. -/
@[expose] def ofCodeTree : CodeTree α → NaryTree 2 α
  | .leaf a => .leaf a
  | .branch l r => .node fun i ↦ if i.val = 0 then ofCodeTree l else ofCodeTree r

@[simp] theorem toCodeTree_ofCodeTree (T : CodeTree α) : toCodeTree (ofCodeTree T) = T := by
  induction T with
  | leaf _ => rfl
  | branch l r ihl ihr => simp [ofCodeTree, toCodeTree, ihl, ihr]

@[simp] theorem ofCodeTree_toCodeTree (T : NaryTree 2 α) : ofCodeTree (toCodeTree T) = T := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [toCodeTree, ofCodeTree]
    refine congrArg node (funext fun i ↦ ?_)
    rcases i with ⟨_ | _ | _, hi⟩
    · exact ih 0
    · exact ih 1
    · omega

/-- Canonical equivalence between `NaryTree 2 α` and `Cslib.Algorithms.Lean.Huffman.CodeTree α`. -/
def equivCodeTree (α : Type*) : NaryTree 2 α ≃ CodeTree α where
  toFun := toCodeTree
  invFun := ofCodeTree
  left_inv := ofCodeTree_toCodeTree
  right_inv := toCodeTree_ofCodeTree

/-- `toCodeTree` preserves the left-to-right leaf list. -/
@[simp] theorem leaves_toCodeTree (T : NaryTree 2 α) : (toCodeTree T).leaves = T.leaves := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [toCodeTree, CodeTree.leaves_branch, leaves_node, List.finRange_succ,
      List.finRange_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil]
    simpa using congrArg₂ (· ++ ·) (ih 0) (ih 1)

/-- `toCodeTree` preserves subtree weight. -/
@[simp] theorem weight_toCodeTree [AddCommMonoid β] (w : α → β) (T : NaryTree 2 α) :
    (toCodeTree T).weight w = T.weight w := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [toCodeTree, CodeTree.weight_branch, weight_node, Fin.sum_univ_two, ih 0, ih 1]

/-- `toCodeTree` preserves weighted path length. -/
@[simp] theorem weightedPathLength_toCodeTree [AddCommMonoid β] (w : α → β) (T : NaryTree 2 α) :
    (toCodeTree T).weightedPathLength w = T.weightedPathLength w := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [toCodeTree, CodeTree.weightedPathLength_branch, weightedPathLength_node,
      Fin.sum_univ_two, ih 0, ih 1, weight_toCodeTree]

/-- `ofCodeTree` preserves the left-to-right leaf list. -/
@[simp] theorem leaves_ofCodeTree (T : CodeTree α) : (ofCodeTree T).leaves = T.leaves := by
  rw [← leaves_toCodeTree, toCodeTree_ofCodeTree]

/-- `ofCodeTree` preserves subtree weight. -/
@[simp] theorem weight_ofCodeTree [AddCommMonoid β] (w : α → β) (T : CodeTree α) :
    (ofCodeTree T).weight w = T.weight w := by
  rw [← weight_toCodeTree, toCodeTree_ofCodeTree]

/-- `ofCodeTree` preserves weighted path length. -/
@[simp] theorem weightedPathLength_ofCodeTree [AddCommMonoid β] (w : α → β) (T : CodeTree α) :
    (ofCodeTree T).weightedPathLength w = T.weightedPathLength w := by
  rw [← weightedPathLength_toCodeTree, toCodeTree_ofCodeTree]

end BinaryEquiv

end NaryTree

end Papers.arxiv_2105_07073

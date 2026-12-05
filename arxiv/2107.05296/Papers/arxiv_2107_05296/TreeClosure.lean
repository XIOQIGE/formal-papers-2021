module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar, Felipe Ferreira Santos,
   "Separating LREC from LFP", arXiv:2107.05296, https://arxiv.org/abs/2107.05296. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Pebbling.BinaryTree
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Binary Tree Closure, Frontiers, and Circuit Geometry

This module formalizes the first half of Section 4 (`extender.tex`,
`arXiv:2107.05296`) of Dawar and Ferreira Santos, *Separating LREC from LFP*: complete binary tree
geometry on `Cslib.Pebbling.BinaryTreeVertex n`, related triples, closure, minimum height
invariance (Proposition 4.1), connected sets, enclosing sets, frontiers, the frontier height bound
(Proposition 4.2), and the linear-algebraic circuit theorem for leaf indicators over `ZMod p`.

## Main definitions

* `Papers.arxiv_2107_05296.TreeNode`: alias for `Cslib.Pebbling.BinaryTreeVertex`.
* `Papers.arxiv_2107_05296.height`, `IsLeaf`, `IsAncestor`, `IsChild`, `child`, `parent`,
  `sibling`, `leafBelow`, `allVertices`: tree navigation and enumeration.
* `Papers.arxiv_2107_05296.IsClosed`, `closure`, `minHeight`, `maxHeight`, `IsConnected`,
  `Encloses`, `MinimallyEncloses`, `frontier`: closure and frontier geometry.
* `Papers.arxiv_2107_05296.leafIndicator`: indicator vector in `(Fin n → Bool) → ZMod p`.

## Main results

* `Papers.arxiv_2107_05296.minHeight_closure`: Proposition 4.1 (`extender.tex:13-20`).
* `Papers.arxiv_2107_05296.setHeight_lt_card_frontier`: Proposition 4.2 (`extender.tex:43-46`).
* `Papers.arxiv_2107_05296.exists_minimallyEncloses_of_linearDependent`: binary tree circuit
  characterization over `ZMod p`.
* `Papers.arxiv_2107_05296.card_frontier_closure_le`: `|frontier (closure X)| ≤ |X|`.
* `Papers.arxiv_2107_05296.exists_circuit_of_mem_closure`: minimal enclosing circuit witnessing
  `v ∈ closure X`.
-/

public section

namespace Papers.arxiv_2107_05296

open Cslib.Pebbling

/-- Vertices of the complete binary tree of height `n`, reusing
`Cslib.Pebbling.BinaryTreeVertex n`. -/
abbrev TreeNode (n : ℕ) := BinaryTreeVertex n

/-! ### Basic tree geometry and finite enumeration -/

/-- Height of a node in the complete binary tree of height `n` (`0` at leaves, `n` at root). -/
@[expose] def height {n : ℕ} (v : TreeNode n) : ℕ :=
  n - v.path.length

/-- A node is a leaf iff its depth equals `n` (equivalently, its height is `0`). -/
@[expose] def IsLeaf {n : ℕ} (v : TreeNode n) : Prop :=
  v.path.length = n

/-- `u` is an ancestor of `v` iff `u.path` is a prefix of `v.path`. -/
@[expose] def IsAncestor {n : ℕ} (u v : TreeNode n) : Prop :=
  u.path <+: v.path

instance {n : ℕ} (u v : TreeNode n) : Decidable (IsAncestor u v) :=
  inferInstanceAs (Decidable (u.path <+: v.path))

/-- `v` is a child of `u` (directed edge `E(u, v)` from parent `u` to child `v`). -/
@[expose] def IsChild {n : ℕ} (u v : TreeNode n) : Prop :=
  ∃ b : Bool, v.path = u.path ++ [b]

/-- The `b`-child (`false` = left, `true` = right) of an internal node `v`. -/
@[expose] def child {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) (b : Bool) : TreeNode n :=
  ⟨v.path ++ [b], by simp; omega⟩

/-- The parent of a non-root node `v`. -/
@[expose] def parent {n : ℕ} (v : TreeNode n) (_hv : v.path ≠ []) : TreeNode n :=
  ⟨v.path.dropLast, by have := v.length_le; simp; omega⟩

/-- The sibling of a non-root node `v`, obtained by flipping the last bit of `v.path`. -/
@[expose] def sibling {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) : TreeNode n :=
  ⟨v.path.dropLast ++ [!(v.path.getLast hv)], by
    have := v.length_le
    have hpos : 0 < v.path.length := List.length_pos_of_ne_nil hv
    simp; omega⟩

theorem height_eq_sub_length {n : ℕ} (v : TreeNode n) : height v = n - v.path.length := rfl

theorem height_le {n : ℕ} (v : TreeNode n) : height v ≤ n := Nat.sub_le _ _

theorem isLeaf_iff_length_eq {n : ℕ} {v : TreeNode n} : IsLeaf v ↔ v.path.length = n := Iff.rfl

theorem child_path {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) (b : Bool) :
    (child v hv b).path = v.path ++ [b] := rfl

theorem parent_path {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) :
    (parent v hv).path = v.path.dropLast := rfl

theorem sibling_path {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) :
    (sibling v hv).path = v.path.dropLast ++ [!(v.path.getLast hv)] := rfl

/-- Equivalence between `TreeNode n` and `Σ k : Fin (n + 1), Fin k.val → Bool`. -/
def treeNodeEquivSigma (n : ℕ) : TreeNode n ≃ Σ k : Fin (n + 1), Fin k.val → Bool where
  toFun v := ⟨⟨v.path.length, Nat.lt_succ_of_le v.length_le⟩, fun i => v.path[i.val]'i.isLt⟩
  invFun p := ⟨List.ofFn p.2, by simp; omega⟩
  left_inv v := BinaryTreeVertex.ext (List.ofFn_getElem (xs := v.path))
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, f⟩
    refine Sigma.ext (Fin.ext (by simp)) ?_
    refine Function.hfunext (by simp) fun i j hij => ?_
    have hval : i.val = j.val := (Fin.heq_ext_iff (by simp)).mp hij
    simp only [List.getElem_ofFn]
    exact heq_of_eq (congrArg f (Fin.ext hval))

/-- All vertices of the complete binary tree of height `n` as a `Finset`. -/
def allVertices (n : ℕ) : Finset (TreeNode n) :=
  Finset.univ.map (treeNodeEquivSigma n).symm.toEmbedding

theorem mem_allVertices {n : ℕ} (v : TreeNode n) : v ∈ allVertices n := by
  simp only [allVertices, Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and]
  exact ⟨treeNodeEquivSigma n v, (treeNodeEquivSigma n).symm_apply_apply v⟩

theorem card_allVertices (n : ℕ) : (allVertices n).card = 2 ^ (n + 1) - 1 := by
  rw [allVertices, Finset.card_map, Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum : ∀ m : ℕ, ∑ k : Fin (m + 1), (2 : ℕ) ^ k.val = 2 ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [pow_succ', two_mul]
      omega
  exact hsum n

theorem finite_treeNode (n : ℕ) : Finite (TreeNode n) :=
  Finite.of_equiv _ (treeNodeEquivSigma n).symm

/-- Leaf index `l : Fin n → Bool` lies in the subtree rooted at `v`. -/
@[expose] def LeafInSubtree {n : ℕ} (v : TreeNode n) (l : Fin n → Bool) : Prop :=
  v.path <+: List.ofFn l

instance {n : ℕ} (v : TreeNode n) (l : Fin n → Bool) : Decidable (LeafInSubtree v l) :=
  inferInstanceAs (Decidable (v.path <+: List.ofFn l))

/-- The leaf vertex corresponding to a bitstring `l : Fin n → Bool`. -/
@[expose] def leafNode {n : ℕ} (l : Fin n → Bool) : TreeNode n :=
  ⟨List.ofFn l, by simp⟩

theorem leafNode_path {n : ℕ} (l : Fin n → Bool) : (leafNode l).path = List.ofFn l := rfl

theorem isLeaf_leafNode {n : ℕ} (l : Fin n → Bool) : IsLeaf (leafNode l) := List.length_ofFn

/-- The finite set of leaves in the subtree rooted at `v`. -/
def leafBelow {n : ℕ} (v : TreeNode n) : Finset (Fin n → Bool) :=
  Finset.univ.filter (LeafInSubtree v)

/-- The finite set of tree vertices in the subtree rooted at `v`. -/
def subtree {n : ℕ} (v : TreeNode n) : Finset (TreeNode n) :=
  (allVertices n).filter (IsAncestor v)

theorem mem_subtree_iff {n : ℕ} {u v : TreeNode n} : u ∈ subtree v ↔ IsAncestor v u := by
  simp [subtree, mem_allVertices]

theorem mem_leafBelow_iff {n : ℕ} {v : TreeNode n} {l : Fin n → Bool} :
    l ∈ leafBelow v ↔ v.path <+: List.ofFn l := by
  simp [leafBelow, LeafInSubtree]

theorem isChild_iff_completeBinaryTree {n : ℕ} {u v : TreeNode n} :
    IsChild u v ↔ (completeBinaryTree n).Adj v u :=
  completeBinaryTree_adj.symm

theorem height_eq_zero_iff {n : ℕ} {v : TreeNode n} : height v = 0 ↔ IsLeaf v := by
  have := v.length_le
  simp only [height, IsLeaf]
  omega

theorem height_root (n : ℕ) : height (BinaryTreeVertex.root n) = n := by
  simp [height]

theorem height_child {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) (b : Bool) :
    height (child v hv b) = height v - 1 := by
  simp only [height, child, List.length_append, List.length_singleton]
  omega

theorem height_child_add_one {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) (b : Bool) :
    height (child v hv b) + 1 = height v := by
  simp only [height, child, List.length_append, List.length_singleton]
  omega

theorem child_ne_child {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) {b₁ b₂ : Bool}
    (hb : b₁ ≠ b₂) : child v hv b₁ ≠ child v hv b₂ := by
  intro h
  have hp : v.path ++ [b₁] = v.path ++ [b₂] := congrArg BinaryTreeVertex.path h
  have : b₁ = b₂ := by simpa only [List.append_cancel_left_eq, List.cons.injEq, and_true] using hp
  exact hb this

theorem parent_path_lt {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) :
    (parent v hv).path.length < n := by
  have h1 := v.length_le
  have h2 : 0 < v.path.length := List.length_pos_of_ne_nil hv
  simp only [parent, List.length_dropLast]
  omega

theorem child_parent_getLast {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) :
    child (parent v hv) (parent_path_lt v hv) (v.path.getLast hv) = v :=
  BinaryTreeVertex.ext (List.dropLast_append_getLast hv)

theorem sibling_eq_child_parent {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) :
    sibling v hv = child (parent v hv) (parent_path_lt v hv) (!(v.path.getLast hv)) := rfl

theorem height_parent {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) :
    height (parent v hv) = height v + 1 := by
  have h1 := v.length_le
  have h2 : 0 < v.path.length := List.length_pos_of_ne_nil hv
  simp only [height, parent, List.length_dropLast]
  omega

theorem height_sibling {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) :
    height (sibling v hv) = height v := by
  have h1 := v.length_le
  have h2 : 0 < v.path.length := List.length_pos_of_ne_nil hv
  simp only [height, sibling, List.length_append, List.length_dropLast, List.length_singleton]
  omega

theorem sibling_ne_self {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) : sibling v hv ≠ v := by
  intro h
  have hp := congrArg BinaryTreeVertex.path h
  conv_rhs at hp => rw [← List.dropLast_append_getLast hv]
  simp only [sibling, List.append_cancel_left_eq, List.cons.injEq, and_true] at hp
  exact Bool.not_ne_self _ hp

theorem sibling_ne_nil {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) : (sibling v hv).path ≠ [] := by
  simp [sibling]

theorem parent_sibling {n : ℕ} (v : TreeNode n) (hv : v.path ≠ []) :
    parent (sibling v hv) (sibling_ne_nil v hv) = parent v hv :=
  BinaryTreeVertex.ext (by simp [parent, sibling])

theorem isAncestor_refl {n : ℕ} (v : TreeNode n) : IsAncestor v v :=
  List.prefix_refl _

theorem isAncestor_trans {n : ℕ} {u v w : TreeNode n} (h₁ : IsAncestor u v)
    (h₂ : IsAncestor v w) : IsAncestor u w :=
  h₁.trans h₂

theorem isAncestor_antisymm {n : ℕ} {u v : TreeNode n} (h₁ : IsAncestor u v)
    (h₂ : IsAncestor v u) : u = v :=
  BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h₁ (le_antisymm h₁.length_le h₂.length_le))

theorem isAncestor_height_le {n : ℕ} {u v : TreeNode n} (h : IsAncestor u v) :
    height v ≤ height u := by
  have hlen := h.length_le
  simp only [height]
  omega

theorem isAncestor_eq_of_height_eq {n : ℕ} {u v : TreeNode n} (h : IsAncestor u v)
    (heq : height u = height v) : u = v := by
  have hu := u.length_le
  have hv := v.length_le
  have hlen : u.path.length = v.path.length := by simp only [height] at heq; omega
  exact BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h hlen)

theorem isAncestor_total_of_common_desc {n : ℕ} {u v w : TreeNode n}
    (hu : IsAncestor u w) (hv : IsAncestor v w) : IsAncestor u v ∨ IsAncestor v u :=
  List.prefix_or_prefix_of_prefix hu hv

/-- Strict ancestor of a non-root node `v` is an ancestor of `parent v`. -/
theorem isAncestor_parent_of_strict {n : ℕ} {u v : TreeNode n} (h : IsAncestor u v)
    (hne : u ≠ v) (hv : v.path ≠ []) : IsAncestor u (parent v hv) := by
  rcases h with ⟨t, ht⟩
  cases ht' : t.reverse with
  | nil =>
    have ht0 := List.reverse_eq_nil_iff.mp ht'
    subst ht0
    simp only [List.append_nil] at ht
    exact absurd (BinaryTreeVertex.ext ht) hne
  | cons last revt =>
    have ht_eq : t = revt.reverse ++ [last] := by
      have := congrArg List.reverse ht'
      simpa only [List.reverse_reverse, List.reverse_cons] using this
    rw [ht_eq, ← List.append_assoc] at ht
    refine ⟨revt.reverse, ?_⟩
    have hdrop := congrArg List.dropLast ht
    simpa only [parent, List.dropLast_concat] using hdrop

theorem isAncestor_child_self {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) (b : Bool) :
    IsAncestor v (child v hv b) :=
  ⟨[b], rfl⟩

theorem leafBelow_nonempty {n : ℕ} (v : TreeNode n) : (leafBelow v).Nonempty := by
  refine ⟨fun i => if h : i.val < v.path.length then v.path[i.val]'h else false, ?_⟩
  rw [mem_leafBelow_iff]
  refine ⟨List.replicate (n - v.path.length) false, ?_⟩
  apply List.ext_getElem
  · simp [v.length_le]
  · intro i h₁ h₂
    simp only [List.getElem_append, List.getElem_ofFn, List.getElem_replicate]

theorem leafBelow_subset_iff {n : ℕ} {u v : TreeNode n} :
    leafBelow v ⊆ leafBelow u ↔ IsAncestor u v := by
  constructor
  · intro hsub
    obtain ⟨l, hl⟩ := leafBelow_nonempty v
    have hlu := hsub hl
    rw [mem_leafBelow_iff] at hl hlu
    rcases List.prefix_or_prefix_of_prefix hlu hl with h | h
    · exact h
    · by_cases heq : u.path.length = v.path.length
      · exact BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h heq.symm) ▸ isAncestor_refl u
      · exfalso
        have hlt : v.path.length < u.path.length := lt_of_le_of_ne h.length_le (Ne.symm heq)
        let b : Bool := !(u.path[v.path.length]'hlt)
        let l' : Fin n → Bool := fun i =>
          if h₁ : i.val < v.path.length then v.path[i.val]'h₁
          else if i.val = v.path.length then b
          else false
        have hl'v : l' ∈ leafBelow v := by
          rw [mem_leafBelow_iff]
          have hlt_n : v.path.length < n := lt_of_lt_of_le hlt u.length_le
          refine ⟨b :: List.replicate (n - v.path.length - 1) false, ?_⟩
          apply List.ext_getElem
          · simp; omega
          · intro i hi₁ hi₂
            simp only [List.getElem_ofFn]
            by_cases hlt1 : i < v.path.length
            · rw [List.getElem_append_left hlt1]
              simp [l', hlt1]
            · rw [List.getElem_append_right (by omega)]
              by_cases heq1 : i = v.path.length
              · subst heq1; simp [l']
              · have hsub_pos : 0 < i - v.path.length := by omega
                have hi_lt_n : i < n := by
                  simp only [List.length_ofFn] at hi₂; exact hi₂
                have hget : (b :: List.replicate (n - v.path.length - 1) false)[
                    i - v.path.length]'(by simp; omega) = false := by
                  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsub_pos)
                  simp [hm]
                rw [hget]
                simp [l', hlt1, heq1]
        have hl'u := hsub hl'v
        rw [mem_leafBelow_iff] at hl'u
        have hget := List.IsPrefix.getElem hl'u hlt
        simp only [List.getElem_ofFn, l', lt_irrefl, ↓reduceDIte, ↓reduceIte, b] at hget
        exact Bool.not_ne_self _ hget.symm
  · intro h l hl
    rw [mem_leafBelow_iff] at hl ⊢
    exact h.trans hl

theorem leafBelow_disjoint_of_not_comparable {n : ℕ} {u v : TreeNode n}
    (h₁ : ¬ IsAncestor u v) (h₂ : ¬ IsAncestor v u) : Disjoint (leafBelow u) (leafBelow v) := by
  rw [Finset.disjoint_left]
  intro l hlu hlv
  rw [mem_leafBelow_iff] at hlu hlv
  rcases List.prefix_or_prefix_of_prefix hlu hlv with h | h
  · exact h₁ h
  · exact h₂ h

theorem child_not_isAncestor_other {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) {b₁ b₂ : Bool}
    (hb : b₁ ≠ b₂) : ¬ IsAncestor (child v hv b₁) (child v hv b₂) := by
  intro h
  have heq : child v hv b₁ = child v hv b₂ :=
    BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h (by simp [child]))
  exact child_ne_child v hv hb heq

theorem leafBelow_child_disjoint {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) :
    Disjoint (leafBelow (child v hv false)) (leafBelow (child v hv true)) :=
  leafBelow_disjoint_of_not_comparable
    (child_not_isAncestor_other v hv Bool.false_ne_true)
    (child_not_isAncestor_other v hv Bool.false_ne_true.symm)

theorem leafBelow_eq_union_children {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) :
    leafBelow v = leafBelow (child v hv false) ∪ leafBelow (child v hv true) := by
  ext l
  simp only [Finset.mem_union, mem_leafBelow_iff, child]
  constructor
  · intro ⟨t, ht⟩
    cases t with
    | nil =>
      have := congrArg List.length ht
      simp at this
      omega
    | cons b t' =>
      cases b
      · left; exact ⟨t', by simpa [List.append_assoc] using ht⟩
      · right; exact ⟨t', by simpa [List.append_assoc] using ht⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨false :: t, by simpa [List.append_assoc] using ht⟩
    · exact ⟨true :: t, by simpa [List.append_assoc] using ht⟩

theorem child_isAncestor_iff {n : ℕ} {v w : TreeNode n} (hv : v.path.length < n)
    (hvw : IsAncestor v w) (hne : v ≠ w) :
    IsAncestor (child v hv false) w ∨ IsAncestor (child v hv true) w := by
  rcases hvw with ⟨t, ht⟩
  cases t with
  | nil =>
    simp only [List.append_nil] at ht
    exact absurd (BinaryTreeVertex.ext ht) hne
  | cons b t' =>
    cases b
    · left; exact ⟨t', by simpa [child, List.append_assoc] using ht⟩
    · right; exact ⟨t', by simpa [child, List.append_assoc] using ht⟩

theorem leafBelow_leafNode {n : ℕ} (l : Fin n → Bool) :
    leafBelow (leafNode l) = {l} := by
  ext l'
  simp only [mem_leafBelow_iff, leafNode, Finset.mem_singleton]
  constructor
  · intro h
    have heq := List.IsPrefix.eq_of_length h (by simp)
    funext i
    have hget := congrArg (fun xs : List Bool => xs[i.val]?) heq
    simpa using hget.symm
  · rintro rfl
    exact List.prefix_refl _

/-! ### Closed sets, closure, and Proposition 4.1 (`extender.tex:6-32`) -/

/-- A subset `X` of tree vertices is *closed* if for every internal node `v` and its two children
`v₀, v₁`, whenever two of `{v, v₀, v₁}` belong to `X`, the third also belongs to `X`. -/
@[expose] def IsClosed {n : ℕ} (X : Finset (TreeNode n)) : Prop :=
  ∀ (v : TreeNode n) (hv : v.path.length < n),
    (child v hv false ∈ X → child v hv true ∈ X → v ∈ X) ∧
    (v ∈ X → child v hv false ∈ X → child v hv true ∈ X) ∧
    (v ∈ X → child v hv true ∈ X → child v hv false ∈ X)

/-- The closure `closure X` is the smallest closed superset of `X`. -/
noncomputable def closure {n : ℕ} (X : Finset (TreeNode n)) : Finset (TreeNode n) := by
  classical
  exact (allVertices n).filter (fun v => ∀ S : Finset (TreeNode n), X ⊆ S → IsClosed S → v ∈ S)

theorem mem_closure_iff {n : ℕ} {X : Finset (TreeNode n)} {v : TreeNode n} :
    v ∈ closure X ↔ ∀ S : Finset (TreeNode n), X ⊆ S → IsClosed S → v ∈ S := by
  classical
  simp [closure, mem_allVertices]

theorem subset_closure {n : ℕ} (X : Finset (TreeNode n)) : X ⊆ closure X :=
  fun _ hv => mem_closure_iff.mpr fun _ hXS _ => hXS hv

theorem isClosed_closure {n : ℕ} (X : Finset (TreeNode n)) : IsClosed (closure X) := by
  intro v hv
  refine ⟨fun h₀ h₁ => mem_closure_iff.mpr fun S hXS hS => (hS v hv).1
      (mem_closure_iff.mp h₀ S hXS hS) (mem_closure_iff.mp h₁ S hXS hS),
    fun hv' h₀ => mem_closure_iff.mpr fun S hXS hS => (hS v hv).2.1
      (mem_closure_iff.mp hv' S hXS hS) (mem_closure_iff.mp h₀ S hXS hS),
    fun hv' h₁ => mem_closure_iff.mpr fun S hXS hS => (hS v hv).2.2
      (mem_closure_iff.mp hv' S hXS hS) (mem_closure_iff.mp h₁ S hXS hS)⟩

theorem closure_minimal {n : ℕ} {X S : Finset (TreeNode n)} (hXS : X ⊆ S) (hS : IsClosed S) :
    closure X ⊆ S :=
  fun _ hv => mem_closure_iff.mp hv S hXS hS

theorem closure_mono {n : ℕ} {X Y : Finset (TreeNode n)} (hXY : X ⊆ Y) :
    closure X ⊆ closure Y :=
  closure_minimal (hXY.trans (subset_closure Y)) (isClosed_closure Y)

theorem closure_eq_self_of_isClosed {n : ℕ} {X : Finset (TreeNode n)} (hX : IsClosed X) :
    closure X = X :=
  Finset.Subset.antisymm (closure_minimal Finset.Subset.rfl hX) (subset_closure X)

theorem closure_idem {n : ℕ} (X : Finset (TreeNode n)) : closure (closure X) = closure X :=
  closure_eq_self_of_isClosed (isClosed_closure X)

theorem isClosed_empty (n : ℕ) : IsClosed (∅ : Finset (TreeNode n)) := by
  intro v hv; simp

theorem closure_empty (n : ℕ) : closure (∅ : Finset (TreeNode n)) = ∅ :=
  closure_eq_self_of_isClosed (isClosed_empty n)

/-- Minimum height of elements in `X` (defaulting to `n + 1` when `X` is empty). -/
def minHeight {n : ℕ} (X : Finset (TreeNode n)) : ℕ :=
  if h : X.Nonempty then X.inf' h height else n + 1

/-- Maximum height of elements in `X` (defaulting to `0` when `X` is empty). -/
def maxHeight {n : ℕ} (X : Finset (TreeNode n)) : ℕ :=
  X.sup height

theorem minHeight_empty {n : ℕ} : minHeight (∅ : Finset (TreeNode n)) = n + 1 := by
  simp [minHeight]

theorem minHeight_le_of_mem {n : ℕ} {X : Finset (TreeNode n)} {v : TreeNode n} (hv : v ∈ X) :
    minHeight X ≤ height v := by
  have hne : X.Nonempty := ⟨v, hv⟩
  simp only [minHeight, hne, ↓reduceDIte]
  exact Finset.inf'_le height hv

theorem le_minHeight_iff {n : ℕ} {X : Finset (TreeNode n)} (hX : X.Nonempty) {m : ℕ} :
    m ≤ minHeight X ↔ ∀ v ∈ X, m ≤ height v := by
  simp only [minHeight, hX, ↓reduceDIte, Finset.le_inf'_iff]

theorem exists_mem_height_eq_minHeight {n : ℕ} {X : Finset (TreeNode n)} (hX : X.Nonempty) :
    ∃ v ∈ X, height v = minHeight X := by
  obtain ⟨v, hv, hle⟩ := Finset.exists_min_image X height hX
  refine ⟨v, hv, le_antisymm ?_ (minHeight_le_of_mem hv)⟩
  exact (le_minHeight_iff hX).mpr fun u hu => hle u hu

theorem le_maxHeight_of_mem {n : ℕ} {X : Finset (TreeNode n)} {v : TreeNode n} (hv : v ∈ X) :
    height v ≤ maxHeight X :=
  Finset.le_sup (f := height) hv

theorem maxHeight_le_iff {n : ℕ} {X : Finset (TreeNode n)} {m : ℕ} :
    maxHeight X ≤ m ↔ ∀ v ∈ X, height v ≤ m :=
  Finset.sup_le_iff

/-- **Proposition 4.1** (`extender.tex:13-20`): taking the closure preserves minimum height:
`minHeight (closure X) = minHeight X`. -/
theorem minHeight_closure {n : ℕ} (X : Finset (TreeNode n)) :
    minHeight (closure X) = minHeight X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [closure_empty]
  · have hcl : (closure X).Nonempty := hX.mono (subset_closure X)
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv, hveq⟩ := exists_mem_height_eq_minHeight hX
      rw [← hveq]
      exact minHeight_le_of_mem (subset_closure X hv)
    · rw [le_minHeight_iff hcl]
      let S : Finset (TreeNode n) := (allVertices n).filter (fun v => minHeight X ≤ height v)
      have hXS : X ⊆ S := fun v hv => by
        simp [S, mem_allVertices, minHeight_le_of_mem hv]
      have hS : IsClosed S := by
        intro v hv
        simp only [S, Finset.mem_filter, mem_allVertices, true_and]
        have h0 := height_child_add_one v hv false
        have h1 := height_child_add_one v hv true
        exact ⟨fun h _ => by omega, fun _ h => by omega, fun _ h => by omega⟩
      intro v hv
      have hvS := closure_minimal hXS hS hv
      simp only [S, Finset.mem_filter, mem_allVertices, true_and] at hvS
      exact hvS

/-! ### Connected sets, enclosing sets, frontiers, and Proposition 4.2 (`extender.tex:34-51`) -/

/-- A subset `X` of tree vertices is *connected* if for any `x, y ∈ X`, there is a common ancestor
`a ∈ X` of `x` and `y` such that every vertex between `a` and `x` and between `a` and `y` belongs
to `X`. -/
@[expose] def IsConnected {n : ℕ} (X : Finset (TreeNode n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ a ∈ X, IsAncestor a x ∧ IsAncestor a y ∧
    (∀ w, IsAncestor a w → IsAncestor w x → w ∈ X) ∧
    (∀ w, IsAncestor a w → IsAncestor w y → w ∈ X)

/-- `F` *encloses* `v` if every path from `v` to a leaf passes through an element of `F`
below `v`. -/
@[expose] def Encloses {n : ℕ} (F : Finset (TreeNode n)) (v : TreeNode n) : Prop :=
  ∀ l ∈ leafBelow v, ∃ f ∈ F, IsAncestor v f ∧ l ∈ leafBelow f

/-- `F` *minimally encloses* `v` if `F` encloses `v` and no proper subset of `F` encloses `v`. -/
@[expose] def MinimallyEncloses {n : ℕ} (F : Finset (TreeNode n)) (v : TreeNode n) : Prop :=
  Encloses F v ∧ ∀ F' ⊂ F, ¬ Encloses F' v

/-- The *frontier* of a set `X`: all elements of `X` having no child in `X`. -/
def frontier {n : ℕ} (X : Finset (TreeNode n)) : Finset (TreeNode n) :=
  X.filter (fun v => ∀ (hv : v.path.length < n) (b : Bool), child v hv b ∉ X)

theorem mem_frontier_iff {n : ℕ} {X : Finset (TreeNode n)} {v : TreeNode n} :
    v ∈ frontier X ↔ v ∈ X ∧ ∀ (hv : v.path.length < n) (b : Bool), child v hv b ∉ X := by
  simp [frontier]

theorem frontier_subset {n : ℕ} (X : Finset (TreeNode n)) : frontier X ⊆ X :=
  Finset.filter_subset _ _

theorem encloses_singleton {n : ℕ} (v : TreeNode n) : Encloses {v} v :=
  fun _ hl => ⟨v, Finset.mem_singleton_self v, isAncestor_refl v, hl⟩

theorem minimallyEncloses_singleton {n : ℕ} (v : TreeNode n) : MinimallyEncloses {v} v := by
  refine ⟨encloses_singleton v, fun F' hF' hEnc => ?_⟩
  have hEmpty : F' = ∅ := Finset.ssubset_singleton_iff.mp hF'
  subst hEmpty
  obtain ⟨l, hl⟩ := leafBelow_nonempty v
  obtain ⟨f, hf, -⟩ := hEnc l hl
  exact Finset.notMem_empty f hf

theorem minimallyEncloses_iff_antichain {n : ℕ} {F : Finset (TreeNode n)} {v : TreeNode n} :
    MinimallyEncloses F v ↔
      Encloses F v ∧ (∀ f ∈ F, IsAncestor v f) ∧
      (∀ f₁ ∈ F, ∀ f₂ ∈ F, IsAncestor f₁ f₂ → f₁ = f₂) := by
  classical
  constructor
  · rintro ⟨hEnc, hMin⟩
    refine ⟨hEnc, fun f hf => ?_, fun f₁ hf₁ f₂ hf₂ h₁₂ => ?_⟩
    · by_contra hnot
      refine hMin (F.erase f) (Finset.erase_ssubset hf) fun l hl => ?_
      obtain ⟨g, hg, hvg, hlg⟩ := hEnc l hl
      refine ⟨g, Finset.mem_erase.mpr ⟨?_, hg⟩, hvg, hlg⟩
      rintro rfl
      exact hnot hvg
    · by_contra hne
      refine hMin (F.erase f₂) (Finset.erase_ssubset hf₂) fun l hl => ?_
      obtain ⟨g, hg, hvg, hlg⟩ := hEnc l hl
      by_cases hgf₂ : g = f₂
      · subst hgf₂
        have hvf₁ : IsAncestor v f₁ := by
          by_contra hnot
          refine hMin (F.erase f₁) (Finset.erase_ssubset hf₁) fun l' hl' => ?_
          obtain ⟨g', hg', hvg', hlg'⟩ := hEnc l' hl'
          exact ⟨g', Finset.mem_erase.mpr ⟨by rintro rfl; exact hnot hvg', hg'⟩, hvg', hlg'⟩
        exact ⟨f₁, Finset.mem_erase.mpr ⟨hne, hf₁⟩, hvf₁, leafBelow_subset_iff.mpr h₁₂ hlg⟩
      · exact ⟨g, Finset.mem_erase.mpr ⟨hgf₂, hg⟩, hvg, hlg⟩
  · rintro ⟨hEnc, hAnc, hAnti⟩
    refine ⟨hEnc, fun F' hF' hEnc' => ?_⟩
    obtain ⟨f, hfF, hfF'⟩ := Finset.exists_of_ssubset hF'
    obtain ⟨l, hl⟩ := leafBelow_nonempty f
    have hlv : l ∈ leafBelow v := leafBelow_subset_iff.mpr (hAnc f hfF) hl
    obtain ⟨g, hgF', -, hlg⟩ := hEnc' l hlv
    have hgF : g ∈ F := hF'.1 hgF'
    rw [mem_leafBelow_iff] at hl hlg
    rcases List.prefix_or_prefix_of_prefix hl hlg with hfg | hgf
    · exact hfF' ((hAnti f hfF g hgF hfg) ▸ hgF')
    · exact hfF' ((hAnti g hgF f hfF hgf) ▸ hgF')

theorem minimallyEncloses_children {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) :
    MinimallyEncloses {child v hv false, child v hv true} v := by
  rw [minimallyEncloses_iff_antichain]
  refine ⟨fun l hl => ?_, ?_, ?_⟩
  · rw [leafBelow_eq_union_children v hv, Finset.mem_union] at hl
    rcases hl with hl | hl
    · exact ⟨child v hv false, by simp, ⟨[false], rfl⟩, hl⟩
    · exact ⟨child v hv true, by simp, ⟨[true], rfl⟩, hl⟩
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨[false], rfl⟩
    · exact ⟨[true], rfl⟩
  · intro f₁ hf₁ f₂ hf₂ h₁₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf₁ hf₂
    rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl
    · rfl
    · exact absurd h₁₂ (child_not_isAncestor_other v hv Bool.false_ne_true)
    · exact absurd h₁₂ (child_not_isAncestor_other v hv Bool.false_ne_true.symm)
    · rfl

theorem minimallyEncloses_pairwiseDisjoint {n : ℕ} {F : Finset (TreeNode n)} {v : TreeNode n}
    (hF : MinimallyEncloses F v) :
    Set.PairwiseDisjoint (F : Set (TreeNode n)) leafBelow := by
  obtain ⟨-, -, hAnti⟩ := minimallyEncloses_iff_antichain.mp hF
  intro f₁ hf₁ f₂ hf₂ hne
  exact leafBelow_disjoint_of_not_comparable
    (fun h => hne (hAnti f₁ hf₁ f₂ hf₂ h))
    (fun h => hne (hAnti f₂ hf₂ f₁ hf₁ h).symm)

theorem minimallyEncloses_nonempty {n : ℕ} {F : Finset (TreeNode n)} {v : TreeNode n}
    (hF : MinimallyEncloses F v) : F.Nonempty := by
  obtain ⟨l, hl⟩ := leafBelow_nonempty v
  obtain ⟨f, hf, -⟩ := hF.1 l hl
  exact ⟨f, hf⟩

theorem minimallyEncloses_eq_singleton_of_mem {n : ℕ} {F : Finset (TreeNode n)} {v : TreeNode n}
    (hF : MinimallyEncloses F v) (hv : v ∈ F) : F = {v} := by
  obtain ⟨-, hAnc, hAnti⟩ := minimallyEncloses_iff_antichain.mp hF
  ext f
  simp only [Finset.mem_singleton]
  exact ⟨fun hf => (hAnti v hv f hf (hAnc f hf)).symm, fun h => h ▸ hv⟩

theorem minimallyEncloses_split_children {n : ℕ} {F : Finset (TreeNode n)} {v : TreeNode n}
    (hF : MinimallyEncloses F v) (hvF : v ∉ F) :
    ∃ hv : v.path.length < n,
      let F₀ := F.filter (IsAncestor (child v hv false))
      let F₁ := F.filter (IsAncestor (child v hv true))
      Disjoint F₀ F₁ ∧ F = F₀ ∪ F₁ ∧
      MinimallyEncloses F₀ (child v hv false) ∧
      MinimallyEncloses F₁ (child v hv true) := by
  have hv : v.path.length < n := by
    by_contra hge
    have hlen : v.path.length = n := le_antisymm v.length_le (by omega)
    obtain ⟨f, hf⟩ := minimallyEncloses_nonempty hF
    have hanc := (minimallyEncloses_iff_antichain.mp hF).2.1 f hf
    have hf_len : v.path.length = f.path.length :=
      le_antisymm hanc.length_le (by have := f.length_le; omega)
    have heq : f = v := BinaryTreeVertex.ext (List.IsPrefix.eq_of_length hanc hf_len).symm
    exact hvF (heq ▸ hf)
  refine ⟨hv, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro u hu₀ hu₁
    have h₀ := (Finset.mem_filter.mp hu₀).2
    have h₁ := (Finset.mem_filter.mp hu₁).2
    obtain ⟨l, hl⟩ := leafBelow_nonempty u
    exact Finset.disjoint_left.mp (leafBelow_child_disjoint v hv)
      (leafBelow_subset_iff.mpr h₀ hl) (leafBelow_subset_iff.mpr h₁ hl)
  · ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      have hanc := (minimallyEncloses_iff_antichain.mp hF).2.1 u hu
      have hne : v ≠ u := fun h => hvF (h ▸ hu)
      rcases child_isAncestor_iff hv hanc hne with h₀ | h₁
      · exact Or.inl ⟨hu, h₀⟩
      · exact Or.inr ⟨hu, h₁⟩
    · rintro (⟨hu, -⟩ | ⟨hu, -⟩) <;> exact hu
  · obtain ⟨hEnc, _, hAnti⟩ := minimallyEncloses_iff_antichain.mp hF
    rw [minimallyEncloses_iff_antichain]
    refine ⟨fun l hl => ?_, fun f hf => (Finset.mem_filter.mp hf).2,
      fun f₁ hf₁ f₂ hf₂ h => hAnti f₁ (Finset.mem_filter.mp hf₁).1
        f₂ (Finset.mem_filter.mp hf₂).1 h⟩
    have hlv : l ∈ leafBelow v := by
      rw [leafBelow_eq_union_children v hv, Finset.mem_union]; exact Or.inl hl
    obtain ⟨f, hf, hvf, hlf⟩ := hEnc l hlv
    have hne : v ≠ f := fun h => hvF (h ▸ hf)
    rcases child_isAncestor_iff hv hvf hne with h₀ | h₁
    · exact ⟨f, Finset.mem_filter.mpr ⟨hf, h₀⟩, h₀, hlf⟩
    · exfalso
      exact Finset.disjoint_left.mp (leafBelow_child_disjoint v hv) hl
        (leafBelow_subset_iff.mpr h₁ hlf)
  · obtain ⟨hEnc, _, hAnti⟩ := minimallyEncloses_iff_antichain.mp hF
    rw [minimallyEncloses_iff_antichain]
    refine ⟨fun l hl => ?_, fun f hf => (Finset.mem_filter.mp hf).2,
      fun f₁ hf₁ f₂ hf₂ h => hAnti f₁ (Finset.mem_filter.mp hf₁).1
        f₂ (Finset.mem_filter.mp hf₂).1 h⟩
    have hlv : l ∈ leafBelow v := by
      rw [leafBelow_eq_union_children v hv, Finset.mem_union]; exact Or.inr hl
    obtain ⟨f, hf, hvf, hlf⟩ := hEnc l hlv
    have hne : v ≠ f := fun h => hvF (h ▸ hf)
    rcases child_isAncestor_iff hv hvf hne with h₀ | h₁
    · exfalso
      exact Finset.disjoint_left.mp (leafBelow_child_disjoint v hv)
        (leafBelow_subset_iff.mpr h₀ hlf) hl
    · exact ⟨f, Finset.mem_filter.mpr ⟨hf, h₁⟩, h₁, hlf⟩

theorem mem_closure_of_minimallyEncloses {n : ℕ} {F : Finset (TreeNode n)} {v : TreeNode n}
    (hF : MinimallyEncloses F v) : v ∈ closure F := by
  have hgen : ∀ k : ℕ, ∀ (v : TreeNode n) (F : Finset (TreeNode n)),
      height v = k → MinimallyEncloses F v → v ∈ closure F := by
    intro k
    induction k with
    | zero =>
      intro v F hk hF
      have hvF : v ∈ F := by
        obtain ⟨f, hf⟩ := minimallyEncloses_nonempty hF
        have hanc := (minimallyEncloses_iff_antichain.mp hF).2.1 f hf
        have hle := isAncestor_height_le hanc
        exact (isAncestor_eq_of_height_eq hanc (by omega)) ▸ hf
      exact subset_closure F hvF
    | succ k ih =>
      intro v F hk hF
      by_cases hvF : v ∈ F
      · exact subset_closure F hvF
      · obtain ⟨hv, -, -, hF₀, hF₁⟩ := minimallyEncloses_split_children hF hvF
        have h₀ : child v hv false ∈ closure F :=
          closure_mono (Finset.filter_subset (IsAncestor (child v hv false)) F)
            (ih (child v hv false) _ (by have := height_child_add_one v hv false; omega) hF₀)
        have h₁ : child v hv true ∈ closure F :=
          closure_mono (Finset.filter_subset (IsAncestor (child v hv true)) F)
            (ih (child v hv true) _ (by have := height_child_add_one v hv true; omega) hF₁)
        exact (isClosed_closure F v hv).1 h₀ h₁
  exact hgen (height v) v F rfl hF

/-- Every nonempty connected set `X` has a unique maximum-height root ancestor. -/
theorem exists_unique_root_of_isConnected {n : ℕ} {X : Finset (TreeNode n)} (hX : X.Nonempty)
    (hconn : IsConnected X) :
    ∃! r ∈ X, ∀ y ∈ X, IsAncestor r y := by
  obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image X height hX
  refine ⟨r, ⟨hr, fun y hy => ?_⟩, fun r' ⟨hr', hall⟩ =>
    isAncestor_antisymm (hall r hr) ?_⟩
  · obtain ⟨a, ha, har, hay, -⟩ := hconn r hr y hy
    have hle1 : height r ≤ height a := isAncestor_height_le har
    have hle2 : height a ≤ height r := hrmax a ha
    exact (isAncestor_eq_of_height_eq har (le_antisymm hle2 hle1)) ▸ hay
  · obtain ⟨a, ha, har, har', -⟩ := hconn r hr r' hr'
    have hle1 : height r ≤ height a := isAncestor_height_le har
    have hle2 : height a ≤ height r := hrmax a ha
    exact (isAncestor_eq_of_height_eq har (le_antisymm hle2 hle1)) ▸ har'

/-- Every nonempty closed connected set `X` with root `r` has frontier minimally enclosing `r`
and satisfies `closure (frontier X) = X`. -/
theorem frontier_minimallyEncloses_of_closed_connected {n : ℕ} {X : Finset (TreeNode n)}
    (hclosed : IsClosed X) (hconn : IsConnected X)
    {r : TreeNode n} (hr : r ∈ X) (hroot : ∀ y ∈ X, IsAncestor r y) :
    MinimallyEncloses (frontier X) r ∧ closure (frontier X) = X := by
  have hbelow_aux : ∀ k : ℕ, ∀ v ∈ X, height v = k →
      ∀ l ∈ leafBelow v, ∃ f ∈ frontier X, IsAncestor v f ∧ l ∈ leafBelow f := by
    intro k
    induction k with
    | zero =>
      intro v hv hk l hl
      refine ⟨v, mem_frontier_iff.mpr ⟨hv, fun hlt _ => ?_⟩, isAncestor_refl v, hl⟩
      simp only [height] at hk; omega
    | succ k ih =>
      intro v hv hk l hl
      by_cases hf : v ∈ frontier X
      · exact ⟨v, hf, isAncestor_refl v, hl⟩
      · have hlt : v.path.length < n := by simp only [height] at hk; omega
        rw [mem_frontier_iff] at hf
        push Not at hf
        obtain ⟨_, b, hb⟩ := hf hv
        have hboth : child v hlt false ∈ X ∧ child v hlt true ∈ X := by
          cases b
          · exact ⟨hb, (hclosed v hlt).2.1 hv hb⟩
          · exact ⟨(hclosed v hlt).2.2 hv hb, hb⟩
        rw [leafBelow_eq_union_children v hlt, Finset.mem_union] at hl
        rcases hl with hl | hl
        · obtain ⟨f, hfX, hcf, hlf⟩ := ih (child v hlt false) hboth.1
            (by have := height_child_add_one v hlt false; omega) l hl
          exact ⟨f, hfX, isAncestor_trans ⟨[false], rfl⟩ hcf, hlf⟩
        · obtain ⟨f, hfX, hcf, hlf⟩ := ih (child v hlt true) hboth.2
            (by have := height_child_add_one v hlt true; omega) l hl
          exact ⟨f, hfX, isAncestor_trans ⟨[true], rfl⟩ hcf, hlf⟩
  have hEnc : Encloses (frontier X) r := hbelow_aux (height r) r hr rfl
  have hAnti : ∀ f₁ ∈ frontier X, ∀ f₂ ∈ frontier X, IsAncestor f₁ f₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ h₁₂
    by_contra hne
    have hlt : f₁.path.length < n := by
      have h1 := h₁₂.length_le; have h2 := f₂.length_le
      have hne_len : f₁.path.length ≠ f₂.path.length := fun heq =>
        hne (BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h₁₂ heq))
      omega
    rcases child_isAncestor_iff hlt h₁₂ hne with hc | hc
    · obtain ⟨a, _, haf₁, _, _, hpath₂⟩ := hconn f₁ (frontier_subset X hf₁)
        f₂ (frontier_subset X hf₂)
      exact (mem_frontier_iff.mp hf₁).2 hlt false
        (hpath₂ _ (isAncestor_trans haf₁ ⟨[false], rfl⟩) hc)
    · obtain ⟨a, _, haf₁, _, _, hpath₂⟩ := hconn f₁ (frontier_subset X hf₁)
        f₂ (frontier_subset X hf₂)
      exact (mem_frontier_iff.mp hf₁).2 hlt true
        (hpath₂ _ (isAncestor_trans haf₁ ⟨[true], rfl⟩) hc)
  have hMin : MinimallyEncloses (frontier X) r :=
    minimallyEncloses_iff_antichain.mpr ⟨hEnc, fun f hf => hroot f (frontier_subset X hf), hAnti⟩
  have hcl : closure (frontier X) = X := by
    refine Finset.Subset.antisymm (closure_minimal (frontier_subset X) hclosed) fun v hv => ?_
    have hv_enc : MinimallyEncloses ((frontier X).filter (IsAncestor v)) v := by
      rw [minimallyEncloses_iff_antichain]
      refine ⟨fun l hl => ?_, fun f hf => (Finset.mem_filter.mp hf).2,
        fun f₁ hf₁ f₂ hf₂ h => hAnti f₁ (Finset.mem_filter.mp hf₁).1
          f₂ (Finset.mem_filter.mp hf₂).1 h⟩
      obtain ⟨f, hf, hvf, hlf⟩ := hbelow_aux (height v) v hv rfl l hl
      exact ⟨f, Finset.mem_filter.mpr ⟨hf, hvf⟩, hvf, hlf⟩
    exact closure_mono (Finset.filter_subset (IsAncestor v) (frontier X))
      (mem_closure_of_minimallyEncloses hv_enc)
  exact ⟨hMin, hcl⟩

/-- **Proposition 4.2** (`extender.tex:43-46`): for any nonempty closed connected set `X`,
`maxHeight X - minHeight X < (frontier X).card`. -/
theorem setHeight_lt_card_frontier {n : ℕ} {X : Finset (TreeNode n)} (hX : X.Nonempty)
    (hclosed : IsClosed X) (hconn : IsConnected X) :
    maxHeight X - minHeight X < (frontier X).card := by
  have hgen : ∀ h : ℕ, ∀ (X : Finset (TreeNode n)),
      X.Nonempty → IsClosed X → IsConnected X →
      maxHeight X - minHeight X = h → h < (frontier X).card := by
    intro h
    induction h with
    | zero =>
      intro X hX hclosed hconn _
      obtain ⟨r, ⟨hr, hroot⟩, -⟩ := exists_unique_root_of_isConnected hX hconn
      obtain ⟨hMin, -⟩ := frontier_minimallyEncloses_of_closed_connected hclosed hconn hr hroot
      exact Finset.card_pos.mpr (minimallyEncloses_nonempty hMin)
    | succ h ih =>
      intro X hX hclosed hconn hh
      obtain ⟨r, ⟨hr, hroot⟩, -⟩ := exists_unique_root_of_isConnected hX hconn
      have hrmax : height r = maxHeight X :=
        le_antisymm (le_maxHeight_of_mem hr)
          (maxHeight_le_iff.mpr fun y hy => isAncestor_height_le (hroot y hy))
      obtain ⟨u, huX, humin⟩ := exists_mem_height_eq_minHeight hX
      have hne_ur : r ≠ u := by rintro rfl; omega
      have hrlt : r.path.length < n := by
        have h1 : height u < height r := by omega
        have := r.length_le; have := u.length_le
        simp only [height] at h1; omega
      have hchild_mem : child r hrlt false ∈ X ∧ child r hrlt true ∈ X := by
        obtain ⟨a, ha, har, _, _, hpath⟩ := hconn r hr u huX
        have ha_eq : a = r := isAncestor_antisymm har (hroot a ha)
        rw [ha_eq] at hpath
        rcases child_isAncestor_iff hrlt (hroot u huX) hne_ur with h₀ | h₁
        · have h0 : child r hrlt false ∈ X := hpath _ ⟨[false], rfl⟩ h₀
          exact ⟨h0, (hclosed r hrlt).2.1 hr h0⟩
        · have h1 : child r hrlt true ∈ X := hpath _ ⟨[true], rfl⟩ h₁
          exact ⟨(hclosed r hrlt).2.2 hr h1, h1⟩
      let X₀ := X.filter (IsAncestor (child r hrlt false))
      let X₁ := X.filter (IsAncestor (child r hrlt true))
      have hX₀_ne : X₀.Nonempty := ⟨child r hrlt false, Finset.mem_filter.mpr
        ⟨hchild_mem.1, isAncestor_refl _⟩⟩
      have hX₁_ne : X₁.Nonempty := ⟨child r hrlt true, Finset.mem_filter.mpr
        ⟨hchild_mem.2, isAncestor_refl _⟩⟩
      have hsub_props : ∀ (b : Bool),
          let Xb := X.filter (IsAncestor (child r hrlt b))
          IsClosed Xb ∧ IsConnected Xb ∧ (frontier Xb).Nonempty ∧ frontier Xb ⊆ frontier X := by
        intro b
        dsimp only
        have hcb_mem : child r hrlt b ∈ X := by
          cases b <;> [exact hchild_mem.1; exact hchild_mem.2]
        have hclb : IsClosed (X.filter (IsAncestor (child r hrlt b))) := by
          intro v hv
          simp only [Finset.mem_filter]
          refine ⟨fun h₀ h₁ => ⟨(hclosed v hv).1 h₀.1 h₁.1, ?_⟩,
            fun hv' h₀ => ⟨(hclosed v hv).2.1 hv'.1 h₀.1, isAncestor_trans hv'.2 ⟨[true], rfl⟩⟩,
            fun hv' h₁ => ⟨(hclosed v hv).2.2 hv'.1 h₁.1, isAncestor_trans hv'.2 ⟨[false], rfl⟩⟩⟩
          rcases isAncestor_total_of_common_desc h₀.2 ⟨[false], rfl⟩ with h' | h'
          · exact h'
          · have hlt : (child r hrlt b).path.length ≤ (child v hv false).path.length :=
              h₀.2.length_le
            have hlt2 : v.path.length ≤ (child r hrlt b).path.length := h'.length_le
            by_cases heq : v.path.length = (child r hrlt b).path.length
            · exact BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h' heq) ▸ isAncestor_refl _
            · exfalso
              have hlen_c0 : (child v hv false).path.length = v.path.length + 1 := by simp [child]
              have hlen_c1 : (child v hv true).path.length = v.path.length + 1 := by simp [child]
              have heq_len : (child r hrlt b).path.length = (child v hv false).path.length := by
                omega
              have hce : child r hrlt b = child v hv false :=
                BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h₀.2 heq_len)
              have hce' : child r hrlt b = child v hv true :=
                BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h₁.2 (by omega))
              exact child_ne_child v hv Bool.false_ne_true (hce.symm.trans hce')
        have hconnb : IsConnected (X.filter (IsAncestor (child r hrlt b))) := by
          intro x hx y hy
          simp only [Finset.mem_filter] at hx hy
          obtain ⟨a, ha, hax, hay, hpx, hpy⟩ := hconn x hx.1 y hy.1
          rcases isAncestor_total_of_common_desc hax hx.2 with hab | hba
          · exact ⟨child r hrlt b, Finset.mem_filter.mpr ⟨hcb_mem, isAncestor_refl _⟩, hx.2, hy.2,
              fun w h₁ h₂ => Finset.mem_filter.mpr ⟨hpx w (isAncestor_trans hab h₁) h₂, h₁⟩,
              fun w h₁ h₂ => Finset.mem_filter.mpr ⟨hpy w (isAncestor_trans hab h₁) h₂, h₁⟩⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hba⟩, hax, hay,
              fun w h₁ h₂ => Finset.mem_filter.mpr ⟨hpx w h₁ h₂, isAncestor_trans hba h₁⟩,
              fun w h₁ h₂ => Finset.mem_filter.mpr ⟨hpy w h₁ h₂, isAncestor_trans hba h₁⟩⟩
        refine ⟨hclb, hconnb, ?_, ?_⟩
        · obtain ⟨hMin_b, -⟩ := frontier_minimallyEncloses_of_closed_connected hclb hconnb
            (Finset.mem_filter.mpr ⟨hcb_mem, isAncestor_refl _⟩)
            (fun y hy => (Finset.mem_filter.mp hy).2)
          exact minimallyEncloses_nonempty hMin_b
        · intro v hv
          rw [mem_frontier_iff] at hv ⊢
          refine ⟨(Finset.mem_filter.mp hv.1).1, fun hlt b' hc => hv.2 hlt b' ?_⟩
          exact Finset.mem_filter.mpr ⟨hc, isAncestor_trans (Finset.mem_filter.mp hv.1).2 ⟨[b'],
            rfl⟩⟩
      obtain ⟨hcl₀, hconn₀, hF₀_ne, hF₀_sub⟩ := hsub_props false
      obtain ⟨hcl₁, hconn₁, hF₁_ne, hF₁_sub⟩ := hsub_props true
      have hdisj : Disjoint (frontier X₀) (frontier X₁) := by
        rw [Finset.disjoint_left]
        intro v hv₀ hv₁
        have h0 := (Finset.mem_filter.mp (frontier_subset X₀ hv₀)).2
        have h1 := (Finset.mem_filter.mp (frontier_subset X₁ hv₁)).2
        obtain ⟨l, hl⟩ := leafBelow_nonempty v
        exact Finset.disjoint_left.mp (leafBelow_child_disjoint r hrlt)
          (leafBelow_subset_iff.mpr h0 hl) (leafBelow_subset_iff.mpr h1 hl)
      have hcard_le : (frontier X₀).card + (frontier X₁).card ≤ (frontier X).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hF₀_sub hF₁_sub)
      have hmax_child : ∀ b : Bool,
          maxHeight (X.filter (IsAncestor (child r hrlt b))) = height r - 1 := by
        intro b
        have hcb_mem : child r hrlt b ∈ X := by
          cases b <;> [exact hchild_mem.1; exact hchild_mem.2]
        have hc_mem : child r hrlt b ∈ X.filter (IsAncestor (child r hrlt b)) :=
          Finset.mem_filter.mpr ⟨hcb_mem, isAncestor_refl _⟩
        rw [← height_child r hrlt b]
        exact le_antisymm
          (maxHeight_le_iff.mpr fun y hy => isAncestor_height_le (Finset.mem_filter.mp hy).2)
          (le_maxHeight_of_mem hc_mem)
      rcases child_isAncestor_iff hrlt (hroot u huX) hne_ur with hu₀ | hu₁
      · have hmin₀ : minHeight X₀ = minHeight X :=
          le_antisymm (humin ▸ minHeight_le_of_mem (Finset.mem_filter.mpr ⟨huX, hu₀⟩))
            ((le_minHeight_iff hX₀_ne).mpr fun v hv =>
              minHeight_le_of_mem (Finset.mem_filter.mp hv).1)
        have hlt₀ : h < (frontier X₀).card :=
          ih X₀ hX₀_ne hcl₀ hconn₀ (by rw [hmax_child false, hmin₀]; omega)
        have hpos₁ : 1 ≤ (frontier X₁).card := Finset.card_pos.mpr hF₁_ne
        omega
      · have hmin₁ : minHeight X₁ = minHeight X :=
          le_antisymm (humin ▸ minHeight_le_of_mem (Finset.mem_filter.mpr ⟨huX, hu₁⟩))
            ((le_minHeight_iff hX₁_ne).mpr fun v hv =>
              minHeight_le_of_mem (Finset.mem_filter.mp hv).1)
        have hlt₁ : h < (frontier X₁).card :=
          ih X₁ hX₁_ne hcl₁ hconn₁ (by rw [hmax_child true, hmin₁]; omega)
        have hpos₀ : 1 ≤ (frontier X₀).card := Finset.card_pos.mpr hF₀_ne
        omega
  exact hgen (maxHeight X - minHeight X) X hX hclosed hconn rfl

/-- For any closed set `X`, `closure (frontier X) = X`. -/
theorem closure_frontier_eq_of_isClosed {n : ℕ} {X : Finset (TreeNode n)} (hX : IsClosed X) :
    closure (frontier X) = X := by
  refine Finset.Subset.antisymm (closure_minimal (frontier_subset X) hX) ?_
  have hgen : ∀ k : ℕ, ∀ w ∈ X, height w = k → w ∈ closure (frontier X) := by
    intro k
    induction k with
    | zero =>
      intro w hw hk
      refine subset_closure _ (mem_frontier_iff.mpr ⟨hw, fun hlt _ => ?_⟩)
      simp only [height] at hk; omega
    | succ k ih =>
      intro w hw hk
      by_cases hf : w ∈ frontier X
      · exact subset_closure _ hf
      · have hlt : w.path.length < n := by simp only [height] at hk; omega
        rw [mem_frontier_iff] at hf
        push Not at hf
        obtain ⟨_, b, hb⟩ := hf hw
        have h0 : child w hlt false ∈ X := by
          cases b
          · exact hb
          · exact (hX w hlt).2.2 hw hb
        have h1 : child w hlt true ∈ X := by
          cases b
          · exact (hX w hlt).2.1 hw hb
          · exact hb
        exact (isClosed_closure _ w hlt).1
          (ih _ h0 (by have := height_child_add_one w hlt false; omega))
          (ih _ h1 (by have := height_child_add_one w hlt true; omega))
  exact fun w hw => hgen (height w) w hw rfl

/-- For any `F` minimally enclosing `r`, `closure F` is nonempty, closed, connected, has root `r`,
and has frontier equal to `F`. -/
theorem closure_of_minimallyEncloses_props {n : ℕ} {F : Finset (TreeNode n)} {r : TreeNode n}
    (hF : MinimallyEncloses F r) :
    (closure F).Nonempty ∧ IsClosed (closure F) ∧ IsConnected (closure F) ∧
      r ∈ closure F ∧ (∀ y ∈ closure F, IsAncestor r y) ∧ frontier (closure F) = F := by
  obtain ⟨hEnc, hAnc, hAnti⟩ := minimallyEncloses_iff_antichain.mp hF
  let S : Finset (TreeNode n) := (allVertices n).filter (fun y =>
    ∃ f ∈ F, IsAncestor r y ∧ IsAncestor y f)
  have hFS : F ⊆ S := fun f hf => by
    simp only [S, Finset.mem_filter, mem_allVertices, true_and]
    exact ⟨f, hf, hAnc f hf, isAncestor_refl f⟩
  have hS_closed : IsClosed S := by
    intro v hv
    simp only [S, Finset.mem_filter, mem_allVertices, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨f₀, hf₀, hr₀, hc₀⟩ ⟨_, _, hr₁, _⟩
      have hrv : IsAncestor r v := by
        rcases isAncestor_total_of_common_desc hr₀ ⟨[false], rfl⟩ with h | h
        · exact h
        · have hle : r.path.length ≤ (child v hv false).path.length := hr₀.length_le
          have hle2 : v.path.length ≤ r.path.length := h.length_le
          by_cases heq : v.path.length = r.path.length
          · exact BinaryTreeVertex.ext (List.IsPrefix.eq_of_length h heq) ▸ isAncestor_refl _
          · exfalso
            have heq1 : r.path.length = (child v hv false).path.length := by
              simp only [child, List.length_append, List.length_singleton] at hle ⊢; omega
            have e0 : r = child v hv false :=
              BinaryTreeVertex.ext (List.IsPrefix.eq_of_length hr₀ heq1)
            have e1 : r = child v hv true :=
              BinaryTreeVertex.ext (List.IsPrefix.eq_of_length hr₁ (by
                simp only [child, List.length_append, List.length_singleton] at heq1 ⊢; omega))
            exact child_ne_child v hv Bool.false_ne_true (e0.symm.trans e1)
      exact ⟨f₀, hf₀, hrv, isAncestor_trans ⟨[false], rfl⟩ hc₀⟩
    · rintro ⟨_, _, hrv, _⟩ ⟨f₀, hf₀, -, hc₀⟩
      obtain ⟨l, hl⟩ := leafBelow_nonempty (child v hv true)
      have hlr : l ∈ leafBelow r :=
        leafBelow_subset_iff.mpr (isAncestor_trans hrv ⟨[true], rfl⟩) hl
      obtain ⟨f₁, hf₁, -, hlf₁⟩ := hEnc l hlr
      have hcf₁ : IsAncestor (child v hv true) f₁ := by
        rcases List.prefix_or_prefix_of_prefix (mem_leafBelow_iff.mp hl)
            (mem_leafBelow_iff.mp hlf₁) with h | h
        · exact h
        · by_cases hfeq : f₁ = child v hv true
          · exact hfeq ▸ isAncestor_refl _
          · exfalso
            have hcnil : (child v hv true).path ≠ [] := by simp [child]
            have hf₁v : IsAncestor f₁ v := by
              have hp := isAncestor_parent_of_strict h hfeq hcnil
              have hpeq : parent (child v hv true) hcnil = v :=
                BinaryTreeVertex.ext (by simp [parent, child])
              rwa [hpeq] at hp
            have heq := hAnti f₁ hf₁ f₀ hf₀
              (isAncestor_trans hf₁v (isAncestor_trans ⟨[false], rfl⟩ hc₀))
            subst heq
            exact Finset.disjoint_left.mp (leafBelow_child_disjoint v hv)
              (leafBelow_subset_iff.mpr hc₀ hlf₁) hl
      exact ⟨f₁, hf₁, isAncestor_trans hrv ⟨[true], rfl⟩, hcf₁⟩
    · rintro ⟨_, _, hrv, _⟩ ⟨f₁, hf₁, -, hc₁⟩
      obtain ⟨l, hl⟩ := leafBelow_nonempty (child v hv false)
      have hlr : l ∈ leafBelow r :=
        leafBelow_subset_iff.mpr (isAncestor_trans hrv ⟨[false], rfl⟩) hl
      obtain ⟨f₀, hf₀, -, hlf₀⟩ := hEnc l hlr
      have hcf₀ : IsAncestor (child v hv false) f₀ := by
        rcases List.prefix_or_prefix_of_prefix (mem_leafBelow_iff.mp hl)
            (mem_leafBelow_iff.mp hlf₀) with h | h
        · exact h
        · by_cases hfeq : f₀ = child v hv false
          · exact hfeq ▸ isAncestor_refl _
          · exfalso
            have hcnil : (child v hv false).path ≠ [] := by simp [child]
            have hf₀v : IsAncestor f₀ v := by
              have hp := isAncestor_parent_of_strict h hfeq hcnil
              have hpeq : parent (child v hv false) hcnil = v :=
                BinaryTreeVertex.ext (by simp [parent, child])
              rwa [hpeq] at hp
            have heq := hAnti f₀ hf₀ f₁ hf₁
              (isAncestor_trans hf₀v (isAncestor_trans ⟨[true], rfl⟩ hc₁))
            subst heq
            exact Finset.disjoint_left.mp (leafBelow_child_disjoint v hv)
              hl (leafBelow_subset_iff.mpr hc₁ hlf₀)
      exact ⟨f₀, hf₀, isAncestor_trans hrv ⟨[false], rfl⟩, hcf₀⟩
  have hS_eq : closure F = S := by
    refine Finset.Subset.antisymm (closure_minimal hFS hS_closed) fun y hy => ?_
    simp only [S, Finset.mem_filter, mem_allVertices, true_and] at hy
    obtain ⟨f, hf, hry, hyf⟩ := hy
    have hy_min : MinimallyEncloses (F.filter (IsAncestor y)) y := by
      rw [minimallyEncloses_iff_antichain]
      refine ⟨fun l hl => ?_, fun g hg => (Finset.mem_filter.mp hg).2,
        fun g₁ hg₁ g₂ hg₂ h => hAnti g₁ (Finset.mem_filter.mp hg₁).1
          g₂ (Finset.mem_filter.mp hg₂).1 h⟩
      have hlr : l ∈ leafBelow r := leafBelow_subset_iff.mpr hry hl
      obtain ⟨g, hg, -, hlg⟩ := hEnc l hlr
      rcases List.prefix_or_prefix_of_prefix (mem_leafBelow_iff.mp hl)
          (mem_leafBelow_iff.mp hlg) with hyg | hgy
      · exact ⟨g, Finset.mem_filter.mpr ⟨hg, hyg⟩, hyg, hlg⟩
      · have heq := hAnti g hg f hf (isAncestor_trans hgy hyf)
        subst heq
        have heqy : y = g := isAncestor_antisymm hyf hgy
        subst heqy
        exact ⟨y, Finset.mem_filter.mpr ⟨hg, isAncestor_refl y⟩, isAncestor_refl y, hl⟩
    exact closure_mono (Finset.filter_subset (IsAncestor y) F)
      (mem_closure_of_minimallyEncloses hy_min)
  have hrS : r ∈ S := by
    obtain ⟨f, hf⟩ := minimallyEncloses_nonempty hF
    exact Finset.mem_filter.mpr ⟨mem_allVertices _, f, hf, isAncestor_refl r, hAnc f hf⟩
  have hS_conn : IsConnected S := by
    intro x hx y hy
    simp only [S, Finset.mem_filter, mem_allVertices, true_and] at hx hy
    obtain ⟨fx, hfx, hrx, hxfx⟩ := hx
    obtain ⟨fy, hfy, hry, hyfy⟩ := hy
    refine ⟨r, hrS, hrx, hry, ?_, ?_⟩
    · intro w hrw hwx
      exact Finset.mem_filter.mpr ⟨mem_allVertices _, fx, hfx, hrw, isAncestor_trans hwx hxfx⟩
    · intro w hrw hwy
      exact Finset.mem_filter.mpr ⟨mem_allVertices _, fy, hfy, hrw, isAncestor_trans hwy hyfy⟩
  have hS_fr : frontier S = F := by
    ext v
    rw [mem_frontier_iff]
    constructor
    · rintro ⟨hvS, hnochild⟩
      simp only [S, Finset.mem_filter, mem_allVertices, true_and] at hvS
      obtain ⟨f, hf, hrv, hvf⟩ := hvS
      by_cases hvf_eq : v = f
      · exact hvf_eq ▸ hf
      · exfalso
        have hlt : v.path.length < n := by
          have h1 := hvf.length_le; have h2 := f.length_le
          have hne_len : v.path.length ≠ f.path.length := fun heq =>
            hvf_eq (BinaryTreeVertex.ext (List.IsPrefix.eq_of_length hvf heq))
          omega
        rcases child_isAncestor_iff hlt hvf hvf_eq with h₀ | h₁
        · exact hnochild hlt false (Finset.mem_filter.mpr
            ⟨mem_allVertices _, f, hf, isAncestor_trans hrv ⟨[false], rfl⟩, h₀⟩)
        · exact hnochild hlt true (Finset.mem_filter.mpr
            ⟨mem_allVertices _, f, hf, isAncestor_trans hrv ⟨[true], rfl⟩, h₁⟩)
    · intro hvF
      refine ⟨hFS hvF, fun hlt b hcb => ?_⟩
      simp only [S, Finset.mem_filter, mem_allVertices, true_and] at hcb
      obtain ⟨f, hf, -, hcf⟩ := hcb
      have heq := hAnti v hvF f hf (isAncestor_trans ⟨[b], rfl⟩ hcf)
      subst heq
      have hlen := hcf.length_le
      simp only [child, List.length_append, List.length_singleton] at hlen
      omega
  rw [hS_eq]
  refine ⟨⟨r, hrS⟩, hS_eq ▸ isClosed_closure F, hS_conn, hrS, fun y hy => ?_, hS_fr⟩
  simp only [S, Finset.mem_filter, mem_allVertices, true_and] at hy
  exact hy.choose_spec.2.1

/-- Height spread bound on any minimal enclosing configuration: if `MinimallyEncloses F r`,
then for any `a, b ∈ closure F`, `height a < height b + F.card`. -/
theorem height_lt_add_card_of_minimallyEncloses {n : ℕ} {F : Finset (TreeNode n)}
    {r : TreeNode n} (hF : MinimallyEncloses F r) {a b : TreeNode n}
    (ha : a ∈ closure F) (hb : b ∈ closure F) :
    height a < height b + F.card := by
  obtain ⟨hne, hcl, hconn, _, _, hfr⟩ := closure_of_minimallyEncloses_props hF
  have hlt := setHeight_lt_card_frontier hne hcl hconn
  rw [hfr] at hlt
  have ha_le : height a ≤ maxHeight (closure F) := le_maxHeight_of_mem ha
  have hb_ge : minHeight (closure F) ≤ height b := minHeight_le_of_mem hb
  omega

/-! ### Leaf indicators and the binary tree circuit theorem -/

/-- The indicator vector in `(Fin n → Bool) → ZMod p` of the leaves below `v`. -/
@[expose] def leafIndicator (p : ℕ) {n : ℕ} (v : TreeNode n) : (Fin n → Bool) → ZMod p :=
  fun l => if l ∈ leafBelow v then 1 else 0

theorem leafIndicator_apply (p : ℕ) {n : ℕ} (v : TreeNode n) (l : Fin n → Bool) :
    leafIndicator p v l = if l ∈ leafBelow v then 1 else 0 := rfl

theorem leafIndicator_eq_add_children (p : ℕ) {n : ℕ} (v : TreeNode n) (hv : v.path.length < n) :
    leafIndicator p v =
      leafIndicator p (child v hv false) + leafIndicator p (child v hv true) := by
  funext l
  simp only [leafIndicator, Pi.add_apply]
  have hunion := leafBelow_eq_union_children v hv
  have hdisj := leafBelow_child_disjoint v hv
  by_cases h₀ : l ∈ leafBelow (child v hv false)
  · have h₁ : l ∉ leafBelow (child v hv true) := Finset.disjoint_left.mp hdisj h₀
    have hv' : l ∈ leafBelow v := by rw [hunion, Finset.mem_union]; exact Or.inl h₀
    simp [h₀, h₁, hv']
  · by_cases h₁ : l ∈ leafBelow (child v hv true)
    · have hv' : l ∈ leafBelow v := by rw [hunion, Finset.mem_union]; exact Or.inr h₁
      simp [h₀, h₁, hv']
    · have hv' : l ∉ leafBelow v := by rw [hunion, Finset.mem_union]; tauto
      simp [h₀, h₁, hv']

theorem leafIndicator_eq_sum_of_minimallyEncloses (p : ℕ) {n : ℕ} {F : Finset (TreeNode n)}
    {v : TreeNode n} (hF : MinimallyEncloses F v) :
    leafIndicator p v = ∑ f ∈ F, leafIndicator p f := by
  funext l
  simp only [leafIndicator, Finset.sum_apply]
  by_cases hlv : l ∈ leafBelow v
  · obtain ⟨f, hf, -, hlf⟩ := hF.1 l hlv
    simp only [hlv, ↓reduceIte]
    rw [Finset.sum_eq_single f]
    · simp [hlf]
    · intro g hg hgf
      have hnot : l ∉ leafBelow g :=
        Finset.disjoint_right.mp (minimallyEncloses_pairwiseDisjoint hF hg hf hgf) hlf
      simp [hnot]
    · intro h; exact absurd hf h
  · simp only [hlv, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun f hf => ?_
    have hnot : l ∉ leafBelow f := fun hlf =>
      hlv (leafBelow_subset_iff.mpr ((minimallyEncloses_iff_antichain.mp hF).2.1 f hf) hlf)
    simp [hnot]

/-- **Circuit Theorem for the binary tree matroid**: any nontrivial linear relation among
`{leafIndicator p v | v ∈ X}` over `ZMod p` contains a vertex `x ∈ X` and a subset `F ⊆ X \ {x}`
minimally enclosing `x`. -/
theorem exists_minimallyEncloses_of_linearDependent {p n : ℕ}
    {X : Finset (TreeNode n)} {c : TreeNode n → ZMod p}
    (hsupp : ∃ v ∈ X, c v ≠ 0) (hrel : ∑ v ∈ X, c v • leafIndicator p v = 0) :
    ∃ x ∈ X, ∃ F ⊆ X.erase x, MinimallyEncloses F x := by
  classical
  let S := X.filter (fun v => c v ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨v, hvX, hvc⟩ := hsupp
    exact ⟨v, Finset.mem_filter.mpr ⟨hvX, hvc⟩⟩
  have hSsum : ∑ v ∈ S, c v • leafIndicator p v = 0 := by
    rw [← hrel]
    refine Finset.sum_subset (Finset.filter_subset _ X) fun v hvX hvS => ?_
    simp only [S, Finset.mem_filter, hvX, true_and, not_not] at hvS
    simp [hvS]
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S height hSne
  let D := (S.erase x).filter (IsAncestor x)
  have hD_enc : Encloses D x := by
    intro l hlx
    by_contra hnone
    push Not at hnone
    have hval := congrFun hSsum l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, leafIndicator] at hval
    rw [Finset.sum_eq_single x] at hval
    · simp only [hlx, ↓reduceIte, mul_one] at hval
      exact (Finset.mem_filter.mp hxS).2 hval
    · intro y hyS hyx
      by_cases hly : l ∈ leafBelow y
      · exfalso
        rcases List.prefix_or_prefix_of_prefix (mem_leafBelow_iff.mp hlx)
            (mem_leafBelow_iff.mp hly) with hxy | hyx'
        · exact hnone y (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hyS⟩, hxy⟩) hxy hly
        · have hle1 : height x ≤ height y := isAncestor_height_le hyx'
          have hle2 : height y ≤ height x := hxmax y hyS
          exact hyx (isAncestor_eq_of_height_eq hyx' (le_antisymm hle2 hle1))
      · simp [hly]
    · intro h; exact absurd hxS h
  have hP : ∃ k, ∃ F ⊆ D, F.card = k ∧ Encloses F x := ⟨D.card, D, Finset.Subset.rfl, rfl, hD_enc⟩
  obtain ⟨F, hFD, hFcard, hFenc⟩ := Nat.find_spec hP
  refine ⟨x, (Finset.mem_filter.mp hxS).1, F,
    hFD.trans ((Finset.filter_subset _ _).trans
      (Finset.erase_subset_erase x (Finset.filter_subset _ X))),
    hFenc, fun F' hF' hF'enc =>
      Nat.find_min hP (by rw [← hFcard]; exact Finset.card_lt_card hF')
        ⟨F', hF'.1.trans hFD, rfl, hF'enc⟩⟩

/-- For any closed set `X`, `{leafIndicator p v | v ∈ frontier X}` has no nontrivial `ZMod p`
linear relation. -/
theorem frontier_linearRel_eq_zero {p n : ℕ} {X : Finset (TreeNode n)}
    (hX : IsClosed X) {c : TreeNode n → ZMod p}
    (hrel : ∑ v ∈ frontier X, c v • leafIndicator p v = 0) :
    ∀ v ∈ frontier X, c v = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hxF, F, hFF, hFmin⟩ := exists_minimallyEncloses_of_linearDependent hne hrel
  have hxnotF : x ∉ F := fun h => (Finset.mem_erase.mp (hFF h)).1 rfl
  obtain ⟨hv, -, -, hF₀, _⟩ := minimallyEncloses_split_children hFmin hxnotF
  have hF_sub_X : F ⊆ X := hFF.trans ((Finset.erase_subset _ _).trans (frontier_subset X))
  have h0_mem : child x hv false ∈ X :=
    closure_minimal ((Finset.filter_subset _ F).trans hF_sub_X) hX
      (mem_closure_of_minimallyEncloses hF₀)
  exact (mem_frontier_iff.mp hxF).2 hv false h0_mem

private theorem leafIndicator_mem_span_of_mem_closure {p n : ℕ} {X : Finset (TreeNode n)}
    {v : TreeNode n} (hv : v ∈ closure X) :
    leafIndicator p v ∈ Submodule.span (ZMod p) (leafIndicator p '' (X : Set (TreeNode n))) := by
  classical
  let S : Finset (TreeNode n) := (allVertices n).filter (fun w =>
    leafIndicator p w ∈ Submodule.span (ZMod p) (leafIndicator p '' (X : Set (TreeNode n))))
  have hXS : X ⊆ S := fun w hw => by
    simp only [S, Finset.mem_filter, mem_allVertices, true_and]
    exact Submodule.subset_span ⟨w, hw, rfl⟩
  have hS : IsClosed S := by
    intro w hw
    simp only [S, Finset.mem_filter, mem_allVertices, true_and]
    have hadd := leafIndicator_eq_add_children p w hw
    refine ⟨fun h₀ h₁ => by rw [hadd]; exact Submodule.add_mem _ h₀ h₁,
      fun hw' h₀ => ?_, fun hw' h₁ => ?_⟩
    · have hsub : leafIndicator p (child w hw true) =
          leafIndicator p w - leafIndicator p (child w hw false) := by
        rw [hadd, add_sub_cancel_left]
      rw [hsub]; exact Submodule.sub_mem _ hw' h₀
    · have hsub : leafIndicator p (child w hw false) =
          leafIndicator p w - leafIndicator p (child w hw true) := by
        rw [hadd, add_sub_cancel_right]
      rw [hsub]; exact Submodule.sub_mem _ hw' h₁
  exact (Finset.mem_filter.mp (closure_minimal hXS hS hv)).2

/-- The frontier of `closure X` has cardinality at most `X.card`. -/
theorem card_frontier_closure_le {n : ℕ} (X : Finset (TreeNode n)) :
    (frontier (closure X)).card ≤ X.card := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hli : LinearIndependent (ZMod 2)
      (fun v : frontier (closure X) => leafIndicator 2 v.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    let c : TreeNode n → ZMod 2 := fun v => if h : v ∈ frontier (closure X) then g ⟨v, h⟩ else 0
    have hrel : ∑ v ∈ frontier (closure X), c v • leafIndicator 2 v = 0 := by
      rw [← Finset.sum_attach (frontier (closure X))]
      calc ∑ x ∈ (frontier (closure X)).attach, c x.1 • leafIndicator 2 x.1
          = ∑ x : frontier (closure X), g x • leafIndicator 2 x.1 :=
            Finset.sum_congr rfl fun x _ => by simp [c, x.2]
        _ = 0 := hsum
    intro v
    have h0 := frontier_linearRel_eq_zero (isClosed_closure X) hrel v.1 v.2
    simpa [c, v.2] using h0
  let S := Submodule.span (ZMod 2) (leafIndicator 2 '' (X : Set (TreeNode n)))
  have hsub : ∀ v : frontier (closure X), leafIndicator 2 v.1 ∈ S := fun v =>
    leafIndicator_mem_span_of_mem_closure (frontier_subset _ v.2)
  have hli' : LinearIndependent (ZMod 2)
      (fun v : frontier (closure X) => (⟨leafIndicator 2 v.1, hsub v⟩ : S)) :=
    hli.of_comp S.subtype
  have hcard_le : Fintype.card (frontier (closure X)) ≤ Module.finrank (ZMod 2) S :=
    LinearIndependent.fintype_card_le_finrank hli'
  have hfinrank_le : Module.finrank (ZMod 2) S ≤ X.card := by
    have hle := finrank_span_le_card (R := ZMod 2) (leafIndicator 2 '' (X : Set (TreeNode n)))
    have hcard_img : (leafIndicator 2 '' (X : Set (TreeNode n))).toFinset.card ≤ X.card := by
      calc (leafIndicator 2 '' (X : Set (TreeNode n))).toFinset.card
          = (X.image (leafIndicator 2)).card := by congr 1; ext; simp
        _ ≤ X.card := Finset.card_image_le
    exact hle.trans hcard_img
  simpa [Fintype.card_coe] using hcard_le.trans hfinrank_le

/-- **Circuit existence**: if `v ∈ closure X` and `v ∉ X`, there exist `r` and `F` minimally
enclosing `r` with `r ∉ F`, `insert r F ⊆ insert v X`, `v ∈ insert r F`, and `F.card ≤ X.card`. -/
theorem exists_circuit_of_mem_closure {n : ℕ} {X : Finset (TreeNode n)} {v : TreeNode n}
    (hv : v ∈ closure X) (hvnot : v ∉ X) :
    ∃ r F, MinimallyEncloses F r ∧ r ∉ F ∧ insert r F ⊆ insert v X ∧
      v ∈ insert r F ∧ F.card ≤ X.card := by
  classical
  have hP : ∃ k, ∃ S ⊆ X, S.card = k ∧ v ∈ closure S := ⟨X.card, X, Finset.Subset.rfl, rfl, hv⟩
  obtain ⟨S, hSX, hScard, hvS⟩ := Nat.find_spec hP
  have hS_min : ∀ S' ⊂ S, v ∉ closure S' := fun S' hS' hv' =>
    Nat.find_min hP (by rw [← hScard]; exact Finset.card_lt_card hS')
      ⟨S', hS'.1.trans hSX, rfl, hv'⟩
  have hspan := leafIndicator_mem_span_of_mem_closure (p := 2) hvS
  rw [Finsupp.mem_span_image_iff_linearCombination] at hspan
  obtain ⟨f, hf_supp, hf_eq⟩ := hspan
  have hvnotS : v ∉ S := fun h => hvnot (hSX h)
  let c : TreeNode n → ZMod 2 := fun w => if w = v then 1 else f w
  have hrel : ∑ w ∈ insert v S, c w • leafIndicator 2 w = 0 := by
    rw [Finset.sum_insert hvnotS]
    simp only [c, ↓reduceIte, one_smul]
    have hsum_f : ∑ w ∈ S, (if w = v then (1 : ZMod 2) else f w) • leafIndicator 2 w =
        leafIndicator 2 v := by
      rw [← hf_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      calc ∑ w ∈ S, (if w = v then (1 : ZMod 2) else f w) • leafIndicator 2 w
          = ∑ w ∈ S, f w • leafIndicator 2 w :=
            Finset.sum_congr rfl fun w hw => by
              have hne : w ≠ v := fun h => hvnotS (h ▸ hw)
              simp [hne]
        _ = ∑ w ∈ f.support, f w • leafIndicator 2 w := by
            symm
            refine Finset.sum_subset (fun w hw => Finset.mem_coe.mp (hf_supp hw)) fun w _ hw => ?_
            simp [Finsupp.notMem_support_iff.mp hw]
    rw [hsum_f]
    funext l
    simp only [Pi.add_apply, Pi.zero_apply]
    have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
    exact htwo _
  -- Check that `S` has no nontrivial linear relation (else drop an element from `S`!).
  have hS_indep : ∀ g : TreeNode n → ZMod 2,
      (∃ u ∈ S, g u ≠ 0) → ∑ w ∈ S, g w • leafIndicator 2 w ≠ 0 := by
    intro g hsupp hsum
    obtain ⟨r', hr'S, F', hF'S, hF'min⟩ := exists_minimallyEncloses_of_linearDependent hsupp hsum
    have hr'_cl : r' ∈ closure (S.erase r') :=
      closure_mono hF'S (mem_closure_of_minimallyEncloses hF'min)
    have hS_sub : S ⊆ closure (S.erase r') := fun w hw => by
      by_cases hwr : w = r'
      · exact hwr ▸ hr'_cl
      · exact subset_closure _ (Finset.mem_erase.mpr ⟨hwr, hw⟩)
    have hv' : v ∈ closure (S.erase r') := by
      rw [← closure_idem]
      exact closure_mono hS_sub hvS
    exact hS_min (S.erase r') (Finset.erase_ssubset hr'S) hv'
  obtain ⟨r, hrIS, F, hFIS, hFmin⟩ := exists_minimallyEncloses_of_linearDependent
    ⟨v, Finset.mem_insert_self v S, by simp [c]⟩ hrel
  have hrnotF : r ∉ F := fun h => (Finset.mem_erase.mp (hFIS h)).1 rfl
  have hv_mem : v ∈ insert r F := by
    by_contra hvnot'
    have hrS : r ∈ S := (Finset.mem_insert.mp hrIS).resolve_left
      (fun h => hvnot' (h ▸ Finset.mem_insert_self r F))
    have hFS : F ⊆ S := fun w hw =>
      (Finset.mem_insert.mp (Finset.mem_erase.mp (hFIS hw)).2).resolve_left
        (fun h => hvnot' (Finset.mem_insert_of_mem (h ▸ hw)))
    let g : TreeNode n → ZMod 2 := fun w => if w = r then 1 else if w ∈ F then 1 else 0
    refine hS_indep g ⟨r, hrS, by simp [g]⟩ ?_
    rw [← Finset.add_sum_erase _ _ hrS]
    simp only [g, ↓reduceIte, one_smul]
    have hFsub : F ⊆ S.erase r := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hrnotF (h ▸ hw), hFS hw⟩
    have hrest : ∑ w ∈ S.erase r,
        (if w = r then (1 : ZMod 2) else if w ∈ F then 1 else 0) • leafIndicator 2 w =
        ∑ w ∈ F, leafIndicator 2 w := by
      rw [← Finset.sum_subset hFsub]
      · exact Finset.sum_congr rfl fun w hw => by
          have hne : w ≠ r := fun h => hrnotF (h ▸ hw)
          simp [hne, hw]
      · intro w hwS hwF
        have hne : w ≠ r := (Finset.mem_erase.mp hwS).1
        simp [hne, hwF]
    rw [hrest, ← leafIndicator_eq_sum_of_minimallyEncloses 2 hFmin]
    funext l
    simp only [Pi.add_apply, Pi.zero_apply]
    have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
    exact htwo _
  have hsub_vX : insert r F ⊆ insert v X := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwF
    · exact Finset.insert_subset_insert v hSX hrIS
    · exact Finset.insert_subset_insert v hSX (Finset.mem_erase.mp (hFIS hwF)).2
  have hFcard : F.card ≤ X.card := by
    have hcard_le : (insert r F).card ≤ (insert v X).card := Finset.card_le_card hsub_vX
    rw [Finset.card_insert_of_notMem hrnotF, Finset.card_insert_of_notMem hvnot] at hcard_le
    omega
  exact ⟨r, F, hFmin, hrnotF, hsub_vX, hv_mem, hFcard⟩

end Papers.arxiv_2107_05296

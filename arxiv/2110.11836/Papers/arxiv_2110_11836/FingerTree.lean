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

public import Papers.arxiv_2110_11836.TopTree
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Heterogeneous Finger Search Tree: Core Structure, Queries, and Top-Tree Combinators

This module implements the core concrete heterogeneous finger search tree used in Section 5
(`apdx: apm`, `main.tex:604-828`) of Blelloch and Dobson,
*The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`): an unindexed 2-3 finger tree
storing keys at internal nodes with cached subtree sizes, redundant digits of length `2..5`
(safe `{3, 4}`, unsafe `{2, 5}`), a direct embedding `toBinaryTree : NEFinger α → BinaryTree α`
into Mathlib's `BinaryTree` preserving `Cslib.DataStructure.SearchTree.Ordered`, reusable
`TopTreeTransform` unwrapping combinators, and `O(1)` min/max plus `O(log n)` order-statistic
queries.

## Main definitions

* `Tree23`, `Tree23.ValidAt`, `Tree23.toBinaryTree`, `Tree23.kth`: internal-node 2-3 trees
  with cached sizes and logarithmic order-statistic lookup.
* `NEFinger`, `NEFinger.ValidAt`, `NEFinger.toBinaryTree`, `NEFinger.phi`, `NEFinger.depth`:
  double-ended finger search trees, their potential function `Φ`, and binary tree embedding.
* `NEFinger.minKey?`, `NEFinger.maxKey?`, `NEFinger.kth`: `O(1)` minimum/maximum and `O(log n)`
  `k`-th key (median) lookup.

## Main results

* `Tree23.ValidAt.size_lower_bound`: every rank-`r` 2-3 tree satisfies `2 ^ r ≤ t.size + 1`.
* `NEFinger.ValidAt.depth_le_log`: every valid rank-0 finger tree has `depth ≤ Nat.log 2 size`.
* `topTreeTransform_unwrap_deep`, `topTreeTransform_unwrap_embedShallow`,
  `topTreeTransform_from_leaves`: compositional `TopTreeTransform` algebra for finger trees.
* `NEFinger.minKey?_spec`, `NEFinger.maxKey?_spec`, `NEFinger.kth_spec`: exact correctness and
  cost bounds for min, max, and `k`-th element queries.
-/

public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

/-! ### Internal-node 2-3 trees with cached size -/

section Tree23Section

variable {α : Type*}

/-- Internal-node 2-3 tree storing cached subtree sizes; rank 0 is `leaf` (0 keys). -/
inductive Tree23 (α : Type*) : Type _
  | leaf : Tree23 α
  | node2 (sz : ℕ) (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α) : Tree23 α
  | node3 (sz : ℕ) (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α) (b : α) (t₃ : Tree23 α) : Tree23 α
  deriving DecidableEq, Repr

/-- Cached number of keys stored in a `Tree23`. -/
@[expose] def Tree23.size : Tree23 α → ℕ
  | .leaf => 0
  | .node2 sz _ _ _ => sz
  | .node3 sz _ _ _ _ _ => sz

/-- Smart constructor for a 2-node updating the cached size. -/
@[expose] def Tree23.mkNode2 (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α) : Tree23 α :=
  .node2 (t₁.size + 1 + t₂.size) t₁ a t₂

/-- Smart constructor for a 3-node updating the cached size. -/
@[expose] def Tree23.mkNode3 (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α) (b : α)
    (t₃ : Tree23 α) : Tree23 α :=
  .node3 (t₁.size + 1 + t₂.size + 1 + t₃.size) t₁ a t₂ b t₃

/-- Embed a `Tree23 α` directly into a `BinaryTree α`. -/
@[expose] def Tree23.toBinaryTree : Tree23 α → BinaryTree α
  | .leaf => .nil
  | .node2 _ t₁ a t₂ => .node a t₁.toBinaryTree t₂.toBinaryTree
  | .node3 _ t₁ a t₂ b t₃ => .node a t₁.toBinaryTree (.node b t₂.toBinaryTree t₃.toBinaryTree)

@[simp] theorem Tree23.toBinaryTree_leaf : (Tree23.leaf : Tree23 α).toBinaryTree = .nil := rfl

@[simp] theorem Tree23.toBinaryTree_node2 (sz : ℕ) (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α) :
    (Tree23.node2 sz t₁ a t₂).toBinaryTree = .node a t₁.toBinaryTree t₂.toBinaryTree := rfl

@[simp] theorem Tree23.toBinaryTree_node3 (sz : ℕ) (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α)
    (b : α) (t₃ : Tree23 α) :
    (Tree23.node3 sz t₁ a t₂ b t₃).toBinaryTree =
      .node a t₁.toBinaryTree (.node b t₂.toBinaryTree t₃.toBinaryTree) := rfl

@[simp] theorem Tree23.mkNode2_size (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α) :
    (Tree23.mkNode2 t₁ a t₂).size = t₁.size + 1 + t₂.size := rfl

@[simp] theorem Tree23.mkNode3_size (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α)
    (b : α) (t₃ : Tree23 α) :
    (Tree23.mkNode3 t₁ a t₂ b t₃).size = t₁.size + 1 + t₂.size + 1 + t₃.size := rfl

@[simp] theorem Tree23.mkNode2_toBinaryTree (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α) :
    (Tree23.mkNode2 t₁ a t₂).toBinaryTree = .node a t₁.toBinaryTree t₂.toBinaryTree := rfl

@[simp] theorem Tree23.mkNode3_toBinaryTree (t₁ : Tree23 α) (a : α) (t₂ : Tree23 α)
    (b : α) (t₃ : Tree23 α) :
    (Tree23.mkNode3 t₁ a t₂ b t₃).toBinaryTree =
      .node a t₁.toBinaryTree (.node b t₂.toBinaryTree t₃.toBinaryTree) := rfl

/-- Rank-`r` validity invariant for `Tree23`: uniform leaf depth `r`, exact cached sizes, and
strict BST ordering. -/
@[expose] def Tree23.ValidAt [LinearOrder α] : ℕ → Tree23 α → Prop
  | 0, .leaf => True
  | 0, .node2 _ _ _ _ => False
  | 0, .node3 _ _ _ _ _ _ => False
  | _ + 1, .leaf => False
  | r + 1, .node2 sz t₁ a t₂ =>
      t₁.ValidAt r ∧ t₂.ValidAt r ∧ sz = t₁.size + 1 + t₂.size ∧
      (∀ x ∈ elements t₁.toBinaryTree, x < a) ∧
      (∀ x ∈ elements t₂.toBinaryTree, a < x)
  | r + 1, .node3 sz t₁ a t₂ b t₃ =>
      t₁.ValidAt r ∧ t₂.ValidAt r ∧ t₃.ValidAt r ∧
      sz = t₁.size + 1 + t₂.size + 1 + t₃.size ∧ a < b ∧
      (∀ x ∈ elements t₁.toBinaryTree, x < a) ∧
      (∀ x ∈ elements t₂.toBinaryTree, a < x ∧ x < b) ∧
      (∀ x ∈ elements t₃.toBinaryTree, b < x)

theorem Tree23.ValidAt.ordered [LinearOrder α] {r : ℕ} {t : Tree23 α} (h : t.ValidAt r) :
    Ordered t.toBinaryTree := by
  induction r generalizing t with
  | zero => cases t <;> simp_all [ValidAt, toBinaryTree, Ordered]
  | succ r ih =>
    cases t with
    | leaf => exact h.elim
    | node2 sz t₁ a t₂ =>
      obtain ⟨h1, h2, _, hlt, hgt⟩ := h
      exact ⟨ih h1, ih h2, hlt, hgt⟩
    | node3 sz t₁ a t₂ b t₃ =>
      obtain ⟨h1, h2, h3, _, hab, hlt1, hmid, hgt3⟩ := h
      refine ⟨ih h1, ⟨ih h2, ih h3, fun x hx => (hmid x hx).2, hgt3⟩, hlt1, fun x hx => ?_⟩
      rcases mem_elements_node.mp hx with rfl | hx | hx
      · exact hab
      · exact (hmid x hx).1
      · exact hab.trans (hgt3 x hx)

theorem Tree23.ValidAt.card_elements [LinearOrder α] {r : ℕ} {t : Tree23 α} (h : t.ValidAt r) :
    (elements t.toBinaryTree).card = t.size := by
  induction r generalizing t with
  | zero => cases t <;> simp_all [ValidAt, toBinaryTree, elements, size]
  | succ r ih =>
    cases t with
    | leaf => exact h.elim
    | node2 sz t₁ a t₂ =>
      have ho := h.ordered
      obtain ⟨h1, h2, hsz, hlt, hgt⟩ := h
      rw [Cslib.DataStructure.SearchTree.card_elements ho]
      have c1 := ih h1; rw [Cslib.DataStructure.SearchTree.card_elements h1.ordered] at c1
      have c2 := ih h2; rw [Cslib.DataStructure.SearchTree.card_elements h2.ordered] at c2
      simp only [toBinaryTree, BinaryTree.numNodes, size]
      omega
    | node3 sz t₁ a t₂ b t₃ =>
      have ho := h.ordered
      obtain ⟨h1, h2, h3, hsz, _, _, _, _⟩ := h
      rw [Cslib.DataStructure.SearchTree.card_elements ho]
      have c1 := ih h1; rw [Cslib.DataStructure.SearchTree.card_elements h1.ordered] at c1
      have c2 := ih h2; rw [Cslib.DataStructure.SearchTree.card_elements h2.ordered] at c2
      have c3 := ih h3; rw [Cslib.DataStructure.SearchTree.card_elements h3.ordered] at c3
      simp only [toBinaryTree, BinaryTree.numNodes, size]
      omega

/-- Every rank-`r` valid 2-3 tree satisfies `2 ^ r ≤ t.size + 1`. -/
theorem Tree23.ValidAt.size_lower_bound [LinearOrder α] {r : ℕ} {t : Tree23 α} (h : t.ValidAt r) :
    2 ^ r ≤ t.size + 1 := by
  induction r generalizing t with
  | zero => cases t <;> simp_all [ValidAt, size]
  | succ r ih =>
    cases t with
    | leaf => exact h.elim
    | node2 sz t₁ a t₂ =>
      obtain ⟨h1, h2, hsz, _, _⟩ := h
      have s1 := ih h1; have s2 := ih h2
      simp only [size, pow_succ]; omega
    | node3 sz t₁ a t₂ b t₃ =>
      obtain ⟨h1, h2, h3, hsz, _, _, _, _⟩ := h
      have s1 := ih h1; have s2 := ih h2
      simp only [size, pow_succ]; omega

theorem Tree23.validAt_mkNode2 [LinearOrder α] {r : ℕ} {t₁ t₂ : Tree23 α} {a : α}
    (h1 : t₁.ValidAt r) (h2 : t₂.ValidAt r)
    (hlt : ∀ x ∈ elements t₁.toBinaryTree, x < a)
    (hgt : ∀ x ∈ elements t₂.toBinaryTree, a < x) :
    (Tree23.mkNode2 t₁ a t₂).ValidAt (r + 1) :=
  ⟨h1, h2, rfl, hlt, hgt⟩

theorem Tree23.validAt_mkNode3 [LinearOrder α] {r : ℕ} {t₁ t₂ t₃ : Tree23 α} {a b : α}
    (h1 : t₁.ValidAt r) (h2 : t₂.ValidAt r) (h3 : t₃.ValidAt r) (hab : a < b)
    (hlt1 : ∀ x ∈ elements t₁.toBinaryTree, x < a)
    (hmid : ∀ x ∈ elements t₂.toBinaryTree, a < x ∧ x < b)
    (hgt3 : ∀ x ∈ elements t₃.toBinaryTree, b < x) :
    (Tree23.mkNode3 t₁ a t₂ b t₃).ValidAt (r + 1) :=
  ⟨h1, h2, h3, rfl, hab, hlt1, hmid, hgt3⟩

/-- Lookup the `i`-th key (0-indexed in sorted in-order) of a `Tree23`, returning the key and
number of node visits (`≤ 2 * r + 1`). -/
def Tree23.kth : Tree23 α → ℕ → Option (α × ℕ)
  | .leaf, _ => none
  | .node2 _ t₁ a t₂, i =>
      if i < t₁.size then
        (t₁.kth i).map fun (x, w) => (x, w + 1)
      else if i = t₁.size then
        some (a, 1)
      else
        (t₂.kth (i - t₁.size - 1)).map fun (x, w) => (x, w + 1)
  | .node3 _ t₁ a t₂ b t₃, i =>
      if i < t₁.size then
        (t₁.kth i).map fun (x, w) => (x, w + 1)
      else if i = t₁.size then
        some (a, 1)
      else if i < t₁.size + 1 + t₂.size then
        (t₂.kth (i - t₁.size - 1)).map fun (x, w) => (x, w + 1)
      else if i = t₁.size + 1 + t₂.size then
        some (b, 1)
      else
        (t₃.kth (i - t₁.size - 1 - t₂.size - 1)).map fun (x, w) => (x, w + 1)

/-- `Tree23.kth` returns the exact `i`-th in-order element in at most `r` steps (`r ≥ 1`). -/
theorem Tree23.kth_spec [LinearOrder α] {r : ℕ} {t : Tree23 α} (h : t.ValidAt r)
    {i : ℕ} (hi : i < t.size) :
    ∃ x w, t.kth i = some (x, w) ∧
      x = (inOrder t.toBinaryTree)[i]'(by
        rw [length_inOrder, ← card_elements h.ordered, h.card_elements]; exact hi) ∧
      w ≤ r := by
  induction r generalizing t i with
  | zero =>
    cases t with
    | leaf => simp [size] at hi
    | node2 _ _ _ _ => exact h.elim
    | node3 _ _ _ _ _ _ => exact h.elim
  | succ r ih =>
    have hlen : ∀ (u : Tree23 α), u.ValidAt r → (inOrder u.toBinaryTree).length = u.size := by
      intro u hu
      rw [length_inOrder, ← Cslib.DataStructure.SearchTree.card_elements hu.ordered,
        hu.card_elements]
    cases t with
    | leaf => exact h.elim
    | node2 sz t₁ a t₂ =>
      obtain ⟨h1, h2, hsz, _, _⟩ := h
      have hl1 := hlen t₁ h1; have hl2 := hlen t₂ h2
      simp only [size] at hi
      simp only [kth]
      split_ifs with hlt heq
      · obtain ⟨x, w, hk, hx, hw⟩ := ih h1 hlt
        refine ⟨x, w + 1, by simp [hk], ?_, by omega⟩
        simp only [toBinaryTree, inOrder_node]
        rw [List.getElem_append_left (by omega)]
        exact hx
      · refine ⟨a, 1, rfl, ?_, by omega⟩
        simp only [toBinaryTree, inOrder_node]
        rw [List.getElem_append_right (by omega)]
        simp [heq, hl1]
      · have hi2 : i - t₁.size - 1 < t₂.size := by omega
        obtain ⟨x, w, hk, hx, hw⟩ := ih h2 hi2
        refine ⟨x, w + 1, by simp [hk], ?_, by omega⟩
        simp only [toBinaryTree, inOrder_node]
        rw [List.getElem_append_right (by omega)]
        have hpos : i - (inOrder t₁.toBinaryTree).length = (i - t₁.size - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ]
        exact hx
    | node3 sz t₁ a t₂ b t₃ =>
      obtain ⟨h1, h2, h3, hsz, _, _, _, _⟩ := h
      have hl1 := hlen t₁ h1; have hl2 := hlen t₂ h2; have hl3 := hlen t₃ h3
      simp only [size] at hi
      simp only [kth]
      split_ifs with hlt1 heq1 hlt2 heq2
      · obtain ⟨x, w, hk, hx, hw⟩ := ih h1 hlt1
        refine ⟨x, w + 1, by simp [hk], ?_, by omega⟩
        simp only [toBinaryTree, inOrder_node]
        rw [List.getElem_append_left (by omega)]
        exact hx
      · refine ⟨a, 1, rfl, ?_, by omega⟩
        simp only [toBinaryTree, inOrder_node]
        rw [List.getElem_append_right (by omega)]
        simp [heq1, hl1]
      · have hi2 : i - t₁.size - 1 < t₂.size := by omega
        obtain ⟨x, w, hk, hx, hw⟩ := ih h2 hi2
        refine ⟨x, w + 1, by simp [hk], ?_, by omega⟩
        simp only [toBinaryTree, inOrder_node]
        rw [List.getElem_append_right (by omega)]
        have hpos : i - (inOrder t₁.toBinaryTree).length = (i - t₁.size - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]
        exact hx
      · refine ⟨b, 1, rfl, ?_, by omega⟩
        simp only [toBinaryTree, inOrder_node]
        rw [List.getElem_append_right (by omega)]
        have hpos : i - (inOrder t₁.toBinaryTree).length = t₂.size + 1 := by omega
        simp only [hpos, List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega)]
        simp [hl2]
      · have hi3 : i - t₁.size - 1 - t₂.size - 1 < t₃.size := by omega
        obtain ⟨x, w, hk, hx, hw⟩ := ih h3 hi3
        refine ⟨x, w + 1, by simp [hk], ?_, by omega⟩
        simp only [toBinaryTree, inOrder_node]
        rw [List.getElem_append_right (by omega)]
        have hpos : i - (inOrder t₁.toBinaryTree).length = (i - t₁.size - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega)]
        have hpos2 : i - t₁.size - 1 - (inOrder t₂.toBinaryTree).length =
            (i - t₁.size - 1 - t₂.size - 1) + 1 := by omega
        simp only [hpos2, List.getElem_cons_succ]
        exact hx

end Tree23Section

/-! ### Double-ended 2-3 finger trees (`NEFinger`) -/

section FingerCore

variable {α : Type*}

/-- Embed a left digit `[(t₁, k₁), ..., (t_d, k_d)]` around an inner BST `rest`. -/
@[expose] def embedLeft : List (Tree23 α × α) → BinaryTree α → BinaryTree α
  | [], rest => rest
  | (t, k) :: ds, rest => .node k t.toBinaryTree (embedLeft ds rest)

/-- Embed a right digit `[(k₁, s₁), ..., (k_e, s_e)]` (stored outermost-first!) around `rest`. -/
@[expose] def embedRight : List (α × Tree23 α) → BinaryTree α → BinaryTree α
  | [], rest => rest
  | (k, s) :: ds, rest => .node k (embedRight ds rest) s.toBinaryTree

/-- Embed a shallow chain `(h, [(k₁, t₁), ..., (k_m, t_m)])` into a `BinaryTree α`. -/
@[expose] def embedShallow : Tree23 α → List (α × Tree23 α) → BinaryTree α
  | h, [] => h.toBinaryTree
  | h, (k, t) :: rest => .node k h.toBinaryTree (embedShallow t rest)

/-- Sum of sizes of a left digit `List (Tree23 α × α)`. -/
@[expose] def ldigitSize : List (Tree23 α × α) → ℕ
  | [] => 0
  | (t, _) :: ds => t.size + 1 + ldigitSize ds

/-- Sum of sizes of a right digit `List (α × Tree23 α)`. -/
@[expose] def rdigitSize : List (α × Tree23 α) → ℕ
  | [] => 0
  | (_, t) :: ds => t.size + 1 + rdigitSize ds

/-- Sum of sizes of a shallow chain `(h, tail)`. -/
@[expose] def shallowSize (h : Tree23 α) (tail : List (α × Tree23 α)) : ℕ :=
  h.size + rdigitSize tail

/-- Double-ended 2-3 finger search tree with cached total size, redundant digits of length `2..5`
(safe `{3, 4}`, unsafe `{2, 5}`), and direct BST embedding. -/
inductive NEFinger (α : Type*) : Type _
  | shallow (sz : ℕ) (head : Tree23 α) (tail : List (α × Tree23 α)) : NEFinger α
  | deep (sz : ℕ) (left : List (Tree23 α × α)) (mid : NEFinger α)
      (right : List (α × Tree23 α)) : NEFinger α
  deriving DecidableEq, Repr

/-- Cached key count of a finger tree. -/
@[expose] def NEFinger.size : NEFinger α → ℕ
  | .shallow sz _ _ => sz
  | .deep sz _ _ _ => sz

/-- Spine depth of a finger tree (0 for `shallow`, `mid.depth + 1` for `deep`). -/
@[expose] def NEFinger.depth : NEFinger α → ℕ
  | .shallow _ _ _ => 0
  | .deep _ _ mid _ => mid.depth + 1

/-- Potential contribution of a single digit length: 0 for safe `{2, 3, 4}`, 1 for `{1, 5}`. -/
@[expose] def digitPhi (len : ℕ) : ℕ :=
  if len = 2 ∨ len = 3 ∨ len = 4 then 0 else 1

/-- Amortized potential `Φ(f)`: number of unsafe digits (length `1` or `5`) in `f`. -/
@[expose] def NEFinger.phi : NEFinger α → ℕ
  | .shallow _ _ _ => 0
  | .deep _ l mid r => digitPhi l.length + mid.phi + digitPhi r.length

/-- Embed a `NEFinger α` directly into a `BinaryTree α`. -/
@[expose] def NEFinger.toBinaryTree : NEFinger α → BinaryTree α
  | .shallow _ h tail => embedShallow h tail
  | .deep _ l mid r => embedLeft l (embedRight r mid.toBinaryTree)

/-- Empty finger tree at rank 0. -/
@[expose] def NEFinger.empty : NEFinger α :=
  .shallow 0 .leaf []

/-- Singleton finger tree at rank 0 storing key `a`. -/
@[expose] def NEFinger.singleton (a : α) : NEFinger α :=
  .shallow 1 .leaf [(a, .leaf)]

/-- Smart constructor for `NEFinger.shallow`. -/
@[expose] def NEFinger.mkShallow (h : Tree23 α) (tail : List (α × Tree23 α)) : NEFinger α :=
  .shallow (shallowSize h tail) h tail

/-- Smart constructor for `NEFinger.deep`. -/
@[expose] def NEFinger.mkDeep (l : List (Tree23 α × α)) (mid : NEFinger α)
    (r : List (α × Tree23 α)) : NEFinger α :=
  .deep (ldigitSize l + mid.size + rdigitSize r) l mid r

@[simp] theorem embedLeft_nil (rest : BinaryTree α) : embedLeft [] rest = rest := rfl

@[simp] theorem embedLeft_cons (t : Tree23 α) (k : α) (ds : List (Tree23 α × α))
    (rest : BinaryTree α) :
    embedLeft ((t, k) :: ds) rest = .node k t.toBinaryTree (embedLeft ds rest) := rfl

@[simp] theorem embedRight_nil (rest : BinaryTree α) : embedRight [] rest = rest := rfl

@[simp] theorem embedRight_cons (k : α) (s : Tree23 α) (ds : List (α × Tree23 α))
    (rest : BinaryTree α) :
    embedRight ((k, s) :: ds) rest = .node k (embedRight ds rest) s.toBinaryTree := rfl

@[simp] theorem embedShallow_nil (h : Tree23 α) : embedShallow h [] = h.toBinaryTree := rfl

@[simp] theorem embedShallow_cons (h : Tree23 α) (k : α) (t : Tree23 α)
    (rest : List (α × Tree23 α)) :
    embedShallow h ((k, t) :: rest) = .node k h.toBinaryTree (embedShallow t rest) := rfl

@[simp] theorem ldigitSize_nil : ldigitSize ([] : List (Tree23 α × α)) = 0 := rfl

@[simp] theorem ldigitSize_cons (t : Tree23 α) (k : α) (ds : List (Tree23 α × α)) :
    ldigitSize ((t, k) :: ds) = t.size + 1 + ldigitSize ds := rfl

@[simp] theorem NEFinger.size_shallow (sz : ℕ) (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.shallow sz h tail).size = sz := rfl

@[simp] theorem NEFinger.size_deep (sz : ℕ) (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) : (NEFinger.deep sz l mid rgt).size = sz := rfl

@[simp] theorem NEFinger.depth_shallow (sz : ℕ) (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.shallow sz h tail).depth = 0 := rfl

@[simp] theorem NEFinger.depth_deep (sz : ℕ) (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) : (NEFinger.deep sz l mid rgt).depth = mid.depth + 1 := rfl

@[simp] theorem digitPhi_zero : digitPhi 0 = 1 := rfl
@[simp] theorem digitPhi_one : digitPhi 1 = 1 := rfl
@[simp] theorem digitPhi_two : digitPhi 2 = 0 := rfl
@[simp] theorem digitPhi_three : digitPhi 3 = 0 := rfl
@[simp] theorem digitPhi_four : digitPhi 4 = 0 := rfl
@[simp] theorem digitPhi_five : digitPhi 5 = 1 := rfl

theorem digitPhi_le_one (n : ℕ) : digitPhi n ≤ 1 := by
  unfold digitPhi; split_ifs <;> omega

theorem digitPhi_eq_zero_of_mem {n : ℕ} (h : n = 2 ∨ n = 3 ∨ n = 4) : digitPhi n = 0 := by
  unfold digitPhi; simp [h]

theorem digitPhi_eq_one_of_not_mem {n : ℕ} (h : ¬(n = 2 ∨ n = 3 ∨ n = 4)) : digitPhi n = 1 := by
  unfold digitPhi; simp [h]

@[simp] theorem NEFinger.phi_shallow (sz : ℕ) (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.shallow sz h tail).phi = 0 := rfl

@[simp] theorem NEFinger.phi_deep (sz : ℕ) (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) :
    (NEFinger.deep sz l mid rgt).phi = digitPhi l.length + mid.phi + digitPhi rgt.length := rfl

@[simp] theorem NEFinger.toBinaryTree_shallow (sz : ℕ) (h : Tree23 α)
    (tail : List (α × Tree23 α)) :
    (NEFinger.shallow sz h tail).toBinaryTree = embedShallow h tail := rfl

@[simp] theorem NEFinger.toBinaryTree_deep (sz : ℕ) (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) :
    (NEFinger.deep sz l mid rgt).toBinaryTree = embedLeft l (embedRight rgt mid.toBinaryTree) := rfl

@[simp] theorem NEFinger.empty_size : (NEFinger.empty : NEFinger α).size = 0 := rfl
@[simp] theorem NEFinger.empty_depth : (NEFinger.empty : NEFinger α).depth = 0 := rfl
@[simp] theorem NEFinger.empty_phi : (NEFinger.empty : NEFinger α).phi = 0 := rfl
@[simp] theorem NEFinger.empty_toBinaryTree :
    (NEFinger.empty : NEFinger α).toBinaryTree = .nil := rfl

@[simp] theorem NEFinger.singleton_size (a : α) : (NEFinger.singleton a).size = 1 := rfl
@[simp] theorem NEFinger.singleton_depth (a : α) : (NEFinger.singleton a).depth = 0 := rfl
@[simp] theorem NEFinger.singleton_phi (a : α) : (NEFinger.singleton a).phi = 0 := rfl
@[simp] theorem NEFinger.singleton_toBinaryTree (a : α) :
    (NEFinger.singleton a).toBinaryTree = .node a .nil .nil := rfl

@[simp] theorem NEFinger.mkShallow_size (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.mkShallow h tail).size = shallowSize h tail := rfl

@[simp] theorem NEFinger.mkShallow_depth (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.mkShallow h tail).depth = 0 := rfl

@[simp] theorem NEFinger.mkShallow_phi (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.mkShallow h tail).phi = 0 := rfl

@[simp] theorem NEFinger.mkShallow_toBinaryTree (h : Tree23 α) (tail : List (α × Tree23 α)) :
    (NEFinger.mkShallow h tail).toBinaryTree = embedShallow h tail := rfl

@[simp] theorem NEFinger.mkDeep_size (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) :
    (NEFinger.mkDeep l mid rgt).size = ldigitSize l + mid.size + rdigitSize rgt := rfl

@[simp] theorem NEFinger.mkDeep_depth (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) : (NEFinger.mkDeep l mid rgt).depth = mid.depth + 1 := rfl

@[simp] theorem NEFinger.mkDeep_phi (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) :
    (NEFinger.mkDeep l mid rgt).phi = digitPhi l.length + mid.phi + digitPhi rgt.length := rfl

@[simp] theorem NEFinger.mkDeep_toBinaryTree (l : List (Tree23 α × α)) (mid : NEFinger α)
    (rgt : List (α × Tree23 α)) :
    (NEFinger.mkDeep l mid rgt).toBinaryTree = embedLeft l (embedRight rgt mid.toBinaryTree) := rfl

/-- Rank-`r` validity for `NEFinger`: uniform 2-3 tree ranks at every level, digit lengths in
`[1, 5]`, `shallow` tail length `≤ 10`, exact cached sizes, and strict BST ordering of
`toBinaryTree`. -/
@[expose] def NEFinger.ValidAt [LinearOrder α] : ℕ → NEFinger α → Prop
  | r, .shallow sz h tail =>
      h.ValidAt r ∧ (∀ p ∈ tail, p.2.ValidAt r) ∧ tail.length ≤ 10 ∧
      sz = shallowSize h tail ∧ Ordered (embedShallow h tail)
  | r, .deep sz l mid rgt =>
      (∀ p ∈ l, p.1.ValidAt r) ∧ (∀ p ∈ rgt, p.2.ValidAt r) ∧
      1 ≤ l.length ∧ l.length ≤ 5 ∧ 1 ≤ rgt.length ∧ rgt.length ≤ 5 ∧
      mid.ValidAt (r + 1) ∧ sz = ldigitSize l + mid.size + rdigitSize rgt ∧
      Ordered (embedLeft l (embedRight rgt mid.toBinaryTree))

theorem NEFinger.ValidAt.ordered [LinearOrder α] {r : ℕ} {f : NEFinger α} (h : f.ValidAt r) :
    Ordered f.toBinaryTree := by
  cases f with
  | shallow _ _ _ => exact h.2.2.2.2
  | deep _ _ _ _ => exact h.2.2.2.2.2.2.2.2

theorem elements_embedLeft [LinearOrder α] (l : List (Tree23 α × α)) (rest : BinaryTree α) :
    elements (embedLeft l rest) =
      (l.foldr (fun p acc => insert p.2 (elements p.1.toBinaryTree ∪ acc)) ∅) ∪ elements rest := by
  induction l with
  | nil => simp [embedLeft]
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    simp only [embedLeft, elements, List.foldr_cons, ih, Finset.insert_union, Finset.union_assoc]

theorem elements_embedRight [LinearOrder α] (rgt : List (α × Tree23 α)) (rest : BinaryTree α) :
    elements (embedRight rgt rest) =
      (rgt.foldr (fun p acc => insert p.1 (elements p.2.toBinaryTree ∪ acc)) ∅) ∪
        elements rest := by
  induction rgt with
  | nil => simp [embedRight]
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp only [embedRight, elements, List.foldr_cons, ih]
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto

theorem numNodes_embedLeft (l : List (Tree23 α × α)) (rest : BinaryTree α)
    (hl : ∀ p ∈ l, p.1.toBinaryTree.numNodes = p.1.size) :
    (embedLeft l rest).numNodes = ldigitSize l + rest.numNodes := by
  induction l with
  | nil => simp [embedLeft, ldigitSize]
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    have ht := hl (t, k) List.mem_cons_self
    have hds := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [embedLeft, BinaryTree.numNodes, ldigitSize, ht, hds]
    omega

theorem numNodes_embedRight (rgt : List (α × Tree23 α)) (rest : BinaryTree α)
    (hr : ∀ p ∈ rgt, p.2.toBinaryTree.numNodes = p.2.size) :
    (embedRight rgt rest).numNodes = rdigitSize rgt + rest.numNodes := by
  induction rgt with
  | nil => simp [embedRight, rdigitSize]
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    have hs := hr (k, s) List.mem_cons_self
    have hds := ih fun q hq => hr q (List.mem_cons_of_mem _ hq)
    simp only [embedRight, BinaryTree.numNodes, rdigitSize, hs, hds]
    omega

theorem numNodes_embedShallow (h : Tree23 α) (tail : List (α × Tree23 α))
    (hh : h.toBinaryTree.numNodes = h.size)
    (ht : ∀ p ∈ tail, p.2.toBinaryTree.numNodes = p.2.size) :
    (embedShallow h tail).numNodes = shallowSize h tail := by
  induction tail generalizing h with
  | nil => simp [embedShallow, shallowSize, rdigitSize, hh]
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    have ht1 := ht (k, t) List.mem_cons_self
    have hrest := ih t ht1 fun q hq => ht q (List.mem_cons_of_mem _ hq)
    simp only [embedShallow, BinaryTree.numNodes, shallowSize, rdigitSize] at hrest ⊢
    omega

theorem Tree23.ValidAt.numNodes_eq [LinearOrder α] {r : ℕ} {t : Tree23 α} (h : t.ValidAt r) :
    t.toBinaryTree.numNodes = t.size := by
  rw [← Cslib.DataStructure.SearchTree.card_elements h.ordered, h.card_elements]

theorem NEFinger.ValidAt.card_elements [LinearOrder α] {r : ℕ} {f : NEFinger α} (h : f.ValidAt r) :
    (elements f.toBinaryTree).card = f.size := by
  rw [Cslib.DataStructure.SearchTree.card_elements h.ordered]
  induction f generalizing r with
  | shallow sz hd tail =>
    obtain ⟨hh, htl, _, hsz, _⟩ := h
    rw [hsz]
    exact numNodes_embedShallow hd tail hh.numNodes_eq fun p hp => (htl p hp).numNodes_eq
  | deep sz l mid rgt ih =>
    obtain ⟨hl, hr, _, _, _, _, hmid, hsz, _⟩ := h
    rw [hsz, toBinaryTree, numNodes_embedLeft l _ (fun p hp => (hl p hp).numNodes_eq),
      numNodes_embedRight rgt _ (fun p hp => (hr p hp).numNodes_eq), ih hmid, NEFinger.size]
    omega

/-- Every valid `NEFinger` at rank `r` has size at least `2 ^ (r + f.depth) - 1`, and for
`deep` (depth ≥ 1) has `2 ^ (r + f.depth) ≤ f.size`. -/
theorem NEFinger.ValidAt.size_lower_bound [LinearOrder α] {r : ℕ} {f : NEFinger α}
    (h : f.ValidAt r) :
    2 ^ (r + f.depth) ≤ f.size + 1 := by
  induction f generalizing r with
  | shallow sz hd tail =>
    obtain ⟨hh, _, _, hsz, _⟩ := h
    have := hh.size_lower_bound
    change 2 ^ (r + 0) ≤ sz + 1
    rw [add_zero, hsz, shallowSize]
    omega
  | deep sz l mid rgt ih =>
    obtain ⟨_, _, _, _, _, _, hmid, hsz, _⟩ := h
    have hm := ih hmid
    change 2 ^ (r + (mid.depth + 1)) ≤ sz + 1
    rw [hsz, show r + (mid.depth + 1) = (r + 1) + mid.depth by omega]
    omega

/-- Stronger lower bound: for `r = 0` and any valid `NEFinger` with `size ≥ 1`,
`2 ^ f.depth ≤ f.size`. -/
theorem NEFinger.ValidAt.pow_depth_le_size [LinearOrder α] {f : NEFinger α} (h : f.ValidAt 0)
    (hpos : 1 ≤ f.size) : 2 ^ f.depth ≤ f.size := by
  cases f with
  | shallow _ _ _ => simp only [depth, pow_zero]; exact hpos
  | deep sz l mid rgt =>
    obtain ⟨hl, hr, hl1, _, hr1, _, hmid, hsz, _⟩ := h
    have hm := hmid.size_lower_bound
    have hld : 1 ≤ ldigitSize l := by
      cases l with
      | nil => simp at hl1
      | cons _ _ => simp [ldigitSize]; omega
    have hrd : 1 ≤ rdigitSize rgt := by
      cases rgt with
      | nil => simp at hr1
      | cons _ _ => simp [rdigitSize]; omega
    change 2 ^ (mid.depth + 1) ≤ sz
    rw [hsz]
    rw [show 1 + mid.depth = mid.depth + 1 by omega] at hm
    omega

/-- Depth of any valid rank-0 finger tree is at most `Nat.log 2 f.size`. -/
theorem NEFinger.ValidAt.depth_le_log [LinearOrder α] {f : NEFinger α} (h : f.ValidAt 0)
    (hpos : 1 ≤ f.size) : f.depth ≤ Nat.log 2 f.size :=
  (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (h.pow_depth_le_size hpos)

/-- Left digit key set for top-tree tracking. -/
@[expose] def ldigitKeys [DecidableEq α] : List (Tree23 α × α) → Finset α
  | [] => ∅
  | (_, k) :: ds => insert k (ldigitKeys ds)

/-- Right digit key set for top-tree tracking. -/
@[expose] def rdigitKeys [DecidableEq α] : List (α × Tree23 α) → Finset α
  | [] => ∅
  | (k, _) :: ds => insert k (rdigitKeys ds)

@[simp] theorem ldigitKeys_nil [DecidableEq α] :
    ldigitKeys ([] : List (Tree23 α × α)) = ∅ := rfl

@[simp] theorem ldigitKeys_cons [DecidableEq α] (t : Tree23 α) (k : α)
    (ds : List (Tree23 α × α)) : ldigitKeys ((t, k) :: ds) = insert k (ldigitKeys ds) := rfl

@[simp] theorem rdigitKeys_nil [DecidableEq α] :
    rdigitKeys ([] : List (α × Tree23 α)) = ∅ := rfl

@[simp] theorem rdigitKeys_cons [DecidableEq α] (k : α) (s : Tree23 α)
    (ds : List (α × Tree23 α)) : rdigitKeys ((k, s) :: ds) = insert k (rdigitKeys ds) := rfl

theorem card_ldigitKeys_le [DecidableEq α] (l : List (Tree23 α × α)) :
    (ldigitKeys l).card ≤ l.length := by
  induction l with
  | nil => simp [ldigitKeys]
  | cons p ds ih =>
    simp only [ldigitKeys, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

theorem card_rdigitKeys_le [DecidableEq α] (rgt : List (α × Tree23 α)) :
    (rdigitKeys rgt).card ≤ rgt.length := by
  induction rgt with
  | nil => simp [rdigitKeys]
  | cons p ds ih =>
    simp only [rdigitKeys, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

/-! ### `inOrder` characterization of `Ordered` and `TopTreeTransform` combinators -/

/-- A binary tree is an ordered BST iff its in-order traversal is strictly increasing. -/
theorem ordered_iff_inOrder_pairwise [LinearOrder α] {t : BinaryTree α} :
    Ordered t ↔ (inOrder t).Pairwise (· < ·) := by
  refine ⟨pairwise_lt_inOrder, fun h => ?_⟩
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    simp only [inOrder_node, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h
    exact ⟨ihl h.1, ihr h.2.1.2,
      fun x hx => h.2.2 x (mem_inOrder.mpr hx) a (Or.inl rfl),
      fun x hx => h.2.1.1 x (mem_inOrder.mpr hx)⟩

theorem Tree23.validAt_mkNode2_of_ordered [LinearOrder α] {r : ℕ} {t₁ t₂ : Tree23 α} {a : α}
    (h1 : t₁.ValidAt r) (h2 : t₂.ValidAt r)
    (hord : Ordered (Tree23.mkNode2 t₁ a t₂).toBinaryTree) :
    (Tree23.mkNode2 t₁ a t₂).ValidAt (r + 1) :=
  ⟨h1, h2, rfl, hord.2.2.1, hord.2.2.2⟩

theorem Tree23.validAt_mkNode3_of_ordered [LinearOrder α] {r : ℕ} {t₁ t₂ t₃ : Tree23 α} {a b : α}
    (h1 : t₁.ValidAt r) (h2 : t₂.ValidAt r) (h3 : t₃.ValidAt r)
    (hord : Ordered (Tree23.mkNode3 t₁ a t₂ b t₃).toBinaryTree) :
    (Tree23.mkNode3 t₁ a t₂ b t₃).ValidAt (r + 1) :=
  ⟨h1, h2, h3, rfl, hord.2.2.2 b (by simp), hord.2.2.1,
    fun x hx => ⟨hord.2.2.2 x (mem_elements_node.mpr (Or.inr (Or.inl hx))), hord.2.1.2.2.1 x hx⟩,
    hord.2.1.2.2.2⟩

/-- In-order sequence of a left digit `List (Tree23 α × α)`. -/
@[expose] def ldigitInOrder : List (Tree23 α × α) → List α
  | [] => []
  | (t, k) :: ds => inOrder t.toBinaryTree ++ k :: ldigitInOrder ds

/-- In-order sequence of a right digit `List (α × Tree23 α)` (stored outermost-first). -/
@[expose] def rdigitInOrder : List (α × Tree23 α) → List α
  | [] => []
  | (k, s) :: ds => rdigitInOrder ds ++ k :: inOrder s.toBinaryTree

/-- In-order sequence of a shallow tail `List (α × Tree23 α)` (stored leftmost-first). -/
@[expose] def shallowTailInOrder : List (α × Tree23 α) → List α
  | [] => []
  | (k, t) :: rest => k :: (inOrder t.toBinaryTree ++ shallowTailInOrder rest)

@[simp] theorem ldigitInOrder_nil : ldigitInOrder ([] : List (Tree23 α × α)) = [] := rfl

@[simp] theorem ldigitInOrder_cons (t : Tree23 α) (k : α) (ds : List (Tree23 α × α)) :
    ldigitInOrder ((t, k) :: ds) = inOrder t.toBinaryTree ++ k :: ldigitInOrder ds := rfl

@[simp] theorem rdigitInOrder_nil : rdigitInOrder ([] : List (α × Tree23 α)) = [] := rfl

@[simp] theorem rdigitInOrder_cons (k : α) (s : Tree23 α) (ds : List (α × Tree23 α)) :
    rdigitInOrder ((k, s) :: ds) = rdigitInOrder ds ++ k :: inOrder s.toBinaryTree := rfl

@[simp] theorem shallowTailInOrder_nil : shallowTailInOrder ([] : List (α × Tree23 α)) = [] := rfl

@[simp] theorem shallowTailInOrder_cons (k : α) (t : Tree23 α) (rest : List (α × Tree23 α)) :
    shallowTailInOrder ((k, t) :: rest) =
      k :: (inOrder t.toBinaryTree ++ shallowTailInOrder rest) := rfl

theorem shallowTailInOrder_append (xs ys : List (α × Tree23 α)) :
    shallowTailInOrder (xs ++ ys) = shallowTailInOrder xs ++ shallowTailInOrder ys := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, t⟩
    simp [shallowTailInOrder, ih, List.append_assoc]

theorem rdigitInOrder_eq_shallowTailInOrder_reverse (rgt : List (α × Tree23 α)) :
    rdigitInOrder rgt = shallowTailInOrder rgt.reverse := by
  induction rgt with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp [rdigitInOrder, ih, List.reverse_cons, shallowTailInOrder_append, shallowTailInOrder]

theorem inOrder_embedLeft (l : List (Tree23 α × α)) (rest : BinaryTree α) :
    inOrder (embedLeft l rest) = ldigitInOrder l ++ inOrder rest := by
  induction l with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    simp [embedLeft, ldigitInOrder, ih, List.append_assoc]

theorem inOrder_embedRight (rgt : List (α × Tree23 α)) (rest : BinaryTree α) :
    inOrder (embedRight rgt rest) = inOrder rest ++ rdigitInOrder rgt := by
  induction rgt with
  | nil => simp [embedRight, rdigitInOrder]
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp [embedRight, rdigitInOrder, ih, List.append_assoc]

theorem inOrder_embedShallow (h : Tree23 α) (tail : List (α × Tree23 α)) :
    inOrder (embedShallow h tail) = inOrder h.toBinaryTree ++ shallowTailInOrder tail := by
  induction tail generalizing h with
  | nil => simp [embedShallow, shallowTailInOrder]
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp [embedShallow, shallowTailInOrder, ih]

theorem length_ldigitInOrder [LinearOrder α] {r : ℕ} {l : List (Tree23 α × α)}
    (hl : ∀ p ∈ l, p.1.ValidAt r) :
    (ldigitInOrder l).length = ldigitSize l := by
  induction l with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    have ht := (hl (t, k) List.mem_cons_self).numNodes_eq
    have hds := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [ldigitInOrder, List.length_append, List.length_cons, length_inOrder, ht, hds,
      ldigitSize]
    omega

theorem length_rdigitInOrder [LinearOrder α] {r : ℕ} {rgt : List (α × Tree23 α)}
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) :
    (rdigitInOrder rgt).length = rdigitSize rgt := by
  induction rgt with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    have hs := (hr (k, s) List.mem_cons_self).numNodes_eq
    have hds := ih fun q hq => hr q (List.mem_cons_of_mem _ hq)
    simp only [rdigitInOrder, List.length_append, List.length_cons, length_inOrder, hs, hds,
      rdigitSize]
    omega

theorem length_shallowTailInOrder [LinearOrder α] {r : ℕ} {tail : List (α × Tree23 α)}
    (ht : ∀ p ∈ tail, p.2.ValidAt r) :
    (shallowTailInOrder tail).length = rdigitSize tail := by
  induction tail with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    have ht1 := (ht (k, t) List.mem_cons_self).numNodes_eq
    have hrest := ih fun q hq => ht q (List.mem_cons_of_mem _ hq)
    simp only [shallowTailInOrder, List.length_cons, List.length_append, length_inOrder, ht1,
      hrest, rdigitSize]
    omega

/-- Any two ordered forests with the same set of non-nil trees are zero-cost `TopTreeTransform`
equivalent (`K = ∅`). -/
theorem topTreeTransform_of_nonNil_eq [LinearOrder α] {F₀ F₁ : List (BinaryTree α)}
    (ho0 : ∀ t ∈ F₀, Ordered t) (ho1 : ∀ u ∈ F₁, Ordered u)
    (heq : (F₀.filter (· ≠ .nil)).toFinset = (F₁.filter (· ≠ .nil)).toFinset) :
    TopTreeTransform F₀ F₁ ∅ := by
  have hhang_empty : ∀ (F : List (BinaryTree α)),
      (F.flatMap fun t => hangingSubtrees t ∅).toFinset = (F.filter (· ≠ .nil)).toFinset := by
    intro F
    ext s
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, hs⟩
      cases t with
      | nil => simp [hangingSubtrees_nil] at hs
      | node a l r =>
        simp only [hangingSubtrees_node, Finset.notMem_empty, ↓reduceIte, List.mem_singleton] at hs
        subst hs
        exact ⟨ht, by simp⟩
    · rintro ⟨hs, hne⟩
      refine ⟨s, hs, ?_⟩
      cases s with
      | nil => exact (hne rfl).elim
      | node a l r => simp [hangingSubtrees_node]
  have hel : forestElements F₀ = forestElements F₁ := by
    ext x
    simp only [mem_forestElements]
    constructor <;> rintro ⟨t, ht, hxt⟩
    · have hne : t ≠ .nil := by rintro rfl; simp [elements] at hxt
      have ht' : t ∈ (F₁.filter (· ≠ .nil)).toFinset := by
        rw [← heq, List.mem_toFinset, List.mem_filter]; exact ⟨ht, decide_eq_true hne⟩
      exact ⟨t, (List.mem_filter.mp (List.mem_toFinset.mp ht')).1, hxt⟩
    · have hne : t ≠ .nil := by rintro rfl; simp [elements] at hxt
      have ht' : t ∈ (F₀.filter (· ≠ .nil)).toFinset := by
        rw [heq, List.mem_toFinset, List.mem_filter]; exact ⟨ht, decide_eq_true hne⟩
      exact ⟨t, (List.mem_filter.mp (List.mem_toFinset.mp ht')).1, hxt⟩
  exact ⟨ho0, ho1, fun t _ => by simpa using isTopTree_empty t,
    fun u _ => by simpa using isTopTree_empty u, hel, by rw [hhang_empty, hhang_empty, heq]⟩

/-- Framing a `TopTreeTransform` on the left of a disjoint ordered forest `G`. -/
theorem topTreeTransform_frame_left [LinearOrder α] {F₀ F₁ G : List (BinaryTree α)}
    {K : Finset α} (hF : TopTreeTransform F₀ F₁ K) (hK : K ⊆ forestElements F₀)
    (hG : ∀ g ∈ G, Ordered g) (hdisj : Disjoint (forestElements F₀) (forestElements G)) :
    TopTreeTransform (F₀ ++ G) (F₁ ++ G) K := by
  simpa using topTreeTransform_append hF (topTreeTransform_refl hG) hK (Finset.empty_subset _) hdisj

/-- Framing a `TopTreeTransform` on the right of a disjoint ordered forest `G`. -/
theorem topTreeTransform_frame_right [LinearOrder α] {G F₀ F₁ : List (BinaryTree α)}
    {K : Finset α} (hG : ∀ g ∈ G, Ordered g) (hF : TopTreeTransform F₀ F₁ K)
    (hK : K ⊆ forestElements F₀) (hdisj : Disjoint (forestElements G) (forestElements F₀)) :
    TopTreeTransform (G ++ F₀) (G ++ F₁) K := by
  simpa using topTreeTransform_append (topTreeTransform_refl hG) hF (Finset.empty_subset _) hK hdisj

/-- Atomic root-unwrapping `TopTreeTransform`: `.node a l r` decomposes into `[l, single a, r]`
touching only `{a}`. -/
theorem topTreeTransform_unwrap_node [LinearOrder α] (a : α) (l r : BinaryTree α)
    (ho : Ordered (.node a l r)) :
    TopTreeTransform [.node a l r] [l, .node a .nil .nil, r] {a} := by
  have ha_l : a ∉ elements l := fun h => lt_irrefl a (ho.2.2.1 a h)
  have ha_r : a ∉ elements r := fun h => lt_irrefl a (ho.2.2.2 a h)
  have hinter_l : ({a} : Finset α) ∩ elements l = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]; rintro rfl; exact ha_l
  have hinter_r : ({a} : Finset α) ∩ elements r = ∅ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]; rintro rfl; exact ha_r
  have hsingle : Ordered (.node a .nil .nil) :=
    ⟨trivial, trivial, fun _ h => by simp [elements] at h, fun _ h => by simp [elements] at h⟩
  have htop_root : IsTopTree (.node a l r) ({a} ∩ elements (.node a l r)) := by
    refine ⟨Finset.inter_subset_right, fun x y hxy hy => ?_⟩
    have hya : y = a := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
    subst hya
    rw [isAncestor_node] at hxy
    rcases hxy with ⟨rfl, _⟩ | hxy | hxy
    · exact Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, by simp⟩
    · exact (ha_l hxy.mem_right).elim
    · exact (ha_r hxy.mem_right).elim
  have htop_single : IsTopTree (.node a .nil .nil) ({a} ∩ elements (.node a .nil .nil)) := by
    refine ⟨Finset.inter_subset_right, fun x y hxy _ => ?_⟩
    rw [isAncestor_node] at hxy
    rcases hxy with ⟨rfl, _⟩ | hxy | hxy
    · exact Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, by simp⟩
    · exact ((isAncestor_nil _ _).mp hxy).elim
    · exact ((isAncestor_nil _ _).mp hxy).elim
  refine ⟨by simp [ho], by simp [ho.1, hsingle, ho.2.1],
    fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact htop_root, ?_, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · rw [hinter_l]; exact isTopTree_empty _
    · exact htop_single
    · rw [hinter_r]; exact isTopTree_empty _
  · simp only [forestElements_cons, forestElements_nil, elements, Finset.union_empty]
    ext x; simp
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      hangingSubtrees_node, Finset.mem_singleton_self, ↓reduceIte, hangingSubtrees_nil]

/-- Unwrapped forest pieces of a left digit. -/
@[expose] def unwrapLeft : List (Tree23 α × α) → List (BinaryTree α)
  | [] => []
  | (t, k) :: ds => t.toBinaryTree :: .node k .nil .nil :: unwrapLeft ds

/-- Unwrapped forest pieces of a right digit. -/
@[expose] def unwrapRight : List (α × Tree23 α) → List (BinaryTree α)
  | [] => []
  | (k, s) :: ds => .node k .nil .nil :: s.toBinaryTree :: unwrapRight ds

@[simp] theorem unwrapLeft_nil : unwrapLeft ([] : List (Tree23 α × α)) = [] := rfl

@[simp] theorem unwrapLeft_cons (t : Tree23 α) (k : α) (ds : List (Tree23 α × α)) :
    unwrapLeft ((t, k) :: ds) = t.toBinaryTree :: .node k .nil .nil :: unwrapLeft ds := rfl

@[simp] theorem unwrapRight_nil : unwrapRight ([] : List (α × Tree23 α)) = [] := rfl

@[simp] theorem unwrapRight_cons (k : α) (s : Tree23 α) (ds : List (α × Tree23 α)) :
    unwrapRight ((k, s) :: ds) = .node k .nil .nil :: s.toBinaryTree :: unwrapRight ds := rfl

theorem elements_unwrapLeft [LinearOrder α] (l : List (Tree23 α × α)) :
    forestElements (unwrapLeft l) =
      l.foldr (fun p acc => insert p.2 (elements p.1.toBinaryTree ∪ acc)) ∅ := by
  induction l with
  | nil => simp [unwrapLeft]
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    simp only [unwrapLeft, forestElements_cons, ih, List.foldr_cons, elements, Finset.union_empty,
      Finset.insert_union, Finset.union_insert]
    ext x; simp [Finset.mem_insert, Finset.mem_union]

theorem elements_unwrapRight [LinearOrder α] (rgt : List (α × Tree23 α)) :
    forestElements (unwrapRight rgt) =
      rgt.foldr (fun p acc => insert p.1 (elements p.2.toBinaryTree ∪ acc)) ∅ := by
  induction rgt with
  | nil => simp [unwrapRight]
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp only [unwrapRight, forestElements_cons, ih, List.foldr_cons, elements, Finset.union_empty,
      Finset.insert_union, Finset.empty_union]

theorem topTreeTransform_unwrap_embedLeft [LinearOrder α] (l : List (Tree23 α × α))
    (rest : BinaryTree α) (ho : Ordered (embedLeft l rest)) :
    TopTreeTransform [embedLeft l rest] (unwrapLeft l ++ [rest]) (ldigitKeys l) ∧
      ldigitKeys l ⊆ elements (embedLeft l rest) := by
  induction l with
  | nil =>
    exact ⟨by simpa [embedLeft, unwrapLeft, ldigitKeys] using
        topTreeTransform_refl (by simpa [embedLeft] using ho),
      Finset.empty_subset _⟩
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    simp only [embedLeft, unwrapLeft, ldigitKeys] at ho ⊢
    obtain ⟨ihT, ihSub⟩ := ih ho.2.1
    have h1 := topTreeTransform_unwrap_node k t.toBinaryTree (embedLeft ds rest) ho
    have hsingle : Ordered (.node k .nil .nil) :=
      ⟨trivial, trivial, fun _ h => by simp [elements] at h, fun _ h => by simp [elements] at h⟩
    have hdisj : Disjoint (forestElements [t.toBinaryTree, .node k .nil .nil])
        (forestElements [embedLeft ds rest]) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
        elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
      rcases hx1 with hxt | rfl
      · exact lt_asymm (ho.2.2.1 x hxt) (ho.2.2.2 x hx2)
      · exact lt_irrefl x (ho.2.2.2 x hx2)
    have h2 : TopTreeTransform ([t.toBinaryTree, .node k .nil .nil] ++ [embedLeft ds rest])
        ([t.toBinaryTree, .node k .nil .nil] ++ (unwrapLeft ds ++ [rest])) (ldigitKeys ds) :=
      topTreeTransform_frame_right (by simp [ho.1, hsingle]) ihT
        (by simpa [forestElements_cons, forestElements_nil] using ihSub) hdisj
    have htr := topTreeTransform_trans h1 h2
    have hK : ({k} : Finset α) ∪ ldigitKeys ds = insert k (ldigitKeys ds) := by
      ext x; simp
    rw [hK] at htr
    refine ⟨htr, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hds
    · simp
    · exact mem_elements_node.mpr (Or.inr (Or.inr (ihSub hds)))

theorem topTreeTransform_unwrap_embedRight [LinearOrder α] (rgt : List (α × Tree23 α))
    (rest : BinaryTree α) (ho : Ordered (embedRight rgt rest)) :
    TopTreeTransform [embedRight rgt rest] (rest :: unwrapRight rgt) (rdigitKeys rgt) ∧
      rdigitKeys rgt ⊆ elements (embedRight rgt rest) := by
  induction rgt with
  | nil =>
    exact ⟨by simpa [embedRight, unwrapRight, rdigitKeys] using
        topTreeTransform_refl (by simpa [embedRight] using ho),
      Finset.empty_subset _⟩
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    simp only [embedRight, unwrapRight, rdigitKeys] at ho ⊢
    obtain ⟨ihT, ihSub⟩ := ih ho.1
    have h1 := topTreeTransform_unwrap_node k (embedRight ds rest) s.toBinaryTree ho
    have hsingle : Ordered (.node k .nil .nil) :=
      ⟨trivial, trivial, fun _ h => by simp [elements] at h, fun _ h => by simp [elements] at h⟩
    have hdisj : Disjoint (forestElements [embedRight ds rest])
        (forestElements [.node k .nil .nil, s.toBinaryTree]) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
        elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
      rcases hx2 with rfl | hxs
      · exact lt_irrefl x (ho.2.2.1 x hx1)
      · exact lt_asymm (ho.2.2.1 x hx1) (ho.2.2.2 x hxs)
    have h2 : TopTreeTransform ([embedRight ds rest] ++ [.node k .nil .nil, s.toBinaryTree])
        ((rest :: unwrapRight ds) ++ [.node k .nil .nil, s.toBinaryTree]) (rdigitKeys ds) :=
      topTreeTransform_frame_left ihT
        (by simpa [forestElements_cons, forestElements_nil] using ihSub)
        (by simp [hsingle, ho.2.1]) hdisj
    have h3 : TopTreeTransform ((rest :: unwrapRight ds) ++ [.node k .nil .nil, s.toBinaryTree])
        (rest :: .node k .nil .nil :: s.toBinaryTree :: unwrapRight ds) ∅ := by
      refine topTreeTransform_of_nonNil_eq h2.2.1 ?_ ?_
      · intro u hu
        have : u ∈ (rest :: unwrapRight ds) ++ [.node k .nil .nil, s.toBinaryTree] := by
          simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto
        exact h2.2.1 u this
      · ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false]; tauto
    have htr := topTreeTransform_trans (topTreeTransform_trans h1 h2) h3
    have hK : (({k} : Finset α) ∪ rdigitKeys ds) ∪ ∅ = insert k (rdigitKeys ds) := by
      ext x; simp
    rw [hK] at htr
    refine ⟨htr, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hds
    · simp
    · exact mem_elements_node.mpr (Or.inr (Or.inl (ihSub hds)))

theorem topTreeTransform_unwrap_embedShallow [LinearOrder α] (h : Tree23 α)
    (tail : List (α × Tree23 α)) (ho : Ordered (embedShallow h tail)) :
    TopTreeTransform [embedShallow h tail] (h.toBinaryTree :: unwrapRight tail) (rdigitKeys tail) ∧
      rdigitKeys tail ⊆ elements (embedShallow h tail) := by
  induction tail generalizing h with
  | nil =>
    exact ⟨by simpa [embedShallow, unwrapRight, rdigitKeys] using
        topTreeTransform_refl (by simpa [embedShallow] using ho),
      Finset.empty_subset _⟩
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp only [embedShallow, unwrapRight, rdigitKeys] at ho ⊢
    obtain ⟨ihT, ihSub⟩ := ih t ho.2.1
    have h1 := topTreeTransform_unwrap_node k h.toBinaryTree (embedShallow t rest) ho
    have hsingle : Ordered (.node k .nil .nil) :=
      ⟨trivial, trivial, fun _ h => by simp [elements] at h, fun _ h => by simp [elements] at h⟩
    have hdisj : Disjoint (forestElements [h.toBinaryTree, .node k .nil .nil])
        (forestElements [embedShallow t rest]) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
        elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
      rcases hx1 with hxh | rfl
      · exact lt_asymm (ho.2.2.1 x hxh) (ho.2.2.2 x hx2)
      · exact lt_irrefl x (ho.2.2.2 x hx2)
    have h2 := topTreeTransform_frame_right (by simp [ho.1, hsingle]) ihT
      (by simpa [forestElements_cons, forestElements_nil] using ihSub) hdisj
    have htr := topTreeTransform_trans h1 h2
    have hK : ({k} : Finset α) ∪ rdigitKeys rest = insert k (rdigitKeys rest) := by
      ext x; simp
    rw [hK] at htr
    refine ⟨htr, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hrest
    · simp
    · exact mem_elements_node.mpr (Or.inr (Or.inr (ihSub hrest)))

theorem topTreeTransform_unwrap_deep [LinearOrder α] (l : List (Tree23 α × α))
    (rgt : List (α × Tree23 α)) (mid : BinaryTree α)
    (ho : Ordered (embedLeft l (embedRight rgt mid))) :
    TopTreeTransform [embedLeft l (embedRight rgt mid)]
      (unwrapLeft l ++ [mid] ++ unwrapRight rgt) (ldigitKeys l ∪ rdigitKeys rgt) ∧
      ldigitKeys l ∪ rdigitKeys rgt ⊆ elements (embedLeft l (embedRight rgt mid)) := by
  obtain ⟨hL, hLsub⟩ := topTreeTransform_unwrap_embedLeft l (embedRight rgt mid) ho
  have hoR : Ordered (embedRight rgt mid) := hL.2.1 _ (by simp)
  obtain ⟨hR, hRsub⟩ := topTreeTransform_unwrap_embedRight rgt mid hoR
  have hdisj : Disjoint (forestElements (unwrapLeft l)) (forestElements [embedRight rgt mid]) := by
    have hel : forestElements [embedLeft l (embedRight rgt mid)] =
        forestElements (unwrapLeft l ++ [embedRight rgt mid]) := hL.2.2.2.2.1
    -- By `Ordered (embedLeft l (embedRight rgt mid))`, every key in `unwrapLeft l` is strictly `<`
    -- every key in `embedRight rgt mid`!
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx2' : x ∈ elements (embedRight rgt mid) := by simpa using hx2
    have hpw := pairwise_lt_inOrder ho
    rw [inOrder_embedLeft, List.pairwise_append] at hpw
    have hx1_in : x ∈ ldigitInOrder l := by
      clear hel hpw hL hR hLsub hRsub hoR ho hx2 hx2'
      induction l with
      | nil => simp [unwrapLeft] at hx1
      | cons p ds ih =>
        rcases p with ⟨t, k⟩
        simp only [unwrapLeft, forestElements_cons, Finset.mem_union, elements, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hx1
        simp only [ldigitInOrder, List.mem_append, List.mem_cons, mem_inOrder]
        rcases hx1 with hxt | rfl | hds
        · exact Or.inl hxt
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ih hds))
    exact lt_irrefl x (hpw.2.2 x hx1_in x (mem_inOrder.mpr hx2'))
  have hframe := topTreeTransform_frame_right (fun g hg => hL.2.1 g (by simp [hg])) hR
    (by simpa [forestElements_cons, forestElements_nil] using hRsub) hdisj
  have htr := topTreeTransform_trans hL hframe
  refine ⟨by simpa [List.append_assoc] using htr, Finset.union_subset hLsub ?_⟩
  intro x hx
  have hx' : x ∈ elements (embedRight rgt mid) := hRsub hx
  rw [elements_embedLeft]
  exact Finset.mem_union_right _ hx'

theorem topTreeTransform_unwrap_node3 [LinearOrder α] (sz : ℕ) (t₁ t₂ t₃ : Tree23 α) (a b : α)
    (ho : Ordered (Tree23.node3 sz t₁ a t₂ b t₃).toBinaryTree) :
    TopTreeTransform [(Tree23.node3 sz t₁ a t₂ b t₃).toBinaryTree]
      [t₁.toBinaryTree, .node a .nil .nil, t₂.toBinaryTree, .node b .nil .nil, t₃.toBinaryTree]
      {a, b} := by
  simp only [Tree23.toBinaryTree] at ho ⊢
  have h1 := topTreeTransform_unwrap_node a t₁.toBinaryTree
    (.node b t₂.toBinaryTree t₃.toBinaryTree) ho
  have h2 := topTreeTransform_unwrap_node b t₂.toBinaryTree t₃.toBinaryTree ho.2.1
  have hsingle : Ordered (.node a .nil .nil) :=
    ⟨trivial, trivial, fun _ h => by simp [elements] at h, fun _ h => by simp [elements] at h⟩
  have hdisj : Disjoint (forestElements [t₁.toBinaryTree, .node a .nil .nil])
      (forestElements [.node b t₂.toBinaryTree t₃.toBinaryTree]) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [forestElements_cons, forestElements_nil, Finset.union_empty, Finset.mem_union,
      elements, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1 hx2
    rcases hx1 with hx1 | rfl
    · exact lt_asymm (ho.2.2.1 x hx1) (ho.2.2.2 x (mem_elements_node.mpr hx2))
    · exact lt_irrefl x (ho.2.2.2 x (mem_elements_node.mpr hx2))
  have hframe := topTreeTransform_frame_right (by simp [ho.1, hsingle]) h2
    (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp) hdisj
  have htr := topTreeTransform_trans h1 hframe
  have hK : ({a} : Finset α) ∪ {b} = {a, b} := by ext x; simp
  simpa [hK] using htr

/-- Combine two unwrappings to identical non-nil leaf forests into a single `TopTreeTransform`. -/
theorem topTreeTransform_from_leaves [LinearOrder α] {F₀ F₁ U V : List (BinaryTree α)}
    {K₀ K₁ : Finset α}
    (h₀ : TopTreeTransform F₀ U K₀) (h₁ : TopTreeTransform F₁ V K₁)
    (heq : (U.filter (· ≠ .nil)).toFinset = (V.filter (· ≠ .nil)).toFinset) :
    TopTreeTransform F₀ F₁ (K₀ ∪ K₁) := by
  have hmid := topTreeTransform_of_nonNil_eq h₀.2.1 h₁.2.1 heq
  have htr := topTreeTransform_trans (topTreeTransform_trans h₀ hmid) (topTreeTransform_symm h₁)
  simpa [Finset.union_empty] using htr

/-! ### `O(1)` minimum/maximum and `O(log n)` `k`-th key queries on `NEFinger` -/

/-- Minimum key of a rank-0 finger tree (`O(1)` time). -/
def NEFinger.minKey? : NEFinger α → Option α
  | .shallow _ _ [] => none
  | .shallow _ _ ((k, _) :: _) => some k
  | .deep _ [] _ _ => none
  | .deep _ ((_, k) :: _) _ _ => some k

/-- Maximum key of a rank-0 finger tree (`O(1)` time). -/
def NEFinger.maxKey? : NEFinger α → Option α
  | .shallow _ _ tail => tail.getLast?.map Prod.fst
  | .deep _ _ _ [] => none
  | .deep _ _ _ ((k, _) :: _) => some k

theorem NEFinger.minKey?_spec [LinearOrder α] {f : NEFinger α} (hf : f.ValidAt 0)
    (hpos : 0 < f.size) :
    ∃ k, f.minKey? = some k ∧
      ∃ rest, inOrder f.toBinaryTree = k :: rest ∧
        k ∈ elements f.toBinaryTree ∧ ∀ x ∈ elements f.toBinaryTree, k ≤ x := by
  have hhead_spec : ∀ k rest, inOrder f.toBinaryTree = k :: rest →
      k ∈ elements f.toBinaryTree ∧ ∀ x ∈ elements f.toBinaryTree, k ≤ x := by
    intro k rest heq
    have hpw := pairwise_lt_inOrder hf.ordered
    rw [heq, List.pairwise_cons] at hpw
    refine ⟨mem_inOrder.mp (by simp [heq]), fun x hx => ?_⟩
    have hx' := mem_inOrder.mpr hx
    rw [heq, List.mem_cons] at hx'
    rcases hx' with rfl | hx'
    · exact le_rfl
    · exact (hpw.1 x hx').le
  cases f with
  | shallow sz hd tail =>
    obtain ⟨hh, _, _, hsz, _⟩ := hf
    cases hd with
    | leaf =>
      cases tail with
      | nil => simp [size, shallowSize, rdigitSize, Tree23.size] at hsz hpos; omega
      | cons p rest =>
        rcases p with ⟨k, t⟩
        have heq : inOrder (NEFinger.shallow sz .leaf ((k, t) :: rest)).toBinaryTree =
            k :: inOrder (embedShallow t rest) := by
          simp [toBinaryTree, embedShallow, Tree23.toBinaryTree]
        exact ⟨k, rfl, _, heq, hhead_spec k _ heq⟩
    | node2 _ _ _ _ => exact hh.elim
    | node3 _ _ _ _ _ _ => exact hh.elim
  | deep sz l mid rgt =>
    obtain ⟨hl, _, hl2, _, _, _, _, _, _⟩ := hf
    cases l with
    | nil => simp at hl2
    | cons p ds =>
      rcases p with ⟨t, k⟩
      have ht := hl (t, k) List.mem_cons_self
      cases t with
      | leaf =>
        have heq : inOrder (NEFinger.deep sz ((.leaf, k) :: ds) mid rgt).toBinaryTree =
            k :: inOrder (embedLeft ds (embedRight rgt mid.toBinaryTree)) := by
          simp [toBinaryTree, embedLeft, Tree23.toBinaryTree]
        exact ⟨k, rfl, _, heq, hhead_spec k _ heq⟩
      | node2 _ _ _ _ => exact ht.elim
      | node3 _ _ _ _ _ _ => exact ht.elim

theorem NEFinger.maxKey?_spec [LinearOrder α] {f : NEFinger α} (hf : f.ValidAt 0)
    (hpos : 0 < f.size) :
    ∃ k, f.maxKey? = some k ∧
      ∃ init, inOrder f.toBinaryTree = init ++ [k] ∧
        k ∈ elements f.toBinaryTree ∧ ∀ x ∈ elements f.toBinaryTree, x ≤ k := by
  have hlast_spec : ∀ k init, inOrder f.toBinaryTree = init ++ [k] →
      k ∈ elements f.toBinaryTree ∧ ∀ x ∈ elements f.toBinaryTree, x ≤ k := by
    intro k init heq
    have hpw := pairwise_lt_inOrder hf.ordered
    rw [heq, List.pairwise_append] at hpw
    refine ⟨mem_inOrder.mp (by simp [heq]), fun x hx => ?_⟩
    have hx' := mem_inOrder.mpr hx
    rw [heq, List.mem_append, List.mem_singleton] at hx'
    rcases hx' with hx' | rfl
    · exact (hpw.2.2 x hx' k (List.mem_singleton_self k)).le
    · exact le_rfl
  cases f with
  | shallow sz hd tail =>
    obtain ⟨hh, htl, _, hsz, _⟩ := hf
    cases hd with
    | leaf =>
      by_cases htail_nil : tail = []
      · subst htail_nil; simp [size, shallowSize, rdigitSize, Tree23.size] at hsz hpos; omega
      · rcases List.eq_nil_or_concat tail with rfl | ⟨init, ⟨k, t⟩, hsplit⟩
        · exact (htail_nil rfl).elim
        have ht : t.ValidAt 0 := htl (k, t) (by rw [hsplit]; simp)
        cases t with
        | leaf =>
          have hmax : (NEFinger.shallow sz .leaf tail).maxKey? = some k := by
            simp [maxKey?, hsplit]
          have heq : inOrder (NEFinger.shallow sz .leaf tail).toBinaryTree =
              shallowTailInOrder init ++ [k] := by
            simp [toBinaryTree, inOrder_embedShallow, Tree23.toBinaryTree, hsplit,
              shallowTailInOrder_append, shallowTailInOrder]
          exact ⟨k, hmax, _, heq, hlast_spec k _ heq⟩
        | node2 _ _ _ _ => exact ht.elim
        | node3 _ _ _ _ _ _ => exact ht.elim
    | node2 _ _ _ _ => exact hh.elim
    | node3 _ _ _ _ _ _ => exact hh.elim
  | deep sz l mid rgt =>
    obtain ⟨_, hr, _, _, hr2, _, _, _, _⟩ := hf
    cases rgt with
    | nil => simp at hr2
    | cons p ds =>
      rcases p with ⟨k, s⟩
      have hs := hr (k, s) List.mem_cons_self
      cases s with
      | leaf =>
        have heq : inOrder (NEFinger.deep sz l mid ((k, .leaf) :: ds)).toBinaryTree =
            (ldigitInOrder l ++ inOrder (embedRight ds mid.toBinaryTree)) ++ [k] := by
          simp [toBinaryTree, inOrder_embedLeft, embedRight, Tree23.toBinaryTree,
            List.append_assoc]
        exact ⟨k, rfl, _, heq, hlast_spec k _ heq⟩
      | node2 _ _ _ _ => exact hs.elim
      | node3 _ _ _ _ _ _ => exact hs.elim

/-- `i`-th element lookup in a left digit. -/
def ldigitKth : List (Tree23 α × α) → ℕ → Option (α × ℕ)
  | [], _ => none
  | (t, k) :: ds, i =>
      if i < t.size then (t.kth i).map fun (x, w) => (x, w + 1)
      else if i = t.size then some (k, 1)
      else (ldigitKth ds (i - t.size - 1)).map fun (x, w) => (x, w + 1)

/-- `i`-th element lookup in a right digit (stored outermost-first). -/
def rdigitKth : List (α × Tree23 α) → ℕ → Option (α × ℕ)
  | [], _ => none
  | (k, s) :: ds, i =>
      let d := rdigitSize ds
      if i < d then (rdigitKth ds i).map fun (x, w) => (x, w + 1)
      else if i = d then some (k, 1)
      else (s.kth (i - d - 1)).map fun (x, w) => (x, w + 1)

/-- `i`-th element lookup in a shallow tail. -/
def shallowTailKth : List (α × Tree23 α) → ℕ → Option (α × ℕ)
  | [], _ => none
  | (k, t) :: rest, i =>
      if i = 0 then some (k, 1)
      else if i - 1 < t.size then (t.kth (i - 1)).map fun (x, w) => (x, w + 1)
      else (shallowTailKth rest (i - 1 - t.size)).map fun (x, w) => (x, w + 1)

/-- `i`-th element lookup (0-indexed in sorted order) on `NEFinger α`, returning `(key, work)`. -/
def NEFinger.kth : NEFinger α → ℕ → Option (α × ℕ)
  | .shallow _ h tail, i =>
      if i < h.size then (h.kth i).map fun (x, w) => (x, w + 1)
      else (shallowTailKth tail (i - h.size)).map fun (x, w) => (x, w + 1)
  | .deep _ l mid rgt, i =>
      let ls := ldigitSize l
      if i < ls then ldigitKth l i
      else if i < ls + mid.size then (mid.kth (i - ls)).map fun (x, w) => (x, w + 1)
      else (rdigitKth rgt (i - ls - mid.size)).map fun (x, w) => (x, w + 1)

private theorem ldigitKth_spec [LinearOrder α] {r : ℕ} {l : List (Tree23 α × α)}
    (hl : ∀ p ∈ l, p.1.ValidAt r) {i : ℕ} (hi : i < ldigitSize l) :
    ∃ x w, ldigitKth l i = some (x, w) ∧
      x = (ldigitInOrder l)[i]'(by rw [length_ldigitInOrder hl]; exact hi) ∧
      w ≤ l.length + r := by
  induction l generalizing i with
  | nil => simp [ldigitSize] at hi
  | cons p ds ih =>
    rcases p with ⟨t, k⟩
    have ht := hl (t, k) List.mem_cons_self
    have hds : ∀ q ∈ ds, q.1.ValidAt r := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hlt_len : (inOrder t.toBinaryTree).length = t.size := by
      rw [length_inOrder, ht.numNodes_eq]
    simp only [ldigitSize] at hi
    simp only [ldigitKth]
    split_ifs with h1 h2
    · obtain ⟨x, w, hk, hx, hw⟩ := Tree23.kth_spec ht h1
      refine ⟨x, w + 1, by simp [hk], ?_, by simp; omega⟩
      simp only [ldigitInOrder]
      rw [List.getElem_append_left (by omega)]
      exact hx
    · refine ⟨k, 1, rfl, ?_, by simp; omega⟩
      simp only [ldigitInOrder]
      rw [List.getElem_append_right (by omega)]
      simp [h2, hlt_len]
    · obtain ⟨x, w, hk, hx, hw⟩ := ih hds (i := i - t.size - 1) (by omega)
      refine ⟨x, w + 1, by simp [hk], ?_, by simp; omega⟩
      simp only [ldigitInOrder]
      rw [List.getElem_append_right (by omega)]
      have hpos : i - (inOrder t.toBinaryTree).length = (i - t.size - 1) + 1 := by omega
      simp only [hpos, List.getElem_cons_succ]
      exact hx

private theorem rdigitKth_spec [LinearOrder α] {r : ℕ} {rgt : List (α × Tree23 α)}
    (hr : ∀ p ∈ rgt, p.2.ValidAt r) {i : ℕ} (hi : i < rdigitSize rgt) :
    ∃ x w, rdigitKth rgt i = some (x, w) ∧
      x = (rdigitInOrder rgt)[i]'(by rw [length_rdigitInOrder hr]; exact hi) ∧
      w ≤ rgt.length + r := by
  induction rgt generalizing i with
  | nil => simp [rdigitSize] at hi
  | cons p ds ih =>
    rcases p with ⟨k, s⟩
    have hs : s.ValidAt r := hr (k, s) List.mem_cons_self
    have hds : ∀ q ∈ ds, q.2.ValidAt r := fun q hq => hr q (List.mem_cons_of_mem _ hq)
    have hds_len : (rdigitInOrder ds).length = rdigitSize ds := length_rdigitInOrder hds
    simp only [rdigitSize] at hi
    simp only [rdigitKth]
    split_ifs with h1 h2
    · obtain ⟨x, w, hk, hx, hw⟩ := ih hds h1
      refine ⟨x, w + 1, by simp [hk], ?_, by simp; omega⟩
      simp only [rdigitInOrder]
      rw [List.getElem_append_left (by omega)]
      exact hx
    · refine ⟨k, 1, rfl, ?_, by simp; omega⟩
      simp only [rdigitInOrder]
      rw [List.getElem_append_right (by omega)]
      simp [h2, hds_len]
    · obtain ⟨x, w, hk, hx, hw⟩ := Tree23.kth_spec hs (i := i - rdigitSize ds - 1) (by omega)
      refine ⟨x, w + 1, by simp [hk], ?_, by simp; omega⟩
      simp only [rdigitInOrder]
      rw [List.getElem_append_right (by omega)]
      have hpos : i - (rdigitInOrder ds).length = (i - rdigitSize ds - 1) + 1 := by omega
      simp only [hpos, List.getElem_cons_succ]
      exact hx

private theorem shallowTailKth_spec [LinearOrder α] {r : ℕ} {tail : List (α × Tree23 α)}
    (ht : ∀ p ∈ tail, p.2.ValidAt r) {i : ℕ} (hi : i < rdigitSize tail) :
    ∃ x w, shallowTailKth tail i = some (x, w) ∧
      x = (shallowTailInOrder tail)[i]'(by rw [length_shallowTailInOrder ht]; exact hi) ∧
      w ≤ tail.length + r := by
  induction tail generalizing i with
  | nil => simp [rdigitSize] at hi
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    have ht1 := ht (k, t) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2.ValidAt r := fun q hq => ht q (List.mem_cons_of_mem _ hq)
    have ht_len : (inOrder t.toBinaryTree).length = t.size := by
      rw [length_inOrder, ht1.numNodes_eq]
    simp only [rdigitSize] at hi
    simp only [shallowTailKth]
    split_ifs with h1 h2
    · subst h1
      exact ⟨k, 1, rfl, by simp [shallowTailInOrder], by simp; omega⟩
    · obtain ⟨x, w, hk, hx, hw⟩ := Tree23.kth_spec ht1 h2
      refine ⟨x, w + 1, by simp [hk], ?_, by simp; omega⟩
      simp only [shallowTailInOrder]
      rw [show (k :: (inOrder t.toBinaryTree ++ shallowTailInOrder rest))[i]'(by
            simp only [List.length_cons, List.length_append, ht_len,
              length_shallowTailInOrder hrest]; omega) =
          (inOrder t.toBinaryTree ++ shallowTailInOrder rest)[i - 1]'(by
            simp only [List.length_append, ht_len, length_shallowTailInOrder hrest]; omega) by
        cases i with
        | zero => omega
        | succ j => rfl]
      rw [List.getElem_append_left (by omega)]
      exact hx
    · obtain ⟨x, w, hk, hx, hw⟩ := ih hrest (i := i - 1 - t.size) (by omega)
      refine ⟨x, w + 1, by simp [hk], ?_, by simp; omega⟩
      simp only [shallowTailInOrder]
      rw [show (k :: (inOrder t.toBinaryTree ++ shallowTailInOrder rest))[i]'(by
            simp only [List.length_cons, List.length_append, ht_len,
              length_shallowTailInOrder hrest]; omega) =
          (inOrder t.toBinaryTree ++ shallowTailInOrder rest)[i - 1]'(by
            simp only [List.length_append, ht_len, length_shallowTailInOrder hrest]; omega) by
        cases i with
        | zero => omega
        | succ j => rfl]
      rw [List.getElem_append_right (by omega)]
      simp only [ht_len]
      exact hx

/-- `NEFinger.kth` returns the exact `i`-th in-order element in `O(r + depth + 1)` steps. -/
theorem NEFinger.kth_spec [LinearOrder α] {r : ℕ} {f : NEFinger α} (hf : f.ValidAt r)
    {i : ℕ} (hi : i < f.size) :
    ∃ x w, f.kth i = some (x, w) ∧
      x = (inOrder f.toBinaryTree)[i]'(by
        rw [length_inOrder, ← Cslib.DataStructure.SearchTree.card_elements hf.ordered,
          hf.card_elements]; exact hi) ∧
      w ≤ r + 2 * f.depth + 12 := by
  induction f generalizing r i with
  | shallow sz h tail =>
    obtain ⟨hh, htl, hlen, hsz, _⟩ := hf
    have hh_len : (inOrder h.toBinaryTree).length = h.size := by
      rw [length_inOrder, hh.numNodes_eq]
    change i < sz at hi
    rw [hsz, shallowSize] at hi
    simp only [kth]
    split_ifs with h1
    · obtain ⟨x, w, hk, hx, hw⟩ := Tree23.kth_spec hh h1
      refine ⟨x, w + 1, by simp [hk], ?_, by simp [depth]; omega⟩
      simp only [toBinaryTree, inOrder_embedShallow]
      rw [List.getElem_append_left (by omega)]
      exact hx
    · obtain ⟨x, w, hk, hx, hw⟩ := shallowTailKth_spec htl (i := i - h.size) (by omega)
      refine ⟨x, w + 1, by simp [hk], ?_, by simp [depth]; omega⟩
      simp only [toBinaryTree, inOrder_embedShallow]
      rw [List.getElem_append_right (by omega)]
      simp only [hh_len]
      exact hx
  | deep sz l mid rgt ih =>
    obtain ⟨hl, hr, _, hl5, _, hr5, hmid, hsz, _⟩ := hf
    have hl_len : (ldigitInOrder l).length = ldigitSize l := length_ldigitInOrder hl
    have hm_len : (inOrder mid.toBinaryTree).length = mid.size := by
      rw [length_inOrder, ← Cslib.DataStructure.SearchTree.card_elements hmid.ordered,
        hmid.card_elements]
    change i < sz at hi
    rw [hsz] at hi
    simp only [kth]
    split_ifs with h1 h2
    · obtain ⟨x, w, hk, hx, hw⟩ := ldigitKth_spec hl h1
      refine ⟨x, w, hk, ?_, by simp [depth]; omega⟩
      simp only [toBinaryTree, inOrder_embedLeft, inOrder_embedRight]
      rw [List.getElem_append_left (by omega)]
      exact hx
    · obtain ⟨x, w, hk, hx, hw⟩ := ih hmid (i := i - ldigitSize l) (by omega)
      refine ⟨x, w + 1, by simp [hk], ?_, by simp [depth]; omega⟩
      simp only [toBinaryTree, inOrder_embedLeft, inOrder_embedRight]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp only [hl_len]
      exact hx
    · obtain ⟨x, w, hk, hx, hw⟩ := rdigitKth_spec hr (i := i - ldigitSize l - mid.size) (by omega)
      refine ⟨x, w + 1, by simp [hk], ?_, by simp [depth]; omega⟩
      simp only [toBinaryTree, inOrder_embedLeft, inOrder_embedRight]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [hl_len, hm_len]
      exact hx

end FingerCore

end Papers.arxiv_2110_11836

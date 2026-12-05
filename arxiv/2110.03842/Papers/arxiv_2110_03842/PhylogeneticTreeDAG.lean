module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import Papers.arxiv_2110_03842.Network

/-!
# Phylogenetic Tree Digraph Embedding (`treeDAG`)

This module embeds canonical nonplanar phylogenetic trees (`PhylogeneticTree m` from
`PaperLib.Combinatorics.PhylogeneticTree.Shape`) into tree-child DAGs (`IsTreeChildDAG` with
`k = 0` reticulation nodes) via binary root-to-node paths:

- `subtreeAt`: navigation of a `BinaryTreeShape α` along `List Bool` (`false` = left,
  `true` = right).
- `validPaths`, `ValidTreePath`: finite enumeration of all `2 * t.numBranches + 1` valid paths
  in `t`.
- `treeDAG`: the finite digraph on `Option (ValidTreePath t)` representing `t` as a rooted
  phylogenetic tree (`none` is the unique root with child `some ⟨[], _⟩`).
- `leafPath`, `treeDAGLeaf`, `isTreeChildDAG_treeDAG`: canonical leaf-label embedding from
  `Finset.Icc 1 (m + 1)` into `Option (ValidTreePath T.val)` and verification of all
  `IsTreeChildDAG _ (m + 1) 0 _` axioms.

## Source correspondence

- `bij-OTCs.tex`:
  - Remark 1 (lines 61--63): representation of phylogenetic trees `PhylogeneticTree m` as
    $k = 0$ tree-child DAGs `(treeDAG T.val, treeDAGLeaf T)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph
open scoped Nat

/-! ### Section 1: Binary Paths and Subtree Navigation -/

/-- Navigate a binary tree shape along a list of left (`false`) / right (`true`) choices. -/
@[expose] def subtreeAt {α : Type*} (t : BinaryTreeShape α) :
    List Bool → Option (BinaryTreeShape α)
  | [] => some t
  | b :: ps =>
    match t with
    | .leaf _ => none
    | .branch l r => match b with | false => subtreeAt l ps | true => subtreeAt r ps

/-- Navigating `subtreeAt` along the empty path `[]` returns `some t`. -/
@[simp]
theorem subtreeAt_nil {α : Type*} (t : BinaryTreeShape α) : subtreeAt t [] = some t := by
  cases t <;> rfl

/-- Navigating `subtreeAt` past a leaf returns `none`. -/
@[simp]
theorem subtreeAt_leaf_cons {α : Type*} (a : α) (b : Bool) (ps : List Bool) :
    subtreeAt (.leaf a) (b :: ps) = none := rfl

/-- Navigating left (`false`) from a branch node descends to the left subtree. -/
@[simp]
theorem subtreeAt_branch_false {α : Type*} (l r : BinaryTreeShape α) (ps : List Bool) :
    subtreeAt (.branch l r) (false :: ps) = subtreeAt l ps := rfl

/-- Navigating right (`true`) from a branch node descends to the right subtree. -/
@[simp]
theorem subtreeAt_branch_true {α : Type*} (l r : BinaryTreeShape α) (ps : List Bool) :
    subtreeAt (.branch l r) (true :: ps) = subtreeAt r ps := rfl

/-- `subtreeAt` distributes over list concatenation via `Option.bind`. -/
theorem subtreeAt_append {α : Type*} (t : BinaryTreeShape α) (p q : List Bool) :
    subtreeAt t (p ++ q) = (subtreeAt t p).bind (fun s ↦ subtreeAt s q) := by
  induction p generalizing t with
  | nil => simp
  | cons b ps ih =>
    cases t with
    | leaf a => rfl
    | branch l r => cases b <;> exact ih _

/-- If `subtreeAt t p = some (.leaf a)`, then `a ∈ t.leafLabels`. -/
theorem mem_leafLabels_of_subtreeAt_eq_leaf {α : Type*} {t : BinaryTreeShape α}
    {p : List Bool} {a : α} (h : subtreeAt t p = some (.leaf a)) : a ∈ t.leafLabels := by
  induction t generalizing p with
  | leaf x =>
    cases p with
    | nil => simp only [subtreeAt_nil, Option.some.injEq, BinaryTreeShape.leaf.injEq] at h
             simp [h]
    | cons _ _ => simp at h
  | branch l r ihl ihr =>
    cases p with
    | nil => simp at h
    | cons b ps =>
      cases b
      · exact List.mem_append_left _ (ihl h)
      · exact List.mem_append_right _ (ihr h)

/-- All valid root-to-node binary paths in a `BinaryTreeShape α`. -/
@[expose] def validPaths {α : Type*} : BinaryTreeShape α → List (List Bool)
  | .leaf _ => [[]]
  | .branch l r =>
    [] :: ((validPaths l).map (false :: ·) ++ (validPaths r).map (true :: ·))

/-- The empty path `[]` is always a valid path. -/
@[simp]
theorem nil_mem_validPaths {α : Type*} (t : BinaryTreeShape α) : [] ∈ validPaths t := by
  cases t <;> simp [validPaths]

/-- A binary path belongs to `validPaths t` if and only if `(subtreeAt t p).isSome`. -/
theorem mem_validPaths_iff_isSome_subtreeAt {α : Type*} (t : BinaryTreeShape α)
    (p : List Bool) : p ∈ validPaths t ↔ (subtreeAt t p).isSome := by
  induction t generalizing p with
  | leaf a => cases p <;> simp [validPaths]
  | branch l r ihl ihr =>
    cases p with
    | nil => simp [validPaths]
    | cons b ps => cases b <;> simp [validPaths, ihl, ihr]

/-- `validPaths t` has no duplicate paths. -/
theorem nodup_validPaths {α : Type*} (t : BinaryTreeShape α) : (validPaths t).Nodup := by
  induction t with
  | leaf _ => simp [validPaths]
  | branch l r ihl ihr =>
    rw [validPaths, List.nodup_cons]
    refine ⟨?_, List.nodup_append.mpr ⟨ihl.map (fun _ _ h ↦ (List.cons.inj h).2),
      ihr.map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩⟩
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨_, _, h⟩; cases h
      · rcases List.mem_map.mp h2 with ⟨_, _, h⟩; cases h
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      cases hxy

/-- `validPaths t` has length `2 * t.numBranches + 1`. -/
theorem length_validPaths {α : Type*} (t : BinaryTreeShape α) :
    (validPaths t).length = 2 * t.numBranches + 1 := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    simp only [validPaths, List.length_cons, List.length_append, List.length_map,
      BinaryTreeShape.numBranches_branch, ihl, ihr]
    omega

/-- A valid root-to-node binary path in a `BinaryTreeShape α`. -/
@[ext]
structure ValidTreePath {α : Type*} (t : BinaryTreeShape α) : Type where
  /-- Sequence of left (`false`) / right (`true`) steps from the root of `t`. -/
  val : List Bool
  /-- Proof that `val` reaches a node of `t`. -/
  mem : val ∈ validPaths t

instance instDecidableEqValidTreePath {α : Type*} (t : BinaryTreeShape α) :
    DecidableEq (ValidTreePath t) :=
  fun a b ↦ decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ ValidTreePath.ext h, congrArg ValidTreePath.val⟩

/-- Equivalence between `ValidTreePath t` and `{p : List Bool // p ∈ (validPaths t).toFinset}`. -/
def validTreePathEquivSubtype {α : Type*} (t : BinaryTreeShape α) :
    ValidTreePath t ≃ {p : List Bool // p ∈ (validPaths t).toFinset} where
  toFun p := ⟨p.val, List.mem_toFinset.mpr p.mem⟩
  invFun p := ⟨p.1, List.mem_toFinset.mp p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeValidTreePath {α : Type*} (t : BinaryTreeShape α) :
    Fintype (ValidTreePath t) :=
  Fintype.ofEquiv _ (validTreePathEquivSubtype t).symm

/-- `ValidTreePath t` has cardinality `2 * t.numBranches + 1`. -/
@[simp]
theorem card_validTreePath {α : Type*} (t : BinaryTreeShape α) :
    Fintype.card (ValidTreePath t) = 2 * t.numBranches + 1 := by
  rw [Fintype.card_congr (validTreePathEquivSubtype t), Fintype.card_coe,
    List.toFinset_card_of_nodup (nodup_validPaths t), length_validPaths]

/-! ### Section 2: `treeDAG` and `isTreeChildDAG_treeDAG` -/

private theorem dropLast_mem_validPaths_of_ne_nil {α : Type*} {t : BinaryTreeShape α}
    {p : List Bool} (hp : p ∈ validPaths t) (hne : p ≠ []) :
    p.dropLast ∈ validPaths t := by
  have hs : (subtreeAt t p).isSome = true := (mem_validPaths_iff_isSome_subtreeAt t p).mp hp
  have hcat : p = p.dropLast ++ [p.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [hcat, subtreeAt_append] at hs
  cases hsub : subtreeAt t p.dropLast with
  | none => simp [hsub] at hs
  | some s => exact (mem_validPaths_iff_isSome_subtreeAt t p.dropLast).mpr (by simp [hsub])

/-- The finite digraph on `Option (ValidTreePath t)` representing a binary tree shape `t` as a
rooted phylogenetic tree DAG (`none` is the unique root with child `some ⟨[], _⟩`). -/
@[expose] def treeDAG {α : Type*} (t : BinaryTreeShape α) : Digraph (Option (ValidTreePath t)) where
  Adj u v := match u, v with
    | none, some q => q.val = []
    | some p, some q => q.val = p.val ++ [false] ∨ q.val = p.val ++ [true]
    | _, _ => False

/-- Unfolding lemma for `(treeDAG t).Adj`. -/
lemma treeDAG_adj_def {α : Type*} (t : BinaryTreeShape α)
    (u v : Option (ValidTreePath t)) :
    (treeDAG t).Adj u v ↔ match u, v with
      | none, some q => q.val = []
      | some p, some q => q.val = p.val ++ [false] ∨ q.val = p.val ++ [true]
      | _, _ => False := Iff.rfl

private def treeDAGRank {α : Type*} {t : BinaryTreeShape α} :
    Option (ValidTreePath t) → ℕ
  | none => 0
  | some p => p.val.length + 1

private theorem treeDAGRank_lt_of_adj {α : Type*} {t : BinaryTreeShape α}
    {u v : Option (ValidTreePath t)} (hadj : (treeDAG t).Adj u v) :
    treeDAGRank u < treeDAGRank v := by
  rw [treeDAG_adj_def] at hadj
  cases u with
  | none =>
    cases v with
    | none => exact hadj.elim
    | some q => simp [treeDAGRank]
  | some p =>
    cases v with
    | none => exact hadj.elim
    | some q =>
      rcases hadj with h | h <;> simp [treeDAGRank, h]

/-- `treeDAG t` is acyclic. -/
theorem isAcyclic_treeDAG {α : Type*} (t : BinaryTreeShape α) : (treeDAG t).IsAcyclic := by
  intro v hcyc
  have hlt : ∀ {u w : Option (ValidTreePath t)},
      TransGen (treeDAG t).Adj u w → treeDAGRank u < treeDAGRank w := by
    intro u w htr
    induction htr with
    | single h => exact treeDAGRank_lt_of_adj h
    | tail _ h ih => exact lt_trans ih (treeDAGRank_lt_of_adj h)
  exact lt_irrefl _ (hlt hcyc)

/-- `none` is a root node of `treeDAG t`. -/
theorem isRootNode_treeDAG_none {α : Type*} (t : BinaryTreeShape α) :
    IsRootNode (treeDAG t) none := by
  rw [isRootNode_iff, inDegree_def, outDegree_def]
  have hin : (treeDAG t).inNeighborSet none = ∅ := by
    ext u
    simp only [mem_inNeighborSet_iff, treeDAG_adj_def, Set.mem_empty_iff_false]
  have hout : (treeDAG t).outNeighborSet none = {some ⟨[], nil_mem_validPaths t⟩} := by
    ext v
    simp only [mem_outNeighborSet_iff, treeDAG_adj_def, Set.mem_singleton_iff]
    cases v with
    | none => simp
    | some q =>
      constructor
      · intro hq; exact congrArg some (ValidTreePath.ext hq)
      · intro hq; cases hq; rfl
  rw [hin, hout, Set.ncard_empty, Set.ncard_singleton]
  exact ⟨rfl, rfl⟩

private theorem inNeighborSet_treeDAG_some {α : Type*} (t : BinaryTreeShape α)
    (p : ValidTreePath t) :
    (treeDAG t).inNeighborSet (some p) =
      if hp0 : p.val = [] then {none}
      else {some ⟨p.val.dropLast, dropLast_mem_validPaths_of_ne_nil p.mem hp0⟩} := by
  by_cases hp0 : p.val = []
  · rw [dite_eq_left hp0]
    ext u
    simp only [mem_inNeighborSet_iff, treeDAG_adj_def, Set.mem_singleton_iff]
    cases u with
    | none => simp [hp0]
    | some p' =>
      constructor
      · rintro (h | h) <;> { have := congrArg List.length h; simp [hp0] at this }
      · intro h; cases h
  · rw [dite_eq_right hp0]
    ext u
    simp only [mem_inNeighborSet_iff, treeDAG_adj_def, Set.mem_singleton_iff]
    cases u with
    | none =>
      constructor
      · intro h; exact (hp0 h).elim
      · intro h; cases h
    | some p' =>
      constructor
      · rintro (h | h) <;>
          { have hd : p.val.dropLast = p'.val := by rw [h]; simp
            exact congrArg some (ValidTreePath.ext hd.symm) }
      · intro hu
        have hp'val : p'.val = p.val.dropLast :=
          congrArg ValidTreePath.val (Option.some.inj hu)
        have hcat := List.dropLast_append_getLast hp0
        cases hlast : p.val.getLast hp0
        · left
          rw [hp'val]
          conv_lhs => rw [← hcat, hlast]
        · right
          rw [hp'val]
          conv_lhs => rw [← hcat, hlast]

private theorem inDegree_treeDAG_some {α : Type*} (t : BinaryTreeShape α)
    (p : ValidTreePath t) : (treeDAG t).inDegree (some p) = 1 := by
  rw [inDegree_def, inNeighborSet_treeDAG_some]
  split_ifs <;> rw [Set.ncard_singleton]

private theorem isLeafNode_treeDAG_some_of_subtreeAt_leaf {α : Type*}
    (t : BinaryTreeShape α) (p : ValidTreePath t) {a : α}
    (hs : subtreeAt t p.val = some (.leaf a)) :
    IsLeafNode (treeDAG t) (some p) := by
  rw [isLeafNode_iff, inDegree_treeDAG_some, outDegree_def]
  have hout : (treeDAG t).outNeighborSet (some p) = ∅ := by
    ext v
    simp only [mem_outNeighborSet_iff, treeDAG_adj_def, Set.mem_empty_iff_false, iff_false]
    cases v with
    | none => simp
    | some q =>
      rintro (hq | hq)
      · have hsome := (mem_validPaths_iff_isSome_subtreeAt t q.val).mp q.mem
        rw [hq, subtreeAt_append, hs] at hsome; simp at hsome
      · have hsome := (mem_validPaths_iff_isSome_subtreeAt t q.val).mp q.mem
        rw [hq, subtreeAt_append, hs] at hsome; simp at hsome
  rw [hout, Set.ncard_empty]
  exact ⟨rfl, rfl⟩

/-- Any path `p` reaching a `.branch l r` subtree defines a tree node `some p` in `treeDAG t`. -/
theorem isTreeNode_treeDAG_some_of_subtreeAt_branch {α : Type*}
    (t : BinaryTreeShape α) (p : ValidTreePath t) {l r : BinaryTreeShape α}
    (hs : subtreeAt t p.val = some (.branch l r)) :
    IsTreeNode (treeDAG t) (some p) := by
  have hf : p.val ++ [false] ∈ validPaths t := by
    rw [mem_validPaths_iff_isSome_subtreeAt, subtreeAt_append, hs]; simp
  have ht : p.val ++ [true] ∈ validPaths t := by
    rw [mem_validPaths_iff_isSome_subtreeAt, subtreeAt_append, hs]; simp
  let qf : ValidTreePath t := ⟨p.val ++ [false], hf⟩
  let qt : ValidTreePath t := ⟨p.val ++ [true], ht⟩
  have hne : (some qf : Option (ValidTreePath t)) ≠ some qt := by
    intro h
    have hv := congrArg ValidTreePath.val (Option.some.inj h)
    have hl := List.append_cancel_left hv
    cases hl
  have hout : (treeDAG t).outNeighborSet (some p) = {some qf, some qt} := by
    ext v
    simp only [mem_outNeighborSet_iff, treeDAG_adj_def, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases v with
    | none => simp
    | some q =>
      constructor
      · rintro (h | h)
        · left; exact congrArg some (ValidTreePath.ext h)
        · right; exact congrArg some (ValidTreePath.ext h)
      · rintro (h | h)
        · left; exact congrArg ValidTreePath.val (Option.some.inj h)
        · right; exact congrArg ValidTreePath.val (Option.some.inj h)
  rw [isTreeNode_iff, inDegree_treeDAG_some, outDegree_def, hout, Set.ncard_pair hne]
  exact ⟨rfl, rfl⟩

private theorem subtreeAt_isSome_of_validTreePath {α : Type*} {t : BinaryTreeShape α}
    (p : ValidTreePath t) : ∃ s : BinaryTreeShape α, subtreeAt t p.val = some s :=
  Option.isSome_iff_exists.mp ((mem_validPaths_iff_isSome_subtreeAt t p.val).mp p.mem)

private theorem node_category_treeDAG {α : Type*} (t : BinaryTreeShape α)
    (u : Option (ValidTreePath t)) :
    IsRootNode (treeDAG t) u ∨ IsLeafNode (treeDAG t) u ∨
      IsTreeNode (treeDAG t) u ∨ IsReticulationNode (treeDAG t) u := by
  cases u with
  | none => exact .inl (isRootNode_treeDAG_none t)
  | some p =>
    obtain ⟨s, hs⟩ := subtreeAt_isSome_of_validTreePath p
    cases s with
    | leaf a => exact .inr (.inl (isLeafNode_treeDAG_some_of_subtreeAt_leaf t p hs))
    | branch l r => exact .inr (.inr (.inl (isTreeNode_treeDAG_some_of_subtreeAt_branch t p hs)))

private theorem isLeafNode_treeDAG_iff {α : Type*} (t : BinaryTreeShape α)
    (u : Option (ValidTreePath t)) :
    IsLeafNode (treeDAG t) u ↔
      ∃ p : ValidTreePath t, ∃ a : α, u = some p ∧ subtreeAt t p.val = some (.leaf a) := by
  constructor
  · intro hu
    cases u with
    | none =>
      have := (isRootNode_treeDAG_none t).2; have := hu.2; omega
    | some p =>
      obtain ⟨s, hs⟩ := subtreeAt_isSome_of_validTreePath p
      cases s with
      | leaf a => exact ⟨p, a, rfl, hs⟩
      | branch l r =>
        have := (isTreeNode_treeDAG_some_of_subtreeAt_branch t p hs).2
        have := hu.2; omega
  · rintro ⟨p, a, rfl, hs⟩
    exact isLeafNode_treeDAG_some_of_subtreeAt_leaf t p hs

/-- Locate the binary path from the root of `t` to a leaf label `x`. -/
@[expose] def leafPath {α : Type*} [DecidableEq α] : BinaryTreeShape α → α → Option (List Bool)
  | .leaf a, x => if x = a then some [] else none
  | .branch l r, x =>
    match leafPath l x with
    | some p => some (false :: p)
    | none => (leafPath r x).map (true :: ·)

/-- If `leafPath t x = some p`, then `subtreeAt t p = some (.leaf x)`. -/
theorem subtreeAt_eq_leaf_of_leafPath_eq_some {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} {x : α} {p : List Bool} (h : leafPath t x = some p) :
    subtreeAt t p = some (.leaf x) := by
  induction t generalizing p with
  | leaf a =>
    simp only [leafPath] at h
    split_ifs at h with hxa
    · cases h; subst hxa; rfl
  | branch l r ihl ihr =>
    simp only [leafPath] at h
    cases hl : leafPath l x with
    | some q =>
      rw [hl] at h
      cases h
      exact ihl hl
    | none =>
      rw [hl, Option.map_eq_some_iff] at h
      obtain ⟨q, hqr, rfl⟩ := h
      exact ihr hqr

/-- `(leafPath t x).isSome` holds if and only if `x ∈ t.leafLabels`. -/
theorem isSome_leafPath_iff_mem_leafLabels {α : Type*} [DecidableEq α]
    (t : BinaryTreeShape α) (x : α) : (leafPath t x).isSome ↔ x ∈ t.leafLabels := by
  induction t with
  | leaf a =>
    simp only [leafPath, BinaryTreeShape.leafLabels_leaf, List.mem_singleton]
    split_ifs with hxa <;> simp [hxa]
  | branch l r ihl ihr =>
    simp only [leafPath, BinaryTreeShape.leafLabels_branch, List.mem_append]
    cases hl : leafPath l x with
    | some q =>
      have hx : x ∈ l.leafLabels := ihl.mp (by simp [hl])
      simp [hx]
    | none =>
      have hnx : x ∉ l.leafLabels := fun hx ↦ by
        have := ihl.mpr hx; rw [hl] at this; simp at this
      simp [hnx, ← ihr]

/-- If `t.leafLabels.Nodup` and `subtreeAt t p = some (.leaf x)`, then `leafPath t x = some p`. -/
theorem leafPath_eq_some_of_subtreeAt_eq_leaf {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {p : List Bool} {x : α}
    (hs : subtreeAt t p = some (.leaf x)) : leafPath t x = some p := by
  induction t generalizing p with
  | leaf a =>
    cases p with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq, BinaryTreeShape.leaf.injEq] at hs
      subst hs; simp [leafPath]
    | cons _ _ => simp at hs
  | branch l r ihl ihr =>
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    cases p with
    | nil => simp at hs
    | cons b ps =>
      cases b
      · have hlp := ihl hdl hs
        simp [leafPath, hlp]
      · have hrp := ihr hdr hs
        have hxr : x ∈ r.leafLabels := mem_leafLabels_of_subtreeAt_eq_leaf hs
        have hxl : x ∉ l.leafLabels := fun hx ↦ hdisj x hx x hxr rfl
        have hln : leafPath l x = none := by
          cases hl : leafPath l x with
          | none => rfl
          | some q =>
            have : (leafPath l x).isSome = true := by simp [hl]
            rw [isSome_leafPath_iff_mem_leafLabels] at this
            exact absurd this hxl
        simp [leafPath, hln, hrp]

/-- Canonical leaf embedding `Finset.Icc 1 (m + 1) ↪ Option (ValidTreePath T.val)` for
`T : PhylogeneticTree m`. -/
@[expose] noncomputable def treeDAGLeaf {m : ℕ} (T : PhylogeneticTree m) :
    Finset.Icc 1 (m + 1) ↪ Option (ValidTreePath T.val) where
  toFun x :=
    let p := (Option.isSome_iff_exists.mp
      ((isSome_leafPath_iff_mem_leafLabels T.val x.1).mpr
        (T.mem_leafLabels_iff.mpr (Finset.mem_Icc.mp x.2)))).choose
    have hp : leafPath T.val x.1 = some p :=
      (Option.isSome_iff_exists.mp
        ((isSome_leafPath_iff_mem_leafLabels T.val x.1).mpr
          (T.mem_leafLabels_iff.mpr (Finset.mem_Icc.mp x.2)))).choose_spec
    have hs : subtreeAt T.val p = some (.leaf x.1) :=
      subtreeAt_eq_leaf_of_leafPath_eq_some hp
    some ⟨p, (mem_validPaths_iff_isSome_subtreeAt T.val p).mpr (by simp [hs])⟩
  inj' x y hxy := by
    have hpx := (Option.isSome_iff_exists.mp
      ((isSome_leafPath_iff_mem_leafLabels T.val x.1).mpr
        (T.mem_leafLabels_iff.mpr (Finset.mem_Icc.mp x.2)))).choose_spec
    have hpy := (Option.isSome_iff_exists.mp
      ((isSome_leafPath_iff_mem_leafLabels T.val y.1).mpr
        (T.mem_leafLabels_iff.mpr (Finset.mem_Icc.mp y.2)))).choose_spec
    have hval : (Option.isSome_iff_exists.mp
        ((isSome_leafPath_iff_mem_leafLabels T.val x.1).mpr
          (T.mem_leafLabels_iff.mpr (Finset.mem_Icc.mp x.2)))).choose =
        (Option.isSome_iff_exists.mp
        ((isSome_leafPath_iff_mem_leafLabels T.val y.1).mpr
          (T.mem_leafLabels_iff.mpr (Finset.mem_Icc.mp y.2)))).choose :=
      congrArg ValidTreePath.val (Option.some.inj hxy)
    have hsx := subtreeAt_eq_leaf_of_leafPath_eq_some hpx
    have hsy := subtreeAt_eq_leaf_of_leafPath_eq_some hpy
    rw [hval, hsy, Option.some.injEq, BinaryTreeShape.leaf.injEq] at hsx
    exact Subtype.ext hsx.symm

/-- `treeDAGLeaf T x` is `some p` where `subtreeAt T.val p.val = some (.leaf x.1)`. -/
theorem treeDAGLeaf_spec {m : ℕ} (T : PhylogeneticTree m) (x : Finset.Icc 1 (m + 1)) :
    ∃ p : ValidTreePath T.val,
      treeDAGLeaf T x = some p ∧ subtreeAt T.val p.val = some (.leaf x.1) := by
  refine ⟨_, rfl, subtreeAt_eq_leaf_of_leafPath_eq_some ?_⟩
  exact (Option.isSome_iff_exists.mp
    ((isSome_leafPath_iff_mem_leafLabels T.val x.1).mpr
      (T.mem_leafLabels_iff.mpr (Finset.mem_Icc.mp x.2)))).choose_spec

/-- Every phylogenetic tree `T : PhylogeneticTree m` induces a valid tree-child DAG
`(treeDAG T.val, treeDAGLeaf T)` with `m + 1` leaves and `0` reticulation nodes. -/
theorem isTreeChildDAG_treeDAG {m : ℕ} (T : PhylogeneticTree m) :
    IsTreeChildDAG (treeDAG T.val) (m + 1) 0 (treeDAGLeaf T) := by
  have hnot_ret : ∀ u : Option (ValidTreePath T.val), ¬ IsReticulationNode (treeDAG T.val) u := by
    intro u hret
    cases u with
    | none => have := (isRootNode_treeDAG_none T.val).1; have := hret.1; omega
    | some p => have := inDegree_treeDAG_some T.val p; have := hret.1; omega
  refine ⟨isAcyclic_treeDAG T.val, node_category_treeDAG T.val, ?_, ?_, ?_, ?_⟩
  · refine ⟨none, isRootNode_treeDAG_none T.val, fun u hu ↦ ?_⟩
    cases u with
    | none => rfl
    | some p => have := inDegree_treeDAG_some T.val p; have := hu.1; omega
  · ext u
    simp only [Set.mem_range, Set.mem_ofPred_eq, isLeafNode_treeDAG_iff]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨p, hp, hs⟩ := treeDAGLeaf_spec T x
      exact ⟨p, x.1, hp, hs⟩
    · rintro ⟨p, a, rfl, hs⟩
      have ha_mem : a ∈ T.val.leafLabels := mem_leafLabels_of_subtreeAt_eq_leaf hs
      have ha_icc : a ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr (T.mem_leafLabels_iff.mp ha_mem)
      let x : Finset.Icc 1 (m + 1) := ⟨a, ha_icc⟩
      refine ⟨x, ?_⟩
      obtain ⟨q, hqx, hqs⟩ := treeDAGLeaf_spec T x
      have hlp_p : leafPath T.val a = some p.val :=
        leafPath_eq_some_of_subtreeAt_eq_leaf T.nodup_leafLabels hs
      have hlp_q : leafPath T.val a = some q.val :=
        leafPath_eq_some_of_subtreeAt_eq_leaf T.nodup_leafLabels hqs
      have hpq : p = q := ValidTreePath.ext (Option.some.inj (hlp_p.symm.trans hlp_q))
      rw [hqx, hpq]
  · intro u hu
    rcases node_category_treeDAG T.val u with hroot | hleaf | htree | hret
    · obtain ⟨w, huw, _⟩ := hroot.existsUnique_adj
      exact ⟨w, huw, hnot_ret w⟩
    · exact (hu hleaf).elim
    · obtain ⟨w₁, w₂, _, hset⟩ := htree.exists_outNeighbors
      have huw : (treeDAG T.val).Adj u w₁ := by
        rw [← mem_outNeighborSet_iff, hset]; simp
      exact ⟨w₁, huw, hnot_ret w₁⟩
    · exact (hnot_ret u hret).elim
  · rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact hnot_ret u

end Papers.arxiv_2110_03842

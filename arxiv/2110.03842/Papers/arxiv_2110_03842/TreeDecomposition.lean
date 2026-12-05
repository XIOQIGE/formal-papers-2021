module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.Network

/-!
# Path Decomposition and Tree Reduction of One-Component Tree-Child Networks

This module formalizes the tree-reduction and path-decomposition infrastructure from Section 2
(lines 135–194 and Figures 1–3) of Michael Fuchs, Hexuan Liu, and Guan-Ru Yu,
*"A Short Note on the Exact Counting of Tree-Child Networks"* (`arXiv:2110.03842v1`):

1. **Reticulation leaves, reticulation parents, and tree leaves
   (`namespace IsOneComponentTreeChildDAG`)**:
   - In any one-component tree-child DAG `(D, leaf)` (`h : IsOneComponentTreeChildDAG D n k leaf`),
     every reticulation node `r` has a unique leaf child `h.retLeaf r : Finset.Icc 1 n`.
   - The map `h.retLeaf` is injective (`h.retLeaf_injective`) and induces a bijection
     `h.retLeafEquiv` from `{v : V // IsReticulationNode D v}` onto the `k`-element subset
     `h.retLeafFinset : Finset (Finset.Icc 1 n)` (`h.card_retLeafFinset`).
   - Every reticulation parent `u` (`IsReticulationParent D u`) has a unique reticulation child
     `h.retChild u` and inherits its reticulation leaf label `h.retParentLabel u`.
   - The complementary set `h.treeLeafFinset : Finset (Finset.Icc 1 n)` of non-reticulation leaves
     has cardinality `n - k` (`h.card_treeLeafFinset`) and is nonempty
     (`h.treeLeafFinset_nonempty`).
2. **Induced tree $T$ after removing reticulation nodes and reticulation leaves (Section 2,
   line 149)**:
   - The tree vertex predicate `h.IsTreeVert v` holds for vertices that are neither reticulation
     nodes nor children of reticulation nodes, comprising `h.1.root`, all `n + k - 1` tree nodes,
     and the `n - k` tree leaves (`2 * n` vertices in total, `h.ncard_isTreeVert`,
     `h.card_treeVert`).
   - The induced subdigraph `h.removedReticulationTree : Digraph {v : V // h.IsTreeVert v}` is an
     out-forest (`h.isOutForest_removedReticulationTree`) with unique source `h.treeRoot`, sinks
     equal to the `n - k` tree leaves (`h.leafCount_removedReticulationTree`), `2 * k` unary
     internal nodes (the reticulation parents, which have outdegree `1` in
     `h.removedReticulationTree`), and `n - 1 - k` binary internal nodes (the remaining tree nodes,
     which have outdegree `2` in `h.removedReticulationTree`).
   - In `h.removedReticulationTree`, every vertex `v` is reachable from `h.treeRoot` by a unique
     directed walk (`h.nonempty_arrowWalk_removedReticulationTree_treeRoot`,
     `h.arrowWalk_removedReticulationTree_subsingleton`), and every vertex (in particular every
     internal vertex) reaches at least one tree leaf
     (`h.exists_treeLeaf_reflTransGen_removedReticulationTree`).
3. **Concrete running example from Section 2 (Figures 1–3, $n = 7, k = 2$)**:
   - The 18-vertex one-component tree-child DAG `(exampleOTCDAG72, exampleOTCLeaf72)` from
     Figure 1(a) and Figure 3(a)–(b), its proof `isOneComponentTreeChildDAG_exampleOTCDAG72`, and
     its network isomorphism class `exampleOTCNetwork72 : OneComponentTreeChildNetwork 7 2`.
   - The concrete path-decomposition word $\tilde{\omega} = [4, 3, 1, 7, 3, 6, 6, 4, 1, 5, 5, 7]$,
     unary label set $\tilde{A} = \{1, 6\}$, reticulation tuple $(6, 1)$, relabeling map
     $3 \mapsto 0, 6 \mapsto 1, 4 \mapsto 2, 1 \mapsto 3, 5 \mapsto 4, 7 \mapsto 5$, relabeled word
     $\omega = [2, 0, 3, 5, 0, 1, 1, 2, 3, 4, 4, 5]$ (`cadfabbcdeef`), $A = \{1, 3\}$,
     $B = \{0, 2, 4, 5\}$, the 5 subwords `[[2, 0, 3, 5], [0, 1, 1], [2, 3, 4], [4], [5]]`
     (`cadf, abb, cde, e, f`), and the $\mathcal{H}_{6,2}$ word
     `[2, 0, 3, 5, 0, 1, 1, 0, 2, 3, 1, 4, 4, 5]` (`cadfabbacdbeef`).

## Main declarations

- `IsReticulationParent`, `IsOneComponentTreeChildDAG.retLeaf`,
  `IsOneComponentTreeChildDAG.retLeafFinset`, `IsOneComponentTreeChildDAG.card_retLeafFinset`,
  `IsOneComponentTreeChildDAG.retLeafEquiv`, `IsOneComponentTreeChildDAG.retChild`,
  `IsOneComponentTreeChildDAG.retParentLabel`, `IsOneComponentTreeChildDAG.treeLeafFinset`,
  `IsOneComponentTreeChildDAG.card_treeLeafFinset`
- `IsOneComponentTreeChildDAG.IsTreeVert`, `IsOneComponentTreeChildDAG.ncard_isTreeVert`,
  `IsOneComponentTreeChildDAG.card_treeVert`,
  `IsOneComponentTreeChildDAG.removedReticulationTree`, `IsOneComponentTreeChildDAG.treeRoot`,
  `IsOneComponentTreeChildDAG.isOutForest_removedReticulationTree`,
  `IsOneComponentTreeChildDAG.leafCount_removedReticulationTree`,
  `IsOneComponentTreeChildDAG.ncard_unaryInternalNodes_removedReticulationTree`,
  `IsOneComponentTreeChildDAG.ncard_binaryInternalNodes_removedReticulationTree`,
  `IsOneComponentTreeChildDAG.arrowWalk_removedReticulationTree_subsingleton`,
  `IsOneComponentTreeChildDAG.exists_treeLeaf_reflTransGen_removedReticulationTree`
- `ExampleOTCVert72`, `exampleOTCDAG72`, `exampleOTCLeaf72`,
  `isOneComponentTreeChildDAG_exampleOTCDAG72`, `exampleOTCNetwork72`
- `exampleRawPathWord72`, `exampleRawUnarySet72`, `exampleReticulationTuple72`,
  `exampleRelabeling72`, `exampleRelabeledWord72`, `exampleUnarySet72`, `exampleBinarySet72`,
  `exampleSubwords72`, `exampleHWord72`

## Source correspondence

- `bij-OTCs.tex`:
  - Section 2, lines 140–150 and Figure 1(a)–(b):
    `IsOneComponentTreeChildDAG.retLeaf`, `IsOneComponentTreeChildDAG.retLeafFinset`,
    `IsOneComponentTreeChildDAG.treeLeafFinset`, `IsOneComponentTreeChildDAG.IsTreeVert`,
    `IsOneComponentTreeChildDAG.removedReticulationTree`,
    `IsOneComponentTreeChildDAG.isOutForest_removedReticulationTree`, `ExampleOTCVert72`,
    `exampleOTCDAG72`, `isOneComponentTreeChildDAG_exampleOTCDAG72`.
  - Section 2, lines 151–168 and Figure 1(c)–(d):
    `exampleRawPathWord72`, `exampleRawUnarySet72`, `exampleReticulationTuple72`,
    `exampleRelabeling72`, `exampleRelabeledWord72`, `exampleUnarySet72`, `exampleHWord72`.
  - Section 2, lines 170–194 and Figures 2–3:
    `exampleBinarySet72`, `exampleSubwords72`, `exampleSubwords72_flatten`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation

open Digraph

section ReticulationParent
variable {V : Type*} [Fintype V]

/-- A vertex `u` of a finite digraph `D` is a reticulation parent if it has an outgoing arc to some
reticulation node `r` of `D`. -/
def IsReticulationParent (D : Digraph V) (u : V) : Prop :=
  ∃ r : V, IsReticulationNode D r ∧ D.Adj u r
/-- Definitional unfolding of `IsReticulationParent`. -/
lemma isReticulationParent_def (D : Digraph V) (u : V) :
    IsReticulationParent D u = (∃ r : V, IsReticulationNode D r ∧ D.Adj u r) := rfl
/-- Characterization of `IsReticulationParent`. -/
@[simp, grind =] theorem isReticulationParent_iff {D : Digraph V} {u : V} :
    IsReticulationParent D u ↔ ∃ r : V, IsReticulationNode D r ∧ D.Adj u r := .rfl

/-- Finite type instance on `{v : V // IsReticulationNode D v}`. -/
noncomputable instance instFintypeIsReticulationNode (D : Digraph V) :
    Fintype {v : V // IsReticulationNode D v} := by classical exact Subtype.fintype _
/-- Finite type instance on `{v : V // IsReticulationParent D v}`. -/
noncomputable instance instFintypeIsReticulationParent (D : Digraph V) :
    Fintype {v : V // IsReticulationParent D v} := by classical exact Subtype.fintype _

end ReticulationParent

namespace IsOneComponentTreeChildDAG
variable {V : Type*} [Fintype V] {D : Digraph V} {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V}

/-! ### Part 1: Reticulation Leaves, Reticulation Parents, and Tree Leaves -/

/-- Every reticulation node `r` in a one-component tree-child DAG has a unique leaf label
`x : Finset.Icc 1 n` such that `D.Adj r (leaf x)`. -/
theorem existsUnique_retLeaf (h : IsOneComponentTreeChildDAG D n k leaf)
    {r : V} (hr : IsReticulationNode D r) : ∃! x : Finset.Icc 1 n, D.Adj r (leaf x) := by
  obtain ⟨w, ⟨hrw, hw_leaf⟩, hw_uniq⟩ := h.existsUnique_leaf_of_isReticulationNode hr
  have hw_range : w ∈ Set.range leaf := by rwa [h.1.range_leaf]
  obtain ⟨x, rfl⟩ := hw_range
  refine ⟨x, hrw, fun y hy ↦ leaf.injective (hw_uniq (leaf y) ⟨hy, h.1.isLeafNode_leaf y⟩)⟩

/-- The unique leaf label `h.retLeaf r : Finset.Icc 1 n` below a reticulation node
`r : {v : V // IsReticulationNode D v}`. -/
noncomputable def retLeaf (h : IsOneComponentTreeChildDAG D n k leaf)
    (r : {v : V // IsReticulationNode D v}) : Finset.Icc 1 n :=
  (h.existsUnique_retLeaf r.2).choose
/-- Definitional unfolding of `IsOneComponentTreeChildDAG.retLeaf`. -/
lemma retLeaf_def (h : IsOneComponentTreeChildDAG D n k leaf)
    (r : {v : V // IsReticulationNode D v}) :
    h.retLeaf r = (h.existsUnique_retLeaf r.2).choose := rfl
/-- Every reticulation node `r` is adjacent to the labeled leaf `leaf (h.retLeaf r)`. -/
theorem adj_leaf_retLeaf (h : IsOneComponentTreeChildDAG D n k leaf)
    (r : {v : V // IsReticulationNode D v}) : D.Adj r.1 (leaf (h.retLeaf r)) :=
  (h.existsUnique_retLeaf r.2).choose_spec.1

/-- Characterization of `h.retLeaf r`: `h.retLeaf r = x` if and only if `D.Adj r.1 (leaf x)`. -/
theorem retLeaf_eq_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {r : {v : V // IsReticulationNode D v}} {x : Finset.Icc 1 n} :
    h.retLeaf r = x ↔ D.Adj r.1 (leaf x) :=
  ⟨fun hx ↦ hx ▸ h.adj_leaf_retLeaf r,
    fun hx ↦ ((h.existsUnique_retLeaf r.2).choose_spec.2 x hx).symm⟩
/-- Any vertex adjacent to a reticulation node `r` equals `leaf (h.retLeaf r)`. -/
theorem eq_leaf_retLeaf_of_adj (h : IsOneComponentTreeChildDAG D n k leaf)
    (r : {v : V // IsReticulationNode D v}) {w : V} (hrw : D.Adj r.1 w) :
    w = leaf (h.retLeaf r) :=
  eq_of_outDegree_le_one (by rw [r.2.2]) hrw (h.adj_leaf_retLeaf r)
/-- Distinct reticulation nodes have distinct leaf children (`h.retLeaf` is injective), because
every leaf node has indegree `1`. -/
theorem retLeaf_injective (h : IsOneComponentTreeChildDAG D n k leaf) :
    Function.Injective h.retLeaf := by
  intro r₁ r₂ heq; ext
  have h₁ : D.Adj r₁.1 (leaf (h.retLeaf r₁)) := h.adj_leaf_retLeaf r₁
  have h₂ : D.Adj r₂.1 (leaf (h.retLeaf r₁)) := heq ▸ h.adj_leaf_retLeaf r₂
  have hleaf : IsLeafNode D (leaf (h.retLeaf r₁)) := h.1.isLeafNode_leaf (h.retLeaf r₁)
  exact eq_of_inDegree_le_one (by rw [hleaf.1]) h₁ h₂
/-- Embedding of the reticulation nodes `{v : V // IsReticulationNode D v}` into the leaf labels
`Finset.Icc 1 n` sending each reticulation node to its unique leaf child. -/
noncomputable def retLeafEmbedding (h : IsOneComponentTreeChildDAG D n k leaf) :
    {v : V // IsReticulationNode D v} ↪ Finset.Icc 1 n where
  toFun := h.retLeaf
  inj' := h.retLeaf_injective
/-- Evaluating `h.retLeafEmbedding` at `r` gives `h.retLeaf r`. -/
@[simp] theorem retLeafEmbedding_apply (h : IsOneComponentTreeChildDAG D n k leaf)
    (r : {v : V // IsReticulationNode D v}) : h.retLeafEmbedding r = h.retLeaf r := rfl
/-- The finite set of reticulation leaf labels in `Finset.Icc 1 n` (leaves directly below a
reticulation node). -/
noncomputable def retLeafFinset (h : IsOneComponentTreeChildDAG D n k leaf) :
    Finset (Finset.Icc 1 n) := by classical exact Finset.univ.map h.retLeafEmbedding
/-- A leaf label `x : Finset.Icc 1 n` belongs to `h.retLeafFinset` if and only if it equals
`h.retLeaf r` for some reticulation node `r`. -/
theorem mem_retLeafFinset_iff_exists_retLeaf (h : IsOneComponentTreeChildDAG D n k leaf)
    {x : Finset.Icc 1 n} :
    x ∈ h.retLeafFinset ↔ ∃ r : {v : V // IsReticulationNode D v}, h.retLeaf r = x := by
  classical simp [retLeafFinset]
/-- A leaf label `x : Finset.Icc 1 n` belongs to `h.retLeafFinset` if and only if `leaf x` is a
child of some reticulation node. -/
@[simp, grind =] theorem mem_retLeafFinset_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {x : Finset.Icc 1 n} :
    x ∈ h.retLeafFinset ↔ ∃ r : V, IsReticulationNode D r ∧ D.Adj r (leaf x) := by
  rw [h.mem_retLeafFinset_iff_exists_retLeaf]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, h.retLeaf_eq_iff.mp hr⟩, fun ⟨r, hr, hadj⟩ ↦ ?_⟩
  exact ⟨⟨r, hr⟩, h.retLeaf_eq_iff.mpr hadj⟩
/-- For every reticulation node `r`, `h.retLeaf r ∈ h.retLeafFinset`. -/
theorem retLeaf_mem_retLeafFinset (h : IsOneComponentTreeChildDAG D n k leaf)
    (r : {v : V // IsReticulationNode D v}) : h.retLeaf r ∈ h.retLeafFinset :=
  h.mem_retLeafFinset_iff_exists_retLeaf.mpr ⟨r, rfl⟩
/-- The number of reticulation nodes `{v : V // IsReticulationNode D v}` as a `Fintype.card` equals
`k`. -/
theorem card_reticulationNodes (h : IsOneComponentTreeChildDAG D n k leaf) :
    Fintype.card {v : V // IsReticulationNode D v} = k := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  simpa using h.1.ncard_isReticulationNode
/-- The set `h.retLeafFinset` of reticulation leaf labels has cardinality `k`. -/
@[simp] theorem card_retLeafFinset (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.retLeafFinset.card = k := by
  classical rw [retLeafFinset, Finset.card_map, Finset.card_univ, h.card_reticulationNodes]
/-- Canonical bijection from the reticulation nodes `{v : V // IsReticulationNode D v}` onto the
`k`-element set `h.retLeafFinset` of reticulation leaf labels. -/
noncomputable def retLeafEquiv (h : IsOneComponentTreeChildDAG D n k leaf) :
    {v : V // IsReticulationNode D v} ≃ h.retLeafFinset :=
  Equiv.ofBijective (fun r ↦ ⟨h.retLeaf r, h.retLeaf_mem_retLeafFinset r⟩)
    ⟨fun _ _ heq ↦ h.retLeaf_injective (Subtype.ext_iff.mp heq),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨r, rfl⟩ := h.mem_retLeafFinset_iff_exists_retLeaf.mp hx; exact ⟨r, rfl⟩⟩
/-- Evaluating `h.retLeafEquiv` at `r` gives `h.retLeaf r`. -/
@[simp] theorem retLeafEquiv_apply_coe (h : IsOneComponentTreeChildDAG D n k leaf)
    (r : {v : V // IsReticulationNode D v}) :
    (h.retLeafEquiv r : Finset.Icc 1 n) = h.retLeaf r := rfl
/-- Every reticulation parent `u` has a unique reticulation child. -/
theorem existsUnique_retChild (h : IsOneComponentTreeChildDAG D n k leaf)
    {u : V} (hu : IsReticulationParent D u) :
    ∃! r : {v : V // IsReticulationNode D v}, D.Adj u r.1 := by
  obtain ⟨r, hr, hur⟩ := hu
  exact ⟨⟨r, hr⟩, hur, fun r' hr' ↦ Subtype.ext (h.adj_isReticulationNode_unique r'.2 hr hr' hur)⟩
/-- The unique reticulation child `h.retChild u` of a reticulation parent
`u : {v : V // IsReticulationParent D v}`. -/
noncomputable def retChild (h : IsOneComponentTreeChildDAG D n k leaf)
    (u : {v : V // IsReticulationParent D v}) : {v : V // IsReticulationNode D v} :=
  (h.existsUnique_retChild u.2).choose
/-- Definitional unfolding of `IsOneComponentTreeChildDAG.retChild`. -/
lemma retChild_def (h : IsOneComponentTreeChildDAG D n k leaf)
    (u : {v : V // IsReticulationParent D v}) :
    h.retChild u = (h.existsUnique_retChild u.2).choose := rfl
/-- Every reticulation parent `u` is adjacent to its unique reticulation child `h.retChild u`. -/
theorem adj_retChild (h : IsOneComponentTreeChildDAG D n k leaf)
    (u : {v : V // IsReticulationParent D v}) : D.Adj u.1 (h.retChild u).1 :=
  (h.existsUnique_retChild u.2).choose_spec.1
/-- Characterization of `h.retChild u`: `h.retChild u = r` if and only if `D.Adj u.1 r.1`. -/
theorem retChild_eq_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {u : {v : V // IsReticulationParent D v}} {r : {v : V // IsReticulationNode D v}} :
    h.retChild u = r ↔ D.Adj u.1 r.1 :=
  ⟨fun hr ↦ hr ▸ h.adj_retChild u,
    fun hr ↦ ((h.existsUnique_retChild u.2).choose_spec.2 r hr).symm⟩
/-- The reticulation leaf label inherited by a reticulation parent `u` in Section 2 (line 150) upon
removing the reticulation nodes and their leaves. -/
noncomputable def retParentLabel (h : IsOneComponentTreeChildDAG D n k leaf)
    (u : {v : V // IsReticulationParent D v}) : Finset.Icc 1 n :=
  h.retLeaf (h.retChild u)
/-- Definitional unfolding of `IsOneComponentTreeChildDAG.retParentLabel`. -/
lemma retParentLabel_def (h : IsOneComponentTreeChildDAG D n k leaf)
    (u : {v : V // IsReticulationParent D v}) :
    h.retParentLabel u = h.retLeaf (h.retChild u) := rfl
/-- The finite set of non-reticulation leaf labels (tree leaves remaining in $T$ after deleting
reticulation nodes and their leaves). -/
noncomputable def treeLeafFinset (h : IsOneComponentTreeChildDAG D n k leaf) :
    Finset (Finset.Icc 1 n) :=
  Finset.univ \ h.retLeafFinset
/-- Definitional unfolding of `IsOneComponentTreeChildDAG.treeLeafFinset`. -/
lemma treeLeafFinset_def (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.treeLeafFinset = Finset.univ \ h.retLeafFinset := rfl
/-- A leaf label `x : Finset.Icc 1 n` belongs to `h.treeLeafFinset` if and only if `x` is not in
`h.retLeafFinset`. -/
@[simp] theorem mem_treeLeafFinset_iff_not_mem_retLeafFinset
    (h : IsOneComponentTreeChildDAG D n k leaf) {x : Finset.Icc 1 n} :
    x ∈ h.treeLeafFinset ↔ x ∉ h.retLeafFinset := by simp [treeLeafFinset]
/-- A leaf label `x : Finset.Icc 1 n` belongs to `h.treeLeafFinset` if and only if `leaf x` is not
a child of any reticulation node. -/
@[grind =] theorem mem_treeLeafFinset_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {x : Finset.Icc 1 n} :
    x ∈ h.treeLeafFinset ↔ ¬ ∃ r : V, IsReticulationNode D r ∧ D.Adj r (leaf x) := by
  rw [h.mem_treeLeafFinset_iff_not_mem_retLeafFinset, h.mem_retLeafFinset_iff]
/-- The set `h.treeLeafFinset` of non-reticulation leaf labels has cardinality `n - k`. -/
@[simp] theorem card_treeLeafFinset (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.treeLeafFinset.card = n - k := by
  have h1 : 1 ≤ n := h.1.one_le_leaves
  have hcard_univ : (Finset.univ : Finset (Finset.Icc 1 n)).card = n := by
    rw [Finset.card_univ, Fintype.card_coe, Nat.card_Icc]; omega
  rw [treeLeafFinset, Finset.card_sdiff, Finset.inter_univ, hcard_univ, h.card_retLeafFinset]
/-- In any one-component tree-child DAG, there is at least one tree leaf
(`h.treeLeafFinset.Nonempty`), since `k + 1 ≤ n`. -/
theorem treeLeafFinset_nonempty (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.treeLeafFinset.Nonempty := by
  rw [← Finset.card_pos, h.card_treeLeafFinset]
  have := h.1.reticulations_add_one_le; omega

/-! ### Part 2: Induced Tree $T$ After Removing Reticulation Nodes and Reticulation Leaves -/

/-- A vertex `v : V` belongs to the tree $T$ obtained by removing reticulation nodes and the leaves
below them (Section 2, line 149) if `v` is neither a reticulation node nor a child of a
reticulation node. -/
def IsTreeVert (_h : IsOneComponentTreeChildDAG D n k leaf) (v : V) : Prop :=
  ¬ IsReticulationNode D v ∧ ¬ (∃ r : V, IsReticulationNode D r ∧ D.Adj r v)
/-- Definitional unfolding of `IsOneComponentTreeChildDAG.IsTreeVert`. -/
lemma isTreeVert_def (h : IsOneComponentTreeChildDAG D n k leaf) (v : V) :
    h.IsTreeVert v =
      (¬ IsReticulationNode D v ∧ ¬ (∃ r : V, IsReticulationNode D r ∧ D.Adj r v)) := rfl
/-- Characterization of `IsOneComponentTreeChildDAG.IsTreeVert`. -/
@[simp, grind =] theorem isTreeVert_iff (h : IsOneComponentTreeChildDAG D n k leaf) {v : V} :
    h.IsTreeVert v ↔
      ¬ IsReticulationNode D v ∧ ¬ (∃ r : V, IsReticulationNode D r ∧ D.Adj r v) := .rfl

/-- Finite type instance on `{v : V // h.IsTreeVert v}`. -/
noncomputable instance instFintypeIsTreeVert (h : IsOneComponentTreeChildDAG D n k leaf) :
    Fintype {v : V // h.IsTreeVert v} := by classical exact Subtype.fintype _

/-- Every root node of `D` satisfies `h.IsTreeVert`. -/
theorem isTreeVert_of_isRootNode (h : IsOneComponentTreeChildDAG D n k leaf) {v : V}
    (hv : IsRootNode D v) : h.IsTreeVert v :=
  ⟨fun hret ↦ by have := hv.1; have := hret.1; omega, fun ⟨r, hr⟩ ↦ hv.isSource r hr.2⟩
/-- The unique root `h.1.root` satisfies `h.IsTreeVert`. -/
theorem isTreeVert_root (h : IsOneComponentTreeChildDAG D n k leaf) : h.IsTreeVert h.1.root :=
  h.isTreeVert_of_isRootNode h.1.isRootNode_root
/-- Every tree node of `D` satisfies `h.IsTreeVert`. -/
theorem isTreeVert_of_isTreeNode (h : IsOneComponentTreeChildDAG D n k leaf) {v : V}
    (hv : IsTreeNode D v) : h.IsTreeVert v := by
  refine ⟨fun hret ↦ by have := hv.1; have := hret.1; omega, fun ⟨r, hr⟩ ↦ ?_⟩
  have hleaf : IsLeafNode D v := h.isLeafNode_of_isReticulationNode_of_adj hr.1 hr.2
  have := hv.2; have := hleaf.2; omega
/-- Every reticulation parent of `D` satisfies `h.IsTreeVert`. -/
theorem isTreeVert_of_isReticulationParent (h : IsOneComponentTreeChildDAG D n k leaf) {u : V}
    (hu : IsReticulationParent D u) : h.IsTreeVert u := by
  obtain ⟨r, hr, hur⟩ := hu
  exact h.isTreeVert_of_isTreeNode (h.isTreeNode_of_adj_isReticulationNode hr hur)
/-- A labeled leaf `leaf x` satisfies `h.IsTreeVert (leaf x)` if and only if
`x ∈ h.treeLeafFinset`. -/
theorem isTreeVert_leaf_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {x : Finset.Icc 1 n} : h.IsTreeVert (leaf x) ↔ x ∈ h.treeLeafFinset := by
  rw [isTreeVert_iff, h.mem_treeLeafFinset_iff, and_iff_right]
  intro hret; have hleaf := h.1.isLeafNode_leaf x; have := hleaf.1; have := hret.1; omega
/-- **In-neighbor closure of `IsTreeVert`**: every in-neighbor in `D` of a tree vertex `v` is also
a tree vertex. -/
theorem isTreeVert_of_adj (h : IsOneComponentTreeChildDAG D n k leaf) {u v : V}
    (hv : h.IsTreeVert v) (huv : D.Adj u v) : h.IsTreeVert u :=
  ⟨fun hu_ret ↦ hv.2 ⟨u, hu_ret, huv⟩,
    fun ⟨_, hr⟩ ↦ (h.isLeafNode_of_isReticulationNode_of_adj hr.1 hr.2).isSink v huv⟩

/-- Every ancestor in `D` of a tree vertex `v` is also a tree vertex. -/
theorem isTreeVert_of_reflTransGen (h : IsOneComponentTreeChildDAG D n k leaf) {u v : V}
    (hv : h.IsTreeVert v) (huv : ReflTransGen D.Adj u v) : h.IsTreeVert u := by
  induction huv with
  | refl => exact hv
  | tail _ hadj ih => exact ih (h.isTreeVert_of_adj hv hadj)

/-- **Out-neighbor characterization of `IsTreeVert`**: if `v` is a tree vertex and `D.Adj v w`,
then `w` is a tree vertex if and only if `w` is not a reticulation node. -/
theorem isTreeVert_iff_not_isReticulationNode_of_adj (h : IsOneComponentTreeChildDAG D n k leaf)
    {v w : V} (hv : h.IsTreeVert v) (hvw : D.Adj v w) :
    h.IsTreeVert w ↔ ¬ IsReticulationNode D w := by
  refine ⟨fun hw ↦ hw.1, fun hw_not_ret ↦ ⟨hw_not_ret, fun ⟨r, hr, hrw⟩ ↦ ?_⟩⟩
  have hleaf : IsLeafNode D w := h.isLeafNode_of_isReticulationNode_of_adj hr hrw
  exact hv.1 (eq_of_inDegree_le_one (by rw [hleaf.1]) hvw hrw ▸ hr)

/-- The set of vertices excluded from `h.IsTreeVert` has cardinality `2 * k` (consisting of the `k`
reticulation nodes and their `k` leaf children). -/
theorem ncard_not_isTreeVert (h : IsOneComponentTreeChildDAG D n k leaf) :
    {v : V | ¬ h.IsTreeVert v}.ncard = 2 * k := by
  have hpart : {v : V | ¬ h.IsTreeVert v} =
      {v : V | IsReticulationNode D v} ∪ (leaf '' (h.retLeafFinset : Set (Finset.Icc 1 n))) := by
    ext v
    simp only [Set.mem_ofPred_eq, isTreeVert_iff, not_and_or, not_not, Set.mem_union,
      Set.mem_image, Finset.mem_coe, h.mem_retLeafFinset_iff]
    refine ⟨?_, ?_⟩
    · rintro (hret | ⟨r, hr, hrv⟩)
      · exact .inl hret
      · have hleaf : IsLeafNode D v := h.isLeafNode_of_isReticulationNode_of_adj hr hrv
        have hrange : v ∈ Set.range leaf := by rwa [h.1.range_leaf]
        obtain ⟨x, rfl⟩ := hrange
        exact .inr ⟨x, ⟨r, hr, hrv⟩, rfl⟩
    · rintro (hret | ⟨x, ⟨r, hr, hrx⟩, rfl⟩)
      · exact .inl hret
      · exact .inr ⟨r, hr, hrx⟩
  have hdisj : Disjoint {v : V | IsReticulationNode D v}
      (leaf '' (h.retLeafFinset : Set (Finset.Icc 1 n))) := by
    rw [Set.disjoint_left]
    rintro v hret ⟨x, -, rfl⟩
    have hleaf := h.1.isLeafNode_leaf x; have := hret.1; have := hleaf.1; omega
  rw [hpart, Set.ncard_union_eq hdisj, h.1.ncard_isReticulationNode,
    Set.ncard_image_of_injective _ leaf.injective, Set.ncard_coe_finset, h.card_retLeafFinset,
    two_mul]

/-- The set of tree vertices `{v : V | h.IsTreeVert v}` has cardinality `2 * n`. -/
theorem ncard_isTreeVert (h : IsOneComponentTreeChildDAG D n k leaf) :
    {v : V | h.IsTreeVert v}.ncard = 2 * n := by
  have hcompl : {v : V | ¬ h.IsTreeVert v}.ncard + {v : V | h.IsTreeVert v}.ncard =
      Fintype.card V := by
    change {v : V | h.IsTreeVert v}ᶜ.ncard + {v : V | h.IsTreeVert v}.ncard = Fintype.card V
    rw [Set.ncard_compl_add_ncard, Nat.card_eq_fintype_card]
  rw [h.ncard_not_isTreeVert, h.1.card_verts] at hcompl; omega

/-- The subtype `{v : V // h.IsTreeVert v}` of vertices of $T$ has `Fintype.card = 2 * n`. -/
theorem card_treeVert (h : IsOneComponentTreeChildDAG D n k leaf) :
    Fintype.card {v : V // h.IsTreeVert v} = 2 * n := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  simpa using h.ncard_isTreeVert

/-- The induced subdigraph $T$ on `{v : V // h.IsTreeVert v}` obtained by removing all reticulation
nodes, their incoming and outgoing arcs, and the leaves below them (Section 2, line 149). -/
def removedReticulationTree (h : IsOneComponentTreeChildDAG D n k leaf) :
    Digraph {v : V // h.IsTreeVert v} :=
  D.induce {v : V | h.IsTreeVert v}
/-- Definitional unfolding of `IsOneComponentTreeChildDAG.removedReticulationTree`. -/
lemma removedReticulationTree_def (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.removedReticulationTree = D.induce {v : V | h.IsTreeVert v} := rfl
/-- Adjacency in `h.removedReticulationTree` is adjacency in `D` of the underlying vertices. -/
@[simp, grind =] theorem removedReticulationTree_adj (h : IsOneComponentTreeChildDAG D n k leaf)
    {u v : {v : V // h.IsTreeVert v}} :
    h.removedReticulationTree.Adj u v ↔ D.Adj u.1 v.1 := induce_adj

/-- The root vertex `h.treeRoot` of `h.removedReticulationTree`. -/
noncomputable def treeRoot (h : IsOneComponentTreeChildDAG D n k leaf) :
    {v : V // h.IsTreeVert v} := ⟨h.1.root, h.isTreeVert_root⟩
/-- The underlying vertex of `h.treeRoot` in `V` is `h.1.root`. -/
@[simp] theorem treeRoot_coe (h : IsOneComponentTreeChildDAG D n k leaf) :
    (h.treeRoot : V) = h.1.root := rfl

/-- For every tree vertex `v : {v : V // h.IsTreeVert v}`, its indegree in
`h.removedReticulationTree` equals its indegree in `D`, because every in-neighbor of `v.1` in `D`
is automatically a tree vertex. -/
@[simp] theorem inDegree_removedReticulationTree (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    h.removedReticulationTree.inDegree v = D.inDegree v.1 := by
  rw [inDegree_def, inDegree_def]
  have himg : Subtype.val '' (h.removedReticulationTree.inNeighborSet v) = D.inNeighborSet v.1 := by
    ext u
    simp only [Set.mem_image, Subtype.exists, mem_inNeighborSet_iff, removedReticulationTree_adj]
    exact ⟨fun ⟨_, _, hadj, rfl⟩ ↦ hadj, fun hadj ↦ ⟨u, h.isTreeVert_of_adj v.2 hadj, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Every vertex in `h.removedReticulationTree` has indegree at most `1`. -/
theorem inDegree_removedReticulationTree_le_one (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) : h.removedReticulationTree.inDegree v ≤ 1 := by
  rw [h.inDegree_removedReticulationTree]; exact h.1.inDegree_le_one_of_not_isReticulationNode v.2.1
/-- The induced subdigraph `h.removedReticulationTree` is acyclic. -/
theorem isAcyclic_removedReticulationTree (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.removedReticulationTree.IsAcyclic :=
  h.1.isAcyclic.induce {v : V | h.IsTreeVert v}
/-- **Tree reduction theorem (Section 2, line 149)**: removing the reticulation nodes and their
leaf children from a one-component tree-child DAG yields an out-forest
`h.removedReticulationTree.IsOutForest`. -/
theorem isOutForest_removedReticulationTree (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.removedReticulationTree.IsOutForest :=
  isOutForest_iff_isAcyclic_and_inDegree_le_one.mpr
    ⟨h.isAcyclic_removedReticulationTree, h.inDegree_removedReticulationTree_le_one⟩
/-- In `h.removedReticulationTree`, a vertex has indegree `0` if and only if it is `h.treeRoot`. -/
theorem inDegree_removedReticulationTree_eq_zero_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} :
    h.removedReticulationTree.inDegree v = 0 ↔ v = h.treeRoot := by
  rw [h.inDegree_removedReticulationTree, h.1.inDegree_eq_zero_iff_eq_root, Subtype.ext_iff,
    treeRoot_coe]
/-- In `h.removedReticulationTree`, a vertex has indegree `1` if and only if it is not
`h.treeRoot`. -/
theorem inDegree_removedReticulationTree_eq_one_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} :
    h.removedReticulationTree.inDegree v = 1 ↔ v ≠ h.treeRoot := by
  have hle := h.inDegree_removedReticulationTree_le_one v
  rw [ne_eq, ← h.inDegree_removedReticulationTree_eq_zero_iff]; omega
/-- A vertex of `h.removedReticulationTree` is a source if and only if it equals `h.treeRoot`. -/
@[simp] theorem isSource_removedReticulationTree_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} :
    h.removedReticulationTree.IsSource v ↔ v = h.treeRoot :=
  isSource_iff_inDegree_eq_zero.trans h.inDegree_removedReticulationTree_eq_zero_iff
/-- The root set (`rootSet`) of `h.removedReticulationTree` is the singleton `{h.treeRoot}`. -/
@[simp] theorem rootSet_removedReticulationTree (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.removedReticulationTree.rootSet = {h.treeRoot} := by
  ext v; exact h.isSource_removedReticulationTree_iff
/-- For every tree vertex `v : {v : V // h.IsTreeVert v}`, its out-neighbors in
`h.removedReticulationTree` map via `Subtype.val` onto the non-reticulation out-neighbors of `v.1`
in `D`. -/
theorem image_outNeighborSet_removedReticulationTree (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    Subtype.val '' (h.removedReticulationTree.outNeighborSet v) =
      {w : V | D.Adj v.1 w ∧ ¬ IsReticulationNode D w} := by
  ext w
  simp only [Set.mem_image, Subtype.exists, mem_outNeighborSet_iff, removedReticulationTree_adj,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, htree, hadj, rfl⟩ ↦ ⟨hadj, htree.1⟩, fun ⟨hadj, hnot_ret⟩ ↦ ?_⟩
  exact ⟨w, (h.isTreeVert_iff_not_isReticulationNode_of_adj v.2 hadj).mpr hnot_ret, hadj, rfl⟩
/-- For every tree vertex `v : {v : V // h.IsTreeVert v}`, its outdegree in
`h.removedReticulationTree` plus the number of its reticulation children in `D` equals
`D.outDegree v.1`. -/
theorem outDegree_removedReticulationTree_add_reticulationChildren
    (h : IsOneComponentTreeChildDAG D n k leaf) (v : {v : V // h.IsTreeVert v}) :
    h.removedReticulationTree.outDegree v +
      {w : V | D.Adj v.1 w ∧ IsReticulationNode D w}.ncard = D.outDegree v.1 := by
  rw [outDegree_def, outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    h.image_outNeighborSet_removedReticulationTree]
  have hunion : {w : V | D.Adj v.1 w ∧ ¬ IsReticulationNode D w} ∪
      {w : V | D.Adj v.1 w ∧ IsReticulationNode D w} = D.outNeighborSet v.1 := by
    ext w; simp only [Set.mem_union, Set.mem_ofPred_eq, mem_outNeighborSet_iff]; tauto
  have hdisj : Disjoint {w : V | D.Adj v.1 w ∧ ¬ IsReticulationNode D w}
      {w : V | D.Adj v.1 w ∧ IsReticulationNode D w} := by
    rw [Set.disjoint_left]; rintro w ⟨-, h1⟩ ⟨-, h2⟩; exact h1 h2
  rw [← Set.ncard_union_eq hdisj, hunion]
/-- If `v.1` is not a reticulation parent, then its outdegree in `h.removedReticulationTree` equals
`D.outDegree v.1`. -/
theorem outDegree_removedReticulationTree_of_not_isReticulationParent
    (h : IsOneComponentTreeChildDAG D n k leaf) {v : {v : V // h.IsTreeVert v}}
    (hnp : ¬ IsReticulationParent D v.1) :
    h.removedReticulationTree.outDegree v = D.outDegree v.1 := by
  have hempty : {w : V | D.Adj v.1 w ∧ IsReticulationNode D w} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro w ⟨hadj, hret⟩; exact hnp ⟨w, hret, hadj⟩
  have hadd := h.outDegree_removedReticulationTree_add_reticulationChildren v
  rw [hempty, Set.ncard_empty, add_zero] at hadd; exact hadd
/-- If `v.1` is a reticulation parent, then its outdegree in `h.removedReticulationTree` is `1`. -/
theorem outDegree_removedReticulationTree_of_isReticulationParent
    (h : IsOneComponentTreeChildDAG D n k leaf) {v : {v : V // h.IsTreeVert v}}
    (hp : IsReticulationParent D v.1) :
    h.removedReticulationTree.outDegree v = 1 := by
  obtain ⟨r, hr, hvr⟩ := hp
  have htree : IsTreeNode D v.1 := h.isTreeNode_of_adj_isReticulationNode hr hvr
  have hsing : {w : V | D.Adj v.1 w ∧ IsReticulationNode D w} = {r} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hvw, hw⟩ ↦ h.adj_isReticulationNode_unique hw hr hvw hvr,
      fun heq ↦ heq ▸ ⟨hvr, hr⟩⟩
  have hadd := h.outDegree_removedReticulationTree_add_reticulationChildren v
  rw [hsing, Set.ncard_singleton, htree.2] at hadd; omega
/-- The root `h.treeRoot` is not a reticulation parent in `D`. -/
theorem not_isReticulationParent_root (h : IsOneComponentTreeChildDAG D n k leaf) :
    ¬ IsReticulationParent D h.1.root := by
  rintro ⟨r, hr, hadj⟩
  have htree := h.isTreeNode_of_adj_isReticulationNode hr hadj
  have hroot := h.1.isRootNode_root; have := htree.1; have := hroot.1; omega
/-- The root `h.treeRoot` has outdegree `1` in `h.removedReticulationTree`. -/
@[simp] theorem outDegree_removedReticulationTree_treeRoot
    (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.removedReticulationTree.outDegree h.treeRoot = 1 := by
  rw [h.outDegree_removedReticulationTree_of_not_isReticulationParent
    h.not_isReticulationParent_root]
  exact h.1.isRootNode_root.2
/-- The root `h.treeRoot` is a root node (`inDegree = 0 ∧ outDegree = 1`) of
`h.removedReticulationTree`. -/
theorem isRootNode_removedReticulationTree_treeRoot (h : IsOneComponentTreeChildDAG D n k leaf) :
    IsRootNode h.removedReticulationTree h.treeRoot :=
  ⟨h.inDegree_removedReticulationTree_eq_zero_iff.mpr rfl,
    h.outDegree_removedReticulationTree_treeRoot⟩
/-- A vertex `v` of `h.removedReticulationTree` has outdegree `0` if and only if `v.1` is a leaf
node of `D`. -/
theorem outDegree_removedReticulationTree_eq_zero_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} :
    h.removedReticulationTree.outDegree v = 0 ↔ IsLeafNode D v.1 := by
  refine ⟨fun h0 ↦ ?_, fun hleaf ↦ ?_⟩
  · by_contra hnot_leaf
    obtain ⟨w, hvw, hw_not_ret⟩ := h.1.treeChild hnot_leaf
    have hw_tree : h.IsTreeVert w :=
      (h.isTreeVert_iff_not_isReticulationNode_of_adj v.2 hvw).mpr hw_not_ret
    exact (outDegree_eq_zero_iff.mp h0) ⟨w, hw_tree⟩ (h.removedReticulationTree_adj.mpr hvw)
  · have hnp : ¬ IsReticulationParent D v.1 := fun ⟨r, hr⟩ ↦ hleaf.isSink r hr.2
    rw [h.outDegree_removedReticulationTree_of_not_isReticulationParent hnp, hleaf.2]
/-- A vertex `v` of `h.removedReticulationTree` is a sink if and only if `v.1` is a leaf node of
`D`. -/
@[simp] theorem isSink_removedReticulationTree_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} :
    h.removedReticulationTree.IsSink v ↔ IsLeafNode D v.1 :=
  isSink_iff_outDegree_eq_zero.trans h.outDegree_removedReticulationTree_eq_zero_iff
/-- A vertex `v` of `h.removedReticulationTree` is a leaf node (`inDegree = 1 ∧ outDegree = 0`) if
and only if `v.1` is a leaf node of `D`. -/
theorem isLeafNode_removedReticulationTree_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} :
    IsLeafNode h.removedReticulationTree v ↔ IsLeafNode D v.1 := by
  rw [isLeafNode_iff, h.inDegree_removedReticulationTree,
    h.outDegree_removedReticulationTree_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
/-- Canonical embedding of the non-reticulation leaf labels `h.treeLeafFinset` into the vertices
`{v : V // h.IsTreeVert v}` of `h.removedReticulationTree`. -/
def treeLeafEmbedding (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.treeLeafFinset ↪ {v : V // h.IsTreeVert v} where
  toFun x := ⟨leaf x.1, h.isTreeVert_leaf_iff.mpr x.2⟩
  inj' _ _ heq := Subtype.ext (leaf.injective (Subtype.ext_iff.mp heq))
/-- The range of `h.treeLeafEmbedding` is the set of leaves (sinks) of
`h.removedReticulationTree`. -/
theorem range_treeLeafEmbedding (h : IsOneComponentTreeChildDAG D n k leaf) :
    Set.range h.treeLeafEmbedding = h.removedReticulationTree.leafSet := by
  ext v; simp only [Set.mem_range, mem_leafSet_iff, h.isSink_removedReticulationTree_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ h.1.isLeafNode_leaf x.1, fun hleaf ↦ ?_⟩
  have hrange : v.1 ∈ Set.range leaf := by rwa [h.1.range_leaf]
  obtain ⟨x, hx⟩ := hrange
  exact ⟨⟨x, h.isTreeVert_leaf_iff.mp (hx ▸ v.2)⟩, Subtype.ext hx⟩
/-- The induced tree `h.removedReticulationTree` has exactly `n - k` leaves (sinks). -/
@[simp] theorem leafCount_removedReticulationTree (h : IsOneComponentTreeChildDAG D n k leaf) :
    h.removedReticulationTree.leafCount = n - k := by
  rw [leafCount_def, ← h.range_treeLeafEmbedding,
    Set.ncard_range_of_injective h.treeLeafEmbedding.injective,
    Nat.card_eq_fintype_card, Fintype.card_coe, h.card_treeLeafFinset]
/-- A vertex `v` of `h.removedReticulationTree` is a unary internal node
(`inDegree = 1 ∧ outDegree = 1`) if and only if `v.1` is a reticulation parent in `D`. -/
theorem inDegree_removedReticulationTree_eq_one_and_outDegree_eq_one_iff
    (h : IsOneComponentTreeChildDAG D n k leaf) {v : {v : V // h.IsTreeVert v}} :
    (h.removedReticulationTree.inDegree v = 1 ∧ h.removedReticulationTree.outDegree v = 1) ↔
      IsReticulationParent D v.1 := by
  refine ⟨fun ⟨hin, hout⟩ ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hnp
    rw [h.inDegree_removedReticulationTree] at hin
    rw [h.outDegree_removedReticulationTree_of_not_isReticulationParent hnp] at hout
    rcases h.1.node_category v.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hret <;>
      first | omega | exact v.2.1 hret
  · rcases hp with ⟨r, hr, hvr⟩
    have htree := h.isTreeNode_of_adj_isReticulationNode hr hvr
    rw [h.inDegree_removedReticulationTree, htree.1]
    exact ⟨rfl, h.outDegree_removedReticulationTree_of_isReticulationParent ⟨r, hr, hvr⟩⟩
/-- The number of unary internal nodes (`inDegree = 1 ∧ outDegree = 1`) in
`h.removedReticulationTree` equals `2 * k`. -/
theorem ncard_unaryInternalNodes_removedReticulationTree
    (h : IsOneComponentTreeChildDAG D n k leaf) :
    {v : {v : V // h.IsTreeVert v} |
      h.removedReticulationTree.inDegree v = 1 ∧
        h.removedReticulationTree.outDegree v = 1}.ncard = 2 * k := by
  have himg : Subtype.val '' {v : {v : V // h.IsTreeVert v} |
      h.removedReticulationTree.inDegree v = 1 ∧
        h.removedReticulationTree.outDegree v = 1} =
      {u : V | ∃ r : V, IsReticulationNode D r ∧ D.Adj u r} := by
    ext u; simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, htree, hdeg, rfl⟩ ↦
      (h.inDegree_removedReticulationTree_eq_one_and_outDegree_eq_one_iff (v := ⟨u, htree⟩)).mp
        hdeg,
      fun hp ↦ ⟨u, h.isTreeVert_of_isReticulationParent hp,
        (h.inDegree_removedReticulationTree_eq_one_and_outDegree_eq_one_iff
          (v := ⟨u, h.isTreeVert_of_isReticulationParent hp⟩)).mpr hp, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, h.ncard_reticulationParents]
/-- If `v.1` is a tree node of `D` that is not a reticulation parent, then `v` has outdegree `2` in
`h.removedReticulationTree`. -/
theorem outDegree_removedReticulationTree_of_isTreeNode_of_not_isReticulationParent
    (h : IsOneComponentTreeChildDAG D n k leaf) {v : {v : V // h.IsTreeVert v}}
    (ht : IsTreeNode D v.1) (hnp : ¬ IsReticulationParent D v.1) :
    h.removedReticulationTree.outDegree v = 2 := by
  rw [h.outDegree_removedReticulationTree_of_not_isReticulationParent hnp, ht.2]
/-- A vertex `v` of `h.removedReticulationTree` is a binary internal node (`IsTreeNode`, i.e.,
`inDegree = 1 ∧ outDegree = 2`) if and only if `v.1` is a tree node of `D` and not a reticulation
parent. -/
theorem isTreeNode_removedReticulationTree_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} :
    IsTreeNode h.removedReticulationTree v ↔ IsTreeNode D v.1 ∧ ¬ IsReticulationParent D v.1 := by
  refine ⟨fun ⟨hin, hout⟩ ↦ ?_, fun ⟨ht, hnp⟩ ↦ ?_⟩
  · have hnp : ¬ IsReticulationParent D v.1 := fun hp ↦ by
      have := h.outDegree_removedReticulationTree_of_isReticulationParent (v := v) hp; omega
    rw [h.inDegree_removedReticulationTree] at hin
    rw [h.outDegree_removedReticulationTree_of_not_isReticulationParent hnp] at hout
    exact ⟨⟨hin, hout⟩, hnp⟩
  · rw [isTreeNode_iff, h.inDegree_removedReticulationTree, ht.1,
      h.outDegree_removedReticulationTree_of_isTreeNode_of_not_isReticulationParent ht hnp]
    exact ⟨rfl, rfl⟩
/-- The number of binary internal nodes (`IsTreeNode`, i.e., `inDegree = 1 ∧ outDegree = 2`) in
`h.removedReticulationTree` equals `n - 1 - k`. -/
theorem ncard_binaryInternalNodes_removedReticulationTree
    (h : IsOneComponentTreeChildDAG D n k leaf) :
    {v : {v : V // h.IsTreeVert v} | IsTreeNode h.removedReticulationTree v}.ncard = n - 1 - k := by
  have himg : Subtype.val ''
      {v : {v : V // h.IsTreeVert v} | IsTreeNode h.removedReticulationTree v} =
      {u : V | IsTreeNode D u ∧ ¬ IsReticulationParent D u} := by
    ext u; simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, htree, htu, rfl⟩ ↦
      (h.isTreeNode_removedReticulationTree_iff (v := ⟨u, htree⟩)).mp htu,
      fun htu ↦ ⟨u, h.isTreeVert_of_isTreeNode htu.1,
        (h.isTreeNode_removedReticulationTree_iff
          (v := ⟨u, h.isTreeVert_of_isTreeNode htu.1⟩)).mpr htu, rfl⟩⟩
  have hunion : {u : V | IsTreeNode D u ∧ ¬ IsReticulationParent D u} ∪
      {u : V | ∃ r : V, IsReticulationNode D r ∧ D.Adj u r} = {u : V | IsTreeNode D u} := by
    ext u; simp only [Set.mem_union, Set.mem_ofPred_eq, isReticulationParent_iff]
    refine ⟨?_, fun htu ↦ ?_⟩
    · rintro (⟨htu, -⟩ | ⟨r, hr, hur⟩)
      · exact htu
      · exact h.isTreeNode_of_adj_isReticulationNode hr hur
    · by_cases hp : ∃ r, IsReticulationNode D r ∧ D.Adj u r
      · exact .inr hp
      · exact .inl ⟨htu, hp⟩
  have hdisj : Disjoint {u : V | IsTreeNode D u ∧ ¬ IsReticulationParent D u}
      {u : V | ∃ r : V, IsReticulationNode D r ∧ D.Adj u r} := by
    rw [Set.disjoint_left]; rintro u ⟨-, hnp⟩ hp; exact hnp hp
  have hsum : {u : V | IsTreeNode D u ∧ ¬ IsReticulationParent D u}.ncard +
      {u : V | ∃ r : V, IsReticulationNode D r ∧ D.Adj u r}.ncard =
      {u : V | IsTreeNode D u}.ncard := by rw [← Set.ncard_union_eq hdisj, hunion]
  rw [h.ncard_reticulationParents, h.1.ncard_isTreeNode] at hsum
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  have hk := h.1.reticulations_add_one_le; omega
/-- Every vertex `v` in `h.removedReticulationTree` is reachable from `h.treeRoot`. -/
theorem reflTransGen_removedReticulationTree_treeRoot (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    ReflTransGen h.removedReticulationTree.Adj h.treeRoot v := by
  obtain ⟨r, hr, hrv⟩ := h.isAcyclic_removedReticulationTree.exists_isSource_reflTransGen v
  rwa [h.isSource_removedReticulationTree_iff.mp hr] at hrv
/-- In `h.removedReticulationTree`, for every vertex `v`, there exists a directed walk from
`h.treeRoot` to `v`. -/
theorem nonempty_arrowWalk_removedReticulationTree_treeRoot
    (h : IsOneComponentTreeChildDAG D n k leaf) (v : {v : V // h.IsTreeVert v}) :
    Nonempty (TauCeti.ArrowWalk h.removedReticulationTree.AdjHom h.treeRoot v) :=
  nonempty_arrowWalk_iff_reflTransGen.mpr (h.reflTransGen_removedReticulationTree_treeRoot v)
/-- In `h.removedReticulationTree`, there is at most one directed walk between any two vertices
`u` and `v`. -/
theorem arrowWalk_removedReticulationTree_subsingleton
    (h : IsOneComponentTreeChildDAG D n k leaf) (u v : {v : V // h.IsTreeVert v}) :
    Subsingleton (TauCeti.ArrowWalk h.removedReticulationTree.AdjHom u v) :=
  h.isOutForest_removedReticulationTree.arrowWalk_subsingleton u v
/-- In `h.removedReticulationTree`, for every vertex `v`, there is a unique directed walk from
`h.treeRoot` to `v`. -/
@[instance_reducible]
noncomputable def uniqueArrowWalkFromTreeRoot (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    Unique (TauCeti.ArrowWalk h.removedReticulationTree.AdjHom h.treeRoot v) :=
  @uniqueOfSubsingleton _ (h.arrowWalk_removedReticulationTree_subsingleton h.treeRoot v)
    (h.nonempty_arrowWalk_removedReticulationTree_treeRoot v).some
/-- Every vertex `v` of `h.removedReticulationTree` (in particular every internal vertex) can reach
at least one tree leaf `x ∈ h.treeLeafFinset` in `h.removedReticulationTree`. -/
theorem exists_treeLeaf_reflTransGen_removedReticulationTree
    (h : IsOneComponentTreeChildDAG D n k leaf) (v : {v : V // h.IsTreeVert v}) :
    ∃ x : h.treeLeafFinset,
      ReflTransGen h.removedReticulationTree.Adj v (h.treeLeafEmbedding x) := by
  obtain ⟨l, hl_sink, hvl⟩ :=
    h.isOutForest_removedReticulationTree.exists_isSink_reflTransGen v
  have hl_mem : l ∈ Set.range h.treeLeafEmbedding := by
    rw [h.range_treeLeafEmbedding]; exact hl_sink
  obtain ⟨x, rfl⟩ := hl_mem; exact ⟨x, hvl⟩

end IsOneComponentTreeChildDAG


/-! ### Part 3: Concrete Running Example from Section 2 (Figures 1–3, $n = 7, k = 2$) -/

section RunningExample72

/-- The 18 vertices ($2n + 2k = 18$ for $n = 7, k = 2$) of the running-example one-component
tree-child DAG from Figure 1(a) and Figure 3(a)–(b) of `arXiv:2110.03842v1`, ordered in topological
order:
- `root`: the unique root node (with child `v_c`);
- `v_c, v_a, v_f, v_e`: the $n - 1 - k = 4$ binary tree nodes (labeled $c, a, f, e$ in Figure 2);
- `u_d1, u_b1, u_b2, u_d2`: the $2k = 4$ reticulation-parent tree nodes (unary nodes in $T$,
  labeled $d, b, b, d$ in Figure 2);
- `r_b, r_d`: the $k = 2$ reticulation nodes (above leaves `6` and `1`);
- `leaf1..leaf7`: the $n = 7$ leaves labeled $1, \ldots, 7$. -/
inductive ExampleOTCVert72 : Type
  | root | v_c | v_a | u_d1 | u_b1 | u_b2 | u_d2 | v_f | v_e | r_b | r_d
  | leaf1 | leaf2 | leaf3 | leaf4 | leaf5 | leaf6 | leaf7
  deriving DecidableEq, Repr

namespace ExampleOTCVert72

/-- Topological index (`0..17`) of each vertex in `ExampleOTCVert72`. -/
def toNat : ExampleOTCVert72 → ℕ
  | .root => 0 | .v_c => 1 | .v_a => 2 | .u_d1 => 3 | .u_b1 => 4 | .u_b2 => 5
  | .u_d2 => 6 | .v_f => 7 | .v_e => 8 | .r_b => 9 | .r_d => 10
  | .leaf1 => 11 | .leaf2 => 12 | .leaf3 => 13 | .leaf4 => 14 | .leaf5 => 15
  | .leaf6 => 16 | .leaf7 => 17
/-- Explicit enumeration of all 18 vertices of `ExampleOTCVert72`. -/
def allList : List ExampleOTCVert72 :=
  [.root, .v_c, .v_a, .u_d1, .u_b1, .u_b2, .u_d2, .v_f, .v_e, .r_b, .r_d,
   .leaf1, .leaf2, .leaf3, .leaf4, .leaf5, .leaf6, .leaf7]
/-- Finite type instance on `ExampleOTCVert72`. -/
instance instFintype : Fintype ExampleOTCVert72 where
  elems := ⟨allList, by decide⟩
  complete := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    decide
/-- `ExampleOTCVert72` has exactly `18` vertices. -/
@[simp] theorem card_eq : Fintype.card ExampleOTCVert72 = 18 := rfl
/-- Boolean adjacency test for the running-example OTC DAG from Figure 1(a) and Figure 3(a)–(b):
- Root edge: `root → v_c`
- Path 1 (to leaf 2): `v_c → v_a → u_d1 → v_f → leaf2`
- Path 2 (to leaf 3): `v_a → u_b1 → u_b2 → leaf3`
- Path 3 (to leaf 4): `v_c → u_d2 → v_e → leaf4`
- Path 4 (to leaf 5): `v_e → leaf5`
- Path 5 (to leaf 7): `v_f → leaf7`
- Reticulation `r_b` (to leaf 6): `u_b1 → r_b`, `u_b2 → r_b`, `r_b → leaf6`
- Reticulation `r_d` (to leaf 1): `u_d1 → r_d`, `u_d2 → r_d`, `r_d → leaf1`. -/
def adjBool : ExampleOTCVert72 → ExampleOTCVert72 → Bool
  | .root, .v_c | .v_c, .v_a | .v_a, .u_d1 | .u_d1, .v_f | .v_f, .leaf2
  | .v_a, .u_b1 | .u_b1, .u_b2 | .u_b2, .leaf3
  | .v_c, .u_d2 | .u_d2, .v_e | .v_e, .leaf4
  | .v_e, .leaf5 | .v_f, .leaf7
  | .u_b1, .r_b | .u_b2, .r_b | .r_b, .leaf6
  | .u_d1, .r_d | .u_d2, .r_d | .r_d, .leaf1 => true
  | _, _ => false

end ExampleOTCVert72

/-- The concrete 18-vertex one-component tree-child DAG (`n = 7, k = 2`) from Figure 1(a) and
Figure 3(a)–(b) of `arXiv:2110.03842v1`. -/
def exampleOTCDAG72 : Digraph ExampleOTCVert72 where
  Adj u v := ExampleOTCVert72.adjBool u v = true
/-- Decidable adjacency instance for `exampleOTCDAG72`. -/
instance instDecidableRelExampleOTCDAG72Adj : DecidableRel exampleOTCDAG72.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (ExampleOTCVert72.adjBool u v = true))
/-- Every arc `(u, v)` of `exampleOTCDAG72` strictly increases `ExampleOTCVert72.toNat`. -/
theorem toNat_lt_of_exampleOTCDAG72_adj {u v : ExampleOTCVert72} (h : exampleOTCDAG72.Adj u v) :
    u.toNat < v.toNat := by revert u v; decide
/-- Positive-length reachability in `exampleOTCDAG72` strictly increases
`ExampleOTCVert72.toNat`. -/
theorem toNat_lt_of_exampleOTCDAG72_transGen {u v : ExampleOTCVert72}
    (h : TransGen exampleOTCDAG72.Adj u v) : u.toNat < v.toNat := by
  induction h with
  | single hadj => exact toNat_lt_of_exampleOTCDAG72_adj hadj
  | tail _ hadj ih => exact ih.trans (toNat_lt_of_exampleOTCDAG72_adj hadj)
/-- The digraph `exampleOTCDAG72` is acyclic. -/
theorem isAcyclic_exampleOTCDAG72 : exampleOTCDAG72.IsAcyclic :=
  fun v hv ↦ Nat.lt_irrefl v.toNat (toNat_lt_of_exampleOTCDAG72_transGen hv)
/-- Map from leaf labels `1..7` to the 7 leaf vertices of `exampleOTCDAG72`. -/
def exampleOTCLeafFun72 (x : Finset.Icc 1 7) : ExampleOTCVert72 :=
  if x.1 = 1 then .leaf1 else if x.1 = 2 then .leaf2 else if x.1 = 3 then .leaf3
  else if x.1 = 4 then .leaf4 else if x.1 = 5 then .leaf5 else if x.1 = 6 then .leaf6
  else .leaf7
/-- The leaf-labeling map `exampleOTCLeafFun72` is injective. -/
theorem exampleOTCLeafFun72_injective : Function.Injective exampleOTCLeafFun72 := by decide
/-- The leaf-labeling embedding `Finset.Icc 1 7 ↪ ExampleOTCVert72` for `exampleOTCDAG72`. -/
def exampleOTCLeaf72 : Finset.Icc 1 7 ↪ ExampleOTCVert72 where
  toFun := exampleOTCLeafFun72
  inj' := exampleOTCLeafFun72_injective
/-- Characterization of `IsRootNode exampleOTCDAG72` via decidable filter cardinalities. -/
theorem isRootNode_iff_card_filter_exampleOTCDAG72 (v : ExampleOTCVert72) :
    IsRootNode exampleOTCDAG72 v ↔
      #{u : ExampleOTCVert72 | exampleOTCDAG72.Adj u v} = 0 ∧
        #{w : ExampleOTCVert72 | exampleOTCDAG72.Adj v w} = 1 := by
  rw [isRootNode_iff, inDegree_eq_card_filter, outDegree_eq_card_filter]
/-- Characterization of `IsLeafNode exampleOTCDAG72` via decidable filter cardinalities. -/
theorem isLeafNode_iff_card_filter_exampleOTCDAG72 (v : ExampleOTCVert72) :
    IsLeafNode exampleOTCDAG72 v ↔
      #{u : ExampleOTCVert72 | exampleOTCDAG72.Adj u v} = 1 ∧
        #{w : ExampleOTCVert72 | exampleOTCDAG72.Adj v w} = 0 := by
  rw [isLeafNode_iff, inDegree_eq_card_filter, outDegree_eq_card_filter]
/-- Characterization of `IsTreeNode exampleOTCDAG72` via decidable filter cardinalities. -/
theorem isTreeNode_iff_card_filter_exampleOTCDAG72 (v : ExampleOTCVert72) :
    IsTreeNode exampleOTCDAG72 v ↔
      #{u : ExampleOTCVert72 | exampleOTCDAG72.Adj u v} = 1 ∧
        #{w : ExampleOTCVert72 | exampleOTCDAG72.Adj v w} = 2 := by
  rw [isTreeNode_iff, inDegree_eq_card_filter, outDegree_eq_card_filter]
/-- Characterization of `IsReticulationNode exampleOTCDAG72` via decidable filter cardinalities. -/
theorem isReticulationNode_iff_card_filter_exampleOTCDAG72 (v : ExampleOTCVert72) :
    IsReticulationNode exampleOTCDAG72 v ↔
      #{u : ExampleOTCVert72 | exampleOTCDAG72.Adj u v} = 2 ∧
        #{w : ExampleOTCVert72 | exampleOTCDAG72.Adj v w} = 1 := by
  rw [isReticulationNode_iff, inDegree_eq_card_filter,
    outDegree_eq_card_filter]

/-- Decidable predicate instance for `IsRootNode exampleOTCDAG72`. -/
instance instDecidablePredIsRootNodeExampleOTCDAG72 : DecidablePred (IsRootNode exampleOTCDAG72) :=
  fun v ↦ decidable_of_iff' _ (isRootNode_iff_card_filter_exampleOTCDAG72 v)
/-- Decidable predicate instance for `IsLeafNode exampleOTCDAG72`. -/
instance instDecidablePredIsLeafNodeExampleOTCDAG72 : DecidablePred (IsLeafNode exampleOTCDAG72) :=
  fun v ↦ decidable_of_iff' _ (isLeafNode_iff_card_filter_exampleOTCDAG72 v)
/-- Decidable predicate instance for `IsTreeNode exampleOTCDAG72`. -/
instance instDecidablePredIsTreeNodeExampleOTCDAG72 : DecidablePred (IsTreeNode exampleOTCDAG72) :=
  fun v ↦ decidable_of_iff' _ (isTreeNode_iff_card_filter_exampleOTCDAG72 v)
/-- Decidable predicate instance for `IsReticulationNode exampleOTCDAG72`. -/
instance instDecidablePredIsReticulationNodeExampleOTCDAG72 :
    DecidablePred (IsReticulationNode exampleOTCDAG72) :=
  fun v ↦ decidable_of_iff' _ (isReticulationNode_iff_card_filter_exampleOTCDAG72 v)

/-- The concrete 18-vertex digraph `(exampleOTCDAG72, exampleOTCLeaf72)` from Figure 1(a) and
Figure 3(a)–(b) is a valid one-component tree-child DAG with `n = 7` leaves and `k = 2`
reticulation nodes. -/
theorem isOneComponentTreeChildDAG_exampleOTCDAG72 :
    IsOneComponentTreeChildDAG exampleOTCDAG72 7 2 exampleOTCLeaf72 := by
  refine ⟨⟨isAcyclic_exampleOTCDAG72, by decide, ⟨.root, by decide, by decide⟩, ?_, by decide, ?_⟩,
    by decide⟩
  · ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]; revert v; decide
  · have hset : {v : ExampleOTCVert72 | IsReticulationNode exampleOTCDAG72 v} =
        ((Finset.univ.filter (IsReticulationNode exampleOTCDAG72) : Finset ExampleOTCVert72) :
          Set ExampleOTCVert72) := by ext v; simp
    rw [hset, Set.ncard_coe_finset]; decide

/-- The one-component tree-child network `exampleOTCNetwork72 : OneComponentTreeChildNetwork 7 2`
($\mathcal{OTC}_{7,2}$) represented by `(exampleOTCDAG72, exampleOTCLeaf72)` from Figure 1(a). -/
noncomputable def exampleOTCNetwork72 : OneComponentTreeChildNetwork 7 2 :=
  OneComponentTreeChildNetwork.ofDAG exampleOTCDAG72 exampleOTCLeaf72
    isOneComponentTreeChildDAG_exampleOTCDAG72

/-- The reticulation leaf labels of `exampleOTCDAG72` are `{1, 6}`. -/
theorem retLeafFinset_exampleOTCDAG72 :
    (isOneComponentTreeChildDAG_exampleOTCDAG72.retLeafFinset.map
      ⟨Subtype.val, Subtype.val_injective⟩) = ({1, 6} : Finset ℕ) := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
    isOneComponentTreeChildDAG_exampleOTCDAG72.mem_retLeafFinset_iff]
  constructor
  · rintro ⟨a, ha, ⟨r, hr, hadj⟩, rfl⟩; revert r hr hadj; revert a ha; decide
  · intro hm; rcases Finset.mem_insert.mp hm with rfl | hm6
    · exact ⟨1, by decide, ⟨.r_d, by decide, by decide⟩, rfl⟩
    · rcases Finset.mem_singleton.mp hm6 with rfl
      exact ⟨6, by decide, ⟨.r_b, by decide, by decide⟩, rfl⟩
/-- The non-reticulation (tree) leaf labels of `exampleOTCDAG72` are `{2, 3, 4, 5, 7}`. -/
theorem treeLeafFinset_exampleOTCDAG72 :
    (isOneComponentTreeChildDAG_exampleOTCDAG72.treeLeafFinset.map
      ⟨Subtype.val, Subtype.val_injective⟩) = ({2, 3, 4, 5, 7} : Finset ℕ) := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
    isOneComponentTreeChildDAG_exampleOTCDAG72.mem_treeLeafFinset_iff]
  constructor
  · rintro ⟨a, ha, hnot, rfl⟩; revert hnot; revert a ha; decide
  · intro hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact ⟨2, by decide, by decide, rfl⟩
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact ⟨3, by decide, by decide, rfl⟩
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact ⟨4, by decide, by decide, rfl⟩
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact ⟨5, by decide, by decide, rfl⟩
    rcases Finset.mem_singleton.mp hm with rfl
    exact ⟨7, by decide, by decide, rfl⟩

/-! ### Part 4: Concrete Intermediate Path-Decomposition Objects of Section 2 (Lines 155–185) -/

/-- The raw path word $\tilde{\omega} = [4, 3, 1, 7, 3, 6, 6, 4, 1, 5, 5, 7]$ from Section 2,
line 155, obtained by reading the labels along the 5 indexed paths of $T$ in Figure 1(d):
- Path 1 (to leaf 2): `[4, 3, 1, 7]`
- Path 2 (to leaf 3): `[3, 6, 6]`
- Path 3 (to leaf 4): `[4, 1, 5]`
- Path 4 (to leaf 5): `[5]`
- Path 5 (to leaf 7): `[7]`. -/
def exampleRawPathWord72 : List ℕ := [4, 3, 1, 7, 3, 6, 6, 4, 1, 5, 5, 7]
/-- The raw unary label set $\tilde{A} = \{1, 6\}$ from Section 2, line 155, recording the labels
of the unary nodes (reticulation parents) in Figure 1(d). -/
def exampleRawUnarySet72 : Finset ℕ := {1, 6}
/-- The reticulation leaf tuple $(6, 1)$ from Section 2, line 159, ordered by the second
occurrences of the letters of $\tilde{A} = \{1, 6\}$ in $\tilde{\omega}$ (`6` appears for the
second time at index 6, before `1` appears for the second time at index 8). -/
def exampleReticulationTuple72 : List ℕ := [6, 1]
/-- The order-of-second-occurrence relabeling map from Section 2, lines 161–165, mapping the
6 internal-node labels `{3, 6, 4, 1, 5, 7}` to `0..5` (`a..f`):
$3 \mapsto 0\ (a),\ 6 \mapsto 1\ (b),\ 4 \mapsto 2\ (c),\ 1 \mapsto 3\ (d),\ 5 \mapsto 4\ (e),\
7 \mapsto 5\ (f)$. -/
def exampleRelabeling72 : ℕ → ℕ
  | 3 => 0 | 6 => 1 | 4 => 2 | 1 => 3 | 5 => 4 | 7 => 5 | m => m
/-- The relabeled word $\omega = [2, 0, 3, 5, 0, 1, 1, 2, 3, 4, 4, 5]$ (`cadfabbcdeef`) in
$\mathcal{C}_{6,0}$ from Section 2, lines 166 and 181. -/
def exampleRelabeledWord72 : List ℕ := [2, 0, 3, 5, 0, 1, 1, 2, 3, 4, 4, 5]
/-- Applying `exampleRelabeling72` to `exampleRawPathWord72` produces `exampleRelabeledWord72`. -/
@[simp] theorem map_exampleRelabeling72_exampleRawPathWord72 :
    exampleRawPathWord72.map exampleRelabeling72 = exampleRelabeledWord72 := rfl
/-- The relabeled unary set $A = \{1, 3\}$ (`{b, d}`) of cardinality $k = 2$ from Section 2,
lines 166 and 181. -/
def exampleUnarySet72 : Finset ℕ := {1, 3}
/-- Applying `exampleRelabeling72` to `exampleRawUnarySet72` produces `exampleUnarySet72`. -/
@[simp] theorem image_exampleRelabeling72_exampleRawUnarySet72 :
    exampleRawUnarySet72.image exampleRelabeling72 = exampleUnarySet72 := by decide
/-- The complementary binary label set $B = \{0, 2, 4, 5\}$ (`{a, c, e, f}`) of cardinality
$n - 1 - k = 4$ from Section 2, line 181. -/
def exampleBinarySet72 : Finset ℕ := {0, 2, 4, 5}
/-- The binary label set `exampleBinarySet72` is the complement of `exampleUnarySet72` in
`Finset.range 6` (`{0, 1, 2, 3, 4, 5}`). -/
theorem exampleBinarySet72_eq_sdiff :
    exampleBinarySet72 = Finset.range 6 \ exampleUnarySet72 := by decide
/-- The $n - k = 5$ subwords `[[2, 0, 3, 5], [0, 1, 1], [2, 3, 4], [4], [5]]`
(`cadf, abb, cde, e, f`) obtained in Section 2, line 181, by splitting `exampleRelabeledWord72`
immediately before the second occurrence of each letter in $B = \{0, 2, 4, 5\}$. -/
def exampleSubwords72 : List (List ℕ) := [[2, 0, 3, 5], [0, 1, 1], [2, 3, 4], [4], [5]]
/-- Concatenating the 5 subwords in `exampleSubwords72` recovers `exampleRelabeledWord72`. -/
@[simp] theorem exampleSubwords72_flatten :
    exampleSubwords72.flatten = exampleRelabeledWord72 := rfl
/-- There are $n - k = 5$ subwords in `exampleSubwords72`, corresponding to the 5 tree paths ending
at the tree leaves `[2, 3, 4, 5, 7]`. -/
@[simp] theorem exampleSubwords72_length : exampleSubwords72.length = 5 := rfl
/-- The full word `cadfabbacdbeef` ($[2, 0, 3, 5, 0, 1, 1, 0, 2, 3, 1, 4, 4, 5]$) in
$\mathcal{H}_{6,2}$ from Section 2, lines 166–168 and 179, obtained from
$(\omega, A) = (\text{cadfabbcdeef}, \{b, d\})$ via Lemma 1 by inserting the third occurrences of
$a (0)$ and $b (1)$ after the second occurrences of the elements of $A = \{b (1), d (3)\}$. -/
def exampleHWord72 : List ℕ := [2, 0, 3, 5, 0, 1, 1, 0, 2, 3, 1, 4, 4, 5]
/-- The 5 tree paths in `exampleOTCDAG72` from Figure 1(c) and Figure 2, matching the 5 subwords
`cadf, abb, cde, e, f` and terminating at the 5 tree leaves `leaf2, leaf3, leaf4, leaf5, leaf7`. -/
theorem exampleOTCDAG72_treePaths :
    (exampleOTCDAG72.Adj .root .v_c ∧ exampleOTCDAG72.Adj .v_c .v_a ∧
      exampleOTCDAG72.Adj .v_a .u_d1 ∧ exampleOTCDAG72.Adj .u_d1 .v_f ∧
      exampleOTCDAG72.Adj .v_f .leaf2) ∧
    (exampleOTCDAG72.Adj .v_a .u_b1 ∧ exampleOTCDAG72.Adj .u_b1 .u_b2 ∧
      exampleOTCDAG72.Adj .u_b2 .leaf3) ∧
    (exampleOTCDAG72.Adj .v_c .u_d2 ∧ exampleOTCDAG72.Adj .u_d2 .v_e ∧
      exampleOTCDAG72.Adj .v_e .leaf4) ∧
    exampleOTCDAG72.Adj .v_e .leaf5 ∧ exampleOTCDAG72.Adj .v_f .leaf7 ∧
    (exampleOTCDAG72.Adj .u_b1 .r_b ∧ exampleOTCDAG72.Adj .u_b2 .r_b ∧
      exampleOTCDAG72.Adj .r_b .leaf6) ∧
    (exampleOTCDAG72.Adj .u_d1 .r_d ∧ exampleOTCDAG72.Adj .u_d2 .r_d ∧
      exampleOTCDAG72.Adj .r_d .leaf1) := by decide

end RunningExample72

end Papers.arxiv_2110_03842

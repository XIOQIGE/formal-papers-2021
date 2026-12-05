module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.TreeDecomposition
public import Papers.arxiv_2110_03842.WordSplitting

/-!
# Indexed Path Decomposition of Reduced One-Component Tree-Child Trees

This module formalizes the forward path-decomposition map from Section 2 (lines 151–168 and
Figure 1(c)–(d)) of Michael Fuchs, Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact
Counting of Tree-Child Networks"* (`arXiv:2110.03842v1`):

1. **Sorted tree leaves and unique root-to-vertex walks (`sortedTreeLeaf`, `rootVerts`)**:
   - In the reduced tree $T = h.\mathrm{removedReticulationTree}$ of a one-component tree-child
     DAG `(D, leaf)` with $n$ leaves and $k$ reticulation nodes, the $n - k$ non-reticulation
     leaves are ordered increasingly as `sortedTreeLeaf h : Fin (n - k) ↪o h.treeLeafFinset`.
   - Every vertex $v$ of $T$ has a unique directed walk `rootWalk h v` from `h.treeRoot` to $v$,
     whose vertex list `rootVerts h v` characterizes reachability in $T$.
2. **Indexed path decomposition (`fullInternalPath`, `indexedPath`, `newInternalPath`,
   `junction`)**:
   - Path $0$ consists of all internal vertices on the unique path from `h.treeRoot` to
     `treeLeafVert h 0`.
   - Each subsequent path $i$ ($1 \le i < n - k$) begins at the deepest vertex `junction h i` on
     the path to `treeLeafVert h i` already covered by paths $0, \dots, i - 1$ and continues down
     to the parent of `treeLeafVert h i`.
   - `newInternalPath h i` isolates the strictly fresh internal vertices of path $i$, which
     partition the internal vertices of $T$, and every `junction h i` is a binary internal node
     (`isTreeNode_junction`).

## Main declarations

- `IsOneComponentTreeChildDAG.sortedTreeLeaf`,
  `IsOneComponentTreeChildDAG.treeLeafVert`,
  `IsOneComponentTreeChildDAG.rootWalk`,
  `IsOneComponentTreeChildDAG.rootVerts`
- `IsOneComponentTreeChildDAG.fullInternalPath`,
  `IsOneComponentTreeChildDAG.coveredBefore`,
  `IsOneComponentTreeChildDAG.junction`,
  `IsOneComponentTreeChildDAG.indexedPath`,
  `IsOneComponentTreeChildDAG.newInternalPath`,
  `IsOneComponentTreeChildDAG.isTreeNode_junction`

## Source correspondence

- `bij-OTCs.tex`: Section 2, path decomposition of $T$
  (lines 151–154 and Figure 1(c)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph

namespace IsOneComponentTreeChildDAG

variable {V : Type*} [Fintype V] {D : Digraph V} {n k : ℕ} {leaf : Finset.Icc 1 n ↪ V}

/-! ### Section 1: Sorted Tree Leaves and Root-to-Vertex Walks in $T$ -/

/-- The `i`-th non-reticulation (tree) leaf label in increasing order (`i : Fin (n - k)`). -/
noncomputable def sortedTreeLeaf (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : h.treeLeafFinset :=
  h.treeLeafFinset.orderIsoOfFin h.card_treeLeafFinset i

/-- `sortedTreeLeaf h` is strictly monotone. -/
theorem sortedTreeLeaf_strictMono (h : IsOneComponentTreeChildDAG D n k leaf) :
    StrictMono (h.sortedTreeLeaf) :=
  (h.treeLeafFinset.orderIsoOfFin h.card_treeLeafFinset).strictMono

/-- `sortedTreeLeaf h` is injective. -/
theorem sortedTreeLeaf_injective (h : IsOneComponentTreeChildDAG D n k leaf) :
    Function.Injective (h.sortedTreeLeaf) :=
  h.sortedTreeLeaf_strictMono.injective

/-- `sortedTreeLeaf h` is surjective onto `h.treeLeafFinset`. -/
theorem sortedTreeLeaf_surjective (h : IsOneComponentTreeChildDAG D n k leaf) :
    Function.Surjective (h.sortedTreeLeaf) :=
  (h.treeLeafFinset.orderIsoOfFin h.card_treeLeafFinset).surjective

/-- `sortedTreeLeaf h` is bijective onto `h.treeLeafFinset`. -/
theorem sortedTreeLeaf_bijective (h : IsOneComponentTreeChildDAG D n k leaf) :
    Function.Bijective (h.sortedTreeLeaf) :=
  (h.treeLeafFinset.orderIsoOfFin h.card_treeLeafFinset).bijective

/-- The `i`-th tree leaf vertex in `h.removedReticulationTree` (`i : Fin (n - k)`). -/
noncomputable def treeLeafVert (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : {v : V // h.IsTreeVert v} :=
  h.treeLeafEmbedding (h.sortedTreeLeaf i)

/-- `treeLeafVert h` is injective. -/
theorem treeLeafVert_injective (h : IsOneComponentTreeChildDAG D n k leaf) :
    Function.Injective (h.treeLeafVert) :=
  h.treeLeafEmbedding.injective.comp h.sortedTreeLeaf_injective

/-- Every `treeLeafVert h i` is a leaf node of `D`. -/
theorem isLeafNode_treeLeafVert (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : IsLeafNode D (h.treeLeafVert i).1 :=
  h.1.isLeafNode_leaf (h.sortedTreeLeaf i).1

/-- Every sink (leaf) of `h.removedReticulationTree` is `treeLeafVert h i` for a unique `i`. -/
theorem existsUnique_treeLeafVert_eq (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} (hv : IsLeafNode D v.1) :
    ∃! i : Fin (n - k), h.treeLeafVert i = v := by
  have hmem : v ∈ Set.range h.treeLeafEmbedding := by
    rw [h.range_treeLeafEmbedding, mem_leafSet_iff, h.isSink_removedReticulationTree_iff]
    exact hv
  obtain ⟨x, rfl⟩ := hmem
  obtain ⟨i, rfl⟩ := h.sortedTreeLeaf_surjective x
  exact ⟨i, rfl, fun j hj ↦ h.treeLeafVert_injective hj⟩

/-- The unique directed walk in `h.removedReticulationTree` from `h.treeRoot` to `v`. -/
noncomputable def rootWalk (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    TauCeti.ArrowWalk h.removedReticulationTree.AdjHom h.treeRoot v :=
  (h.uniqueArrowWalkFromTreeRoot v).default

/-- The vertex list of `h.rootWalk v`. -/
noncomputable def rootVerts (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) : List {v : V // h.IsTreeVert v} :=
  (h.rootWalk v).vertices

/-- `h.rootWalk v` is a simple path (no repeated vertices). -/
theorem isPath_rootWalk (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) : (h.rootWalk v).IsPath :=
  h.isAcyclic_removedReticulationTree.isPath_arrowWalk (h.rootWalk v)

/-- `h.rootVerts v` has no duplicate vertices. -/
theorem rootVerts_nodup (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) : (h.rootVerts v).Nodup :=
  (TauCeti.ArrowWalk.isPath_def _).mp (h.isPath_rootWalk v)

/-- `h.rootVerts v` is an adjacency chain in `h.removedReticulationTree`. -/
theorem isChain_rootVerts (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    (h.rootVerts v).IsChain h.removedReticulationTree.Adj := by
  have hc := (arrowWalkEquiv h.removedReticulationTree h.treeRoot v (h.rootWalk v)).2.1
  rwa [arrowWalkEquiv_apply_coe] at hc

/-- `(h.rootVerts v).head? = some h.treeRoot`. -/
theorem rootVerts_head? (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    (h.rootVerts v).head? = some h.treeRoot := by
  have hh := (arrowWalkEquiv h.removedReticulationTree h.treeRoot v (h.rootWalk v)).2.2.1
  rwa [arrowWalkEquiv_apply_coe] at hh

/-- `(h.rootVerts v).getLast? = some v`. -/
theorem rootVerts_getLast? (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    (h.rootVerts v).getLast? = some v := by
  have hl := (arrowWalkEquiv h.removedReticulationTree h.treeRoot v (h.rootWalk v)).2.2.2
  rwa [arrowWalkEquiv_apply_coe] at hl

private theorem reflTransGen_of_isChain_and_getLast {α : Type*} {r : α → α → Prop}
    {L : List α} (hchain : L.IsChain r) {u v : α} (hu : u ∈ L) (hlast : L.getLast? = some v) :
    ReflTransGen r u v := by
  induction L generalizing u with
  | nil => simp at hu
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp only [List.mem_singleton] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hu; subst hlast; exact .refl
    · rw [List.isChain_cons_cons] at hchain
      rcases List.mem_cons.mp hu with rfl | hut
      · exact .head hchain.1 (ih hchain.2 List.mem_cons_self hlast)
      · exact ih hchain.2 hut hlast

/-- Every vertex in `h.rootVerts v` reaches `v` in `h.removedReticulationTree`. -/
theorem reflTransGen_of_mem_rootVerts (h : IsOneComponentTreeChildDAG D n k leaf)
    {u v : {v : V // h.IsTreeVert v}} (hu : u ∈ h.rootVerts v) :
    ReflTransGen h.removedReticulationTree.Adj u v :=
  reflTransGen_of_isChain_and_getLast (h.isChain_rootVerts v) hu (h.rootVerts_getLast? v)

/-- `h.treeRoot ∈ h.rootVerts v`. -/
theorem treeRoot_mem_rootVerts (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    h.treeRoot ∈ h.rootVerts v :=
  List.mem_of_mem_head? (h.rootVerts_head? v)

/-- `v ∈ h.rootVerts v`. -/
theorem self_mem_rootVerts (h : IsOneComponentTreeChildDAG D n k leaf)
    (v : {v : V // h.IsTreeVert v}) :
    v ∈ h.rootVerts v :=
  List.mem_of_mem_getLast? (h.rootVerts_getLast? v)

/-- `u ∈ h.rootVerts v` if and only if `ReflTransGen h.removedReticulationTree.Adj u v`. -/
theorem mem_rootVerts_iff_reflTransGen (h : IsOneComponentTreeChildDAG D n k leaf)
    {u v : {v : V // h.IsTreeVert v}} :
    u ∈ h.rootVerts v ↔ ReflTransGen h.removedReticulationTree.Adj u v := by
  refine ⟨h.reflTransGen_of_mem_rootVerts, fun huv ↦ ?_⟩
  obtain ⟨w₂⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr huv
  have heq : (h.rootWalk u).comp w₂ = h.rootWalk v :=
    (h.uniqueArrowWalkFromTreeRoot v).uniq _
  have hhead : w₂.vertices.head? = some u := by
    have hh := (arrowWalkEquiv h.removedReticulationTree u v w₂).2.2.1
    rwa [arrowWalkEquiv_apply_coe] at hh
  have hmem : u ∈ ((h.rootWalk u).comp w₂).vertices := by
    rw [TauCeti.ArrowWalk.vertices_comp]
    exact List.mem_append_right _ (List.mem_of_mem_head? hhead)
  rwa [heq] at hmem

/-- `u ∈ h.rootVerts v` if and only if `h.rootVerts u <+: h.rootVerts v`. -/
theorem mem_rootVerts_iff_prefix (h : IsOneComponentTreeChildDAG D n k leaf)
    {u v : {v : V // h.IsTreeVert v}} :
    u ∈ h.rootVerts v ↔ h.rootVerts u <+: h.rootVerts v := by
  refine ⟨fun hu ↦ ?_, fun hpref ↦ List.IsPrefix.mem (h.self_mem_rootVerts u) hpref⟩
  obtain ⟨w₂⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (h.reflTransGen_of_mem_rootVerts hu)
  have heq : (h.rootWalk u).comp w₂ = h.rootWalk v :=
    (h.uniqueArrowWalkFromTreeRoot v).uniq _
  change (h.rootWalk u).vertices <+: (h.rootWalk v).vertices
  rw [← heq, TauCeti.ArrowWalk.vertices_comp]
  have hlast : (h.rootVerts u).getLast? = some u := h.rootVerts_getLast? u
  have hne_nil : h.rootVerts u ≠ [] := by intro hnil; simp [hnil] at hlast
  have hconcat : h.rootVerts u = (h.rootVerts u).dropLast ++ [u] := by
    have hgl : (h.rootVerts u).getLast hne_nil = u := by
      rw [List.getLast_eq_iff_getLast?_eq_some]; exact hlast
    have hd := List.dropLast_append_getLast hne_nil
    rw [hgl] at hd
    exact hd.symm
  have hhead2 : w₂.vertices.head? = some u := by
    have hh := (arrowWalkEquiv h.removedReticulationTree u v w₂).2.2.1
    rwa [arrowWalkEquiv_apply_coe] at hh
  have hcons2 : w₂.vertices = u :: w₂.vertices.tail := List.eq_cons_of_mem_head? hhead2
  change (h.rootVerts u) <+: (h.rootVerts u).dropLast ++ w₂.vertices
  rw [hcons2]
  exact ⟨w₂.vertices.tail, by
    calc (h.rootVerts u) ++ w₂.vertices.tail
        = ((h.rootVerts u).dropLast ++ [u]) ++ w₂.vertices.tail := by rw [← hconcat]
      _ = (h.rootVerts u).dropLast ++ (u :: w₂.vertices.tail) := by simp [List.append_assoc]⟩

/-- For any `i : Fin (n - k)`, `h.rootVerts (h.treeLeafVert i)` decomposes as
`h.treeRoot :: (mid ++ [h.treeLeafVert i])`. -/
theorem rootVerts_treeLeafVert_eq (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) :
    ∃ mid : List {v : V // h.IsTreeVert v},
      h.rootVerts (h.treeLeafVert i) = h.treeRoot :: (mid ++ [h.treeLeafVert i]) := by
  have hne : h.treeRoot ≠ h.treeLeafVert i := by
    intro heq
    have h1 := h.1.isRootNode_root.1
    have h2 := (h.isLeafNode_treeLeafVert i).1
    have hval : (h.treeRoot).1 = (h.treeLeafVert i).1 := congrArg Subtype.val heq
    rw [h.treeRoot_coe] at hval
    rw [hval] at h1; omega
  have hhead : (h.rootVerts (h.treeLeafVert i)).head? = some h.treeRoot :=
    h.rootVerts_head? (h.treeLeafVert i)
  have hlast : (h.rootVerts (h.treeLeafVert i)).getLast? = some (h.treeLeafVert i) :=
    h.rootVerts_getLast? (h.treeLeafVert i)
  rcases hverts : h.rootVerts (h.treeLeafVert i) with _ | ⟨r, rest⟩
  · simp [hverts] at hhead
  · rw [hverts, List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rcases rest.eq_nil_or_concat with rfl | ⟨mid, last, hrest⟩
    · rw [hverts, List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd hlast hne
    · rw [hverts, hrest, List.concat_eq_append] at hlast
      rcases mid with _ | ⟨m₀, ms⟩
      · simp only [List.nil_append, List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq] at hlast
        subst hlast
        exact ⟨[], by simp [hrest]⟩
      · rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact ⟨m₀ :: ms, by simp [hrest, List.concat_eq_append]⟩

/-! ### Section 2: Full Internal Paths and Indexed Path Decomposition -/

/-- The list of internal vertices (strictly between `h.treeRoot` and `h.treeLeafVert i`) on the
unique root-to-leaf path for the `i`-th tree leaf (`i : Fin (n - k)`). -/
noncomputable def fullInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : List {v : V // h.IsTreeVert v} :=
  ((h.rootVerts (h.treeLeafVert i)).tail).dropLast

/-- `h.rootVerts (h.treeLeafVert i)` decomposes as
`h.treeRoot :: (h.fullInternalPath i ++ [h.treeLeafVert i])`. -/
theorem rootVerts_treeLeafVert_eq_fullInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) :
    h.rootVerts (h.treeLeafVert i) =
      h.treeRoot :: (h.fullInternalPath i ++ [h.treeLeafVert i]) := by
  obtain ⟨mid, hmid⟩ := h.rootVerts_treeLeafVert_eq i
  have hfull : h.fullInternalPath i = mid := by
    unfold fullInternalPath
    rw [hmid, List.tail_cons, List.dropLast_append_of_ne_nil (by simp)]
    simp
  rw [hfull]; exact hmid

/-- `h.fullInternalPath i` has no duplicate vertices. -/
theorem fullInternalPath_nodup (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : (h.fullInternalPath i).Nodup := by
  have hnodup := h.rootVerts_nodup (h.treeLeafVert i)
  rw [h.rootVerts_treeLeafVert_eq_fullInternalPath i, List.nodup_cons,
    List.nodup_append] at hnodup
  exact hnodup.2.1

/-- Membership characterization for `h.fullInternalPath i`: `v` is an internal vertex reaching
`h.treeLeafVert i` in `h.removedReticulationTree`. -/
theorem mem_fullInternalPath_iff (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) (v : {v : V // h.IsTreeVert v}) :
    v ∈ h.fullInternalPath i ↔
      v ≠ h.treeRoot ∧ v ≠ h.treeLeafVert i ∧
        ReflTransGen h.removedReticulationTree.Adj v (h.treeLeafVert i) := by
  rw [← h.mem_rootVerts_iff_reflTransGen, h.rootVerts_treeLeafVert_eq_fullInternalPath i]
  simp only [List.mem_cons, List.mem_append]
  constructor
  · intro hv
    have hnodup := h.rootVerts_nodup (h.treeLeafVert i)
    rw [h.rootVerts_treeLeafVert_eq_fullInternalPath i, List.nodup_cons,
      List.nodup_append] at hnodup
    refine ⟨fun hvr ↦ hnodup.1 (List.mem_append_left _ (hvr ▸ hv)),
      fun hvl ↦ hnodup.2.2.2 v hv (h.treeLeafVert i) (List.mem_singleton.mpr rfl) hvl,
      .inr (.inl hv)⟩
  · rintro ⟨hvr, hvl, h1 | h2 | h3⟩
    · exact absurd h1 hvr
    · exact h2
    · simp only [List.not_mem_nil, or_false] at h3
      exact absurd h3 hvl

/-- Every vertex in `h.fullInternalPath i` is either a binary node or a unary node of
`h.removedReticulationTree`. -/
theorem isTreeNode_or_isReticulationParent_of_mem_fullInternalPath
    (h : IsOneComponentTreeChildDAG D n k leaf) {i : Fin (n - k)}
    {v : {v : V // h.IsTreeVert v}} (hv : v ∈ h.fullInternalPath i) :
    IsTreeNode h.removedReticulationTree v ∨ IsReticulationParent D v.1 := by
  obtain ⟨hvr, hvl, _⟩ := (h.mem_fullInternalPath_iff i v).mp hv
  have hin : h.removedReticulationTree.inDegree v = 1 :=
    (h.inDegree_removedReticulationTree_eq_one_iff).mpr hvr
  have hout0 : h.removedReticulationTree.outDegree v ≠ 0 := by
    rw [ne_eq, h.outDegree_removedReticulationTree_eq_zero_iff]
    intro hleaf
    obtain ⟨j, rfl⟩ := (h.existsUnique_treeLeafVert_eq hleaf).exists
    have hreach := ((h.mem_fullInternalPath_iff i (h.treeLeafVert j)).mp hv).2.2
    have hsink := (h.isSink_removedReticulationTree_iff).mpr (h.isLeafNode_treeLeafVert j)
    rcases ReflTransGen.cases_head hreach with heq | ⟨w, hadj, _⟩
    · exact hvl heq
    · exact hsink w hadj
  by_cases hp : IsReticulationParent D v.1
  · exact .inr hp
  · refine .inl ⟨hin, ?_⟩
    rw [h.outDegree_removedReticulationTree_of_not_isReticulationParent hp]
    rcases h.1.node_category v.1 with ⟨h1, h2⟩ | hleaf | ⟨_, h2⟩ | hret
    · exact absurd
        (Subtype.ext ((h.1.eq_root_of_isRootNode ⟨h1, h2⟩).trans h.treeRoot_coe.symm)) hvr
    · exfalso; apply hout0
      rw [h.outDegree_removedReticulationTree_eq_zero_iff]; exact hleaf
    · exact h2
    · exact absurd hret v.2.1

private theorem prefix_of_prefix_length_le {α : Type*} {l₁ l₂ l : List α}
    (h1 : l₁ <+: l) (h2 : l₂ <+: l) (hlen : l₁.length ≤ l₂.length) : l₁ <+: l₂ := by
  induction l₁ generalizing l₂ l with
  | nil => exact List.nil_prefix
  | cons a t₁ ih =>
    rcases l with _ | ⟨b, l'⟩
    · simp at h1
    · rcases l₂ with _ | ⟨c, t₂⟩
      · simp at hlen
      · rw [List.cons_prefix_cons] at h1 h2
        rcases h1 with ⟨rfl, ht₁⟩
        rcases h2 with ⟨rfl, ht₂⟩
        exact List.cons_prefix_cons.mpr ⟨rfl, ih ht₁ ht₂ (by simpa using hlen)⟩

private theorem idxOf_eq_of_prefix {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (hp : l₁ <+: l₂) {x : α} (hx : x ∈ l₁) : l₁.idxOf x = l₂.idxOf x := by
  rcases hp with ⟨t, rfl⟩
  exact (List.idxOf_append_of_mem hx).symm

private theorem idxOf_getLast_eq {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (hne : l ≠ []) : l.idxOf (l.getLast hne) + 1 = l.length := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp
    · rw [List.nodup_cons] at hnd
      have hne_t : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hmem_gl : (b :: t').getLast hne_t ∈ b :: t' := List.getLast_mem hne_t
      have hne_a : a ≠ (b :: t').getLast hne_t := fun heq ↦ hnd.1 (heq ▸ hmem_gl)
      rw [List.getLast_cons hne_t, List.idxOf_cons_ne _ hne_a, List.length_cons]
      have := ih hnd.2 hne_t
      omega

/-- The set of internal tree vertices already covered by paths `j < i`. -/
noncomputable def coveredBefore (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : Set {v : V // h.IsTreeVert v} :=
  {v | ∃ j : Fin (n - k), j < i ∧ v ∈ h.fullInternalPath j}

/-- `coveredBefore h i` is prefix-closed along `h.fullInternalPath i`: if `u` appears before `v`
in `h.fullInternalPath i` and `v ∈ coveredBefore h i`, then `u ∈ coveredBefore h i`. -/
theorem mem_coveredBefore_of_lt_idx (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} {idx₁ idx₂ : ℕ} (hlt : idx₁ < idx₂)
    (h₂ : idx₂ < (h.fullInternalPath i).length)
    (hcov : (h.fullInternalPath i)[idx₂] ∈ h.coveredBefore i) :
    (h.fullInternalPath i)[idx₁]'(lt_trans hlt h₂) ∈ h.coveredBefore i := by
  classical
  obtain ⟨j, hji, hj⟩ := hcov
  have h1 : idx₁ < (h.fullInternalPath i).length := lt_trans hlt h₂
  have hrv := h.rootVerts_treeLeafVert_eq_fullInternalPath i
  have hmem₁ : (h.fullInternalPath i)[idx₁] ∈ h.rootVerts (h.treeLeafVert i) := by
    rw [hrv]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem h1))
  have hmem₂ : (h.fullInternalPath i)[idx₂] ∈ h.rootVerts (h.treeLeafVert i) := by
    rw [hrv]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem h₂))
  have hreach12 : ReflTransGen h.removedReticulationTree.Adj
      (h.fullInternalPath i)[idx₁] (h.fullInternalPath i)[idx₂] := by
    have hp₁ : h.rootVerts (h.fullInternalPath i)[idx₁] <+: h.rootVerts (h.treeLeafVert i) :=
      (h.mem_rootVerts_iff_prefix).mp hmem₁
    have hp₂ : h.rootVerts (h.fullInternalPath i)[idx₂] <+: h.rootVerts (h.treeLeafVert i) :=
      (h.mem_rootVerts_iff_prefix).mp hmem₂
    have hlen : (h.rootVerts (h.fullInternalPath i)[idx₁]).length ≤
        (h.rootVerts (h.fullInternalPath i)[idx₂]).length := by
      have hi1 :
          (h.rootVerts (h.treeLeafVert i)).idxOf (h.fullInternalPath i)[idx₁] = idx₁ + 1 := by
        rw [hrv]
        have hne : h.treeRoot ≠ (h.fullInternalPath i)[idx₁] :=
          ((h.mem_fullInternalPath_iff i _).mp (List.getElem_mem h1)).1.symm
        rw [List.idxOf_cons_ne _ hne, List.idxOf_append_of_mem (List.getElem_mem h1),
          (h.fullInternalPath_nodup i).idxOf_getElem]
      have hi2 :
          (h.rootVerts (h.treeLeafVert i)).idxOf (h.fullInternalPath i)[idx₂] = idx₂ + 1 := by
        rw [hrv]
        have hne : h.treeRoot ≠ (h.fullInternalPath i)[idx₂] :=
          ((h.mem_fullInternalPath_iff i _).mp (List.getElem_mem h₂)).1.symm
        rw [List.idxOf_cons_ne _ hne, List.idxOf_append_of_mem (List.getElem_mem h₂),
          (h.fullInternalPath_nodup i).idxOf_getElem]
      have hsub1 : (h.rootVerts (h.fullInternalPath i)[idx₁]).idxOf (h.fullInternalPath i)[idx₁] =
          idx₁ + 1 := by
        rw [idxOf_eq_of_prefix hp₁ (h.self_mem_rootVerts _), hi1]
      have hsub2 : (h.rootVerts (h.fullInternalPath i)[idx₂]).idxOf (h.fullInternalPath i)[idx₂] =
          idx₂ + 1 := by
        rw [idxOf_eq_of_prefix hp₂ (h.self_mem_rootVerts _), hi2]
      have hle2 : idx₂ + 1 < (h.rootVerts (h.fullInternalPath i)[idx₂]).length := by
        rw [← hsub2]; exact List.idxOf_lt_length_iff.mpr (h.self_mem_rootVerts _)
      have heq1 : (h.rootVerts (h.fullInternalPath i)[idx₁]).length = idx₁ + 2 := by
        have hlast := h.rootVerts_getLast? (h.fullInternalPath i)[idx₁]
        have hnodup1 := h.rootVerts_nodup (h.fullInternalPath i)[idx₁]
        have hne_nil : h.rootVerts (h.fullInternalPath i)[idx₁] ≠ [] := by
          intro hnil; simp [hnil] at hlast
        have hidx_last := idxOf_getLast_eq hnodup1 hne_nil
        have hgl : (h.rootVerts (h.fullInternalPath i)[idx₁]).getLast hne_nil =
            (h.fullInternalPath i)[idx₁] := by
          rw [List.getLast_eq_iff_getLast?_eq_some]; exact hlast
        rw [hgl] at hidx_last; omega
      omega
    have hp12 : h.rootVerts (h.fullInternalPath i)[idx₁] <+:
        h.rootVerts (h.fullInternalPath i)[idx₂] :=
      prefix_of_prefix_length_le hp₁ hp₂ hlen
    exact h.reflTransGen_of_mem_rootVerts ((h.mem_rootVerts_iff_prefix).mpr hp12)
  obtain ⟨hvr, -, _⟩ := (h.mem_fullInternalPath_iff i _).mp (List.getElem_mem h1)
  obtain ⟨-, hvl, hreach2j⟩ := (h.mem_fullInternalPath_iff j _).mp hj
  refine ⟨j, hji, (h.mem_fullInternalPath_iff j _).mpr ⟨hvr, fun heq ↦ ?_, hreach12.trans hreach2j⟩⟩
  have hsink := (h.isSink_removedReticulationTree_iff).mpr (h.isLeafNode_treeLeafVert j)
  rcases ReflTransGen.cases_head hreach12 with heq12 | ⟨w, hadj, _⟩
  · exact hvl (heq12 ▸ heq)
  · exact hsink w (heq ▸ hadj)

/-- For `0 < i.1`, the unique child `c` of `h.treeRoot` belongs to
`h.fullInternalPath i ∩ h.coveredBefore i`. -/
theorem root_child_mem_fullInternalPath_and_coveredBefore
    (h : IsOneComponentTreeChildDAG D n k leaf) {i : Fin (n - k)} (hi : 0 < i.1) :
    ∃ c : {v : V // h.IsTreeVert v},
      c ∈ h.fullInternalPath i ∧ c ∈ h.coveredBefore i := by
  obtain ⟨c₀, hrc₀, -⟩ := h.isRootNode_removedReticulationTree_treeRoot.existsUnique_adj
  have hi_lt : i.1 < n - k := i.2
  have h0_lt : 0 < n - k := by omega
  have h1_lt : 1 < n - k := by omega
  have hc_mem : ∀ j : Fin (n - k), c₀ ∈ h.fullInternalPath j := by
    intro j
    have hreach : ReflTransGen h.removedReticulationTree.Adj h.treeRoot (h.treeLeafVert j) :=
      h.reflTransGen_removedReticulationTree_treeRoot (h.treeLeafVert j)
    rcases ReflTransGen.cases_head hreach with heq | ⟨w, hrw, hwj⟩
    · have h1 := h.1.isRootNode_root.1
      have h2 := (h.isLeafNode_treeLeafVert j).1
      have hval : (h.treeRoot).1 = (h.treeLeafVert j).1 := congrArg Subtype.val heq
      rw [h.treeRoot_coe] at hval; rw [hval] at h1; omega
    · have hwc : w = c₀ :=
        eq_of_outDegree_le_one (by rw [h.outDegree_removedReticulationTree_treeRoot]) hrw hrc₀
      subst hwc
      refine (h.mem_fullInternalPath_iff j w).mpr ⟨?_, ?_, hwj⟩
      · exact (h.isAcyclic_removedReticulationTree.isLoopless.ne_of_adj hrc₀).symm
      · intro hleaf
        have hvc : D.Adj h.1.root (h.treeLeafVert j).1 :=
          h.removedReticulationTree_adj.mp (hleaf ▸ hrc₀)
        have hsub : ({(h.treeLeafVert j).1} : Set V) ⊆ D.outNeighborSet h.1.root := by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hvc
        have hcard : ({(h.treeLeafVert j).1} : Set V).ncard =
            (D.outNeighborSet h.1.root).ncard := by
          rw [Set.ncard_singleton, ← outDegree_def, h.1.isRootNode_root.2]
        have heq_out : ({(h.treeLeafVert j).1} : Set V) = D.outNeighborSet h.1.root :=
          Set.eq_of_subset_of_ncard_le hsub hcard.ge (Set.toFinite _)
        let hother : Fin (n - k) := if j = ⟨0, h0_lt⟩ then ⟨1, h1_lt⟩ else ⟨0, h0_lt⟩
        have hne_j : hother ≠ j := by
          by_cases hj0 : j = ⟨0, h0_lt⟩
          · simp only [hother, hj0, ↓reduceIte]
            intro h01
            have h01' := congrArg Fin.val h01
            simp at h01'
          · simp only [hother, hj0, ↓reduceIte]
            exact fun h ↦ hj0 h.symm
        have hreach_other :
            ReflTransGen h.removedReticulationTree.Adj h.treeRoot (h.treeLeafVert hother) :=
          h.reflTransGen_removedReticulationTree_treeRoot _
        rcases ReflTransGen.cases_head hreach_other with heq0 | ⟨u, hru, hu_other⟩
        · have h1 := h.1.isRootNode_root.1
          have h2 := (h.isLeafNode_treeLeafVert hother).1
          have hval : (h.treeRoot).1 = (h.treeLeafVert hother).1 := congrArg Subtype.val heq0
          rw [h.treeRoot_coe] at hval; rw [hval] at h1; omega
        · have hu_mem : u.1 ∈ ({(h.treeLeafVert j).1} : Set V) :=
            heq_out.symm ▸ h.removedReticulationTree_adj.mp hru
          have huj : u = h.treeLeafVert j := Subtype.ext (Set.mem_singleton_iff.mp hu_mem)
          subst huj
          have hsink := (h.isSink_removedReticulationTree_iff).mpr (h.isLeafNode_treeLeafVert j)
          rcases ReflTransGen.cases_head hu_other with heq_jj | ⟨z, hjz, _⟩
          · exact hne_j (h.treeLeafVert_injective heq_jj.symm)
          · exact hsink z hjz
  exact ⟨c₀, hc_mem i, ⟨⟨0, by omega⟩, Fin.mk_lt_mk.mpr hi, hc_mem ⟨0, by omega⟩⟩⟩

/-- For `0 < i.1`, the junction vertex `junction h i hi` where path `i` branches off from the
union of earlier paths `j < i`. -/
noncomputable def junction (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) (hi : 0 < i.1) : {v : V // h.IsTreeVert v} := by
  classical
  have hne : (h.fullInternalPath i).filter (fun v ↦ v ∈ h.coveredBefore i) ≠ [] := by
    obtain ⟨c, hc1, hc2⟩ := h.root_child_mem_fullInternalPath_and_coveredBefore hi
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc1, decide_eq_true hc2⟩)
  exact ((h.fullInternalPath i).filter (fun v ↦ v ∈ h.coveredBefore i)).getLast hne

/-- The `i`-th indexed path of internal vertices (`i : Fin (n - k)`): `fullInternalPath h 0` for
`i = 0`, and `junction h i hi :: strictNew` for `0 < i.1`. -/
noncomputable def indexedPath (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : List {v : V // h.IsTreeVert v} := by
  classical
  exact if hi : 0 < i.1 then
    h.junction i hi :: (h.fullInternalPath i).filter (fun v ↦ v ∉ h.coveredBefore i)
  else
    h.fullInternalPath i

/-- For `i = 0`, `indexedPath h i = fullInternalPath h i`. -/
theorem indexedPath_of_eq_zero (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} (hi : i.1 = 0) : h.indexedPath i = h.fullInternalPath i := by
  unfold indexedPath; simp [hi]

private theorem list_eq_filter_append_filter_not {α : Type*} (L : List α) (P : α → Bool)
    (hanti : ∀ (idx₁ idx₂ : ℕ) (h₁ : idx₁ < L.length) (h₂ : idx₂ < L.length),
      idx₁ ≤ idx₂ → P L[idx₂] = true → P L[idx₁] = true) :
    L = L.filter P ++ L.filter (fun v ↦ !P v) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : P a = true
    · have ht_anti : ∀ (idx₁ idx₂ : ℕ) (h₁ : idx₁ < t.length) (h₂ : idx₂ < t.length),
          idx₁ ≤ idx₂ → P t[idx₂] = true → P t[idx₁] = true := by
        intro idx₁ idx₂ h₁ h₂ hle hp2
        exact hanti (idx₁ + 1) (idx₂ + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
          (Nat.succ_le_succ hle) hp2
      rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [ha]), List.cons_append]
      congr 1
      exact ih ht_anti
    · simp only [Bool.not_eq_true] at ha
      have hall : ∀ y ∈ t, P y = false := by
        intro y hy
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
        by_contra hpy
        simp only [Bool.not_eq_false] at hpy
        have := hanti 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx)
          (Nat.zero_le _) hpy
        simp [ha] at this
      have hf1 : (a :: t).filter P = [] := by
        rw [List.filter_cons_of_neg (by simp [ha]), List.filter_eq_nil_iff]
        intro y hy; simp [hall y hy]
      have hf2 : (a :: t).filter (fun v ↦ !P v) = a :: t := by
        rw [List.filter_cons_of_pos (by simp [ha])]
        congr 1
        exact List.filter_eq_self.mpr fun y hy ↦ by simp [hall y hy]
      rw [hf1, hf2, List.nil_append]

/-- For `0 < i.1`, `indexedPath h i` starts with `junction h i hi` and is a suffix of
`fullInternalPath h i`. -/
theorem indexedPath_suffix_of_pos (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} (hi : 0 < i.1) :
    ∃ pref : List {v : V // h.IsTreeVert v},
      h.fullInternalPath i = pref ++ h.indexedPath i ∧
        (∀ v ∈ pref, v ∈ h.coveredBefore i) := by
  classical
  let L := h.fullInternalPath i
  let P := fun v : {v : V // h.IsTreeVert v} ↦ decide (v ∈ h.coveredBefore i)
  have hanti : ∀ (idx₁ idx₂ : ℕ) (h₁ : idx₁ < L.length) (h₂ : idx₂ < L.length),
      idx₁ ≤ idx₂ → P L[idx₂] = true → P L[idx₁] = true := by
    intro idx₁ idx₂ h₁ h₂ hle hp2
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hp2
    · exact decide_eq_true (h.mem_coveredBefore_of_lt_idx hlt h₂ (of_decide_eq_true hp2))
  have hsplit : L = L.filter P ++ L.filter (fun v ↦ !P v) :=
    list_eq_filter_append_filter_not L P hanti
  have hne : L.filter P ≠ [] := by
    obtain ⟨c, hc1, hc2⟩ := h.root_child_mem_fullInternalPath_and_coveredBefore hi
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc1, decide_eq_true hc2⟩)
  have hconcat : L.filter P = (L.filter P).dropLast ++ [h.junction i hi] :=
    (List.dropLast_append_getLast hne).symm
  refine ⟨(L.filter P).dropLast, ?_, fun v hv ↦ ?_⟩
  · unfold indexedPath
    rw [dite_eq_left hi]
    calc L = L.filter P ++ L.filter (fun v ↦ !P v) := hsplit
      _ = ((L.filter P).dropLast ++ [h.junction i hi]) ++ L.filter (fun v ↦ !P v) := by
          rw [← hconcat]
      _ = (L.filter P).dropLast ++ (h.junction i hi :: L.filter (fun v ↦ !P v)) := by
          simp [List.append_assoc]
  · have hv_mem : v ∈ L.filter P := List.dropLast_subset _ hv
    exact of_decide_eq_true (List.mem_filter.mp hv_mem).2

/-- Every vertex in `h.indexedPath i` belongs to `h.fullInternalPath i`. -/
theorem mem_fullInternalPath_of_mem_indexedPath (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} {v : {v : V // h.IsTreeVert v}} (hv : v ∈ h.indexedPath i) :
    v ∈ h.fullInternalPath i := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rwa [h.indexedPath_of_eq_zero hi0] at hv
  · obtain ⟨pref, hpref, _⟩ := h.indexedPath_suffix_of_pos hipos
    rw [hpref]; exact List.mem_append_right pref hv

/-- `h.indexedPath i` has no duplicate vertices. -/
theorem indexedPath_nodup (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : (h.indexedPath i).Nodup := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [h.indexedPath_of_eq_zero hi0]; exact h.fullInternalPath_nodup i
  · obtain ⟨pref, hpref, _⟩ := h.indexedPath_suffix_of_pos hipos
    have hnd := h.fullInternalPath_nodup i
    rw [hpref, List.nodup_append] at hnd
    exact hnd.2.1

/-- For `0 < i.1`, `h.junction i hi` belongs to `h.fullInternalPath i` and `h.coveredBefore i`. -/
theorem junction_mem_fullInternalPath_and_coveredBefore
    (h : IsOneComponentTreeChildDAG D n k leaf) {i : Fin (n - k)} (hi : 0 < i.1) :
    h.junction i hi ∈ h.fullInternalPath i ∧ h.junction i hi ∈ h.coveredBefore i := by
  classical
  have hmem : h.junction i hi ∈ (h.fullInternalPath i).filter (fun v ↦ v ∈ h.coveredBefore i) :=
    List.getLast_mem _
  rw [List.mem_filter] at hmem
  exact ⟨hmem.1, of_decide_eq_true hmem.2⟩

/-- For `0 < i.1`, every vertex in `(h.indexedPath i).tail` does not belong to
`h.coveredBefore i`. -/
theorem not_mem_coveredBefore_of_mem_tail_indexedPath
    (h : IsOneComponentTreeChildDAG D n k leaf) {i : Fin (n - k)} (hi : 0 < i.1)
    {v : {v : V // h.IsTreeVert v}} (hv : v ∈ (h.indexedPath i).tail) :
    v ∉ h.coveredBefore i := by
  classical
  unfold indexedPath at hv
  rw [dite_eq_left hi, List.tail_cons, List.mem_filter] at hv
  exact decide_eq_true_iff.mp hv.2

/-- The strictly new internal vertices introduced on path `i` (`fullInternalPath h 0` for `i = 0`,
and `(indexedPath h i).tail` for `0 < i.1`). -/
noncomputable def newInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : List {v : V // h.IsTreeVert v} := by
  classical
  exact if 0 < i.1 then
    (h.fullInternalPath i).filter (fun v ↦ v ∉ h.coveredBefore i)
  else
    h.fullInternalPath i

/-- For `i = 0`, `newInternalPath h i = indexedPath h i = fullInternalPath h i`. -/
theorem newInternalPath_of_eq_zero (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} (hi : i.1 = 0) : h.newInternalPath i = h.fullInternalPath i := by
  unfold newInternalPath; simp [hi]

/-- For `0 < i.1`, `indexedPath h i = junction h i hi :: newInternalPath h i`. -/
theorem indexedPath_eq_cons_newInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} (hi : 0 < i.1) :
    h.indexedPath i = h.junction i hi :: h.newInternalPath i := by
  unfold indexedPath newInternalPath; simp [hi]

/-- Every vertex in `h.newInternalPath i` belongs to `h.indexedPath i`. -/
theorem mem_indexedPath_of_mem_newInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} {v : {v : V // h.IsTreeVert v}} (hv : v ∈ h.newInternalPath i) :
    v ∈ h.indexedPath i := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rwa [h.indexedPath_of_eq_zero hi0, ← h.newInternalPath_of_eq_zero hi0]
  · rw [h.indexedPath_eq_cons_newInternalPath hipos]; exact List.mem_cons_of_mem _ hv

/-- Every vertex in `h.newInternalPath i` belongs to `h.fullInternalPath i`. -/
theorem mem_fullInternalPath_of_mem_newInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} {v : {v : V // h.IsTreeVert v}} (hv : v ∈ h.newInternalPath i) :
    v ∈ h.fullInternalPath i :=
  h.mem_fullInternalPath_of_mem_indexedPath (h.mem_indexedPath_of_mem_newInternalPath hv)

/-- `h.newInternalPath i` has no duplicate vertices. -/
theorem newInternalPath_nodup (h : IsOneComponentTreeChildDAG D n k leaf)
    (i : Fin (n - k)) : (h.newInternalPath i).Nodup := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [h.newInternalPath_of_eq_zero hi0]; exact h.fullInternalPath_nodup i
  · have hnd := h.indexedPath_nodup i
    rw [h.indexedPath_eq_cons_newInternalPath hipos, List.nodup_cons] at hnd
    exact hnd.2

/-- Every vertex in `h.newInternalPath i` does not belong to `h.coveredBefore i`. -/
theorem not_mem_coveredBefore_of_mem_newInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} {v : {v : V // h.IsTreeVert v}} (hv : v ∈ h.newInternalPath i) :
    v ∉ h.coveredBefore i := by
  classical
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rintro ⟨j, hji, _⟩; exact absurd (Fin.lt_def.mp hji) (by omega)
  · unfold newInternalPath at hv
    rw [ite_eq_left hipos, List.mem_filter] at hv
    exact decide_eq_true_iff.mp hv.2

/-- Distinct new internal paths `h.newInternalPath j` and `h.newInternalPath i` (`j ≠ i`) are
disjoint. -/
theorem disjoint_newInternalPath (h : IsOneComponentTreeChildDAG D n k leaf)
    {j i : Fin (n - k)} (hji : j ≠ i) :
    List.Disjoint (h.newInternalPath j) (h.newInternalPath i) := by
  intro v hvj hvi
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · exact h.not_mem_coveredBefore_of_mem_newInternalPath hvi
      ⟨j, hlt, h.mem_fullInternalPath_of_mem_newInternalPath hvj⟩
  · exact h.not_mem_coveredBefore_of_mem_newInternalPath hvj
      ⟨i, hgt, h.mem_fullInternalPath_of_mem_newInternalPath hvi⟩

/-- Cumulative union of `fullInternalPath` up to `i` coincides with cumulative union of
`newInternalPath` up to `i`. -/
theorem mem_fullInternalPath_iff_exists_le_newInternalPath
    (h : IsOneComponentTreeChildDAG D n k leaf) (i : Fin (n - k))
    (v : {v : V // h.IsTreeVert v}) :
    (∃ j : Fin (n - k), j ≤ i ∧ v ∈ h.fullInternalPath j) ↔
      (∃ j : Fin (n - k), j ≤ i ∧ v ∈ h.newInternalPath j) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, i.1 = m := ⟨i.1, rfl⟩
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    subst hm
    constructor
    · rintro ⟨j, hji, hvj⟩
      rcases lt_or_eq_of_le hji with hlt | rfl
      · obtain ⟨l, hlj, hvl⟩ := (ih j.1 (Fin.lt_def.mp hlt) j rfl).mp ⟨j, le_rfl, hvj⟩
        exact ⟨l, le_trans hlj (le_of_lt hlt), hvl⟩
      · rcases Nat.eq_zero_or_pos j.1 with hi0 | hipos
        · exact ⟨j, le_rfl, by rwa [h.newInternalPath_of_eq_zero hi0]⟩
        · obtain ⟨pref, hpref, hcov⟩ := h.indexedPath_suffix_of_pos hipos
          rw [hpref, h.indexedPath_eq_cons_newInternalPath hipos, List.mem_append,
            List.mem_cons] at hvj
          rcases hvj with hv_pref | rfl | hv_new
          · obtain ⟨j₀, hj₀i, hvj₀⟩ := hcov v hv_pref
            obtain ⟨l, hlj₀, hvl⟩ :=
              (ih j₀.1 (Fin.lt_def.mp hj₀i) j₀ rfl).mp ⟨j₀, le_rfl, hvj₀⟩
            exact ⟨l, le_trans hlj₀ (le_of_lt hj₀i), hvl⟩
          · obtain ⟨j₀, hj₀i, hvj₀⟩ := (h.junction_mem_fullInternalPath_and_coveredBefore hipos).2
            obtain ⟨l, hlj₀, hvl⟩ :=
              (ih j₀.1 (Fin.lt_def.mp hj₀i) j₀ rfl).mp ⟨j₀, le_rfl, hvj₀⟩
            exact ⟨l, le_trans hlj₀ (le_of_lt hj₀i), hvl⟩
          · exact ⟨j, le_rfl, hv_new⟩
    · rintro ⟨j, hji, hvj⟩
      exact ⟨j, hji, h.mem_fullInternalPath_of_mem_newInternalPath hvj⟩

/-- Every internal vertex of `h.removedReticulationTree` belongs to `h.newInternalPath i` for a
unique `i : Fin (n - k)`. -/
theorem existsUnique_mem_newInternalPath_of_internal
    (h : IsOneComponentTreeChildDAG D n k leaf)
    {v : {v : V // h.IsTreeVert v}} (hvr : v ≠ h.treeRoot) (hvl : ¬ IsLeafNode D v.1) :
    ∃! i : Fin (n - k), v ∈ h.newInternalPath i := by
  obtain ⟨x, hreach⟩ := h.exists_treeLeaf_reflTransGen_removedReticulationTree v
  obtain ⟨i, hi⟩ := h.sortedTreeLeaf_surjective x
  have hleaf_eq : h.treeLeafEmbedding x = h.treeLeafVert i := by
    unfold treeLeafVert; rw [hi]
  rw [hleaf_eq] at hreach
  have hv_full : v ∈ h.fullInternalPath i :=
    (h.mem_fullInternalPath_iff i v).mpr ⟨hvr, fun heq ↦ hvl (heq ▸ h.isLeafNode_treeLeafVert i),
      hreach⟩
  obtain ⟨j, _, hvj⟩ :=
    (h.mem_fullInternalPath_iff_exists_le_newInternalPath i v).mp ⟨i, le_rfl, hv_full⟩
  refine ⟨j, hvj, fun j' hvj' ↦ ?_⟩
  by_contra hne
  exact h.disjoint_newInternalPath hne hvj' hvj

/-- For `0 < i.1`, `h.junction i hi` belongs to `h.newInternalPath l` for a unique `l < i`. -/
theorem existsUnique_junction_mem_newInternalPath
    (h : IsOneComponentTreeChildDAG D n k leaf) {i : Fin (n - k)} (hi : 0 < i.1) :
    ∃! l : Fin (n - k), l < i ∧ h.junction i hi ∈ h.newInternalPath l := by
  obtain ⟨j₀, hj₀i, hvj₀⟩ := (h.junction_mem_fullInternalPath_and_coveredBefore hi).2
  obtain ⟨l, hlj₀, hvl⟩ :=
    (h.mem_fullInternalPath_iff_exists_le_newInternalPath j₀ (h.junction i hi)).mp
      ⟨j₀, le_rfl, hvj₀⟩
  refine ⟨l, ⟨lt_of_le_of_lt hlj₀ hj₀i, hvl⟩, fun l' ⟨_, hvl'⟩ ↦ ?_⟩
  by_contra hne
  exact h.disjoint_newInternalPath hne hvl' hvl

/-- Every junction `h.junction i hi` (`0 < i.1`) is a binary internal node (`IsTreeNode`) of
`h.removedReticulationTree`. -/
theorem isTreeNode_junction (h : IsOneComponentTreeChildDAG D n k leaf)
    {i : Fin (n - k)} (hi : 0 < i.1) :
    IsTreeNode h.removedReticulationTree (h.junction i hi) := by
  classical
  let u := h.junction i hi
  obtain ⟨hu_full, _⟩ := h.junction_mem_fullInternalPath_and_coveredBefore hi
  obtain ⟨l, ⟨hli, hu_new_l⟩, _⟩ := h.existsUnique_junction_mem_newInternalPath hi
  have hu_full_l : u ∈ h.fullInternalPath l :=
    h.mem_fullInternalPath_of_mem_newInternalPath hu_new_l
  have hsucc : ∀ (m : Fin (n - k)) (hm : u ∈ h.fullInternalPath m),
      ∃ w : {v : V // h.IsTreeVert v},
        h.removedReticulationTree.Adj u w ∧
          (w ∈ h.fullInternalPath m ∨ w = h.treeLeafVert m) := by
    intro m hm
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
    have hrv := h.rootVerts_treeLeafVert_eq_fullInternalPath m
    have hidx_rv : idx + 1 < (h.rootVerts (h.treeLeafVert m)).length := by
      rw [hrv, ← List.cons_append]; simp; omega
    have hidx_rv2 : idx + 2 < (h.rootVerts (h.treeLeafVert m)).length := by
      rw [hrv, ← List.cons_append]; simp; omega
    have hadj := (h.isChain_rootVerts (h.treeLeafVert m)).getElem (idx + 1) hidx_rv2
    have hget1 : (h.rootVerts (h.treeLeafVert m))[idx + 1]'hidx_rv = u := by
      simp only [hrv, List.getElem_cons_succ, List.getElem_append_left hidx]
      exact hget
    rw [hget1] at hadj
    refine ⟨(h.rootVerts (h.treeLeafVert m))[idx + 2]'hidx_rv2, hadj, ?_⟩
    by_cases hlast : idx + 1 = (h.fullInternalPath m).length
    · right
      simp only [hrv, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      simp [show idx + 1 - (h.fullInternalPath m).length = 0 by omega]
    · left
      simp only [hrv, List.getElem_cons_succ,
        List.getElem_append_left (show idx + 1 < (h.fullInternalPath m).length by omega)]
      exact List.getElem_mem (by omega)
  obtain ⟨w₁, hadj₁, hw₁⟩ := hsucc l hu_full_l
  obtain ⟨w₂, hadj₂, hw₂⟩ := hsucc i hu_full
  have hne_w : w₁ ≠ w₂ := by
    intro heq
    subst heq
    rcases hw₁ with hw₁_in | hw₁_leaf
    · have hw₁_cov : w₁ ∈ h.coveredBefore i := ⟨l, hli, hw₁_in⟩
      obtain ⟨pref, hpref, _⟩ := h.indexedPath_suffix_of_pos hi
      rw [h.indexedPath_eq_cons_newInternalPath hi] at hpref
      have hnd := h.fullInternalPath_nodup i
      rw [hpref] at hnd
      have hu_idx : (h.fullInternalPath i).idxOf u = pref.length := by
        rw [hpref, List.idxOf_append_of_notMem]
        · rw [List.idxOf_cons_self, add_zero]
        · intro hu_pref
          rw [List.nodup_append] at hnd
          exact hnd.2.2 u hu_pref u List.mem_cons_self rfl
      rcases hw₂ with hw₂_in | hw₂_leaf
      · have hgt_idx : (h.fullInternalPath i).idxOf u < (h.fullInternalPath i).idxOf w₁ := by
          have hrv := h.rootVerts_treeLeafVert_eq_fullInternalPath i
          have hpref_w : h.rootVerts u <+: h.rootVerts w₁ :=
            (h.mem_rootVerts_iff_prefix).mp
              ((h.mem_rootVerts_iff_reflTransGen).mpr (Relation.ReflTransGen.single hadj₁))
          have hne_uw : u ≠ w₁ := h.isAcyclic_removedReticulationTree.isLoopless.ne_of_adj hadj₁
          have hlt_len : (h.rootVerts u).length < (h.rootVerts w₁).length := by
            have hle := hpref_w.length_le
            rcases eq_or_lt_of_le hle with heq_len | hlt_len
            · exfalso
              have hrv_eq : h.rootVerts u = h.rootVerts w₁ := hpref_w.eq_of_length heq_len
              have hlast1 := h.rootVerts_getLast? u
              have hlast2 := h.rootVerts_getLast? w₁
              rw [hrv_eq, hlast2, Option.some.injEq] at hlast1
              exact hne_uw hlast1.symm
            · exact hlt_len
          have hmem_u_rv : u ∈ h.rootVerts (h.treeLeafVert i) := by
            rw [hrv, ← List.cons_append]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ hu_full)
          have hmem_w_rv : w₁ ∈ h.rootVerts (h.treeLeafVert i) := by
            rw [hrv, ← List.cons_append]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ hw₂_in)
          have hpu : h.rootVerts u <+: h.rootVerts (h.treeLeafVert i) :=
            (h.mem_rootVerts_iff_prefix).mp hmem_u_rv
          have hpw : h.rootVerts w₁ <+: h.rootVerts (h.treeLeafVert i) :=
            (h.mem_rootVerts_iff_prefix).mp hmem_w_rv
          have idx_u_rv : (h.rootVerts (h.treeLeafVert i)).idxOf u =
              (h.fullInternalPath i).idxOf u + 1 := by
            rw [hrv]
            have hne_r : h.treeRoot ≠ u := ((h.mem_fullInternalPath_iff i u).mp hu_full).1.symm
            rw [List.idxOf_cons_ne _ hne_r, List.idxOf_append_of_mem hu_full]
          have idx_w_rv : (h.rootVerts (h.treeLeafVert i)).idxOf w₁ =
              (h.fullInternalPath i).idxOf w₁ + 1 := by
            rw [hrv]
            have hne_r : h.treeRoot ≠ w₁ := ((h.mem_fullInternalPath_iff i w₁).mp hw₂_in).1.symm
            rw [List.idxOf_cons_ne _ hne_r, List.idxOf_append_of_mem hw₂_in]
          have sub_u : (h.rootVerts u).idxOf u = (h.fullInternalPath i).idxOf u + 1 := by
            rw [idxOf_eq_of_prefix hpu (h.self_mem_rootVerts _), idx_u_rv]
          have sub_w : (h.rootVerts w₁).idxOf w₁ = (h.fullInternalPath i).idxOf w₁ + 1 := by
            rw [idxOf_eq_of_prefix hpw (h.self_mem_rootVerts _), idx_w_rv]
          have last_u : (h.rootVerts u).idxOf u + 1 = (h.rootVerts u).length := by
            have hlast := h.rootVerts_getLast? u
            have hnd_u := h.rootVerts_nodup u
            have hne_nil : h.rootVerts u ≠ [] := by intro hnil; simp [hnil] at hlast
            have hgl : (h.rootVerts u).getLast hne_nil = u := by
              rw [List.getLast_eq_iff_getLast?_eq_some]; exact hlast
            have := idxOf_getLast_eq hnd_u hne_nil
            rw [hgl] at this; omega
          have last_w : (h.rootVerts w₁).idxOf w₁ + 1 = (h.rootVerts w₁).length := by
            have hlast := h.rootVerts_getLast? w₁
            have hnd_w := h.rootVerts_nodup w₁
            have hne_nil : h.rootVerts w₁ ≠ [] := by intro hnil; simp [hnil] at hlast
            have hgl : (h.rootVerts w₁).getLast hne_nil = w₁ := by
              rw [List.getLast_eq_iff_getLast?_eq_some]; exact hlast
            have := idxOf_getLast_eq hnd_w hne_nil
            rw [hgl] at this; omega
          omega
        have hw₁_not_pref : w₁ ∉ pref := by
          intro hw₁_pref
          have hidx_pref : (h.fullInternalPath i).idxOf w₁ < pref.length := by
            rw [hpref, List.idxOf_append_of_mem hw₁_pref]
            exact List.idxOf_lt_length_iff.mpr hw₁_pref
          omega
        rw [hpref, List.mem_append, List.mem_cons] at hw₂_in
        rcases hw₂_in with h1 | rfl | h2
        · exact absurd h1 hw₁_not_pref
        · exact h.isAcyclic_removedReticulationTree.isLoopless.ne_of_adj hadj₁ rfl
        · exact absurd hw₁_cov (h.not_mem_coveredBefore_of_mem_newInternalPath h2)
      · rw [hw₂_leaf] at hw₁_in
        have hout0 :=
          (h.outDegree_removedReticulationTree_eq_zero_iff).mpr (h.isLeafNode_treeLeafVert i)
        rcases h.isTreeNode_or_isReticulationParent_of_mem_fullInternalPath hw₁_in with ht | hp
        · have := ht.2; omega
        · have := h.outDegree_removedReticulationTree_of_isReticulationParent hp; omega
    · rw [hw₁_leaf] at hw₂
      rcases hw₂ with hw₂_in | hw₂_leaf
      · have hout0 :=
          (h.outDegree_removedReticulationTree_eq_zero_iff).mpr (h.isLeafNode_treeLeafVert l)
        rcases h.isTreeNode_or_isReticulationParent_of_mem_fullInternalPath hw₂_in with ht | hp
        · have := ht.2; omega
        · have := h.outDegree_removedReticulationTree_of_isReticulationParent hp; omega
      · exact (ne_of_lt hli) (h.treeLeafVert_injective hw₂_leaf)
  have hout2 : 2 ≤ h.removedReticulationTree.outDegree u := by
    have hsub : ({w₁, w₂} : Set {v : V // h.IsTreeVert v}) ⊆
        h.removedReticulationTree.outNeighborSet u := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · exact hadj₁
      · rw [Set.mem_singleton_iff.mp hx2]; exact hadj₂
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hne_w, ← outDegree_def] at hcard
    exact hcard
  have hnot_ret : ¬ IsReticulationParent D u.1 := by
    intro hp
    have := h.outDegree_removedReticulationTree_of_isReticulationParent (v := u) hp
    omega
  rw [h.isTreeNode_removedReticulationTree_iff]
  refine ⟨?_, hnot_ret⟩
  rcases h.1.node_category u.1 with ⟨h1, h2⟩ | hleaf | htree | hret
  · exact absurd (Subtype.ext ((h.1.eq_root_of_isRootNode ⟨h1, h2⟩).trans h.treeRoot_coe.symm))
      ((h.mem_fullInternalPath_iff i u).mp hu_full).1
  · exfalso
    have hout0 := (h.outDegree_removedReticulationTree_eq_zero_iff (v := u)).mpr hleaf
    omega
  · exact htree
  · exact absurd hret u.2.1

end IsOneComponentTreeChildDAG

end Papers.arxiv_2110_03842

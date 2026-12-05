module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritajit Majumdar, Debasmita Bhoumik, Dhiraj
   Madan, Dhinakaran Vinayagamurthy, Shesha Raghunathan, Susmita Sur-Kolay, "Depth Optimized
   Ansatz Circuit in QAOA for Max-Cut", arXiv:2110.04637, https://arxiv.org/abs/2110.04637.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Rooted Spanning Trees, Branching Factors, Delayed Start, and Problem 1

This module formalizes the graph-theoretic definitions and structural bounds from Sections 2.2
and 3 of *Depth Optimized Ansatz Circuit in QAOA for Max-Cut* (`arXiv:2110.04637`):

- Rooted spanning trees (`IsSpanningTree`), vertex **level** (`level`, `main.tex:270-272`),
  **tree height** (`treeHeight`, `main.tex:213`), and **branching factor** (`branchingFactor`,
  `main.tex:266-268`), including the degree identity `branchingFactor_root` and
  `branchingFactor_add_one_eq_degree`.
- Canonical orientation of rooted tree edges (`parentEdge`, `edgeChild`, `edgeParent`) and the
  strict edge-ancestor relation (`IsAncestorEdge`), proved equivalent to membership on the unique
  root-to-child geodesic path (`isAncestorEdge_iff_mem_uniquePath_edges`).
- **Problem 1** (`main.tex:289-296`): valid ancestor-distinct edge colorings
  (`AncestorEdgeColoring`, `AncestorEdgeColorable`, `ancestorChromaticIndex`, `problem1OptColors`)
  built directly on `SimpleGraph.EdgeColoring` from `TauCeti`.
- **Ordered circuit step schedules** (`TreeStepSchedule`, `minStepDepth`) modeling conditions (i)
  and (ii) of Section 2.2 (`main.tex:180-182`) and proving the **Delayed Start** lower bound
  (`delayed_start_lower_bound`, `main.tex:274`) as well as universal `(n - 1)`-colorability of
  every `n`-vertex rooted tree (`exists_treeStepSchedule_card_sub_one`).
-/

public section

namespace Papers.arxiv_2110_04637

open SimpleGraph

/-! ### Rooted Spanning Trees, Levels, Height, and Branching Factor -/

section RootedSpanningTree

variable {V : Type*}

/-- A spanning tree of a simple graph `G` is an acyclic connected spanning subgraph `T ≤ G`. -/
structure IsSpanningTree (G T : SimpleGraph V) : Prop where
  /-- Every edge of `T` belongs to `G`. -/
  le : T ≤ G
  /-- `T` is a tree (connected and acyclic). -/
  isTree : T.IsTree

/-- Every spanning tree is connected. -/
theorem IsSpanningTree.connected {G T : SimpleGraph V} (h : IsSpanningTree G T) : T.Connected :=
  h.isTree.connected

/-- Every spanning tree is acyclic. -/
theorem IsSpanningTree.isAcyclic {G T : SimpleGraph V} (h : IsSpanningTree G T) : T.IsAcyclic :=
  h.isTree.isAcyclic

/-- Every spanning tree on a finite vertex set of size `n` has `n - 1` edges. -/
theorem IsSpanningTree.card_edgeFinset_add_one [Fintype V] {G T : SimpleGraph V}
    [Fintype T.edgeSet] (h : IsSpanningTree G T) :
    T.edgeFinset.card + 1 = Fintype.card V :=
  h.isTree.card_edgeFinset

/-- The **level** of a vertex `v` in a graph `T` rooted at `r` (`main.tex:270-272`):
the shortest-path distance from `r` to `v`. -/
noncomputable def level (T : SimpleGraph V) (r v : V) : ℕ :=
  T.vertexLength r v

/-- `level T r v` equals `T.vertexLength r v`. -/
theorem level_eq_vertexLength (T : SimpleGraph V) (r v : V) :
    level T r v = T.vertexLength r v := by
  unfold level
  rfl

/-- The root vertex has level `0` (`main.tex:270`). -/
@[simp]
theorem level_root (T : SimpleGraph V) (r : V) : level T r r = 0 :=
  T.vertexLength_self r

/-- If `v` is discovered from `u` in a rooted tree `T`, then `level(v) = level(u) + 1`
(`main.tex:270`). -/
theorem level_of_isChild {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : hT.IsChild r u v) :
    level T r v = level T r u + 1 :=
  h.vertexLength_eq

/-- For any non-root vertex `v`, the level of its parent plus one equals the level of `v`. -/
theorem level_treeParent_add_one {T : SimpleGraph V} (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    level T r (hT.treeParent r v) + 1 = level T r v :=
  hT.vertexLength_treeParent_add_one hv

/-- In a rooted tree, only the root has level `0`. -/
theorem level_eq_zero_iff {T : SimpleGraph V} (hT : T.IsTree) {r v : V} :
    level T r v = 0 ↔ v = r :=
  hT.vertexLength_eq_zero_iff

/-- A strict ancestor has strictly smaller level. -/
theorem level_lt_of_isAncestor_ne {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hanc : hT.IsAncestor r u v) (hne : u ≠ v) :
    level T r u < level T r v :=
  hT.vertexLength_lt_of_isAncestor_ne hanc hne

/-- In a finite rooted tree on `n` vertices, every vertex has level strictly less than `n`
(`main.tex:324`, ensuring `n - l_v > 0`). -/
theorem level_lt_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    level T r v < Fintype.card V := by
  classical
  have hcard : (hT.ancestorFinset r v).card = level T r v + 1 := hT.card_ancestorFinset r v
  have hle : (hT.ancestorFinset r v).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- The **height** of a finite rooted tree `(T, r)` is the maximum vertex level. -/
noncomputable def treeHeight [Fintype V] (T : SimpleGraph V) (r : V) : ℕ :=
  Finset.univ.sup (level T r)

/-- Every vertex level is bounded above by the tree height. -/
theorem level_le_treeHeight [Fintype V] (T : SimpleGraph V) (r v : V) :
    level T r v ≤ treeHeight T r :=
  Finset.le_sup (f := level T r) (Finset.mem_univ v)

/-- The height of a tree is at most `k` iff every vertex has level at most `k`. -/
theorem treeHeight_le_iff [Fintype V] (T : SimpleGraph V) (r : V) (k : ℕ) :
    treeHeight T r ≤ k ↔ ∀ v : V, level T r v ≤ k := by
  simp [treeHeight]

/-- Any rooted tree on `n` vertices has height at most `n - 1` (`main.tex:128, 187, 213`). -/
theorem treeHeight_le_card_sub_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    treeHeight T r ≤ Fintype.card V - 1 := by
  rw [treeHeight_le_iff]
  intro v
  have h := level_lt_card hT r v
  omega

/-- The **branching factor** of a vertex `v` in a locally finite rooted tree `(T, r)`
(`main.tex:266-268`): the number of children discovered from `v`. -/
noncomputable def branchingFactor {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (r v : V) : ℕ :=
  (hT.childrenFinset r v).card

/-- `branchingFactor` equals the cardinality of `childrenFinset`. -/
theorem branchingFactor_eq_card_childrenFinset {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] (r v : V) :
    branchingFactor hT r v = (hT.childrenFinset r v).card := by
  unfold branchingFactor
  rfl

/-- The branching factor of the root equals its degree in the tree (`main.tex:268`). -/
theorem branchingFactor_root {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] (r : V) :
    branchingFactor hT r r = T.degree r := by
  unfold branchingFactor
  rw [← T.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [IsTree.mem_childrenFinset_iff, mem_neighborFinset]
  exact ⟨fun h ↦ h.adj, fun hadj ↦ ⟨hadj, hT.isAncestor_root r v⟩⟩

/-- For every non-root vertex `v`, `branchingFactor v + 1 = degree v`, i.e., its branching factor
is one less than its degree in `T` (`main.tex:268`). -/
theorem branchingFactor_add_one_eq_degree {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {r v : V} (hv : v ≠ r) :
    branchingFactor hT r v + 1 = T.degree v := by
  classical
  unfold branchingFactor
  rw [← T.card_neighborFinset_eq_degree]
  have hp_not_child : hT.treeParent r v ∉ hT.childrenFinset r v := by
    rw [IsTree.mem_childrenFinset_iff]
    intro hchild
    have h1 := hchild.vertexLength_eq
    have h2 := hT.vertexLength_treeParent_add_one hv
    omega
  have hinsert : insert (hT.treeParent r v) (hT.childrenFinset r v) = T.neighborFinset v := by
    ext w
    simp only [Finset.mem_insert, IsTree.mem_childrenFinset_iff, mem_neighborFinset]
    constructor
    · rintro (rfl | hw)
      · exact (hT.adj_treeParent hv).symm
      · exact hw.adj
    · intro hadj
      rcases hT.adj_iff_isChild_or_isChild (o := r).mp hadj with hvw | hwv
      · exact Or.inr hvw
      · exact Or.inl (hT.isAncestor_treeParent_of_isChild hwv).symm
  rw [← hinsert, Finset.card_insert_of_notMem hp_not_child]

/-- For every non-root vertex `v`, its branching factor equals `T.degree v - 1` (`main.tex:268`). -/
theorem branchingFactor_of_ne_root {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {r v : V} (hv : v ≠ r) :
    branchingFactor hT r v = T.degree v - 1 := by
  have h := branchingFactor_add_one_eq_degree hT hv
  omega

/-- The sum of branching factors over all vertices of a finite rooted tree equals `|V| - 1`. -/
theorem sum_branchingFactor_add_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] (r : V) :
    (∑ v : V, branchingFactor hT r v) + 1 = Fintype.card V := by
  classical
  have hbi : (Finset.univ.biUnion (fun v : V ↦ hT.childrenFinset r v)) = Finset.univ.erase r := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, IsTree.mem_childrenFinset_iff,
      Finset.mem_erase, and_true]
    exact ⟨fun ⟨_, h⟩ ↦ h.ne_root, fun hw ↦ ⟨hT.treeParent r w, hT.isChild_treeParent hw⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset V)) (hT.childrenFinset r) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (hT.childrenFinset r u₁) (hT.childrenFinset r u₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [IsTree.mem_childrenFinset_iff] at hw₁ hw₂
    exact hne (hw₁.unique_parent hw₂)
  have hcard :
      (Finset.univ.biUnion (fun v : V ↦ hT.childrenFinset r v)).card =
        ∑ v : V, (hT.childrenFinset r v).card :=
    Finset.card_biUnion hdisj
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [hbi, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hcard
  change (∑ v : V, (hT.childrenFinset r v).card) + 1 = Fintype.card V
  omega

/-! ### Canonical Edge Orientation and Edge Ancestry -/

/-- The unique tree edge connecting a non-root vertex `v` to its parent `treeParent r v`. -/
noncomputable def parentEdge {T : SimpleGraph V} (hT : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    T.edgeSet :=
  ⟨s(hT.treeParent r v, v), hT.adj_treeParent hv⟩

private theorem existsUnique_child_of_edge {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (e : T.edgeSet) :
    ∃! v : {w : V // w ≠ r}, parentEdge hT r v.2 = e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : T.Adj u v := he
    have huniq : ∀ {v₁ v₂ : {w : V // w ≠ r}},
        parentEdge hT r v₁.2 = parentEdge hT r v₂.2 → v₁ = v₂ := by
      intro v₁ v₂ h
      have hsym : s(hT.treeParent r v₁.1, v₁.1) = s(hT.treeParent r v₂.1, v₂.1) :=
        congrArg Subtype.val h
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hv⟩ | ⟨hp1, hp2⟩
      · exact Subtype.ext hv
      · exfalso
        have h1 := hT.vertexLength_treeParent_add_one v₁.2
        have h2 := hT.vertexLength_treeParent_add_one v₂.2
        rw [hp1] at h1
        rw [← hp2] at h2
        omega
    rcases hT.adj_iff_isChild_or_isChild (o := r).mp hadj with huv | hvu
    · refine ⟨⟨v, huv.ne_root⟩, ?_, fun w hw ↦ huniq (hw.trans ?_)⟩
      · apply Subtype.ext
        change s(hT.treeParent r v, v) = s(u, v)
        rw [hT.isAncestor_treeParent_of_isChild huv]
      · apply Subtype.ext
        change s(u, v) = s(hT.treeParent r v, v)
        rw [hT.isAncestor_treeParent_of_isChild huv]
    · refine ⟨⟨u, hvu.ne_root⟩, ?_, fun w hw ↦ huniq (hw.trans ?_)⟩
      · apply Subtype.ext
        change s(hT.treeParent r u, u) = s(u, v)
        rw [hT.isAncestor_treeParent_of_isChild hvu, Sym2.eq_swap]
      · apply Subtype.ext
        change s(u, v) = s(hT.treeParent r u, u)
        rw [hT.isAncestor_treeParent_of_isChild hvu, Sym2.eq_swap]

/-- Canonical bijection between non-root vertices and edges of a rooted tree `(T, r)`. -/
noncomputable def nonRootEquivEdgeSet {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    {v : V // v ≠ r} ≃ T.edgeSet :=
  Equiv.ofBijective (fun v ↦ parentEdge hT r v.2)
    ⟨fun _ v₂ h ↦ (existsUnique_child_of_edge hT r (parentEdge hT r v₂.2)).unique h rfl,
     fun e ↦ let ⟨v, hv, _⟩ := existsUnique_child_of_edge hT r e; ⟨v, hv⟩⟩

/-- The child (deeper) endpoint of an edge `e` in the rooted tree `(T, r)`. -/
noncomputable def edgeChild {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) : V :=
  ((nonRootEquivEdgeSet hT r).symm e).1

/-- The parent (shallower) endpoint of an edge `e` in the rooted tree `(T, r)`. -/
noncomputable def edgeParent {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) : V :=
  hT.treeParent r (edgeChild hT r e)

/-- `edgeParent hT r e` is the tree parent of `edgeChild hT r e`. -/
theorem edgeParent_eq_treeParent {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) :
    edgeParent hT r e = hT.treeParent r (edgeChild hT r e) := by
  unfold edgeParent
  rfl

/-- The child endpoint of any tree edge is distinct from the root. -/
theorem edgeChild_ne_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) :
    edgeChild hT r e ≠ r :=
  ((nonRootEquivEdgeSet hT r).symm e).2

/-- The child endpoint of `parentEdge hT r hv` is `v`. -/
@[simp]
theorem edgeChild_parentEdge {T : SimpleGraph V} (hT : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    edgeChild hT r (parentEdge hT r hv) = v :=
  congrArg Subtype.val ((nonRootEquivEdgeSet hT r).symm_apply_apply ⟨v, hv⟩)

/-- The parent endpoint of `parentEdge hT r hv` is `hT.treeParent r v`. -/
@[simp]
theorem edgeParent_parentEdge {T : SimpleGraph V} (hT : T.IsTree) (r : V) {v : V} (hv : v ≠ r) :
    edgeParent hT r (parentEdge hT r hv) = hT.treeParent r v := by
  simp [edgeParent]

/-- Every edge equals the `parentEdge` of its child endpoint. -/
theorem parentEdge_edgeChild {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) :
    parentEdge hT r (edgeChild_ne_root hT r e) = e :=
  (nonRootEquivEdgeSet hT r).apply_symm_apply e

/-- Every edge `e` is `{edgeParent e, edgeChild e}`. -/
theorem edge_val_eq_mk {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) :
    (e : Sym2 V) = s(edgeParent hT r e, edgeChild hT r e) := by
  exact (congrArg Subtype.val (parentEdge_edgeChild hT r e)).symm

/-- `edgeChild` is a child of `edgeParent` in `(T, r)`. -/
theorem isChild_edgeParent_edgeChild {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) :
    hT.IsChild r (edgeParent hT r e) (edgeChild hT r e) :=
  hT.isChild_treeParent (edgeChild_ne_root hT r e)

/-- `edgeParent e` is an endpoint of `e`. -/
theorem edgeParent_mem_edge {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) :
    edgeParent hT r e ∈ (e : Sym2 V) := by
  rw [edge_val_eq_mk hT r e]
  exact Sym2.mem_mk_left _ _

/-- `edgeChild e` is an endpoint of `e`. -/
theorem edgeChild_mem_edge {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e : T.edgeSet) :
    edgeChild hT r e ∈ (e : Sym2 V) := by
  rw [edge_val_eq_mk hT r e]
  exact Sym2.mem_mk_right _ _

/-- Distinct edges have distinct child endpoints. -/
theorem edgeChild_injective {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    Function.Injective (edgeChild hT r) := by
  intro e₁ e₂ h
  have hsub : (nonRootEquivEdgeSet hT r).symm e₁ = (nonRootEquivEdgeSet hT r).symm e₂ :=
    Subtype.ext h
  exact (nonRootEquivEdgeSet hT r).symm.injective hsub

/-- Strict **edge ancestry** in a rooted tree `(T, r)` (`main.tex:180, 283, 294`):
edge `e₁` is an ancestor of `e₂` iff the child endpoint of `e₁` is an ancestor of the parent
endpoint of `e₂`. -/
def IsAncestorEdge {T : SimpleGraph V} (hT : T.IsTree) (r : V) (e₁ e₂ : T.edgeSet) : Prop :=
  hT.IsAncestor r (edgeChild hT r e₁) (edgeParent hT r e₂)

/-- Characterization of `IsAncestorEdge` via vertex ancestry of endpoints. -/
theorem isAncestorEdge_iff {T : SimpleGraph V} (hT : T.IsTree) {r : V} {e₁ e₂ : T.edgeSet} :
    IsAncestorEdge hT r e₁ e₂ ↔ hT.IsAncestor r (edgeChild hT r e₁) (edgeParent hT r e₂) := by
  unfold IsAncestorEdge
  exact Iff.rfl

/-- `IsAncestorEdge hT r e₁ e₂` holds iff `edgeChild e₁` is a strict ancestor of `edgeChild e₂`. -/
theorem isAncestorEdge_iff_strict_child {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {e₁ e₂ : T.edgeSet} :
    IsAncestorEdge hT r e₁ e₂ ↔
      hT.IsAncestor r (edgeChild hT r e₁) (edgeChild hT r e₂) ∧ e₁ ≠ e₂ := by
  unfold IsAncestorEdge edgeParent
  rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent (edgeChild_ne_root hT r e₂)]
  constructor
  · intro h
    refine ⟨Or.inr h, fun heq ↦ ?_⟩
    subst heq
    have hlt := hT.vertexLength_treeParent_add_one (edgeChild_ne_root hT r e₁)
    have hle := hT.vertexLength_le_of_isAncestor h
    omega
  · rintro ⟨heq | hanc, hne⟩
    · exact absurd (edgeChild_injective hT r heq) hne
    · exact hanc

/-- Strict edge ancestry is irreflexive. -/
theorem isAncestorEdge_irrefl {T : SimpleGraph V} (hT : T.IsTree) {r : V} (e : T.edgeSet) :
    ¬ IsAncestorEdge hT r e e := by
  rw [isAncestorEdge_iff_strict_child]
  exact fun h ↦ h.2 rfl

/-- Strict edge ancestry is transitive. -/
theorem isAncestorEdge_trans {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {e₁ e₂ e₃ : T.edgeSet}
    (h₁₂ : IsAncestorEdge hT r e₁ e₂) (h₂₃ : IsAncestorEdge hT r e₂ e₃) :
    IsAncestorEdge hT r e₁ e₃ := by
  have h₁₂' := (isAncestorEdge_iff_strict_child hT).mp h₁₂
  exact hT.isAncestor_trans h₁₂'.1 h₂₃

/-- An ancestor edge has strictly smaller child level than any of its descendants. -/
theorem level_lt_of_isAncestorEdge {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {e₁ e₂ : T.edgeSet} (h : IsAncestorEdge hT r e₁ e₂) :
    level T r (edgeChild hT r e₁) < level T r (edgeChild hT r e₂) := by
  obtain ⟨hanc, hne⟩ := (isAncestorEdge_iff_strict_child hT).mp h
  exact level_lt_of_isAncestor_ne hT hanc (fun heq ↦ hne (edgeChild_injective hT r heq))

/-- If `u ≠ r` and `v` is a child of `u`, then the parent edge of `u` is an ancestor edge of the
parent edge of `v`. -/
theorem isAncestorEdge_parentEdge_of_isChild {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hu : u ≠ r) (huv : hT.IsChild r u v) :
    IsAncestorEdge hT r (parentEdge hT r hu) (parentEdge hT r huv.ne_root) := by
  unfold IsAncestorEdge
  rw [edgeChild_parentEdge, edgeParent_parentEdge, hT.isAncestor_treeParent_of_isChild huv]
  exact hT.isAncestor_refl r u

private theorem mem_edges_uniquePath_iff_isAncestor {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} {e : T.edgeSet} :
    e.1 ∈ (hT.uniquePath r v).edges ↔ hT.IsAncestor r (edgeChild hT r e) v := by
  constructor
  · intro hmem
    have hc_supp : edgeChild hT r e ∈ (hT.uniquePath r v).support :=
      Walk.fst_mem_support_of_mem_edges (hT.uniquePath r v)
        (by rwa [edge_val_eq_mk hT r e, Sym2.eq_swap] at hmem)
    exact hc_supp
  · intro hanc
    have hsplit :
        (hT.uniquePath r (edgeChild hT r e)).append (hT.uniquePath (edgeChild hT r e) v) =
          hT.uniquePath r v :=
      hT.uniquePath_append_of_mem_support hanc
    rw [← hsplit, Walk.edges_append, List.mem_append]
    left
    have hchild := isChild_edgeParent_edgeChild hT r e
    have hconcat :
        hT.uniquePath r (edgeChild hT r e) =
          (hT.uniquePath r (edgeParent hT r e)).concat hchild.adj :=
      hT.isAcyclic.path_concat (hT.uniquePath_isPath r (edgeParent hT r e))
        (hT.uniquePath_isPath r (edgeChild hT r e)) hchild.adj hchild.isAncestor
    rw [hconcat, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    right
    exact edge_val_eq_mk hT r e

/-- Geodesic path characterization of edge ancestry (`main.tex:180, 283, 294`):
`e₁` is an ancestor edge of `e₂` iff `e₁` is a distinct edge on the unique path from the root `r`
to the child endpoint of `e₂`. -/
theorem isAncestorEdge_iff_mem_uniquePath_edges {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    {e₁ e₂ : T.edgeSet} :
    IsAncestorEdge hT r e₁ e₂ ↔
      e₁.1 ∈ (hT.uniquePath r (edgeChild hT r e₂)).edges ∧ e₁ ≠ e₂ := by
  rw [isAncestorEdge_iff_strict_child, mem_edges_uniquePath_iff_isAncestor]

/-! ### Problem 1: Ancestor-Distinct Edge Colorings and Ordered Step Schedules -/

/-- A valid edge coloring of a rooted tree `(T, r)` satisfying Conditions (i) and (ii) of
**Problem 1** (`main.tex:289-296`):
1. No two edges incident on a common vertex share a color (`SimpleGraph.EdgeColoring`).
2. No edge has the same color as any of its ancestor edges (`ancestor_ne`). -/
@[ext]
structure AncestorEdgeColoring {T : SimpleGraph V} (hT : T.IsTree) (r : V) (C : Type*) where
  /-- The underlying proper edge coloring of `T`. -/
  toEdgeColoring : T.EdgeColoring C
  /-- No edge receives the same color as any of its ancestor edges. -/
  ancestor_ne : ∀ ⦃e₁ e₂ : T.edgeSet⦄,
    IsAncestorEdge hT r e₁ e₂ → toEdgeColoring e₁ ≠ toEdgeColoring e₂

/-- A rooted tree `(T, r)` is `k`-colorable under Problem 1 if it admits an
`AncestorEdgeColoring` with `Fin k`. -/
def AncestorEdgeColorable {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) : Prop :=
  Nonempty (AncestorEdgeColoring hT r (Fin k))

/-- Characterization of `AncestorEdgeColorable` via existence of a `Fin k` coloring. -/
theorem ancestorEdgeColorable_iff {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) :
    AncestorEdgeColorable hT r k ↔ Nonempty (AncestorEdgeColoring hT r (Fin k)) := by
  unfold AncestorEdgeColorable
  exact Iff.rfl

/-- Increasing the number of available colors preserves Problem-1 colorability. -/
theorem AncestorEdgeColorable.mono {T : SimpleGraph V} {hT : T.IsTree} {r : V} {k m : ℕ}
    (hkm : k ≤ m) (h : AncestorEdgeColorable hT r k) :
    AncestorEdgeColorable hT r m := by
  obtain ⟨c⟩ := h
  refine ⟨⟨T.lineGraph.recolorOfEmbedding (Fin.castLEEmb hkm) c.toEdgeColoring, ?_⟩⟩
  intro e₁ e₂ hanc heq
  exact c.ancestor_ne hanc ((Fin.castLEEmb hkm).injective heq)

/-- Minimum number of colors needed to color the rooted tree `(T, r)` under Problem 1. -/
noncomputable def ancestorChromaticIndex {T : SimpleGraph V} (hT : T.IsTree) (r : V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : AncestorEdgeColorable hT r k), (k : ℕ∞)

/-- `ancestorChromaticIndex hT r ≤ k` iff `(T, r)` admits a Problem-1 coloring with `k` colors. -/
theorem ancestorChromaticIndex_le_iff {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) :
    ancestorChromaticIndex hT r ≤ k ↔ AncestorEdgeColorable hT r k := by
  constructor
  · intro hle
    by_contra hnot
    have hgt : ∀ m : ℕ, AncestorEdgeColorable hT r m → (k : ℕ∞) < m := by
      intro m hm
      by_contra hmk
      have hmle : m ≤ k := by
        have : (m : ℕ∞) ≤ k := not_lt.mp hmk
        exact Nat.cast_le.mp this
      exact hnot (hm.mono hmle)
    have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ ancestorChromaticIndex hT r := by
      unfold ancestorChromaticIndex
      refine le_iInf₂ fun m hm ↦ ?_
      have hlt : k < m := Nat.cast_lt.mp (hgt m hm)
      exact Nat.cast_le.mpr hlt
    have : (k + 1 : ℕ) ≤ k := Nat.cast_le.mp (hsucc.trans hle)
    omega
  · intro hk
    unfold ancestorChromaticIndex
    exact iInf₂_le k hk

/-- Lower-bound characterization for `ancestorChromaticIndex`: `(k : ℕ∞) ≤ ancestorChromaticIndex`
iff every Problem-1 coloring uses at least `k` colors. -/
theorem le_ancestorChromaticIndex_iff {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) :
    (k : ℕ∞) ≤ ancestorChromaticIndex hT r ↔ ∀ m, AncestorEdgeColorable hT r m → k ≤ m := by
  unfold ancestorChromaticIndex
  constructor
  · intro h m hm
    exact Nat.cast_le.mp (h.trans (iInf₂_le m hm))
  · intro h
    exact le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (h m hm)

/-- Optimal objective value of **Problem 1** (`main.tex:289-296`) on a graph `G` with root `r`:
the minimum Problem-1 color count over all spanning trees `T` of `G`. -/
noncomputable def problem1OptColors (G : SimpleGraph V) (r : V) : ℕ∞ :=
  ⨅ (T : SimpleGraph V) (h : IsSpanningTree G T), ancestorChromaticIndex h.isTree r

/-- An **ordered circuit step schedule** of depth `k` for a rooted tree `(T, r)`
(`main.tex:180, 274`): a proper edge coloring by `Fin k` in which every ancestor edge executes at
a strictly earlier step than every descendant edge. -/
@[ext]
structure TreeStepSchedule {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) where
  /-- Assignment of execution time steps `0, …, k - 1` to tree edges (incident edges disjoint). -/
  toEdgeColoring : T.EdgeColoring (Fin k)
  /-- Every ancestor edge executes strictly before any of its descendants. -/
  ancestor_lt : ∀ ⦃e₁ e₂ : T.edgeSet⦄,
    IsAncestorEdge hT r e₁ e₂ → toEdgeColoring e₁ < toEdgeColoring e₂

/-- Every ordered step schedule of depth `k` is in particular a valid Problem-1 coloring with `k`
colors. -/
def TreeStepSchedule.toAncestorEdgeColoring {T : SimpleGraph V} {hT : T.IsTree} {r : V} {k : ℕ}
    (s : TreeStepSchedule hT r k) :
    AncestorEdgeColoring hT r (Fin k) where
  toEdgeColoring := s.toEdgeColoring
  ancestor_ne _ _ hanc := ne_of_lt (s.ancestor_lt hanc)

/-- Increasing the depth budget preserves existence of a step schedule. -/
theorem TreeStepSchedule.castLE {T : SimpleGraph V} {hT : T.IsTree} {r : V} {k m : ℕ}
    (hkm : k ≤ m) (s : TreeStepSchedule hT r k) :
    Nonempty (TreeStepSchedule hT r m) := by
  refine ⟨⟨T.lineGraph.recolorOfEmbedding (Fin.castLEEmb hkm) s.toEdgeColoring, ?_⟩⟩
  intro e₁ e₂ hanc
  exact s.ancestor_lt hanc

/-- Minimum step depth of an ordered circuit schedule for the rooted tree `(T, r)`. -/
noncomputable def minStepDepth {T : SimpleGraph V} (hT : T.IsTree) (r : V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : Nonempty (TreeStepSchedule hT r k)), (k : ℕ∞)

/-- `minStepDepth hT r ≤ k` iff `(T, r)` admits an ordered step schedule of depth `k`. -/
theorem minStepDepth_le_iff {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) :
    minStepDepth hT r ≤ k ↔ Nonempty (TreeStepSchedule hT r k) := by
  constructor
  · intro hle
    by_contra hnot
    have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ minStepDepth hT r := by
      unfold minStepDepth
      refine le_iInf₂ fun m ⟨sm⟩ ↦ ?_
      have hlt : k < m := by
        by_contra hmk
        exact hnot (sm.castLE (not_lt.mp hmk))
      exact Nat.cast_le.mpr hlt
    have : (k + 1 : ℕ) ≤ k := Nat.cast_le.mp (hsucc.trans hle)
    omega
  · intro hk
    unfold minStepDepth
    exact iInf₂_le k hk

/-- Lower-bound characterization for `minStepDepth`: `(k : ℕ∞) ≤ minStepDepth` iff every ordered
step schedule uses at least `k` steps. -/
theorem le_minStepDepth_iff {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) :
    (k : ℕ∞) ≤ minStepDepth hT r ↔ ∀ m, Nonempty (TreeStepSchedule hT r m) → k ≤ m := by
  unfold minStepDepth
  constructor
  · intro h m hm
    exact Nat.cast_le.mp (h.trans (iInf₂_le m hm))
  · intro h
    exact le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (h m hm)

/-- Problem-1's unordered ancestor chromatic index is always at most the ordered step depth. -/
theorem ancestorChromaticIndex_le_minStepDepth {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ancestorChromaticIndex hT r ≤ minStepDepth hT r := by
  unfold ancestorChromaticIndex minStepDepth
  refine le_iInf₂ fun k ⟨s⟩ ↦ ?_
  exact iInf₂_le k ⟨s.toAncestorEdgeColoring⟩

/-- The step assigned to any edge `e` is at least the level of its parent endpoint
(equivalently, its 1-indexed step is at least the level of its child endpoint). -/
theorem TreeStepSchedule.level_parent_le_step {T : SimpleGraph V} {hT : T.IsTree} {r : V} {k : ℕ}
    (s : TreeStepSchedule hT r k) (e : T.edgeSet) :
    level T r (edgeParent hT r e) ≤ (s.toEdgeColoring e : ℕ) := by
  suffices h : ∀ d : ℕ, ∀ v : V, (hv : v ≠ r) → level T r v = d →
      level T r (hT.treeParent r v) ≤ (s.toEdgeColoring (parentEdge hT r hv) : ℕ) by
    have he := h (level T r (edgeChild hT r e)) (edgeChild hT r e) (edgeChild_ne_root hT r e) rfl
    rwa [parentEdge_edgeChild hT r e] at he
  intro d
  induction d with
  | zero =>
    intro v hv h0
    exact absurd ((level_eq_zero_iff hT).mp h0) hv
  | succ d ih =>
    intro v hv hd
    by_cases hp : hT.treeParent r v = r
    · rw [hp, level_root]
      exact Nat.zero_le _
    · have hp_lvl : level T r (hT.treeParent r v) = d := by
        have h1 := level_treeParent_add_one hT hv
        omega
      have hprev := ih (hT.treeParent r v) hp hp_lvl
      have hpp_lvl := level_treeParent_add_one hT hp
      have hanc : IsAncestorEdge hT r (parentEdge hT r hp) (parentEdge hT r hv) :=
        isAncestorEdge_parentEdge_of_isChild hT hp (hT.isChild_treeParent hv)
      have hlt : (s.toEdgeColoring (parentEdge hT r hp) : ℕ) <
          (s.toEdgeColoring (parentEdge hT r hv) : ℕ) :=
        s.ancestor_lt hanc
      omega

/-- **Delayed Start Lower Bound (`main.tex:274`)**: if `c₀, …, c_{m-1}` are children of a vertex
`v` whose edges `(v, c_i)` execute in strictly increasing step order, then the `i`-th edge
executes earliest at 1-indexed step `level(v) + (i + 1)` (i.e., 0-indexed step `level(v) + i`). -/
theorem delayed_start_lower_bound {T : SimpleGraph V} {hT : T.IsTree} {r : V} {k m : ℕ}
    (s : TreeStepSchedule hT r k) (v : V) (c : Fin m → V)
    (hc : ∀ i, hT.IsChild r v (c i))
    (hmono : StrictMono fun i ↦ s.toEdgeColoring (parentEdge hT r (hc i).ne_root))
    (i : Fin m) :
    level T r v + (i.1 + 1) ≤ (s.toEdgeColoring (parentEdge hT r (hc i).ne_root) : ℕ) + 1 := by
  have hbase : level T r v ≤ (s.toEdgeColoring (parentEdge hT r (hc ⟨0, i.pos⟩).ne_root) : ℕ) := by
    have h0 := s.level_parent_le_step (parentEdge hT r (hc ⟨0, i.pos⟩).ne_root)
    rw [edgeParent_parentEdge, hT.isAncestor_treeParent_of_isChild (hc ⟨0, i.pos⟩)] at h0
    exact h0
  have hstep : ∀ j : ℕ, (hj : j < m) →
      (s.toEdgeColoring (parentEdge hT r (hc ⟨0, Nat.zero_lt_of_lt hj⟩).ne_root) : ℕ) + j ≤
        (s.toEdgeColoring (parentEdge hT r (hc ⟨j, hj⟩).ne_root) : ℕ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j < m := Nat.lt_of_succ_lt hj
      have hprev := ih hj'
      have hlt :
          (s.toEdgeColoring (parentEdge hT r (hc ⟨j, hj'⟩).ne_root) : ℕ) <
            (s.toEdgeColoring (parentEdge hT r (hc ⟨j + 1, hj⟩).ne_root) : ℕ) :=
        hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      omega
  have hi := hstep i.1 i.2
  omega

/-- Every step schedule has depth at least `level(v) + branchingFactor(v)` for every vertex `v`
(quantifying the trade-off between level and branching factor in Section 3, `main.tex:274-277`). -/
theorem TreeStepSchedule.level_add_branchingFactor_le {T : SimpleGraph V} {hT : T.IsTree}
    [T.LocallyFinite] {r : V} {k : ℕ} (s : TreeStepSchedule hT r k) (v : V) :
    level T r v + branchingFactor hT r v ≤ k := by
  classical
  by_cases hne : (hT.childrenFinset r v).Nonempty
  · let f : V → ℕ := fun w ↦
      if hw : w ≠ r then (s.toEdgeColoring (parentEdge hT r hw) : ℕ) else 0
    have hinj : Set.InjOn f (hT.childrenFinset r v : Set V) := by
      intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe, IsTree.mem_childrenFinset_iff] at hw₁ hw₂
      by_contra hne_w
      have hf1 : f w₁ = (s.toEdgeColoring (parentEdge hT r hw₁.ne_root) : ℕ) :=
        dite_eq_left hw₁.ne_root
      have hf2 : f w₂ = (s.toEdgeColoring (parentEdge hT r hw₂.ne_root) : ℕ) :=
        dite_eq_left hw₂.ne_root
      have hedge_ne : parentEdge hT r hw₁.ne_root ≠ parentEdge hT r hw₂.ne_root := by
        intro hpe
        have hc := congrArg (edgeChild hT r) hpe
        simp only [edgeChild_parentEdge] at hc
        exact hne_w hc
      have hcol_ne := s.toEdgeColoring.ne_of_mem hedge_ne
        (x := v)
        (by
          rw [edge_val_eq_mk hT r, edgeParent_parentEdge,
            hT.isAncestor_treeParent_of_isChild hw₁]
          exact Sym2.mem_mk_left _ _)
        (by
          rw [edge_val_eq_mk hT r, edgeParent_parentEdge,
            hT.isAncestor_treeParent_of_isChild hw₂]
          exact Sym2.mem_mk_left _ _)
      apply hcol_ne
      exact Fin.ext (hf1.symm.trans (heq.trans hf2))
    let img : Finset ℕ := (hT.childrenFinset r v).image f
    have himg_card : img.card = branchingFactor hT r v :=
      Finset.card_image_of_injOn hinj
    have himg_sub : img ⊆ Finset.Ico (level T r v) k := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
      rw [IsTree.mem_childrenFinset_iff] at hw
      rw [Finset.mem_Ico]
      have hfw : f w = (s.toEdgeColoring (parentEdge hT r hw.ne_root) : ℕ) :=
        dite_eq_left hw.ne_root
      rw [hfw]
      have hge := s.level_parent_le_step (parentEdge hT r hw.ne_root)
      rw [edgeParent_parentEdge, hT.isAncestor_treeParent_of_isChild hw] at hge
      exact ⟨hge, (s.toEdgeColoring (parentEdge hT r hw.ne_root)).isLt⟩
    have hcard_le : img.card ≤ (Finset.Ico (level T r v) k).card :=
      Finset.card_le_card himg_sub
    rw [himg_card, Nat.card_Ico] at hcard_le
    have hpos : 0 < branchingFactor hT r v := Finset.card_pos.mpr hne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hbf0 : branchingFactor hT r v = 0 := by simp [branchingFactor, hne]
    rw [hbf0, add_zero]
    by_cases hv : v = r
    · rw [hv, level_root]
      exact Nat.zero_le k
    · have h1 := s.level_parent_le_step (parentEdge hT r hv)
      rw [edgeParent_parentEdge] at h1
      have h2 := level_treeParent_add_one hT hv
      have h3 := (s.toEdgeColoring (parentEdge hT r hv)).isLt
      omega

/-- Every step schedule has depth at least the height of the rooted tree. -/
theorem TreeStepSchedule.treeHeight_le [Fintype V] {T : SimpleGraph V} {hT : T.IsTree}
    {r : V} {k : ℕ} (s : TreeStepSchedule hT r k) :
    treeHeight T r ≤ k := by
  classical
  rw [treeHeight_le_iff]
  intro v
  have h := s.level_add_branchingFactor_le v
  omega

/-- Every finite rooted tree on `n` vertices admits an ordered step schedule of depth `n - 1`
(obtained by ordering edges in nondecreasing level order). -/
theorem exists_treeStepSchedule_card_sub_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) :
    Nonempty (TreeStepSchedule hT r (Fintype.card V - 1)) := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : {v : V // v ≠ r} → ℕ ×ₗ Fin (Fintype.card V) :=
    fun v ↦ toLex (level T r v.1, eV v.1)
  have hkey_inj : Function.Injective key := by
    intro v₁ v₂ h
    have h2 : eV v₁.1 = eV v₂.1 := congrArg (fun p ↦ (ofLex p).2) h
    exact Subtype.ext (eV.injective h2)
  let S : Finset (ℕ ×ₗ Fin (Fintype.card V)) := Finset.univ.image key
  have hS_card : S.card = Fintype.card V - 1 := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  let ord : Fin (Fintype.card V - 1) ≃o S := Finset.orderIsoOfFin S hS_card
  let colFun : T.edgeSet → Fin (Fintype.card V - 1) := fun e ↦
    ord.symm ⟨key ((nonRootEquivEdgeSet hT r).symm e),
      Finset.mem_image_of_mem key (Finset.mem_univ _)⟩
  have hcol_inj : Function.Injective colFun := by
    intro e₁ e₂ h
    have h1 := ord.symm.injective h
    have h2 : key ((nonRootEquivEdgeSet hT r).symm e₁) =
        key ((nonRootEquivEdgeSet hT r).symm e₂) := congrArg Subtype.val h1
    exact (nonRootEquivEdgeSet hT r).symm.injective (hkey_inj h2)
  refine ⟨⟨SimpleGraph.EdgeColoring.mk colFun (fun _ _ _ hne _ _ heq ↦ hne (hcol_inj heq)), ?_⟩⟩
  intro e₁ e₂ hanc
  simp only [EdgeColoring.coe_mk, colFun]
  rw [OrderIso.lt_iff_lt]
  change key ((nonRootEquivEdgeSet hT r).symm e₁) < key ((nonRootEquivEdgeSet hT r).symm e₂)
  exact Prod.Lex.left _ _ (level_lt_of_isAncestorEdge hT hanc)

/-- Every finite rooted tree on `n` vertices satisfies the conditions of Problem 1 with at most
`n - 1` colors (`main.tex:289-296, 372`). -/
theorem ancestorEdgeColorable_card_sub_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) :
    AncestorEdgeColorable hT r (Fintype.card V - 1) := by
  obtain ⟨s⟩ := exists_treeStepSchedule_card_sub_one hT r
  exact ⟨s.toAncestorEdgeColoring⟩

/-- The Problem-1 ancestor chromatic index of any finite rooted tree on `n` vertices is at most
`n - 1`. -/
theorem ancestorChromaticIndex_le_card_sub_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) :
    ancestorChromaticIndex hT r ≤ Fintype.card V - 1 :=
  (ancestorChromaticIndex_le_iff hT r (Fintype.card V - 1)).mpr
    (ancestorEdgeColorable_card_sub_one hT r)

end RootedSpanningTree

end Papers.arxiv_2110_04637

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, "A continuous
   generalization of domination-like invariants", arXiv:2101.04349 (v1),
   https://arxiv.org/abs/2101.04349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Algebra.BigOperators.Fin

/-!
# Trees Without Good Edges

This module formalizes the structural characterization of finite trees without good edges from
Section 2 of Michitaka Furuya, *"A continuous generalization of domination-like invariants"*
(`arXiv:2101.04349v1`), under standard Lean axioms:

1. **Edge-deletion branch components and good edges**: for an edge $x_1 x_2$ of a graph $T$,
   `treeEdgeComp T x₁ x₂` models the induced component $T_{x_1 x_2}^{x_1}$ of $T - x_1 x_2$
   containing $x_1$. An edge $x_1 x_2$ is a good edge (`IsGoodEdge T x₁ x₂`) if both branch
   components $T_{x_1 x_2}^{x_1}$ and $T_{x_1 x_2}^{x_2}$ have at least $3$ vertices, and
   `HasGoodEdge T` asserts the existence of a good edge.
2. **The model tree family $T_{p,q}$**: for $p, q \in \mathbb{N}$, `TreePQVert p q` and
   `treePQ p q` construct the tree $T_{p,q}$ of order $2p + q + 1$ consisting of a root $x$, $p$
   arms $x - y_{i,1} - y_{i,2}$ of length $2$, and $q$ pendant leaves $z_k$ adjacent to $x$. We
   prove that `treePQ p q` is always a tree (`isTree_treePQ`) and has no good edges
   (`not_hasGoodEdge_treePQ`).
3. **Characterization of trees without good edges**: via Jordan centroids and bridge-branch
   decomposition, a finite tree $T$ of order at least $3$ has no good edge if and only if $T$ is
   isomorphic to $T_{p,q}$ for some $p, q \in \mathbb{N}$ with $2 \le 2p + q$
   (`IsTree.not_hasGoodEdge_iff_iso_treePQ`).

## Main declarations

- `Papers.«arxiv-2101.04349».treeEdgeComp`,
  `Papers.«arxiv-2101.04349».bridgeReachSet_eq_reachable_deleteEdges`,
  `Papers.«arxiv-2101.04349».bridgeReachSet_eq_connectedComponent_supp_deleteEdges`,
  `Papers.«arxiv-2101.04349».IsTree.treeEdgeComp_eq_induce_deleteEdges`,
  `Papers.«arxiv-2101.04349».IsTree.isTree_treeEdgeComp`,
  `Papers.«arxiv-2101.04349».IsTree.card_treeEdgeComp_add_swap`,
  `Papers.«arxiv-2101.04349».IsTree.bridgeReachSetSumEquiv`,
  `Papers.«arxiv-2101.04349».IsTree.sum_bridgeReachSet_add_swap`
- `Papers.«arxiv-2101.04349».IsGoodEdge`, `Papers.«arxiv-2101.04349».isGoodEdge_def`,
  `Papers.«arxiv-2101.04349».isGoodEdge_iff`, `Papers.«arxiv-2101.04349».IsGoodEdge.symm`,
  `Papers.«arxiv-2101.04349».Iso.isGoodEdge_iff`, `Papers.«arxiv-2101.04349».isGoodEdge_iff_card`,
  `Papers.«arxiv-2101.04349».isGoodEdge_iff_card_edgeSide`,
  `Papers.«arxiv-2101.04349».HasGoodEdge`, `Papers.«arxiv-2101.04349».hasGoodEdge_def`,
  `Papers.«arxiv-2101.04349».hasGoodEdge_iff`, `Papers.«arxiv-2101.04349».Iso.hasGoodEdge_iff`
- `Papers.«arxiv-2101.04349».TreePQVert`, `Papers.«arxiv-2101.04349».treePQVertEquiv`,
  `Papers.«arxiv-2101.04349».instFintypeTreePQVert`, `Papers.«arxiv-2101.04349».card_treePQVert`,
  `Papers.«arxiv-2101.04349».sum_treePQVert`, `Papers.«arxiv-2101.04349».treePQ`,
  `Papers.«arxiv-2101.04349».instDecidableRelTreePQAdj`, `Papers.«arxiv-2101.04349».treePQ_def`,
  `Papers.«arxiv-2101.04349».isTree_treePQ`, `Papers.«arxiv-2101.04349».not_hasGoodEdge_treePQ`
- `Papers.«arxiv-2101.04349».IsTree.not_hasGoodEdge_iff_iso_treePQ`

## Source correspondence

- Section 2 (`\label{sec2}`), edge-deletion subtrees $T_{x_1 x_2}^{x_1}$ and good edges:
  `treeEdgeComp`, `IsTree.treeEdgeComp_eq_induce_deleteEdges`, `IsTree.isTree_treeEdgeComp`,
  `IsTree.card_treeEdgeComp_add_swap`, `IsGoodEdge`, `HasGoodEdge`.
- Section 2 (`\label{sec2}`) and Figure 1 (`\label{f-nogood}`), the tree $T_{p,q}$:
  `TreePQVert`, `treePQ`, `card_treePQVert`, `sum_treePQVert`, `isTree_treePQ`,
  `not_hasGoodEdge_treePQ`.
- Lemma 2.1 (`\label{lem2}`): `IsTree.not_hasGoodEdge_iff_iso_treePQ`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04349

open SimpleGraph

/-! ### Edge-Deletion Branch Subgraphs and Good Edges -/

section GoodEdges

/-- For vertices `x₁` and `x₂` of `T`, `treeEdgeComp T x₁ x₂` is the subgraph induced on
`T.bridgeReachSet x₁ x₂`, modeling the component $T_{x_1 x_2}^{x_1}$ of $T - x_1 x_2$ containing
`x₁`. -/
abbrev treeEdgeComp {V : Type*} (T : SimpleGraph V) (x₁ x₂ : V) :
    SimpleGraph (T.bridgeReachSet x₁ x₂) :=
  T.induce (T.bridgeReachSet x₁ x₂)

/-- Explicit equality between `T.bridgeReachSet x₁ x₂` and the set of vertices reachable from `x₁`
in the edge-deleted graph `T.deleteEdges {s(x₁, x₂)}`. -/
theorem bridgeReachSet_eq_reachable_deleteEdges {V : Type*} (T : SimpleGraph V) (x₁ x₂ : V) :
    T.bridgeReachSet x₁ x₂ = {u : V | (T.deleteEdges {s(x₁, x₂)}).Reachable x₁ u} :=
  T.bridgeReachSet_def x₁ x₂

/-- Explicit equality between `T.bridgeReachSet x₁ x₂` and the vertex support of the connected
component of `x₁` in `T.deleteEdges {s(x₁, x₂)}`. -/
theorem bridgeReachSet_eq_connectedComponent_supp_deleteEdges {V : Type*} (T : SimpleGraph V)
    (x₁ x₂ : V) :
    T.bridgeReachSet x₁ x₂ = ((T.deleteEdges {s(x₁, x₂)}).connectedComponentMk x₁).supp :=
  T.bridgeReachSet_eq_supp x₁ x₂

/-- For an edge `x₁ ~ x₂` of a tree `T`, `treeEdgeComp T x₁ x₂` coincides with the subgraph of
`T.deleteEdges {s(x₁, x₂)}` induced on the component `T.bridgeReachSet x₁ x₂`. -/
theorem IsTree.treeEdgeComp_eq_induce_deleteEdges {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x₁ x₂ : V} (h : T.Adj x₁ x₂) :
    treeEdgeComp T x₁ x₂ = (T.deleteEdges {s(x₁, x₂)}).induce (T.bridgeReachSet x₁ x₂) := by
  have hx₂ : x₂ ∉ T.bridgeReachSet x₁ x₂ := (hT.isBridge_of_adj h).notMem_bridgeReachSet
  ext u v
  simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff, iff_self_and]
  intro _ heq
  rcases Sym2.eq_iff.mp heq with ⟨-, hv⟩ | ⟨hu, -⟩
  · have hv_mem : (v : V) ∈ T.bridgeReachSet x₁ x₂ := v.2
    rw [hv] at hv_mem
    exact hx₂ hv_mem
  · have hu_mem : (u : V) ∈ T.bridgeReachSet x₁ x₂ := u.2
    rw [hu] at hu_mem
    exact hx₂ hu_mem

/-- Every edge-deletion branch component `treeEdgeComp T x₁ x₂` of a tree `T` is a tree. -/
theorem IsTree.isTree_treeEdgeComp {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (x₁ x₂ : V) : (treeEdgeComp T x₁ x₂).IsTree :=
  hT.isTree_induce_bridgeReachSet x₁ x₂

/-- For any edge `x₁ ~ x₂` of a finite tree `T`, the vertex cardinalities of the two branch
components `treeEdgeComp T x₁ x₂` and `treeEdgeComp T x₂ x₁` sum to `Fintype.card V` for any
subtype `Fintype` instances. -/
theorem IsTree.card_treeEdgeComp_add_swap {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {x₁ x₂ : V}
    [Fintype (T.bridgeReachSet x₁ x₂)] [Fintype (T.bridgeReachSet x₂ x₁)]
    (h : T.Adj x₁ x₂) :
    Fintype.card (T.bridgeReachSet x₁ x₂) + Fintype.card (T.bridgeReachSet x₂ x₁) =
      Fintype.card V := by
  have hcard := hT.ncard_bridgeReachSet_add_swap h
  simpa [Set.ncard_def, Nat.card_eq_fintype_card] using hcard

/-- Canonical vertex-set equivalence partitioning a tree `T` across an edge `x₁ ~ x₂` into
`T.bridgeReachSet x₁ x₂ ⊕ T.bridgeReachSet x₂ x₁`. -/
noncomputable def IsTree.bridgeReachSetSumEquiv {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x₁ x₂ : V} (h : T.Adj x₁ x₂) :
    T.bridgeReachSet x₁ x₂ ⊕ T.bridgeReachSet x₂ x₁ ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) ⟨by
    rintro (u₁ | v₁) (u₂ | v₂) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exfalso
      change u₁.1 = v₂.1 at heq
      have hmem : v₂.1 ∈ T.bridgeReachSet x₁ x₂ := by rw [← heq]; exact u₁.2
      exact Set.disjoint_left.mp (hT.isBridge_of_adj h).disjoint_bridgeReachSet hmem v₂.2
    · exfalso
      change v₁.1 = u₂.1 at heq
      have hmem : v₁.1 ∈ T.bridgeReachSet x₁ x₂ := by rw [heq]; exact u₂.2
      exact Set.disjoint_left.mp (hT.isBridge_of_adj h).disjoint_bridgeReachSet hmem v₁.2
    · exact congrArg Sum.inr (Subtype.ext heq), by
    intro z
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x₁ x₂ z with hz | hz
    · exact ⟨.inl ⟨z, hz⟩, rfl⟩
    · exact ⟨.inr ⟨z, hz⟩, rfl⟩⟩

@[simp]
theorem IsTree.bridgeReachSetSumEquiv_inl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x₁ x₂ : V} (h : T.Adj x₁ x₂) (u : T.bridgeReachSet x₁ x₂) :
    IsTree.bridgeReachSetSumEquiv hT h (.inl u) = u.1 :=
  rfl

@[simp]
theorem IsTree.bridgeReachSetSumEquiv_inr {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x₁ x₂ : V} (h : T.Adj x₁ x₂) (v : T.bridgeReachSet x₂ x₁) :
    IsTree.bridgeReachSetSumEquiv hT h (.inr v) = v.1 :=
  rfl

/-- Decomposes a finite sum over `V` across the two branch vertex sets of an edge `x₁ ~ x₂` in a
tree `T`. -/
theorem IsTree.sum_bridgeReachSet_add_swap {V M : Type*} [Fintype V] [AddCommMonoid M]
    {T : SimpleGraph V} (hT : T.IsTree) {x₁ x₂ : V}
    [Fintype (T.bridgeReachSet x₁ x₂)] [Fintype (T.bridgeReachSet x₂ x₁)]
    (h : T.Adj x₁ x₂) (f : V → M) :
    ∑ u : V, f u =
      (∑ u : T.bridgeReachSet x₁ x₂, f u.1) + ∑ v : T.bridgeReachSet x₂ x₁, f v.1 := by
  rw [← (IsTree.bridgeReachSetSumEquiv hT h).sum_comp]
  simp [Fintype.sum_sum_type]

/-- An edge `x₁ ~ x₂` of `T` is a good edge if both `T.bridgeReachSet x₁ x₂` and
`T.bridgeReachSet x₂ x₁` contain at least `3` vertices. -/
def IsGoodEdge {V : Type*} (T : SimpleGraph V) (x₁ x₂ : V) : Prop :=
  T.Adj x₁ x₂ ∧ 3 ≤ (T.bridgeReachSet x₁ x₂).ncard ∧ 3 ≤ (T.bridgeReachSet x₂ x₁).ncard

/-- Definitional equality for `IsGoodEdge`. -/
theorem isGoodEdge_def {V : Type*} (T : SimpleGraph V) (x₁ x₂ : V) :
    IsGoodEdge T x₁ x₂ =
      (T.Adj x₁ x₂ ∧ 3 ≤ (T.bridgeReachSet x₁ x₂).ncard ∧
        3 ≤ (T.bridgeReachSet x₂ x₁).ncard) :=
  rfl

@[simp, grind =]
theorem isGoodEdge_iff {V : Type*} {T : SimpleGraph V} {x₁ x₂ : V} :
    IsGoodEdge T x₁ x₂ ↔
      T.Adj x₁ x₂ ∧ 3 ≤ (T.bridgeReachSet x₁ x₂).ncard ∧
        3 ≤ (T.bridgeReachSet x₂ x₁).ncard :=
  Iff.rfl

/-- Symmetry of `IsGoodEdge` in its two endpoints. -/
theorem IsGoodEdge.symm {V : Type*} {T : SimpleGraph V} {x₁ x₂ : V}
    (h : IsGoodEdge T x₁ x₂) : IsGoodEdge T x₂ x₁ :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Graph isomorphisms preserve good edges. -/
theorem Iso.isGoodEdge_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {x₁ x₂ : V} :
    IsGoodEdge H (e x₁) (e x₂) ↔ IsGoodEdge G x₁ x₂ := by
  have h₁ : (H.bridgeReachSet (e x₁) (e x₂)).ncard = (G.bridgeReachSet x₁ x₂).ncard := by
    rw [← e.image_bridgeReachSet, Set.ncard_image_of_injective _ e.injective]
  have h₂ : (H.bridgeReachSet (e x₂) (e x₁)).ncard = (G.bridgeReachSet x₂ x₁).ncard := by
    rw [← e.image_bridgeReachSet, Set.ncard_image_of_injective _ e.injective]
  simp [h₁, h₂, e.map_adj_iff]

/-- Equivalence of `IsGoodEdge` with `Fintype.card` lower bounds on both branch vertex types. -/
theorem isGoodEdge_iff_card {V : Type*} {T : SimpleGraph V} {x₁ x₂ : V}
    [Fintype (T.bridgeReachSet x₁ x₂)] [Fintype (T.bridgeReachSet x₂ x₁)] :
    IsGoodEdge T x₁ x₂ ↔
      T.Adj x₁ x₂ ∧
        3 ≤ Fintype.card (T.bridgeReachSet x₁ x₂) ∧
        3 ≤ Fintype.card (T.bridgeReachSet x₂ x₁) := by
  simp [Set.ncard_def]

/-- Equivalence of `IsGoodEdge` on a `[Fintype V]` graph with `Finset.card` lower bounds on
`T.edgeSide`. -/
theorem isGoodEdge_iff_card_edgeSide {V : Type*} [Fintype V] {T : SimpleGraph V} {x₁ x₂ : V} :
    IsGoodEdge T x₁ x₂ ↔
      T.Adj x₁ x₂ ∧ 3 ≤ (T.edgeSide x₁ x₂).card ∧ 3 ≤ (T.edgeSide x₂ x₁).card := by
  simp [← coe_edgeSide_eq_bridgeReachSet]

/-- A graph `T` has a good edge if `IsGoodEdge T x₁ x₂` holds for some pair of vertices `x₁, x₂`. -/
def HasGoodEdge {V : Type*} (T : SimpleGraph V) : Prop :=
  ∃ x₁ x₂ : V, IsGoodEdge T x₁ x₂

/-- Definitional equality for `HasGoodEdge`. -/
theorem hasGoodEdge_def {V : Type*} (T : SimpleGraph V) :
    HasGoodEdge T = ∃ x₁ x₂ : V, IsGoodEdge T x₁ x₂ :=
  rfl

@[simp, grind =]
theorem hasGoodEdge_iff {V : Type*} {T : SimpleGraph V} :
    HasGoodEdge T ↔ ∃ x₁ x₂ : V, IsGoodEdge T x₁ x₂ :=
  Iff.rfl

/-- Graph isomorphisms preserve `HasGoodEdge`. -/
theorem Iso.hasGoodEdge_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasGoodEdge G ↔ HasGoodEdge H := by
  constructor
  · rintro ⟨x₁, x₂, h⟩
    exact ⟨e x₁, e x₂, (Iso.isGoodEdge_iff e).mpr h⟩
  · rintro ⟨y₁, y₂, h⟩
    exact ⟨e.symm y₁, e.symm y₂, (Iso.isGoodEdge_iff e.symm).mpr h⟩

end GoodEdges

/-! ### The Model Tree $T_{p,q}$ -/

section TreePQ

/-- Vertex type of the tree $T_{p,q}$, consisting of a central root vertex `root`, `p` arms each
containing two vertices `arm i 0` ($y_{i,1}$) and `arm i 1` ($y_{i,2}$), and `q` pendant leaves
`leaf k` ($z_k$) attached to `root`. -/
inductive TreePQVert (p q : ℕ) : Type
  /-- The central root vertex $x$. -/
  | root : TreePQVert p q
  /-- Vertex $y_{i, j+1}$ (`j = 0` adjacent to `root`, `j = 1` of degree `1`) on arm `i`. -/
  | arm (i : Fin p) (j : Fin 2) : TreePQVert p q
  /-- Leaf vertex $z_k$ adjacent to `root`. -/
  | leaf (k : Fin q) : TreePQVert p q
  deriving DecidableEq

/-- Canonical inhabited instance on `TreePQVert p q` witnessed by `TreePQVert.root`. -/
instance instInhabitedTreePQVert (p q : ℕ) : Inhabited (TreePQVert p q) :=
  ⟨.root⟩

/-- Canonical equivalence identifying `TreePQVert p q` with `Unit ⊕ (Fin p × Fin 2) ⊕ Fin q`. -/
def treePQVertEquiv (p q : ℕ) : TreePQVert p q ≃ Unit ⊕ (Fin p × Fin 2) ⊕ Fin q where
  toFun
    | .root => .inl ()
    | .arm i j => .inr (.inl (i, j))
    | .leaf k => .inr (.inr k)
  invFun
    | .inl () => .root
    | .inr (.inl (i, j)) => .arm i j
    | .inr (.inr k) => .leaf k
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨i, j⟩ | k <;> rfl

@[simp]
theorem treePQVertEquiv_root (p q : ℕ) :
    treePQVertEquiv p q .root = .inl () :=
  rfl

@[simp]
theorem treePQVertEquiv_arm (p q : ℕ) (i : Fin p) (j : Fin 2) :
    treePQVertEquiv p q (.arm i j) = .inr (.inl (i, j)) :=
  rfl

@[simp]
theorem treePQVertEquiv_leaf (p q : ℕ) (k : Fin q) :
    treePQVertEquiv p q (.leaf k) = .inr (.inr k) :=
  rfl

@[simp]
theorem treePQVertEquiv_symm_inl (p q : ℕ) (u : Unit) :
    (treePQVertEquiv p q).symm (.inl u) = .root :=
  rfl

@[simp]
theorem treePQVertEquiv_symm_inr_inl (p q : ℕ) (x : Fin p × Fin 2) :
    (treePQVertEquiv p q).symm (.inr (.inl x)) = .arm x.1 x.2 :=
  rfl

@[simp]
theorem treePQVertEquiv_symm_inr_inr (p q : ℕ) (k : Fin q) :
    (treePQVertEquiv p q).symm (.inr (.inr k)) = .leaf k :=
  rfl

/-- Finite vertex type instance on `TreePQVert p q`. -/
instance instFintypeTreePQVert (p q : ℕ) : Fintype (TreePQVert p q) :=
  Fintype.ofEquiv (Unit ⊕ (Fin p × Fin 2) ⊕ Fin q) (treePQVertEquiv p q).symm

/-- `TreePQVert p q` has cardinality `2 * p + q + 1`. -/
@[simp]
theorem card_treePQVert (p q : ℕ) : Fintype.card (TreePQVert p q) = 2 * p + q + 1 := by
  rw [Fintype.card_congr (treePQVertEquiv p q)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Decomposes any sum over `TreePQVert p q` into the root contribution, the `p` two-vertex arms,
and the `q` leaves attached to the root. -/
theorem sum_treePQVert {M : Type*} [AddCommMonoid M] {p q : ℕ} (f : TreePQVert p q → M) :
    ∑ u : TreePQVert p q, f u =
      f .root + (∑ i : Fin p, (f (.arm i 0) + f (.arm i 1))) + ∑ k : Fin q, f (.leaf k) := by
  rw [← (treePQVertEquiv p q).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    treePQVertEquiv_symm_inl, treePQVertEquiv_symm_inr_inl, treePQVertEquiv_symm_inr_inr,
    add_assoc]

/-- The tree $T_{p,q}$ on `TreePQVert p q` with edge set
$\{x y_{i,1}, y_{i,1} y_{i,2} : 1 \le i \le p\} \cup \{x z_k : 1 \le k \le q\}$. -/
def treePQ (p q : ℕ) : SimpleGraph (TreePQVert p q) where
  Adj
    | .root, .arm _ j => j = 0
    | .arm _ j, .root => j = 0
    | .root, .leaf _ => True
    | .leaf _, .root => True
    | .arm i₁ j₁, .arm i₂ j₂ => i₁ = i₂ ∧ ((j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0))
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp_all [or_comm, and_comm]⟩
  loopless := ⟨by
    intro u h
    cases u with
    | root => exact h
    | arm i j => fin_cases j <;> simp at h
    | leaf k => exact h⟩

/-- Decidable adjacency instance for `treePQ p q`. -/
instance instDecidableRelTreePQAdj (p q : ℕ) : DecidableRel (treePQ p q).Adj
  | .root, .root => isFalse (by simp [treePQ])
  | .root, .arm _ j => decEq j 0
  | .root, .leaf _ => isTrue trivial
  | .arm _ j, .root => decEq j 0
  | .arm i₁ j₁, .arm i₂ j₂ => by
      change Decidable (i₁ = i₂ ∧ ((j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0)))
      infer_instance
  | .arm _ _, .leaf _ => isFalse (by simp [treePQ])
  | .leaf _, .root => isTrue trivial
  | .leaf _, .arm _ _ => isFalse (by simp [treePQ])
  | .leaf _, .leaf _ => isFalse (by simp [treePQ])

@[simp, grind =]
theorem treePQ_adj_root_iff {p q : ℕ} {v : TreePQVert p q} :
    (treePQ p q).Adj .root v ↔ (∃ i : Fin p, v = .arm i 0) ∨ ∃ k : Fin q, v = .leaf k := by
  cases v <;> simp [treePQ]

@[simp, grind =]
theorem treePQ_adj_arm_zero_iff {p q : ℕ} {i : Fin p} {v : TreePQVert p q} :
    (treePQ p q).Adj (.arm i 0) v ↔ v = .root ∨ v = .arm i 1 := by
  cases v with
  | root => simp [treePQ]
  | arm i' j' =>
    fin_cases j' <;> simp [treePQ, eq_comm]
  | leaf k => simp [treePQ]

@[simp, grind =]
theorem treePQ_adj_arm_one_iff {p q : ℕ} {i : Fin p} {v : TreePQVert p q} :
    (treePQ p q).Adj (.arm i 1) v ↔ v = .arm i 0 := by
  cases v with
  | root => simp [treePQ]
  | arm i' j' =>
    fin_cases j' <;> simp [treePQ, eq_comm]
  | leaf k => simp [treePQ]

@[simp, grind =]
theorem treePQ_adj_leaf_iff {p q : ℕ} {k : Fin q} {v : TreePQVert p q} :
    (treePQ p q).Adj (.leaf k) v ↔ v = .root := by
  cases v <;> simp [treePQ]

/-- Explicit edge-list characterization of `treePQ p q` matching
$E(T_{p,q}) = \{x y_{i,1}, y_{i,1} y_{i,2} : 1 \le i \le p\} \cup \{x z_k : 1 \le k \le q\}$. -/
theorem treePQ_def {p q : ℕ} (u v : TreePQVert p q) :
    (treePQ p q).Adj u v ↔
      (∃ i : Fin p, s(u, v) = s(.root, .arm i 0)) ∨
        (∃ i : Fin p, s(u, v) = s(.arm i 0, .arm i 1)) ∨
        ∃ k : Fin q, s(u, v) = s(.root, .leaf k) := by
  cases u with
  | root =>
    cases v with
    | root => simp
    | arm i j => fin_cases j <;> simp
    | leaf k => simp
  | arm i j =>
    fin_cases j <;> cases v with
    | root => simp
    | arm i' j' => fin_cases j' <;> simp [eq_comm]
    | leaf k => simp
  | leaf k =>
    cases v with
    | root => simp
    | arm i j => fin_cases j <;> simp
    | leaf k' => simp

private lemma bridgeReachSet_subset_of_closed {V : Type*} {G : SimpleGraph V} {x y : V}
    {S : Set V} (hx : x ∈ S)
    (hcl : ∀ a ∈ S, ∀ b, (G.deleteEdges {s(x, y)}).Adj a b → b ∈ S) :
    G.bridgeReachSet x y ⊆ S := by
  intro z hz
  obtain ⟨w⟩ := mem_bridgeReachSet.mp hz
  suffices ∀ a b (q : (G.deleteEdges {s(x, y)}).Walk a b), a ∈ S → b ∈ S from this x z w hx
  intro a b q
  induction q with
  | nil => exact id
  | cons hab _ ih => exact fun ha ↦ ih (hcl _ ha _ hab)

private lemma treePQ_bridgeReachSet_leaf_root {p q : ℕ} (k : Fin q) :
    (treePQ p q).bridgeReachSet (.leaf k) .root = {.leaf k} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (self_mem_bridgeReachSet _ _ _))
  refine bridgeReachSet_subset_of_closed (Set.mem_singleton _) ?_
  intro a ha b hab
  rw [Set.mem_singleton_iff] at ha
  subst ha
  rw [deleteEdges_adj, Set.mem_singleton_iff, treePQ_adj_leaf_iff] at hab
  exact (hab.2 (congrArg (s(.leaf k, ·)) hab.1)).elim

private lemma treePQ_bridgeReachSet_arm_one_zero {p q : ℕ} (i : Fin p) :
    (treePQ p q).bridgeReachSet (.arm i 1) (.arm i 0) = {.arm i 1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (self_mem_bridgeReachSet _ _ _))
  refine bridgeReachSet_subset_of_closed (Set.mem_singleton _) ?_
  intro a ha b hab
  rw [Set.mem_singleton_iff] at ha
  subst ha
  rw [deleteEdges_adj, Set.mem_singleton_iff, treePQ_adj_arm_one_iff] at hab
  exact (hab.2 (congrArg (s(.arm i 1, ·)) hab.1)).elim

private lemma treePQ_bridgeReachSet_arm_zero_root {p q : ℕ} (i : Fin p) :
    (treePQ p q).bridgeReachSet (.arm i 0) .root = {.arm i 0, .arm i 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine bridgeReachSet_subset_of_closed (Set.mem_insert _ _) ?_
    intro a ha b hab
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
    rcases ha with rfl | rfl
    · rw [treePQ_adj_arm_zero_iff] at hab
      rcases hab.1 with rfl | rfl
      · exact (hab.2 rfl).elim
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rw [treePQ_adj_arm_one_iff] at hab
      exact hab.1 ▸ Set.mem_insert _ _
  · intro z hz
    rcases hz with rfl | rfl
    · exact self_mem_bridgeReachSet _ _ _
    · refine mem_bridgeReachSet.mpr (Adj.reachable ?_)
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨by simp, by simp⟩

/-- For all `p, q : ℕ`, the graph `treePQ p q` is a tree. -/
theorem isTree_treePQ (p q : ℕ) : (treePQ p q).IsTree := by
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨.root, fun v ↦ ?_⟩
    cases v with
    | root => exact .rfl
    | arm i j =>
      have h0 : (treePQ p q).Reachable .root (.arm i 0) := Adj.reachable (by simp)
      fin_cases j
      · exact h0
      · exact h0.trans (Adj.reachable (by simp))
    | leaf k => exact Adj.reachable (by simp)
  · rw [isAcyclic_iff_forall_adj_isBridge]
    intro u v huv
    rw [treePQ_def] at huv
    rcases huv with ⟨i, heq⟩ | ⟨i, heq⟩ | ⟨k, heq⟩
    · rw [heq, Sym2.eq_swap, ← notMem_bridgeReachSet_iff, treePQ_bridgeReachSet_arm_zero_root]
      simp
    · rw [heq, Sym2.eq_swap, ← notMem_bridgeReachSet_iff, treePQ_bridgeReachSet_arm_one_zero]
      simp
    · rw [heq, Sym2.eq_swap, ← notMem_bridgeReachSet_iff, treePQ_bridgeReachSet_leaf_root]
      simp

/-- For all `p, q : ℕ`, the tree `treePQ p q` has no good edge. -/
theorem not_hasGoodEdge_treePQ (p q : ℕ) : ¬ HasGoodEdge (treePQ p q) := by
  rintro ⟨u, v, huv, h₁, h₂⟩
  rw [treePQ_def] at huv
  rcases huv with ⟨i, heq⟩ | ⟨i, heq⟩ | ⟨k, heq⟩
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [treePQ_bridgeReachSet_arm_zero_root] at h₂
      have hle : ({TreePQVert.arm i 0, TreePQVert.arm i 1} : Set (TreePQVert p q)).ncard ≤ 2 :=
        Set.ncard_insert_le _ _ |> le_trans <| by simp
      omega
    · rw [treePQ_bridgeReachSet_arm_zero_root] at h₁
      have hle : ({TreePQVert.arm i 0, TreePQVert.arm i 1} : Set (TreePQVert p q)).ncard ≤ 2 :=
        Set.ncard_insert_le _ _ |> le_trans <| by simp
      omega
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [treePQ_bridgeReachSet_arm_one_zero, Set.ncard_singleton] at h₂
      omega
    · rw [treePQ_bridgeReachSet_arm_one_zero, Set.ncard_singleton] at h₁
      omega
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [treePQ_bridgeReachSet_leaf_root, Set.ncard_singleton] at h₂
      omega
    · rw [treePQ_bridgeReachSet_leaf_root, Set.ncard_singleton] at h₁
      omega

end TreePQ

/-! ### Characterization of Finite Trees Without Good Edges -/

section Characterization

private lemma IsTree.ncard_bridgeReachSet_eq_one_or_two_of_centroid {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hno : ¬ HasGoodEdge T) {x y : V}
    (hx : ∀ z : V, T.Adj x z → (T.bridgeReachSet z x).ncard ≤ Fintype.card V / 2)
    (hxy : T.Adj x y) :
    (T.bridgeReachSet y x).ncard = 1 ∨ (T.bridgeReachSet y x).ncard = 2 := by
  have hpos : 1 ≤ (T.bridgeReachSet y x).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (T.bridgeReachSet_nonempty y x)
  have hle_half : (T.bridgeReachSet y x).ncard ≤ Fintype.card V / 2 := hx y hxy
  have hsum := hT.ncard_bridgeReachSet_add_swap hxy
  have hle_two : (T.bridgeReachSet y x).ncard ≤ 2 := by
    by_contra hgt
    exact hno ⟨x, y, hxy, by omega, by omega⟩
  omega

private lemma IsTree.bridgeReachSet_eq_singleton_of_ncard_eq_one {V : Type*}
    {T : SimpleGraph V} {x y : V} (h : (T.bridgeReachSet y x).ncard = 1) :
    T.bridgeReachSet y x = {y} := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h
  have hy : y ∈ ({a} : Set V) := ha ▸ T.self_mem_bridgeReachSet y x
  rw [Set.mem_singleton_iff] at hy
  exact hy ▸ ha

private lemma IsTree.exists_arm_tip_of_ncard_eq_two {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {x y : V} (hxy : T.Adj x y)
    (h : (T.bridgeReachSet y x).ncard = 2) :
    ∃ w : V, w ≠ y ∧ T.bridgeReachSet y x = {y, w} ∧ T.Adj y w ∧ ¬ T.Adj x w := by
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp h
  have hex : ∃ w : V, w ≠ y ∧ T.bridgeReachSet y x = {y, w} := by
    have hy : y ∈ ({a, b} : Set V) := hset ▸ T.self_mem_bridgeReachSet y x
    rcases hy with rfl | rfl
    · exact ⟨b, hab.symm, hset⟩
    · refine ⟨a, hab, ?_⟩
      rw [hset, Set.pair_comm]
  obtain ⟨w, hwy, hB⟩ := hex
  have hw_mem : w ∈ T.bridgeReachSet y x := by simp [hB]
  have hyw : T.Adj y w := by
    obtain ⟨q⟩ := (T.connected_induce_bridgeReachSet y x)
      ⟨y, T.self_mem_bridgeReachSet y x⟩ ⟨w, hw_mem⟩
    cases q with
    | nil => exact (hwy rfl).elim
    | cons hadj _ =>
      rename_i z _
      have hz : z.1 ∈ ({y, w} : Set V) := hB ▸ z.2
      rcases hz with hzy | hzw
      · exact (T.ne_of_adj hadj hzy.symm).elim
      · exact hzw ▸ hadj
  have hnot_xw : ¬ T.Adj x w := fun hxw ↦
    hwy ((hT.isBridge_of_adj hxy).right_eq_of_mem_bridgeReachSet_of_adj_or_eq
      (T.self_mem_bridgeReachSet x y) hw_mem (.inl hxw))
  exact ⟨w, hwy, hB, hyw, hnot_xw⟩

private lemma IsTree.not_adj_of_mem_bridgeReachSet_ne {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {x y₁ y₂ u v : V}
    (h₁ : T.Adj x y₁) (h₂ : T.Adj x y₂) (hne : y₁ ≠ y₂)
    (hu : u ∈ T.bridgeReachSet y₁ x) (hv : v ∈ T.bridgeReachSet y₂ x) :
    ¬ T.Adj u v := by
  intro huv
  have hdist := (hT.dist_eq_two_of_mem_bridgeReachSet_neighbor h₁ h₂ hne).2 u hu v hv
  rw [dist_eq_one_iff_adj.mpr huv] at hdist
  omega

private def treePQEmbed {V : Type*} (x : V) {p q : ℕ}
    (y w : Fin p → V) (z : Fin q → V) : TreePQVert p q → V
  | .root => x
  | .arm i j => if j = 0 then y i else w i
  | .leaf k => z k

private lemma IsTree.treePQEmbed_adj_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x : V} {p q : ℕ} {y w : Fin p → V} {z : Fin q → V}
    (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
    (hy_ne_z : ∀ i k, y i ≠ z k)
    (hy_adj : ∀ i, T.Adj x (y i)) (hz_adj : ∀ k, T.Adj x (z k))
    (hw_adj : ∀ i, T.Adj (y i) (w i)) (hw_not_adj : ∀ i, ¬ T.Adj x (w i))
    (harm_mem : ∀ i j, treePQEmbed x y w z (.arm i j) ∈ T.bridgeReachSet (y i) x)
    (u₁ u₂ : TreePQVert p q) :
    T.Adj (treePQEmbed x y w z u₁) (treePQEmbed x y w z u₂) ↔ (treePQ p q).Adj u₁ u₂ := by
  cases u₁ with
  | root =>
    cases u₂ with
    | root => simp [treePQEmbed]
    | arm i j => fin_cases j <;> simp [treePQEmbed, hy_adj i, hw_not_adj i]
    | leaf k => simp [treePQEmbed, hz_adj k]
  | arm i₁ j₁ =>
    cases u₂ with
    | root =>
      rw [adj_comm (G := T), adj_comm (G := treePQ p q)]
      fin_cases j₁ <;> simp [treePQEmbed, hy_adj i₁, hw_not_adj i₁]
    | arm i₂ j₂ =>
      by_cases hi : i₁ = i₂
      · subst hi
        fin_cases j₁ <;> fin_cases j₂ <;> simp [treePQEmbed, hw_adj i₁, (hw_adj i₁).symm]
      · exact iff_of_false (IsTree.not_adj_of_mem_bridgeReachSet_ne hT (hy_adj i₁) (hy_adj i₂)
          (fun h ↦ hi (hy_inj h)) (harm_mem i₁ j₁) (harm_mem i₂ j₂)) fun h ↦ hi h.1
    | leaf k =>
      exact iff_of_false (IsTree.not_adj_of_mem_bridgeReachSet_ne hT (hy_adj i₁) (hz_adj k)
        (hy_ne_z i₁ k) (harm_mem i₁ j₁) (T.self_mem_bridgeReachSet (z k) x)) (by simp [treePQ])
  | leaf k₁ =>
    cases u₂ with
    | root =>
      rw [adj_comm (G := T), adj_comm (G := treePQ p q)]
      simp [treePQEmbed, hz_adj k₁]
    | arm i j =>
      exact iff_of_false (IsTree.not_adj_of_mem_bridgeReachSet_ne hT (hz_adj k₁) (hy_adj i)
        (hy_ne_z i k₁).symm (T.self_mem_bridgeReachSet (z k₁) x) (harm_mem i j))
        (by simp [treePQ])
    | leaf k₂ =>
      by_cases hk : k₁ = k₂
      · subst hk; simp [treePQEmbed]
      · exact iff_of_false (IsTree.not_adj_of_mem_bridgeReachSet_ne hT (hz_adj k₁) (hz_adj k₂)
          (fun h ↦ hk (hz_inj h)) (T.self_mem_bridgeReachSet _ x) (T.self_mem_bridgeReachSet _ x))
          (by simp)

private lemma IsTree.exists_iso_treePQ_of_branches_one_or_two {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (x : V)
    (hbr : ∀ y : V, T.Adj x y →
      (T.bridgeReachSet y x).ncard = 1 ∨ (T.bridgeReachSet y x).ncard = 2) :
    ∃ p q : ℕ, Nonempty (T ≃g treePQ p q) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let N₂ : Finset V := (T.neighborFinset x).filter fun y ↦ (T.bridgeReachSet y x).ncard = 2
  let N₁ : Finset V := (T.neighborFinset x).filter fun y ↦ (T.bridgeReachSet y x).ncard = 1
  let p : ℕ := N₂.card
  let q : ℕ := N₁.card
  let e₂ : Fin p ≃ N₂ := (Fintype.equivFinOfCardEq (by simp [p])).symm
  let e₁ : Fin q ≃ N₁ := (Fintype.equivFinOfCardEq (by simp [q])).symm
  have he₂_adj : ∀ i : Fin p, T.Adj x (e₂ i).1 := fun i ↦
    (mem_neighborFinset T x _).mp (Finset.mem_of_mem_filter _ (e₂ i).2)
  have he₂_ncard : ∀ i : Fin p, (T.bridgeReachSet (e₂ i).1 x).ncard = 2 := fun i ↦
    (Finset.mem_filter.mp (e₂ i).2).2
  have he₁_adj : ∀ k : Fin q, T.Adj x (e₁ k).1 := fun k ↦
    (mem_neighborFinset T x _).mp (Finset.mem_of_mem_filter _ (e₁ k).2)
  have he₁_ncard : ∀ k : Fin q, (T.bridgeReachSet (e₁ k).1 x).ncard = 1 := fun k ↦
    (Finset.mem_filter.mp (e₁ k).2).2
  have harm_ex : ∀ i : Fin p, ∃ w : V, w ≠ (e₂ i).1 ∧
      T.bridgeReachSet (e₂ i).1 x = {(e₂ i).1, w} ∧ T.Adj (e₂ i).1 w ∧ ¬ T.Adj x w :=
    fun i ↦ IsTree.exists_arm_tip_of_ncard_eq_two hT (he₂_adj i) (he₂_ncard i)
  let w : Fin p → V := fun i ↦ (harm_ex i).choose
  have hw_spec : ∀ i : Fin p, w i ≠ (e₂ i).1 ∧
      T.bridgeReachSet (e₂ i).1 x = {(e₂ i).1, w i} ∧
      T.Adj (e₂ i).1 (w i) ∧ ¬ T.Adj x (w i) :=
    fun i ↦ (harm_ex i).choose_spec
  have he₁_set : ∀ k : Fin q, T.bridgeReachSet (e₁ k).1 x = {(e₁ k).1} :=
    fun k ↦ IsTree.bridgeReachSet_eq_singleton_of_ncard_eq_one (he₁_ncard k)
  let φ : TreePQVert p q → V := treePQEmbed x (fun i ↦ (e₂ i).1) w (fun k ↦ (e₁ k).1)
  have hφ_arm_mem : ∀ (i : Fin p) (j : Fin 2), φ (.arm i j) ∈ T.bridgeReachSet (e₂ i).1 x := by
    intro i j
    rw [(hw_spec i).2.1]
    fin_cases j <;> simp [φ, treePQEmbed]
  have he₂_ne_e₁ : ∀ (i : Fin p) (k : Fin q), (e₂ i).1 ≠ (e₁ k).1 := by
    intro i k h
    have h2 := he₂_ncard i
    have h1 := he₁_ncard k
    rw [h] at h2
    omega
  have hdisj_eq : ∀ {y₁ y₂ z : V}, T.Adj x y₁ → T.Adj x y₂ →
      z ∈ T.bridgeReachSet y₁ x → z ∈ T.bridgeReachSet y₂ x → y₁ = y₂ := by
    intro y₁ y₂ z h₁ h₂ hz₁ hz₂
    by_contra hne
    have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet x
      (i := ⟨y₁, h₁⟩) (j := ⟨y₂, h₂⟩) (fun h ↦ hne (congrArg Subtype.val h))
    exact Set.disjoint_left.mp hd hz₁ hz₂
  have hroot_ne_branch : ∀ {y z : V}, T.Adj x y → z ∈ T.bridgeReachSet y x → x ≠ z := by
    intro y z hxy hz hxz
    rw [← hxz] at hz
    exact (hT.isBridge_of_adj hxy).notMem_bridgeReachSet_swap hz
  have hinj : Function.Injective φ := by
    intro u₁ u₂ hφ
    cases u₁ with
    | root =>
      cases u₂ with
      | root => rfl
      | arm i j => exact (hroot_ne_branch (he₂_adj i) (hφ_arm_mem i j) hφ).elim
      | leaf k =>
        exact (hroot_ne_branch (he₁_adj k) (T.self_mem_bridgeReachSet (e₁ k).1 x) hφ).elim
    | arm i₁ j₁ =>
      cases u₂ with
      | root => exact (hroot_ne_branch (he₂_adj i₁) (hφ_arm_mem i₁ j₁) hφ.symm).elim
      | arm i₂ j₂ =>
        have hmem₂ := hφ_arm_mem i₂ j₂
        rw [← hφ] at hmem₂
        have hy : (e₂ i₁).1 = (e₂ i₂).1 :=
          hdisj_eq (he₂_adj i₁) (he₂_adj i₂) (hφ_arm_mem i₁ j₁) hmem₂
        have hi : i₁ = i₂ := e₂.injective (Subtype.ext hy)
        subst hi
        congr 1
        have hw_ne := (hw_spec i₁).1
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all [φ, treePQEmbed]
      | leaf k =>
        have hmem₂ : φ (.leaf k) ∈ T.bridgeReachSet (e₁ k).1 x :=
          T.self_mem_bridgeReachSet (e₁ k).1 x
        rw [← hφ] at hmem₂
        exact (he₂_ne_e₁ i₁ k (hdisj_eq (he₂_adj i₁) (he₁_adj k)
          (hφ_arm_mem i₁ j₁) hmem₂)).elim
    | leaf k₁ =>
      cases u₂ with
      | root =>
        exact (hroot_ne_branch (he₁_adj k₁) (T.self_mem_bridgeReachSet (e₁ k₁).1 x) hφ.symm).elim
      | arm i j =>
        have hmem₂ := hφ_arm_mem i j
        rw [← hφ] at hmem₂
        exact (he₂_ne_e₁ i k₁ (hdisj_eq (he₂_adj i) (he₁_adj k₁) hmem₂
          (T.self_mem_bridgeReachSet (e₁ k₁).1 x))).elim
      | leaf k₂ =>
        exact congrArg TreePQVert.leaf (e₁.injective (Subtype.ext hφ))
  have hsurj : Function.Surjective φ := by
    intro v
    by_cases hvx : v = x
    · exact ⟨.root, hvx.symm⟩
    · have hvc : v ∈ ({x}ᶜ : Set V) := hvx
      rw [← hT.biUnion_bridgeReachSet_neighborSet x] at hvc
      simp only [Set.mem_iUnion, mem_neighborSet] at hvc
      obtain ⟨y, hxy, hvy⟩ := hvc
      rcases hbr y hxy with h1 | h2
      · have hyN₁ : y ∈ N₁ := Finset.mem_filter.mpr ⟨(mem_neighborFinset T x y).mpr hxy, h1⟩
        let k : Fin q := e₁.symm ⟨y, hyN₁⟩
        have he₁k : (e₁ k).1 = y := congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hyN₁⟩)
        have hvy' : v = y := by
          have := he₁k ▸ he₁_set k
          simpa [this] using hvy
        exact ⟨.leaf k, by simp [φ, treePQEmbed, he₁k, hvy']⟩
      · have hyN₂ : y ∈ N₂ := Finset.mem_filter.mpr ⟨(mem_neighborFinset T x y).mpr hxy, h2⟩
        let i : Fin p := e₂.symm ⟨y, hyN₂⟩
        have he₂i : (e₂ i).1 = y := congrArg Subtype.val (e₂.apply_symm_apply ⟨y, hyN₂⟩)
        have hvpair : v ∈ ({(e₂ i).1, w i} : Set V) := by
          rw [← (hw_spec i).2.1, he₂i]
          exact hvy
        rcases hvpair with rfl | rfl
        · exact ⟨.arm i 0, by simp [φ, treePQEmbed]⟩
        · exact ⟨.arm i 1, by simp [φ, treePQEmbed]⟩
  let eqv : TreePQVert p q ≃ V := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  have hadj_iff : ∀ u₁ u₂ : TreePQVert p q, T.Adj (φ u₁) (φ u₂) ↔ (treePQ p q).Adj u₁ u₂ :=
    IsTree.treePQEmbed_adj_iff hT
      (fun _ _ h ↦ e₂.injective (Subtype.ext h)) (fun _ _ h ↦ e₁.injective (Subtype.ext h))
      he₂_ne_e₁ he₂_adj he₁_adj (fun i ↦ (hw_spec i).2.2.1) (fun i ↦ (hw_spec i).2.2.2) hφ_arm_mem
  exact ⟨p, q, ⟨(⟨eqv, hadj_iff _ _⟩ : treePQ p q ≃g T).symm⟩⟩

/-- A finite tree `T` of order at least `3` has no good edge if and only if `T` is isomorphic to
`treePQ p q` for some `p, q : ℕ` with `2 ≤ 2 * p + q`. -/
theorem IsTree.not_hasGoodEdge_iff_iso_treePQ {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    ¬ HasGoodEdge T ↔ ∃ p q : ℕ, 2 ≤ 2 * p + q ∧ Nonempty (T ≃g treePQ p q) := by
  constructor
  · intro hno
    obtain ⟨x, hx⟩ := hT.exists_centroid
    obtain ⟨p, q, ⟨iso⟩⟩ := IsTree.exists_iso_treePQ_of_branches_one_or_two hT x
      fun y hxy ↦ IsTree.ncard_bridgeReachSet_eq_one_or_two_of_centroid hT hno hx hxy
    have hcard_eq : Fintype.card V = 2 * p + q + 1 := by
      rw [Fintype.card_congr iso.toEquiv, card_treePQVert]
    exact ⟨p, q, by omega, ⟨iso⟩⟩
  · rintro ⟨p, q, -, ⟨e⟩⟩
    exact (Iso.hasGoodEdge_iff e).not.mpr (not_hasGoodEdge_treePQ p q)

end Characterization

end Papers.arxiv_2101_04349

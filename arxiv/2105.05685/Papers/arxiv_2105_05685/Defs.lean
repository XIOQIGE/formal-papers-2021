module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.RootedAut
public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
import Mathlib.Tactic

/-!
# Core Tree, Ciphering, and Alphabet Definitions

This module defines the shared mathematical structures, inductive alphabets, and core `@[simp]` /
`@[ext]` / `_def` APIs for Sections 1–2 and Appendix A of Florian Ingels and Romain Azaïs,
*"Isomorphic unordered labeled trees up to substitution ciphering"* (`arXiv:2105.05685v1`), under
standard Lean axioms:

1. **Sequence ciphering and concrete example alphabets (`fig:sequence_cipher`, `fig:rel_induite`,
   `annex:example`)**: `SeqCipherIsom`, `Latin3`, `Greek3`, `Latin4`.
2. **Unordered rooted trees, tree isomorphisms, and AHU classes (`ss:background`,
   `def:isomtree`, `eq:nb_isom`)**: `RootedTree` (including `RootedTree.ofParentMap`), `IsTreeIsom`,
   `TreeIsom`, `TopoIso`, `ahuClass`, `nodeEquivClass`, `childrenSig`, `nbIsom`, `depthSlice`.
3. **Bijective relations, labeled trees, and substitution cipherings (`ss:cipherings`,
   `rmk:restriction`, `annex:proof`)**: `IsBijectiveRel`, `relInv`, `relComp`, `LabeledTree`,
   `inducedRel`, `inducedLabelRel`, `IsTreeCiphering`, `TreeCiphering`, `CipherIso`,
   `IsRestrictedTreeCiphering`, `RestrictedCipherIso`.

## Main declarations

- `Papers.arxiv_2105_05685.SeqCipherIsom`, `Papers.arxiv_2105_05685.Latin3`,
  `Papers.arxiv_2105_05685.Greek3`, `Papers.arxiv_2105_05685.Latin4`
- `Papers.arxiv_2105_05685.RootedTree`, `Papers.arxiv_2105_05685.IsTreeIsom`,
  `Papers.arxiv_2105_05685.TreeIsom`, `Papers.arxiv_2105_05685.TopoIso`
- `Papers.arxiv_2105_05685.IsBijectiveRel`, `Papers.arxiv_2105_05685.relInv`,
  `Papers.arxiv_2105_05685.relComp`, `Papers.arxiv_2105_05685.LabeledTree`,
  `Papers.arxiv_2105_05685.inducedRel`, `Papers.arxiv_2105_05685.inducedLabelRel`
- `Papers.arxiv_2105_05685.IsTreeCiphering`, `Papers.arxiv_2105_05685.TreeCiphering`,
  `Papers.arxiv_2105_05685.CipherIso`,
  `Papers.arxiv_2105_05685.IsRestrictedTreeCiphering`,
  `Papers.arxiv_2105_05685.RestrictedCipherIso`

## Source correspondence

Corresponds to the foundational definitions in `article.tex`:
- Section 1 & Figure 1 (`fig:sequence_cipher`): `SeqCipherIsom`, `Latin3`, `Greek3`.
- Section 2.1 (`ss:background`, Definition 1 `def:isomtree`, Equation (1) `eq:nb_isom`):
  `RootedTree`, `IsTreeIsom`, `TreeIsom`, `TopoIso`.
- Section 2.2 (`ss:cipherings`, Definition 2 `def:cipher-tree-isom`, Remark 1 `rmk:restriction`),
  Figure 5 (`fig:rel_induite`), and Appendix A (`annex:proof`): `IsBijectiveRel`, `relInv`,
  `relComp`, `LabeledTree`, `Latin4`, `inducedRel`, `inducedLabelRel`, `IsTreeCiphering`,
  `TreeCiphering`, `CipherIso`, `IsRestrictedTreeCiphering`, `RestrictedCipherIso`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 1. Sequence Cipherings and Concrete Example Alphabets -/

/-- Two linear messages `w₁ : List α` and `w₂ : List β` are isomorphic up to a simple substitution
cipher if they have equal length and admit a map `f : α → β` injective on the letters occurring in
`w₁` with `w₁.map f = w₂`. -/
def SeqCipherIsom {α β : Type*} (w₁ : List α) (w₂ : List β) : Prop :=
  w₁.length = w₂.length ∧ ∃ f : α → β, Set.InjOn f {a | a ∈ w₁} ∧ w₁.map f = w₂

theorem seqCipherIsom_def {α β : Type*} (w₁ : List α) (w₂ : List β) :
    SeqCipherIsom w₁ w₂ ↔
      w₁.length = w₂.length ∧ ∃ f : α → β, Set.InjOn f {a | a ∈ w₁} ∧ w₁.map f = w₂ := Iff.rfl

/-- Three-letter Latin alphabet `{A, B, C}` used in the concrete examples of the paper. -/
inductive Latin3 : Type | A | B | C deriving DecidableEq, Repr

instance : Inhabited Latin3 := ⟨.A⟩
instance : Fintype Latin3 := ⟨{.A, .B, .C}, fun x ↦ by cases x <;> simp⟩

/-- Three-letter Greek alphabet `{α, β, γ}` used in the concrete examples of the paper. -/
inductive Greek3 : Type | α | β | γ deriving DecidableEq, Repr

instance : Inhabited Greek3 := ⟨.α⟩
instance : Fintype Greek3 := ⟨{.α, .β, .γ}, fun x ↦ by cases x <;> simp⟩

/-- Four-letter Latin alphabet `{A, B, C, D}` used in Figure 5 (`fig:rel_induite`). -/
inductive Latin4 : Type | A | B | C | D deriving DecidableEq, Repr

instance : Inhabited Latin4 := ⟨.A⟩
instance : Fintype Latin4 := ⟨{.A, .B, .C, .D}, fun x ↦ by cases x <;> simp⟩

/-! ### 2. Unordered Rooted Trees and Tree Isomorphisms (§2.1) -/

/-- A finite unordered rooted tree on vertex type `V`, consisting of a simple graph `graph`, a
proof `isTree : graph.IsTree` that it is connected and acyclic, and a distinguished `root : V`. -/
structure RootedTree (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The underlying simple graph of the tree. -/
  graph : SimpleGraph V
  /-- Proof that the underlying graph is a tree (connected and acyclic). -/
  isTree : graph.IsTree
  /-- The distinguished root vertex. -/
  root : V

namespace RootedTree

variable {V : Type*} [Fintype V] [DecidableEq V]

@[ext]
theorem ext {T₁ T₂ : RootedTree V} (hg : T₁.graph = T₂.graph) (hr : T₁.root = T₂.root) :
    T₁ = T₂ := by
  rcases T₁ with ⟨g₁, h₁, r₁⟩
  rcases T₂ with ⟨g₂, h₂, r₂⟩
  subst hg; subst hr; rfl

/-- Construct a `RootedTree V` from a root `r` and parent map `p : V → V` reaching `r` in
finitely many steps via `SimpleGraph.graphOfParentMap`. -/
def ofParentMap (r : V) (p : V → V) (hp0 : p r = r)
    (hp : ∀ v : V, ∃ k, p^[k] v = r) : RootedTree V :=
  ⟨SimpleGraph.graphOfParentMap p, SimpleGraph.isTree_graphOfParentMap hp0 hp, r⟩

@[simp]
theorem ofParentMap_root (r : V) (p : V → V) (hp0 : p r = r)
    (hp : ∀ v : V, ∃ k, p^[k] v = r) : (ofParentMap r p hp0 hp).root = r := by
  rw [ofParentMap]

theorem ofParentMap_graph (r : V) (p : V → V) (hp0 : p r = r)
    (hp : ∀ v : V, ∃ k, p^[k] v = r) :
    (ofParentMap r p hp0 hp).graph = SimpleGraph.graphOfParentMap p := by
  rw [ofParentMap]

theorem ofParentMap_adj (r : V) (p : V → V) (hp0 : p r = r)
    (hp : ∀ v : V, ∃ k, p^[k] v = r) (u v : V) :
    (ofParentMap r p hp0 hp).graph.Adj u v ↔ u ≠ v ∧ (p u = v ∨ p v = u) := by
  rw [ofParentMap]
  exact SimpleGraph.graphOfParentMap_adj p u v

/-- The parent $\mathcal{P}(u)$ of node `u` in the rooted tree `T`. -/
noncomputable def parent (T : RootedTree V) (u : V) : V := T.isTree.treeParent T.root u

theorem parent_def (T : RootedTree V) (u : V) : T.parent u = T.isTree.treeParent T.root u := by
  rw [parent]

@[simp, grind =]
theorem parent_root (T : RootedTree V) : T.parent T.root = T.root := by
  rw [parent_def]
  exact T.isTree.treeParent_root T.root

theorem isChild_parent_of_ne_root (T : RootedTree V) {u : V} (hu : u ≠ T.root) :
    T.isTree.IsChild T.root (T.parent u) u := by
  rw [parent_def]
  exact T.isTree.isChild_treeParent hu

theorem parent_eq_iff_of_ne_root (T : RootedTree V) {u w : V} (hu : u ≠ T.root) :
    T.parent u = w ↔ T.isTree.IsChild T.root w u := by
  rw [parent_def]
  exact T.isTree.treeParent_eq_iff hu

/-- The finset of children $\mathcal{C}(u)$ of node `u` in the rooted tree `T`. -/
noncomputable def children (T : RootedTree V) (u : V) : Finset V :=
  let _ : DecidableRel T.graph.Adj := Classical.decRel T.graph.Adj
  T.isTree.childrenFinset T.root u

@[simp, grind =]
theorem mem_children_iff (T : RootedTree V) {u v : V} :
    v ∈ T.children u ↔ T.isTree.IsChild T.root u v := by
  rw [children]
  let _ : DecidableRel T.graph.Adj := Classical.decRel T.graph.Adj
  exact T.isTree.mem_childrenFinset_iff

@[simp, norm_cast]
theorem coe_children (T : RootedTree V) (u : V) :
    (T.children u : Set V) = T.isTree.children T.root u := by ext v; simp

theorem parent_of_mem_children (T : RootedTree V) {u v : V} (hv : v ∈ T.children u) :
    T.parent v = u := by
  rw [parent_def]
  exact T.isTree.isAncestor_treeParent_of_isChild ((T.mem_children_iff).mp hv)

theorem mem_children_parent_of_ne_root (T : RootedTree V) {u : V} (hu : u ≠ T.root) :
    u ∈ T.children (T.parent u) :=
  (T.mem_children_iff).mpr (T.isChild_parent_of_ne_root hu)

theorem root_notMem_children (T : RootedTree V) (u : V) : T.root ∉ T.children u :=
  fun h ↦ ((T.mem_children_iff).mp h).ne_root rfl

theorem mem_children_iff_ne_root_and_parent_eq (T : RootedTree V) {u v : V} :
    v ∈ T.children u ↔ v ≠ T.root ∧ T.parent v = u := by
  refine ⟨fun hv ↦ ⟨((T.mem_children_iff).mp hv).ne_root, T.parent_of_mem_children hv⟩, ?_⟩
  rintro ⟨hv, hpar⟩
  exact (T.mem_children_iff).mpr ((T.parent_eq_iff_of_ne_root hv).mp hpar)

theorem children_root_eq_neighborFinset (T : RootedTree V) [DecidableRel T.graph.Adj] :
    T.children T.root = T.graph.neighborFinset T.root := by
  ext v; simp [T.isTree.isChild_root_iff_mem_neighborSet]

/-- The out-degree $\deg(u) = \#\mathcal{C}(u)$ of node `u` in `T`. -/
noncomputable def nodeDeg (T : RootedTree V) (u : V) : ℕ := (T.children u).card

theorem nodeDeg_def (T : RootedTree V) (u : V) : T.nodeDeg u = (T.children u).card := by
  rw [nodeDeg]

/-- The degree $\deg(T) = \max_{u \in T} \deg(u)$ of the rooted tree `T`. -/
noncomputable def treeDeg (T : RootedTree V) : ℕ := Finset.univ.sup T.nodeDeg

theorem treeDeg_def (T : RootedTree V) : T.treeDeg = Finset.univ.sup T.nodeDeg := by
  rw [treeDeg]

/-- The finset of leaves $\mathcal{L}(T) = \{u \in T \mid \mathcal{C}(u) = \emptyset\}$. -/
noncomputable def leaves (T : RootedTree V) : Finset V :=
  Finset.univ.filter fun u ↦ T.children u = ∅

theorem leaves_def (T : RootedTree V) :
    T.leaves = Finset.univ.filter fun u ↦ T.children u = ∅ := by
  rw [leaves]

@[simp, grind =]
theorem mem_leaves_iff (T : RootedTree V) {u : V} : u ∈ T.leaves ↔ T.children u = ∅ := by
  simp [leaves]

/-- The depth $\mathcal{D}(u)$ of node `u` in `T`. -/
noncomputable def nodeDepth (T : RootedTree V) (u : V) : ℕ := T.graph.vertexLength T.root u

theorem nodeDepth_def (T : RootedTree V) (u : V) :
    T.nodeDepth u = T.graph.vertexLength T.root u := by
  rw [nodeDepth]

@[simp, grind =]
theorem nodeDepth_root (T : RootedTree V) : T.nodeDepth T.root = 0 := by
  rw [nodeDepth_def]
  exact T.graph.vertexLength_self T.root

theorem nodeDepth_eq_zero_iff (T : RootedTree V) {u : V} :
    T.nodeDepth u = 0 ↔ u = T.root := by
  rw [nodeDepth_def]
  exact T.isTree.vertexLength_eq_zero_iff

theorem nodeDepth_of_mem_children (T : RootedTree V) {u v : V} (hv : v ∈ T.children u) :
    T.nodeDepth v = T.nodeDepth u + 1 := by
  rw [nodeDepth_def, nodeDepth_def]
  exact ((T.mem_children_iff).mp hv).vertexLength_eq

theorem nodeDepth_parent_add_one (T : RootedTree V) {u : V} (hu : u ≠ T.root) :
    T.nodeDepth (T.parent u) + 1 = T.nodeDepth u := by
  rw [nodeDepth_def, nodeDepth_def, parent_def]
  exact T.isTree.vertexLength_treeParent_add_one hu

private lemma parent_eq_of_adj_iff (T : RootedTree V) (p : V → V) (hp0 : p T.root = T.root)
    (hadj : ∀ u v : V, T.graph.Adj u v ↔ u ≠ v ∧ (p u = v ∨ p v = u)) :
    ∀ v : V, T.parent v = p v := by
  suffices ∀ k (v : V), T.nodeDepth v = k → T.parent v = p v from fun v ↦ this _ v rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [T.nodeDepth_eq_zero_iff.mp hv, T.parent_root, hp0]
  | succ k ih =>
    intro v hv
    have hv_ne : v ≠ T.root := by rintro rfl; rw [T.nodeDepth_root] at hv; omega
    have hchild : T.isTree.IsChild T.root (T.parent v) v := T.isChild_parent_of_ne_root hv_ne
    have hdu : T.nodeDepth (T.parent v) = k := by
      have := T.nodeDepth_parent_add_one hv_ne; omega
    rcases (hadj (T.parent v) v).mp hchild.adj with ⟨_, hpu | hpv⟩
    · have hu_ne : T.parent v ≠ T.root := by
        rintro hpar_eq
        rw [hpar_eq, hp0] at hpu
        exact hv_ne hpu.symm
      have hpar_u : T.parent (T.parent v) = v := (ih (T.parent v) hdu).trans hpu
      have hdu' : T.nodeDepth (T.parent v) = T.nodeDepth v + 1 :=
        ((T.parent_eq_iff_of_ne_root hu_ne).mp hpar_u).vertexLength_eq
      omega
    · exact hpv.symm

@[simp]
theorem ofParentMap_parent (r : V) (p : V → V) (hp0 : p r = r)
    (hp : ∀ v : V, ∃ k, p^[k] v = r) (v : V) :
    (ofParentMap r p hp0 hp).parent v = p v :=
  parent_eq_of_adj_iff (ofParentMap r p hp0 hp) p hp0 (ofParentMap_adj r p hp0 hp) v

theorem ofParentMap_children (r : V) (p : V → V) (hp0 : p r = r)
    (hp : ∀ v : V, ∃ k, p^[k] v = r) (u : V) :
    (ofParentMap r p hp0 hp).children u = Finset.univ.filter fun v ↦ v ≠ r ∧ p v = u := by
  ext v
  rw [Finset.mem_filter, mem_children_iff_ne_root_and_parent_eq, ofParentMap_root,
    ofParentMap_parent]
  simp

/-- The depth $\mathcal{D}(T) = \max_{u \in T} \mathcal{D}(u)$ of the rooted tree `T`. -/
noncomputable def treeDepth (T : RootedTree V) : ℕ := T.isTree.height T.root

theorem treeDepth_def (T : RootedTree V) : T.treeDepth = T.isTree.height T.root := by
  rw [treeDepth]

/-- The vertex subtype of the rooted subtree $T[u]$ consisting of `u` and its descendants. -/
abbrev SubtreeVert (T : RootedTree V) (u : V) : Type _ :=
  SimpleGraph.subtreeVerts T.graph T.isTree T.root u

noncomputable instance instFintypeSubtreeVert (T : RootedTree V) (u : V) :
    Fintype (T.SubtreeVert u) := Fintype.ofFinite _

instance instDecidableEqSubtreeVert (T : RootedTree V) (u : V) :
    DecidableEq (T.SubtreeVert u) := Subtype.instDecidableEq

/-- The rooted subtree $T[u]$ rooted at `u`. -/
def subtree (T : RootedTree V) (u : V) : RootedTree (T.SubtreeVert u) :=
  ⟨SimpleGraph.subtreeGraph T.graph T.isTree T.root u, T.isTree.isTree_subtreeGraph T.root u,
    ⟨u, SimpleGraph.self_mem_subtreeVerts T.isTree T.root u⟩⟩

@[simp]
theorem subtree_root_val (T : RootedTree V) (u : V) : (T.subtree u).root.1 = u := by
  rw [subtree]

theorem subtree_graph (T : RootedTree V) (u : V) :
    (T.subtree u).graph = SimpleGraph.subtreeGraph T.graph T.isTree T.root u := by
  rw [subtree]

theorem subtree_root (T : RootedTree V) (u : V) :
    (T.subtree u).root = ⟨u, SimpleGraph.self_mem_subtreeVerts T.isTree T.root u⟩ := by
  rw [subtree]

theorem mem_subtree_children_iff (T : RootedTree V) (u : V) (x y : T.SubtreeVert u) :
    y ∈ (T.subtree u).children x ↔ y.1 ∈ T.children x.1 := by
  rw [(T.subtree u).mem_children_iff, T.mem_children_iff, subtree]
  exact T.isTree.isChild_subtreeGraph_iff T.root u x y

theorem map_subtree_children (T : RootedTree V) (u : V) (x : T.SubtreeVert u) :
    ((T.subtree u).children x).map (Function.Embedding.subtype _) = T.children x.1 := by
  ext v
  simp only [Finset.mem_map, Function.Embedding.coe_subtype]
  refine ⟨fun ⟨y, hy, hval⟩ ↦ hval ▸ (T.mem_subtree_children_iff u x y).mp hy, fun hv ↦ ?_⟩
  have hmem := T.isTree.mem_subtreeVerts_of_isChild x.2 ((T.mem_children_iff).mp hv)
  exact ⟨⟨v, hmem⟩, (T.mem_subtree_children_iff u x ⟨v, hmem⟩).mpr hv, rfl⟩

/-- The AHU canonical subtree isomorphism class $[u]$ of node `u` in `T`. -/
noncomputable def ahuClass (T : RootedTree V) (u : V) : SimpleGraph.CanonTree :=
  SimpleGraph.canonLabel T.graph T.isTree T.root u

theorem ahuClass_def (T : RootedTree V) (u : V) :
    T.ahuClass u = SimpleGraph.canonLabel T.graph T.isTree T.root u := by
  rw [ahuClass]

@[simp]
theorem ahuClass_subtree (T : RootedTree V) (u : V) (w : T.SubtreeVert u) :
    (T.subtree u).ahuClass w = T.ahuClass w.1 := by
  rw [ahuClass_def, ahuClass_def, subtree]
  exact SimpleGraph.canonLabel_subtreeGraph T.graph T.isTree T.root u w

/-- The within-tree AHU equivalence class $[u] = \{v \in T \mid T[u] \equiv T[v]\}$. -/
noncomputable def nodeEquivClass (T : RootedTree V) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ T.ahuClass v = T.ahuClass u

theorem nodeEquivClass_def (T : RootedTree V) (u : V) :
    T.nodeEquivClass u = Finset.univ.filter fun v ↦ T.ahuClass v = T.ahuClass u := by
  rw [nodeEquivClass]

@[simp, grind =]
theorem mem_nodeEquivClass_iff (T : RootedTree V) {u v : V} :
    v ∈ T.nodeEquivClass u ↔ T.ahuClass v = T.ahuClass u := by simp [nodeEquivClass]

/-- The multiset signature $\sigma(v) = \{\![u] \mid u \in \mathcal{C}(v)\!\}$ of AHU classes of
the children of `v` in `T`. -/
noncomputable def childrenSig (T : RootedTree V) (v : V) : Multiset SimpleGraph.CanonTree :=
  (T.children v).val.map T.ahuClass

theorem childrenSig_def (T : RootedTree V) (v : V) :
    T.childrenSig v = (T.children v).val.map T.ahuClass := by
  rw [childrenSig]

/-- Local factorial product at node `u` in `T` appearing in Equation (1). -/
noncomputable def nodeNbIsomFactor (T : RootedTree V) (u : V) : ℕ :=
  ∏ q ∈ (T.children u).image T.ahuClass,
    ((T.children u).filter fun v ↦ T.ahuClass v = q).card.factorial

theorem nodeNbIsomFactor_def (T : RootedTree V) (u : V) :
    T.nodeNbIsomFactor u =
      ∏ q ∈ (T.children u).image T.ahuClass,
        ((T.children u).filter fun v ↦ T.ahuClass v = q).card.factorial := by
  rw [nodeNbIsomFactor]

/-- The isomorphism count $N_\equiv(T)$ from Equation (1) (`eq:nb_isom`). -/
noncomputable def nbIsom (T : RootedTree V) : ℕ :=
  ∏ u : V, T.nodeNbIsomFactor u

theorem nbIsom_def (T : RootedTree V) :
    T.nbIsom =
      ∏ u : V, ∏ q ∈ (T.children u).image T.ahuClass,
        ((T.children u).filter fun v ↦ T.ahuClass v = q).card.factorial := by
  rw [nbIsom]
  simp only [nodeNbIsomFactor_def]

theorem nbIsom_eq_prod_nodeNbIsomFactor (T : RootedTree V) :
    T.nbIsom = ∏ u : V, T.nodeNbIsomFactor u := by
  rw [nbIsom]

/-- The depth slice $T(d) = \{u \in T : \mathcal{D}(u) = d\}$. -/
noncomputable def depthSlice (T : RootedTree V) (d : ℕ) : Finset V :=
  Finset.univ.filter fun u ↦ T.nodeDepth u = d

theorem depthSlice_def (T : RootedTree V) (d : ℕ) :
    T.depthSlice d = Finset.univ.filter fun u ↦ T.nodeDepth u = d := by
  rw [depthSlice]

@[simp, grind =]
theorem mem_depthSlice_iff (T : RootedTree V) {d : ℕ} {u : V} :
    u ∈ T.depthSlice d ↔ T.nodeDepth u = d := by simp [depthSlice]

@[simp, grind =]
theorem depthSlice_zero (T : RootedTree V) : T.depthSlice 0 = {T.root} := by
  ext u
  simp [depthSlice, T.nodeDepth_eq_zero_iff]

theorem card_depthSlice_zero (T : RootedTree V) : (T.depthSlice 0).card = 1 := by
  rw [T.depthSlice_zero, Finset.card_singleton]

end RootedTree

/-- Definition 1 (`def:isomtree`): a bijection `φ : V₁ ≃ V₂` is a tree isomorphism between `T₁` and
`T₂` if it preserves child relations (`u ∈ T₁.children v → φ u ∈ T₂.children (φ v)`) and maps
`T₁.root` to `T₂.root`. -/
def IsTreeIsom {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (φ : V₁ ≃ V₂) : Prop :=
  (∀ u v : V₁, u ∈ T₁.children v → φ u ∈ T₂.children (φ v)) ∧ φ T₁.root = T₂.root

theorem isTreeIsom_def {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (φ : V₁ ≃ V₂) :
    IsTreeIsom T₁ T₂ φ ↔
      (∀ u v : V₁, u ∈ T₁.children v → φ u ∈ T₂.children (φ v)) ∧ φ T₁.root = T₂.root := Iff.rfl

/-- The type $\mathrm{Isom}(T_1, T_2)$ of tree isomorphisms between `T₁` and `T₂`. -/
structure TreeIsom {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) extends V₁ ≃ V₂ where
  /-- Any child of `v` in `T₁` maps to a child of `toEquiv v` in `T₂`. -/
  map_child' : ∀ {u v : V₁}, u ∈ T₁.children v → toEquiv u ∈ T₂.children (toEquiv v)
  /-- The root of `T₁` maps to the root of `T₂`. -/
  map_root' : toEquiv T₁.root = T₂.root

namespace TreeIsom

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}

theorem toEquiv_injective : Function.Injective (toEquiv : TreeIsom T₁ T₂ → (V₁ ≃ V₂))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by congr

instance : FunLike (TreeIsom T₁ T₂) V₁ V₂ :=
  ⟨fun φ ↦ φ.toEquiv, DFunLike.coe_injective.comp toEquiv_injective⟩

instance : EquivLike (TreeIsom T₁ T₂) V₁ V₂ :=
  ⟨fun φ ↦ φ.toEquiv, fun φ ↦ φ.toEquiv.symm, fun φ ↦ φ.toEquiv.left_inv,
    fun φ ↦ φ.toEquiv.right_inv, fun _ _ hf _ ↦ DFunLike.ext' hf⟩

@[simp] theorem coe_toEquiv (φ : TreeIsom T₁ T₂) : ⇑φ.toEquiv = ⇑φ := rfl
@[simp] theorem toEquiv_apply (φ : TreeIsom T₁ T₂) (u : V₁) : φ.toEquiv u = φ u := rfl
@[ext] theorem ext {φ ψ : TreeIsom T₁ T₂} (h : ∀ u : V₁, φ u = ψ u) : φ = ψ := DFunLike.ext φ ψ h
@[simp, grind =] theorem map_root (φ : TreeIsom T₁ T₂) : φ T₁.root = T₂.root := φ.map_root'
theorem map_mem_children (φ : TreeIsom T₁ T₂) {u v : V₁} (h : u ∈ T₁.children v) :
    φ u ∈ T₂.children (φ v) := φ.map_child' h

theorem isTreeIsom_toEquiv (φ : TreeIsom T₁ T₂) : IsTreeIsom T₁ T₂ φ.toEquiv :=
  ⟨fun _ _ h ↦ φ.map_mem_children h, φ.map_root⟩

end TreeIsom

/-- Topological tree isomorphism $T_1 \equiv T_2$: `TreeIsom T₁ T₂` is nonempty. -/
def TopoIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) : Prop := Nonempty (TreeIsom T₁ T₂)

theorem topoIso_def {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) :
    TopoIso T₁ T₂ ↔ Nonempty (TreeIsom T₁ T₂) := Iff.rfl

/-! ### 3. Bijective Relations, Labeled Trees, and Substitution Cipherings (§2.2) -/

/-- A binary relation `R : E → F → Prop` is bijective if every `x : E` relates to a unique `y : F`
and every `y : F` relates to a unique `x : E`. -/
def IsBijectiveRel {E F : Type*} (R : E → F → Prop) : Prop :=
  (∀ x : E, ∃! y : F, R x y) ∧ (∀ y : F, ∃! x : E, R x y)

theorem isBijectiveRel_def {E F : Type*} (R : E → F → Prop) :
    IsBijectiveRel R ↔ (∀ x : E, ∃! y : F, R x y) ∧ (∀ y : F, ∃! x : E, R x y) := Iff.rfl

/-- Converse relation $R^{-1} : F \to E \to \mathrm{Prop}$. -/
def relInv {E F : Type*} (R : E → F → Prop) : F → E → Prop := fun y x ↦ R x y

theorem relInv_def {E F : Type*} (R : E → F → Prop) : relInv R = fun y x ↦ R x y := by
  funext y x
  rw [relInv]

@[simp, grind =]
theorem relInv_apply {E F : Type*} (R : E → F → Prop) (y : F) (x : E) :
    relInv R y x ↔ R x y := by
  rw [relInv]

@[simp]
theorem relInv_relInv {E F : Type*} (R : E → F → Prop) : relInv (relInv R) = R := by
  funext y x
  rw [relInv, relInv]

/-- Relational composition $S \circ R : E \to G \to \mathrm{Prop}$. -/
def relComp {E F G : Type*} (S : F → G → Prop) (R : E → F → Prop) : E → G → Prop :=
  fun x z ↦ ∃ y : F, R x y ∧ S y z

theorem relComp_def {E F G : Type*} (S : F → G → Prop) (R : E → F → Prop) :
    relComp S R = fun x z ↦ ∃ y : F, R x y ∧ S y z := by
  funext x z
  rw [relComp]

@[simp, grind =]
theorem relComp_apply {E F G : Type*} (S : F → G → Prop) (R : E → F → Prop) (x : E) (z : G) :
    relComp S R x z ↔ ∃ y : F, R x y ∧ S y z := by
  rw [relComp]

/-- A finite unordered rooted tree on `V` equipped with node labels `label : V → α`. -/
structure LabeledTree (V α : Type*) [Fintype V] [DecidableEq V] [DecidableEq α]
    extends RootedTree V where
  /-- The label $\overline{u} \in \alpha$ attached to node `u`. -/
  label : V → α

namespace LabeledTree

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

@[ext]
theorem ext {T₁ T₂ : LabeledTree V α} (ht : T₁.toRootedTree = T₂.toRootedTree)
    (hl : T₁.label = T₂.label) : T₁ = T₂ := by
  rcases T₁ with ⟨t₁, l₁⟩
  rcases T₂ with ⟨t₂, l₂⟩
  subst ht; subst hl; rfl

/-- The alphabet $\mathcal{A}(T) = \bigcup_{u \in T} \{\overline{u}\}$ of labels occurring on
`T`. -/
def alphabet (T : LabeledTree V α) : Finset α := Finset.univ.image T.label

theorem alphabet_def (T : LabeledTree V α) : T.alphabet = Finset.univ.image T.label := by
  rw [alphabet]

@[simp, grind =]
theorem mem_alphabet_iff (T : LabeledTree V α) {a : α} :
    a ∈ T.alphabet ↔ ∃ u : V, T.label u = a := by simp [alphabet]

theorem labelMemAlphabet (T : LabeledTree V α) (u : V) : T.label u ∈ T.alphabet :=
  Finset.mem_image_of_mem T.label (Finset.mem_univ u)

/-- The alphabet subtype $\mathcal{A}(T) = \{a : \alpha \mid a \in T.\mathrm{alphabet}\}$. -/
abbrev AlphabetType (T : LabeledTree V α) : Type _ := {a : α // a ∈ T.alphabet}

instance instFintypeAlphabetType (T : LabeledTree V α) : Fintype T.AlphabetType :=
  Finset.fintypeCoeSort T.alphabet

instance instDecidableEqAlphabetType (T : LabeledTree V α) : DecidableEq T.AlphabetType :=
  Subtype.instDecidableEq

/-- Label of node `u` viewed in `T.AlphabetType`. -/
def alphabetLabel (T : LabeledTree V α) (u : V) : T.AlphabetType :=
  ⟨T.label u, T.labelMemAlphabet u⟩

@[simp, grind =]
theorem alphabetLabel_coe (T : LabeledTree V α) (u : V) : (T.alphabetLabel u).1 = T.label u := by
  rw [alphabetLabel]

@[simp, grind =]
theorem alphabetLabel_eq_iff (T : LabeledTree V α) (u v : V) :
    T.alphabetLabel u = T.alphabetLabel v ↔ T.label u = T.label v := Subtype.ext_iff

theorem alphabetLabel_surjective (T : LabeledTree V α) : Function.Surjective T.alphabetLabel := by
  rintro ⟨a, ha⟩; obtain ⟨u, rfl⟩ := (T.mem_alphabet_iff).mp ha; exact ⟨u, rfl⟩

end LabeledTree

/-- The binary relation $R_\varphi$ on $\mathcal{A}(T_1) \times \mathcal{A}(T_2)$ induced by `φ`. -/
def inducedRel {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree)
    (x : T₁.AlphabetType) (y : T₂.AlphabetType) : Prop :=
  ∃ u : V₁, T₁.label u = x.1 ∧ T₂.label (φ u) = y.1

theorem inducedRel_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree)
    (x : T₁.AlphabetType) (y : T₂.AlphabetType) :
    inducedRel T₁ T₂ φ x y ↔ ∃ u : V₁, T₁.label u = x.1 ∧ T₂.label (φ u) = y.1 := Iff.rfl

/-- Unbundled induced label relation on `α₁ × α₂`. -/
def inducedLabelRel {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) (x : α₁) (y : α₂) : Prop :=
  ∃ u : V₁, T₁.label u = x ∧ T₂.label (φ u) = y

theorem inducedLabelRel_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) (x : α₁) (y : α₂) :
    inducedLabelRel T₁ T₂ φ x y ↔ ∃ u : V₁, T₁.label u = x ∧ T₂.label (φ u) = y := Iff.rfl

@[simp, grind =]
theorem inducedRel_iff_inducedLabelRel {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree)
    (x : T₁.AlphabetType) (y : T₂.AlphabetType) :
    inducedRel T₁ T₂ φ x y ↔ inducedLabelRel T₁ T₂ φ x.1 y.1 := Iff.rfl

/-- Definition 2 (`def:cipher-tree-isom`): `φ` is a tree ciphering iff $R_\varphi$ is bijective. -/
def IsTreeCiphering {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) : Prop :=
  IsBijectiveRel (inducedRel T₁ T₂ φ)

theorem isTreeCiphering_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) :
    IsTreeCiphering T₁ T₂ φ ↔ IsBijectiveRel (inducedRel T₁ T₂ φ) := Iff.rfl

/-- The type $\mathrm{Cipher}(T_1, T_2)$ of tree cipherings between labeled trees `T₁` and `T₂`. -/
structure TreeCiphering {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) where
  /-- The underlying rooted tree isomorphism $\varphi \in \mathrm{Isom}(T_1, T_2)$. -/
  toTreeIsom : TreeIsom T₁.toRootedTree T₂.toRootedTree
  /-- Proof that `toTreeIsom` induces a bijective relation on the node alphabets. -/
  isTreeCiphering' : IsTreeCiphering T₁ T₂ toTreeIsom

namespace TreeCiphering

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂] {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}

theorem toTreeIsom_injective :
    Function.Injective (toTreeIsom : TreeCiphering T₁ T₂ → TreeIsom T₁.toRootedTree T₂.toRootedTree)
  | ⟨_, _⟩, ⟨_, _⟩, h => by congr

instance : FunLike (TreeCiphering T₁ T₂) V₁ V₂ :=
  ⟨fun φ ↦ φ.toTreeIsom, DFunLike.coe_injective.comp toTreeIsom_injective⟩

instance : EquivLike (TreeCiphering T₁ T₂) V₁ V₂ :=
  ⟨fun φ ↦ φ.toTreeIsom, fun φ ↦ φ.toTreeIsom.symm,
    fun φ ↦ φ.toTreeIsom.toEquiv.left_inv, fun φ ↦ φ.toTreeIsom.toEquiv.right_inv,
    fun _ _ hf _ ↦ DFunLike.ext' hf⟩

@[simp] theorem coe_toTreeIsom (φ : TreeCiphering T₁ T₂) : ⇑φ.toTreeIsom = ⇑φ := rfl
@[simp] theorem toTreeIsom_apply (φ : TreeCiphering T₁ T₂) (u : V₁) : φ.toTreeIsom u = φ u := rfl
@[ext] theorem ext {φ ψ : TreeCiphering T₁ T₂} (h : ∀ u : V₁, φ u = ψ u) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem isTreeCiphering (φ : TreeCiphering T₁ T₂) : IsTreeCiphering T₁ T₂ φ.toTreeIsom :=
  φ.isTreeCiphering'

end TreeCiphering

/-- Cipher isomorphism $T_1 \sim T_2$: `TreeCiphering T₁ T₂` is nonempty. -/
def CipherIso {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) : Prop :=
  Nonempty (TreeCiphering T₁ T₂)

theorem cipherIso_def {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) :
    CipherIso T₁ T₂ ↔ Nonempty (TreeCiphering T₁ T₂) := Iff.rfl

/-- Subgroup-restricted tree ciphering (`rmk:restriction`): `φ` intertwines labels via some
`g ∈ G`. -/
def IsRestrictedTreeCiphering {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (T₁ : LabeledTree V₁ α) (T₂ : LabeledTree V₂ α)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) : Prop :=
  ∃ g ∈ G, ∀ u : V₁, g (T₁.label u) = T₂.label (φ u)

theorem isRestrictedTreeCiphering_def {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (T₁ : LabeledTree V₁ α) (T₂ : LabeledTree V₂ α)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) :
    IsRestrictedTreeCiphering G T₁ T₂ φ ↔
      ∃ g ∈ G, ∀ u : V₁, g (T₁.label u) = T₂.label (φ u) := Iff.rfl

/-- Subgroup-restricted cipher isomorphism $T_1 \sim_G T_2$ (`rmk:restriction`). -/
def RestrictedCipherIso {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (T₁ : LabeledTree V₁ α) (T₂ : LabeledTree V₂ α) : Prop :=
  ∃ φ : TreeIsom T₁.toRootedTree T₂.toRootedTree, IsRestrictedTreeCiphering G T₁ T₂ φ

theorem restrictedCipherIso_def {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (T₁ : LabeledTree V₁ α) (T₂ : LabeledTree V₂ α) :
    RestrictedCipherIso G T₁ T₂ ↔
      ∃ φ : TreeIsom T₁.toRootedTree T₂.toRootedTree,
        IsRestrictedTreeCiphering G T₁ T₂ φ := Iff.rfl

end Papers.arxiv_2105_05685

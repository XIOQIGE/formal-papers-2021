module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# Edge-Partition Trees, Vertex-Partition Trees, and Trivially Perfect Graphs

This module formalizes the foundational definitions from Sections 2, 3, and 4 of Høgemo,
Bergougnoux, Brandes, Paul, and Telle, *On Dasgupta's hierarchical clustering objective and its
relation to other graph parameters* (`arXiv:2105.12093`), under standard Lean axioms.

## Main definitions

* `EdgePartitionTree`, `eptMax`, `eptSum`: edge-partition trees `EPT(G)` and their maximum and
  total leaf edge-depth parameters `EPT-max` and `EPT-sum` (Section 2, Section 3).
* `VertexPartitionTree`, `vptMax`, `vptSum`, `vptSumForest`, `vptMaxForest`: vertex-partition
  trees `VPT(G)` and their maximum and total vertex-depth parameters `VPT-max` and `VPT-sum`,
  together with forest extensions for possibly disconnected graphs.
* `IsTriviallyPerfect`, `IsTriviallyPerfectCompletion`: trivially perfect graphs (comparability
  graphs of generating vertex-partition forests) and `k`-edge trivially perfect completions.
* `BinTree`, `BinTreeContext`, `BinTree.IsClusteringTree`, `cutEdgeCount`, `dcCost`, `dcValue`,
  `IsOptimalClusteringTree`, `IsMinimalCut`, `IsViableClusteringTree`: clustering trees,
  Dasgupta's objective `DC-value`, minimal cuts, and viable clustering trees.
* `treeLeaves`, `spineVertices`, `spineTree`, `spineLeafCount`, `IsStar`, `IsInternalEdge`,
  `IsPathGraph`, `IsCaterpillar`, `cutMaxCompSize`, `IsBalancedEdge`, `IsBalancedClusteringTree`:
  tree, spine-tree, caterpillar, star, and balanced-cut definitions for Section 4.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u v

@[instance_reducible]
private noncomputable def fintypeConnectedComponent {V : Type u} [Finite V]
    (G : SimpleGraph V) : Fintype G.ConnectedComponent := by
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  exact Fintype.ofFinite G.ConnectedComponent

private lemma connected_of_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G.Connected) : H.Connected where
  preconnected x y := by
    obtain ⟨p⟩ := hG.preconnected (φ.symm x) (φ.symm y)
    exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply x) (φ.apply_symm_apply y)⟩
  nonempty := hG.nonempty.map φ

/-! ### Edge-Partition Trees (`EPT(G)`) -/

/-- An *edge-partition tree* `T ∈ EPT(G)` of a connected simple graph `G` (Section 2):
for a single-vertex graph, `T` is a single leaf; otherwise its root is an edge `e ∈ E(G)` whose
children are edge-partition trees of the connected components of `G - e`. -/
inductive EdgePartitionTree : ∀ {V : Type u}, SimpleGraph V → Type (u + 1)
  | leaf {V : Type u} {G : SimpleGraph V} (v : V) (hV : Subsingleton V) : EdgePartitionTree G
  | node {V : Type u} {G : SimpleGraph V} (e : Sym2 V) (he : e ∈ G.edgeSet) (hconn : G.Connected)
      (children : ∀ C : (G.deleteEdges {e}).ConnectedComponent,
        EdgePartitionTree C.toSimpleGraph) : EdgePartitionTree G

namespace EdgePartitionTree

/-- Any graph admitting an edge-partition tree is connected. -/
theorem connected {V : Type u} {G : SimpleGraph V} : EdgePartitionTree G → G.Connected
  | .leaf v hV =>
      { preconnected := fun u w => by rw [hV.elim u w]
        nonempty := ⟨v⟩ }
  | .node _ _ hconn _ => hconn

/-- The *edge depth* `ed_T(x)` of a leaf vertex `x ∈ V(G)` in an edge-partition tree `T`: the
number of tree edges on the path from the root of `T` to leaf `x`. -/
@[expose] noncomputable def edgeDepth {V : Type u} {G : SimpleGraph V} :
    EdgePartitionTree G → V → ℕ
  | .leaf _ _, _ => 0
  | .node e _ _ children, x =>
      1 + (children ((G.deleteEdges {e}).connectedComponentMk x)).edgeDepth ⟨x, rfl⟩

/-- The *edge height* of an edge-partition tree `T`: maximum leaf edge depth. -/
noncomputable def edgeHeight {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : EdgePartitionTree G) : ℕ :=
  Finset.univ.sup T.edgeDepth

/-- The total leaf edge depth `EPT-sum(G, T) = ∑_{v ∈ V(G)} ed_T(v)` of an EPT `T`. -/
noncomputable def eptSum {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : EdgePartitionTree G) : ℕ :=
  ∑ v : V, T.edgeDepth v

private def isoDeleteEdge {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) : G.deleteEdges {e} ≃g H.deleteEdges {Sym2.map φ e} where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨hadj, hne⟩
      refine ⟨φ.map_rel_iff.mp hadj, fun h => hne ?_⟩
      change Sym2.map φ s(a, b) = Sym2.map φ e
      exact congrArg (Sym2.map φ) h
    · rintro ⟨hadj, hne⟩
      refine ⟨φ.map_rel_iff.mpr hadj, fun h => hne ?_⟩
      exact Sym2.map.injective φ.injective h

private noncomputable def isoComp {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G ≃g H) (C : H.ConnectedComponent) :
    (G.connectedComponentMk (ψ.symm C.out)).toSimpleGraph ≃g C.toSimpleGraph := by
  let C₀ : G.ConnectedComponent := G.connectedComponentMk (ψ.symm C.out)
  have hsupp : ∀ w : W, w ∈ C.supp ↔ ψ.symm w ∈ C₀.supp := by
    intro w
    simp only [ConnectedComponent.mem_supp_iff, C₀]
    constructor
    · intro hw
      obtain ⟨p⟩ := ConnectedComponent.exact (hw.trans C.out_eq.symm)
      exact ConnectedComponent.sound ⟨p.map ψ.symm.toHom⟩
    · intro hw
      obtain ⟨p⟩ := ConnectedComponent.exact hw
      exact (ConnectedComponent.sound
        ⟨(p.map ψ.toHom).copy (ψ.apply_symm_apply w) (ψ.apply_symm_apply C.out)⟩).trans C.out_eq
  exact
    { toFun := fun x => ⟨ψ x.1, (hsupp (ψ x.1)).mpr (by rw [ψ.symm_apply_apply]; exact x.2)⟩
      invFun := fun y => ⟨ψ.symm y.1, (hsupp y.1).mp y.2⟩
      left_inv := fun x => Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (ψ.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} => ψ.map_rel_iff }

/-- Transport an edge-partition tree along a graph isomorphism `φ : G ≃g H`. -/
noncomputable def mapIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : EdgePartitionTree G → EdgePartitionTree H
  | .leaf v hV =>
      .leaf (φ v) ⟨fun w₁ w₂ => by
        have h := hV.elim (φ.symm w₁) (φ.symm w₂)
        simpa using congrArg φ h⟩
  | .node e he hconn children =>
      let e' : Sym2 W := Sym2.map φ e
      have he' : e' ∈ H.edgeSet := by
        rcases e with ⟨a, b⟩
        exact φ.map_rel_iff.mpr he
      .node e' he' (connected_of_iso φ hconn) (fun C =>
        let ψ := isoDeleteEdge φ e
        (children ((G.deleteEdges {e}).connectedComponentMk (ψ.symm C.out))).mapIso (isoComp ψ C))

/-- Transporting an edge-partition tree along an isomorphism preserves leaf edge depths. -/
theorem edgeDepth_mapIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (T : EdgePartitionTree G) (x : V) :
    (T.mapIso φ).edgeDepth (φ x) = T.edgeDepth x := by
  induction T generalizing W with
  | leaf v hV => rfl
  | @node V G e he hconn children ih =>
    simp only [mapIso, edgeDepth]
    set ψ := isoDeleteEdge φ e
    set C : (H.deleteEdges {Sym2.map φ e}).ConnectedComponent :=
      (H.deleteEdges {Sym2.map φ e}).connectedComponentMk (φ x)
    set C₀ : (G.deleteEdges {e}).ConnectedComponent :=
      (G.deleteEdges {e}).connectedComponentMk (ψ.symm C.out)
    have hC₀ : C₀ = (G.deleteEdges {e}).connectedComponentMk x := by
      obtain ⟨p⟩ := ConnectedComponent.exact C.out_eq
      have hr' : (G.deleteEdges {e}).Reachable (ψ.symm C.out) x :=
        ⟨(p.map ψ.symm.toHom).copy rfl (φ.symm_apply_apply x)⟩
      exact ConnectedComponent.sound hr'
    have hx_mem : x ∈ C₀.supp := by
      rw [ConnectedComponent.mem_supp_iff, hC₀]
    have hstep := ih C₀ (isoComp ψ C) ⟨x, hx_mem⟩
    have hval : (isoComp ψ C) ⟨x, hx_mem⟩ = (⟨φ x, rfl⟩ : C) := rfl
    rw [hval] at hstep
    have hrec : ∀ {C₁ C₂ : (G.deleteEdges {e}).ConnectedComponent} (h : C₁ = C₂)
        (hx₁ : x ∈ C₁.supp) (hx₂ : x ∈ C₂.supp),
        (children C₁).edgeDepth ⟨x, hx₁⟩ = (children C₂).edgeDepth ⟨x, hx₂⟩ := by
      intro C₁ C₂ h _ _
      subst h
      rfl
    have hrec' := hrec hC₀ hx_mem rfl
    change 1 + (mapIso (isoComp ψ C) (children C₀)).edgeDepth ⟨φ x, rfl⟩ =
      1 + (children ((G.deleteEdges {e}).connectedComponentMk x)).edgeDepth ⟨x, rfl⟩
    omega

/-- Transporting an edge-partition tree along an isomorphism preserves edge height. -/
theorem edgeHeight_mapIso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (T : EdgePartitionTree G) :
    (T.mapIso φ).edgeHeight = T.edgeHeight := by
  unfold edgeHeight
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    have h := edgeDepth_mapIso φ T (φ.symm w)
    rw [φ.apply_symm_apply] at h
    rw [h]
    exact Finset.le_sup (f := T.edgeDepth) (Finset.mem_univ (φ.symm w))
  · refine Finset.sup_le fun x _ => ?_
    rw [← edgeDepth_mapIso φ T x]
    exact Finset.le_sup (f := (T.mapIso φ).edgeDepth) (Finset.mem_univ (φ x))

/-- Transporting an edge-partition tree along an isomorphism preserves total leaf edge depth. -/
theorem eptSum_mapIso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (T : EdgePartitionTree G) :
    (T.mapIso φ).eptSum = T.eptSum := by
  unfold eptSum
  exact Fintype.sum_equiv φ.symm _ _ fun w => by
    have h := edgeDepth_mapIso φ T (φ.symm w)
    simpa using h

/-- Every finite connected simple graph admits an edge-partition tree. -/
theorem nonempty_of_connected {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    Nonempty (EdgePartitionTree G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ (m : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
      H.Connected → H.edgeFinset.card ≤ m → Nonempty (EdgePartitionTree H) from
    this G.edgeFinset.card G hG le_rfl
  intro m
  induction m with
  | zero =>
    intro W _ H hH hm
    have hempty : H.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    obtain ⟨v⟩ := hH.nonempty
    refine ⟨.leaf v ⟨fun w₁ w₂ => ?_⟩⟩
    by_contra hne
    obtain ⟨p⟩ := hH.preconnected w₁ w₂
    cases p with
    | nil => exact hne rfl
    | @cons _ u _ hadj _ =>
      have hmem : s(w₁, u) ∈ H.edgeFinset := H.mem_edgeFinset.mpr hadj
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
  | succ m ih =>
    intro W _ H hH hm
    by_cases hempty : H.edgeFinset = ∅
    · exact ih H hH (by rw [hempty]; simp)
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have he' : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
      have hchild : ∀ C : (H.deleteEdges {e}).ConnectedComponent,
          Nonempty (EdgePartitionTree C.toSimpleGraph) := by
        intro C
        have hlt : C.toSimpleGraph.edgeFinset.card < H.edgeFinset.card := by
          let f : Sym2 C → Sym2 W := Sym2.map Subtype.val
          have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
          have hsub : C.toSimpleGraph.edgeFinset.image f ⊆ H.edgeFinset.erase e := by
            intro e' he'
            rcases Finset.mem_image.mp he' with ⟨e₀, he₀, rfl⟩
            rcases e₀ with ⟨a, b⟩
            have hadj : (H.deleteEdges {e}).Adj a.1 b.1 :=
              (C.toSimpleGraph.mem_edgeFinset).mp he₀
            rw [deleteEdges_adj] at hadj
            exact Finset.mem_erase.mpr ⟨hadj.2, H.mem_edgeFinset.mpr hadj.1⟩
          calc C.toSimpleGraph.edgeFinset.card
              = (C.toSimpleGraph.edgeFinset.image f).card :=
                  (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ (H.edgeFinset.erase e).card := Finset.card_le_card hsub
            _ < H.edgeFinset.card := Finset.card_erase_lt_of_mem he
        exact ih C.toSimpleGraph C.connected_toSimpleGraph (by omega)
      exact ⟨.node e he' hH (fun C => (hchild C).some)⟩

end EdgePartitionTree

/-- `EPT-max(G)`: the minimum edge height over all edge-partition trees `T ∈ EPT(G)` (Section 3). -/
noncomputable def eptMax {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ T : EdgePartitionTree G, T.edgeHeight = k }

/-- `EPT-sum(G)`: the minimum total leaf edge depth over all `T ∈ EPT(G)`
(Definition `def:EPTsum`). -/
noncomputable def eptSum {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ T : EdgePartitionTree G, T.eptSum = k }

/-- An edge-partition tree attains `eptMax G` for any finite connected graph `G`. -/
theorem exists_eptMax_eq {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : EdgePartitionTree G, T.edgeHeight = eptMax G := by
  obtain ⟨T₀⟩ := EdgePartitionTree.nonempty_of_connected hG
  exact Nat.sInf_mem (s := { k : ℕ | ∃ T : EdgePartitionTree G, T.edgeHeight = k })
    ⟨T₀.edgeHeight, T₀, rfl⟩

/-- `eptMax G` is a lower bound on the edge height of every EPT of `G`. -/
theorem eptMax_le {V : Type u} [Fintype V] {G : SimpleGraph V} (T : EdgePartitionTree G) :
    eptMax G ≤ T.edgeHeight :=
  Nat.sInf_le ⟨T, rfl⟩

/-- An edge-partition tree attains `eptSum G` for any finite connected graph `G`. -/
theorem exists_eptSum_eq {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : EdgePartitionTree G, T.eptSum = eptSum G := by
  obtain ⟨T₀⟩ := EdgePartitionTree.nonempty_of_connected hG
  exact Nat.sInf_mem (s := { k : ℕ | ∃ T : EdgePartitionTree G, T.eptSum = k })
    ⟨T₀.eptSum, T₀, rfl⟩

/-- `eptSum G` is a lower bound on the total leaf edge depth of every EPT of `G`. -/
theorem eptSum_le {V : Type u} [Fintype V] {G : SimpleGraph V} (T : EdgePartitionTree G) :
    eptSum G ≤ T.eptSum :=
  Nat.sInf_le ⟨T, rfl⟩

/-- `eptMax` is invariant under graph isomorphism. -/
theorem eptMax_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : eptMax G = eptMax H := by
  unfold eptMax
  congr 1
  ext k
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.mapIso φ, T.edgeHeight_mapIso φ⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T.mapIso φ.symm, T.edgeHeight_mapIso φ.symm⟩

/-- `eptSum` is invariant under graph isomorphism. -/
theorem eptSum_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : eptSum G = eptSum H := by
  unfold eptSum
  congr 1
  ext k
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.mapIso φ, T.eptSum_mapIso φ⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T.mapIso φ.symm, T.eptSum_mapIso φ.symm⟩

/-! ### Vertex-Partition Trees (`VPT(G)`) and Trivially Perfect Graphs -/

/-- A *vertex-partition tree* `T ∈ VPT(G)` of a connected simple graph `G` (Section 2):
its root is a vertex `r ∈ V(G)` whose children are vertex-partition trees of the connected
components of `G - r`. -/
inductive VertexPartitionTree : ∀ {V : Type u}, SimpleGraph V → Type (u + 1)
  | node {V : Type u} {G : SimpleGraph V} (r : V) (hconn : G.Connected)
      (children : ∀ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
        VertexPartitionTree C.toSimpleGraph) : VertexPartitionTree G

namespace VertexPartitionTree

/-- Any graph admitting a vertex-partition tree is connected. -/
theorem connected {V : Type u} {G : SimpleGraph V} : VertexPartitionTree G → G.Connected
  | .node _ hconn _ => hconn

/-- The root vertex of a vertex-partition tree. -/
@[expose] def root {V : Type u} {G : SimpleGraph V} : VertexPartitionTree G → V
  | .node r _ _ => r

/-- The *vertex depth* `vd_T(x)` of a node `x ∈ V(G)` in a vertex-partition tree `T`: the number
of nodes on the path from the root of `T` to `x` (so the root has vertex depth `1`). -/
@[expose] noncomputable def vertexDepth {V : Type u} {G : SimpleGraph V} :
    VertexPartitionTree G → V → ℕ
  | .node r _ children, x => by
    classical
    exact if hx : x = r then 1
      else 1 + (children ((G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩)).vertexDepth
        ⟨⟨x, hx⟩, rfl⟩

/-- Every node in a vertex-partition tree has vertex depth at least `1`. -/
theorem one_le_vertexDepth {V : Type u} {G : SimpleGraph V} (T : VertexPartitionTree G) (x : V) :
    1 ≤ T.vertexDepth x := by
  cases T with
  | node r _ children =>
    simp only [vertexDepth]
    split_ifs <;> omega

/-- The *vertex height* of a vertex-partition tree `T`: maximum vertex depth. -/
noncomputable def vertexHeight {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : VertexPartitionTree G) : ℕ :=
  Finset.univ.sup T.vertexDepth

/-- The total vertex depth `VPT-sum(G, T) = ∑_{v ∈ V(G)} vd_T(v)` of a VPT `T`. -/
noncomputable def vptSum {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : VertexPartitionTree G) : ℕ :=
  ∑ v : V, T.vertexDepth v

/-- Equation lemma for `VertexPartitionTree.vertexDepth` on an internal node. -/
theorem vertexDepth_node {V : Type u} {G : SimpleGraph V} (r : V) (hconn : G.Connected)
    (children : ∀ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
      VertexPartitionTree C.toSimpleGraph) (x : V) :
    (VertexPartitionTree.node r hconn children).vertexDepth x =
      by
        classical
        exact if hx : x = r then 1
          else 1 + (children ((G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩)).vertexDepth
            ⟨⟨x, hx⟩, rfl⟩ := rfl

/-- Ancestor relation in a vertex-partition tree: `u` lies on the path from the root to `v`. -/
@[expose] def IsAncestor {V : Type u} {G : SimpleGraph V} :
    VertexPartitionTree G → V → V → Prop
  | .node r _ children, u, v =>
      u = r ∨ ∃ (C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent)
        (hu : u ≠ r) (hv : v ≠ r)
        (huC : (⟨u, hu⟩ : {w : V // w ∈ ({r}ᶜ : Set V)}) ∈ C.supp)
        (hvC : (⟨v, hv⟩ : {w : V // w ∈ ({r}ᶜ : Set V)}) ∈ C.supp),
        (children C).IsAncestor ⟨⟨u, hu⟩, huC⟩ ⟨⟨v, hv⟩, hvC⟩

/-- Equation lemma for `VertexPartitionTree.IsAncestor` on a node. -/
theorem isAncestor_node {V : Type u} {G : SimpleGraph V} (r : V) (hconn : G.Connected)
    (children : ∀ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
      VertexPartitionTree C.toSimpleGraph) (u v : V) :
    (VertexPartitionTree.node r hconn children).IsAncestor u v ↔
      u = r ∨ ∃ (C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent)
        (hu : u ≠ r) (hv : v ≠ r)
        (huC : (⟨u, hu⟩ : {w : V // w ∈ ({r}ᶜ : Set V)}) ∈ C.supp)
        (hvC : (⟨v, hv⟩ : {w : V // w ∈ ({r}ᶜ : Set V)}) ∈ C.supp),
        (children C).IsAncestor ⟨⟨u, hu⟩, huC⟩ ⟨⟨v, hv⟩, hvC⟩ := Iff.rfl

/-- Every vertex is an ancestor of itself. -/
theorem isAncestor_refl {V : Type u} {G : SimpleGraph V} (T : VertexPartitionTree G) (v : V) :
    T.IsAncestor v v := by
  induction T with
  | @node V G r _ children ih =>
    by_cases hv : v = r
    · exact Or.inl hv
    · exact Or.inr ⟨(G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩, hv, hv, rfl, rfl,
        ih _ ⟨⟨v, hv⟩, rfl⟩⟩

/-- Ancestor relation is transitive. -/
theorem IsAncestor.trans {V : Type u} {G : SimpleGraph V} {T : VertexPartitionTree G}
    {u v w : V} (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) : T.IsAncestor u w := by
  induction T with
  | @node V G r _ children ih =>
    rcases huv with rfl | ⟨C₁, hu, hv, huC, hvC₁, huv'⟩
    · exact Or.inl rfl
    · rcases hvw with rfl | ⟨C₂, _, hw, hvC₂, hwC, hvw'⟩
      · exact absurd rfl hv
      · have hC : C₁ = C₂ := hvC₁.symm.trans hvC₂
        subst hC
        exact Or.inr ⟨C₁, hu, hw, huC, hwC, ih C₁ huv' hvw'⟩

/-- Ancestor relation is antisymmetric. -/
theorem IsAncestor.antisymm {V : Type u} {G : SimpleGraph V} {T : VertexPartitionTree G}
    {u v : V} (huv : T.IsAncestor u v) (hvu : T.IsAncestor v u) : u = v := by
  induction T with
  | @node V G r _ children ih =>
    rcases huv with rfl | ⟨C₁, hu, hv, huC₁, hvC₁, huv'⟩
    · rcases hvu with rfl | ⟨_, _, hne, _, _, _⟩
      · rfl
      · exact absurd rfl hne
    · rcases hvu with rfl | ⟨C₂, _, _, hvC₂, huC₂, hvu'⟩
      · exact absurd rfl hv
      · have hC : C₁ = C₂ := hvC₁.symm.trans hvC₂
        subst hC
        exact congrArg (fun x => x.1.1) (ih C₁ huv' hvu')

/-- The ancestors of any fixed vertex `v` are linearly ordered. -/
theorem IsAncestor.total {V : Type u} {G : SimpleGraph V} {T : VertexPartitionTree G}
    {u₁ u₂ v : V} (h₁ : T.IsAncestor u₁ v) (h₂ : T.IsAncestor u₂ v) :
    T.IsAncestor u₁ u₂ ∨ T.IsAncestor u₂ u₁ := by
  induction T with
  | @node V G r _ children ih =>
    rcases h₁ with rfl | ⟨C₁, hu₁, hv, hu₁C, hvC₁, h₁'⟩
    · exact Or.inl (Or.inl rfl)
    · rcases h₂ with rfl | ⟨C₂, hu₂, _, hu₂C, hvC₂, h₂'⟩
      · exact Or.inr (Or.inl rfl)
      · have hC : C₁ = C₂ := hvC₁.symm.trans hvC₂
        subst hC
        rcases ih C₁ h₁' h₂' with h | h
        · exact Or.inl (Or.inr ⟨C₁, hu₁, hu₂, hu₁C, hu₂C, h⟩)
        · exact Or.inr (Or.inr ⟨C₁, hu₂, hu₁, hu₂C, hu₁C, h⟩)

/-- Every edge of `G` connects an ancestor-descendant pair in any VPT of `G`. -/
theorem adj_imp_comparable {V : Type u} {G : SimpleGraph V} (T : VertexPartitionTree G)
    {u v : V} (hadj : G.Adj u v) : T.IsAncestor u v ∨ T.IsAncestor v u := by
  induction T with
  | @node V G r _ children ih =>
    by_cases hu : u = r
    · exact Or.inl (Or.inl hu)
    · by_cases hv : v = r
      · exact Or.inr (Or.inl hv)
      · have hadj' : (G.induce ({r}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
        set C := (G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨u, hu⟩
        have hvC : (⟨v, hv⟩ : {w : V // w ∈ ({r}ᶜ : Set V)}) ∈ C.supp :=
          ConnectedComponent.sound hadj'.symm.reachable
        rcases ih C (u := ⟨⟨u, hu⟩, rfl⟩) (v := ⟨⟨v, hv⟩, hvC⟩) hadj' with h | h
        · exact Or.inl (Or.inr ⟨C, hu, hv, rfl, hvC, h⟩)
        · exact Or.inr (Or.inr ⟨C, hv, hu, hvC, rfl, h⟩)

/-- The comparability (ancestor-closure) graph generated by a vertex-partition tree `T`: two
distinct vertices are adjacent iff one is an ancestor of the other in `T`. -/
def closureGraph {V : Type u} {G : SimpleGraph V} (T : VertexPartitionTree G) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (T.IsAncestor u v ∨ T.IsAncestor v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every graph is a subgraph of the ancestor-closure of any of its vertex-partition trees. -/
theorem le_closureGraph {V : Type u} {G : SimpleGraph V} (T : VertexPartitionTree G) :
    G ≤ T.closureGraph :=
  fun _ _ hadj => ⟨hadj.ne, T.adj_imp_comparable hadj⟩

/-- The number of ancestors of `v` in `T` equals `T.vertexDepth v`. -/
theorem card_ancestors_eq_vertexDepth {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : VertexPartitionTree G) (v : V) :
    (by classical exact (Finset.univ.filter (fun u => T.IsAncestor u v)).card) =
      T.vertexDepth v := by
  classical
  revert v
  suffices ∀ {W : Type u} {H : SimpleGraph W} (T : VertexPartitionTree H) [Fintype W] (v : W),
      (Finset.univ.filter (fun u => T.IsAncestor u v)).card = T.vertexDepth v from
    fun v => this T v
  intro W H T
  induction T with
  | @node V G r hconn children ih =>
    intro _ v
    simp only [vertexDepth]
    split_ifs with hv
    · subst v
      have hfilt : (Finset.univ : Finset V).filter
          (fun u => (node r hconn children).IsAncestor u r) = {r} := by
        ext u
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, IsAncestor]
        constructor
        · rintro (rfl | ⟨_, _, hne, _, _, _⟩)
          · rfl
          · exact absurd rfl hne
        · rintro rfl
          exact Or.inl rfl
      rw [hfilt, Finset.card_singleton]
    · let C := (G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩
      let S := Finset.univ.filter (fun u : V => (node r hconn children).IsAncestor u v)
      let S' := Finset.univ.filter (fun u : C => (children C).IsAncestor u ⟨⟨v, hv⟩, rfl⟩)
      have hcard : S.card = 1 + S'.card := by
        have hr_mem : r ∈ S := by
          simp [S, IsAncestor]
        have herase : (S.erase r).card = S'.card := by
          refine Finset.card_bij (fun (u : V) (hu : u ∈ S.erase r) =>
              have huS := (Finset.mem_erase.mp hu).2
              have hne := (Finset.mem_erase.mp hu).1
              have hanc := (Finset.mem_filter.mp huS).2
              (⟨⟨u, hne⟩, by
                rcases hanc with rfl | ⟨C₁, _, _, huC₁, hvC₁, _⟩
                · exact absurd rfl hne
                · have hC : C₁ = C := hvC₁.symm
                  subst hC
                  exact huC₁⟩ : C)) ?_ ?_ ?_
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S']
            have hne := (Finset.mem_erase.mp hu).1
            have hanc := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
            rcases hanc with rfl | ⟨C₁, _, _, huC₁, hvC₁, h'⟩
            · exact absurd rfl hne
            · have hC : C₁ = C := hvC₁.symm
              subst hC
              exact h'
          · intro u₁ _ u₂ _ heq
            exact congrArg (fun x => x.1.1) heq
          · intro u hu
            have hanc := (Finset.mem_filter.mp hu).2
            refine ⟨u.1.1, Finset.mem_erase.mpr ⟨u.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr ⟨C, u.1.2, hv, u.2, rfl, hanc⟩⟩⟩, Subtype.ext (Subtype.ext rfl)⟩
        have := Finset.card_erase_add_one hr_mem
        omega
      change S.card = 1 + (children C).vertexDepth ⟨⟨v, hv⟩, rfl⟩
      rw [hcard, ih C ⟨⟨v, hv⟩, rfl⟩]

private def isoDeleteVertex {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (r : V) : G.induce ({r}ᶜ : Set V) ≃g H.induce ({φ r}ᶜ : Set W) where
  toFun x := ⟨φ x.1, fun h => x.2 (φ.injective h)⟩
  invFun y := ⟨φ.symm y.1, fun h => y.2 (by
    change y.1 = φ r
    rw [← φ.apply_symm_apply y.1]
    exact congrArg φ h)⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' := fun {a b} => φ.map_rel_iff

/-- Transport a vertex-partition tree along a graph isomorphism `φ : G ≃g H`. -/
noncomputable def mapIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : VertexPartitionTree G → VertexPartitionTree H
  | .node r hconn children =>
      .node (φ r) (connected_of_iso φ hconn) (fun C =>
        let ψ := isoDeleteVertex φ r
        (children ((G.induce ({r}ᶜ : Set V)).connectedComponentMk (ψ.symm C.out))).mapIso
          (EdgePartitionTree.isoComp ψ C))

/-- Transporting a VPT along an isomorphism preserves vertex depths. -/
theorem vertexDepth_mapIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (T : VertexPartitionTree G) (x : V) :
    (T.mapIso φ).vertexDepth (φ x) = T.vertexDepth x := by
  classical
  induction T generalizing W with
  | @node V G r hconn children ih =>
    simp only [mapIso, vertexDepth]
    by_cases hx : x = r
    · subst hx
      simp
    · have hφx : φ x ≠ φ r := fun h => hx (φ.injective h)
      simp only [hφx, ↓reduceDIte, hx]
      set ψ := isoDeleteVertex φ r
      set C := (H.induce ({φ r}ᶜ : Set W)).connectedComponentMk ⟨φ x, hφx⟩
      set C₀ := (G.induce ({r}ᶜ : Set V)).connectedComponentMk (ψ.symm C.out)
      have hC₀ : C₀ = (G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩ := by
        obtain ⟨p⟩ := ConnectedComponent.exact C.out_eq
        have hr' : (G.induce ({r}ᶜ : Set V)).Reachable (ψ.symm C.out) ⟨x, hx⟩ :=
          ⟨(p.map ψ.symm.toHom).copy rfl (Subtype.ext (φ.symm_apply_apply x))⟩
        exact ConnectedComponent.sound hr'
      have hx_mem : (⟨x, hx⟩ : {v : V // v ∈ ({r}ᶜ : Set V)}) ∈ C₀.supp := by
        rw [ConnectedComponent.mem_supp_iff, hC₀]
      have hstep := ih C₀ (EdgePartitionTree.isoComp ψ C) ⟨⟨x, hx⟩, hx_mem⟩
      have hval : (EdgePartitionTree.isoComp ψ C) ⟨⟨x, hx⟩, hx_mem⟩ = (⟨⟨φ x, hφx⟩, rfl⟩ : C) := rfl
      rw [hval] at hstep
      have hrec : ∀ {C₁ C₂ : (G.induce ({r}ᶜ : Set V)).ConnectedComponent} (h : C₁ = C₂)
          (hx₁ : (⟨x, hx⟩ : {v : V // v ∈ ({r}ᶜ : Set V)}) ∈ C₁.supp)
          (hx₂ : (⟨x, hx⟩ : {v : V // v ∈ ({r}ᶜ : Set V)}) ∈ C₂.supp),
          (children C₁).vertexDepth ⟨⟨x, hx⟩, hx₁⟩ = (children C₂).vertexDepth ⟨⟨x, hx⟩, hx₂⟩ := by
        intro C₁ C₂ h _ _
        subst h
        rfl
      have hrec' := hrec hC₀ hx_mem rfl
      change 1 + (mapIso (EdgePartitionTree.isoComp ψ C) (children C₀)).vertexDepth
          ⟨⟨φ x, hφx⟩, rfl⟩ =
        1 + (children ((G.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩)).vertexDepth
          ⟨⟨x, hx⟩, rfl⟩
      omega

/-- Transporting a VPT along an isomorphism preserves vertex height. -/
theorem vertexHeight_mapIso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (T : VertexPartitionTree G) :
    (T.mapIso φ).vertexHeight = T.vertexHeight := by
  unfold vertexHeight
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    have h := vertexDepth_mapIso φ T (φ.symm w)
    rw [φ.apply_symm_apply] at h
    rw [h]
    exact Finset.le_sup (f := T.vertexDepth) (Finset.mem_univ (φ.symm w))
  · refine Finset.sup_le fun x _ => ?_
    rw [← vertexDepth_mapIso φ T x]
    exact Finset.le_sup (f := (T.mapIso φ).vertexDepth) (Finset.mem_univ (φ x))

/-- Transporting a VPT along an isomorphism preserves total vertex depth. -/
theorem vptSum_mapIso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (T : VertexPartitionTree G) :
    (T.mapIso φ).vptSum = T.vptSum := by
  unfold vptSum
  exact Fintype.sum_equiv φ.symm _ _ fun w => by
    have h := vertexDepth_mapIso φ T (φ.symm w)
    simpa using h

/-- Transporting a VPT along an isomorphism preserves the ancestor relation. -/
theorem isAncestor_mapIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (T : VertexPartitionTree G) (x y : V) :
    (T.mapIso φ).IsAncestor (φ x) (φ y) ↔ T.IsAncestor x y := by
  induction T generalizing W with
  | @node V G r hconn children ih =>
    simp only [mapIso, IsAncestor]
    set ψ := isoDeleteVertex φ r
    constructor
    · rintro (h | ⟨C, hx', hy', hxC, hyC, hanc⟩)
      · exact Or.inl (φ.injective h)
      · have hx : x ≠ r := fun h => hx' (congrArg φ h)
        have hy : y ≠ r := fun h => hy' (congrArg φ h)
        set C₀ := (G.induce ({r}ᶜ : Set V)).connectedComponentMk (ψ.symm C.out)
        have hx₀ : (⟨x, hx⟩ : {v : V // v ∈ ({r}ᶜ : Set V)}) ∈ C₀.supp := by
          obtain ⟨p⟩ := ConnectedComponent.exact (hxC.trans C.out_eq.symm)
          exact ConnectedComponent.sound
            ⟨(p.map ψ.symm.toHom).copy (Subtype.ext (φ.symm_apply_apply x)) rfl⟩
        have hy₀ : (⟨y, hy⟩ : {v : V // v ∈ ({r}ᶜ : Set V)}) ∈ C₀.supp := by
          obtain ⟨p⟩ := ConnectedComponent.exact (hyC.trans C.out_eq.symm)
          exact ConnectedComponent.sound
            ⟨(p.map ψ.symm.toHom).copy (Subtype.ext (φ.symm_apply_apply y)) rfl⟩
        refine Or.inr ⟨C₀, hx, hy, hx₀, hy₀, ?_⟩
        exact (ih C₀ (EdgePartitionTree.isoComp ψ C) ⟨⟨x, hx⟩, hx₀⟩ ⟨⟨y, hy⟩, hy₀⟩).mp hanc
    · rintro (rfl | ⟨C₀, hx, hy, hx₀, hy₀, hanc⟩)
      · exact Or.inl rfl
      · have hx' : φ x ≠ φ r := fun h => hx (φ.injective h)
        have hy' : φ y ≠ φ r := fun h => hy (φ.injective h)
        set C := (H.induce ({φ r}ᶜ : Set W)).connectedComponentMk ⟨φ x, hx'⟩
        have hyC : (⟨φ y, hy'⟩ : {w : W // w ∈ ({φ r}ᶜ : Set W)}) ∈ C.supp := by
          obtain ⟨p⟩ := ConnectedComponent.exact (hy₀.trans hx₀.symm)
          exact ConnectedComponent.sound ⟨p.map ψ.toHom⟩
        have hC₀ : (G.induce ({r}ᶜ : Set V)).connectedComponentMk (ψ.symm C.out) = C₀ := by
          obtain ⟨p⟩ := ConnectedComponent.exact C.out_eq
          have hr : (G.induce ({r}ᶜ : Set V)).Reachable (ψ.symm C.out) ⟨x, hx⟩ :=
            ⟨(p.map ψ.symm.toHom).copy rfl (Subtype.ext (φ.symm_apply_apply x))⟩
          exact (ConnectedComponent.sound hr).trans hx₀
        refine Or.inr ⟨C, hx', hy', rfl, hyC, ?_⟩
        have hstep := (ih ((G.induce ({r}ᶜ : Set V)).connectedComponentMk (ψ.symm C.out))
          (EdgePartitionTree.isoComp ψ C)
          ⟨⟨x, hx⟩, hC₀.symm ▸ hx₀⟩ ⟨⟨y, hy⟩, hC₀.symm ▸ hy₀⟩).mpr (by subst hC₀; exact hanc)
        exact hstep

/-- Every finite connected simple graph admits a vertex-partition tree. -/
theorem nonempty_of_connected {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    Nonempty (VertexPartitionTree G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
      H.Connected → Fintype.card W ≤ n → Nonempty (VertexPartitionTree H) from
    this (Fintype.card V) G hG le_rfl
  intro n
  induction n with
  | zero =>
    intro W _ H hH hn
    obtain ⟨w⟩ := hH.nonempty
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
    omega
  | succ n ih =>
    intro W _ H hH hn
    obtain ⟨r⟩ := hH.nonempty
    have hchild : ∀ C : (H.induce ({r}ᶜ : Set W)).ConnectedComponent,
        Nonempty (VertexPartitionTree C.toSimpleGraph) := by
      intro C
      have hcard : Fintype.card C < Fintype.card W := by
        let f : C → W := fun x => x.1.1
        have hf : Function.Injective f := fun a b hab => Subtype.ext (Subtype.ext hab)
        have hsub : Finset.univ.image f ⊆ Finset.univ.erase r := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
          exact Finset.mem_erase.mpr ⟨x.1.2, Finset.mem_univ _⟩
        calc Fintype.card C
            = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf).symm
          _ ≤ (Finset.univ.erase r).card := Finset.card_le_card hsub
          _ < Fintype.card W := Finset.card_erase_lt_of_mem (Finset.mem_univ r)
      exact ih C.toSimpleGraph C.connected_toSimpleGraph (by omega)
    exact ⟨.node r hH (fun C => (hchild C).some)⟩

end VertexPartitionTree

/-- `VPT-max(G)`: minimum vertex height over all vertex-partition trees `T ∈ VPT(G)` (Section 3,
equivalent to tree-depth / vertex ranking number). -/
noncomputable def vptMax {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ T : VertexPartitionTree G, T.vertexHeight = k }

/-- `VPT-sum(G)`: minimum total vertex depth over all `T ∈ VPT(G)` (Definition `def:vptsum`). -/
noncomputable def vptSum {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ T : VertexPartitionTree G, T.vptSum = k }

/-- Forest extension of `VPT-max(G)` to possibly disconnected graphs: maximum over components. -/
noncomputable def vptMaxForest {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  let _ := fintypeConnectedComponent G
  exact Finset.univ.sup (fun C : G.ConnectedComponent => vptMax C.toSimpleGraph)

/-- Forest extension of `VPT-sum(G)` to possibly disconnected graphs: sum over components. -/
noncomputable def vptSumForest {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  let _ := fintypeConnectedComponent G
  exact ∑ C : G.ConnectedComponent, vptSum C.toSimpleGraph

/-- A vertex-partition tree attains `vptMax G` for any finite connected graph `G`. -/
theorem exists_vptMax_eq {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : VertexPartitionTree G, T.vertexHeight = vptMax G := by
  obtain ⟨T₀⟩ := VertexPartitionTree.nonempty_of_connected hG
  exact Nat.sInf_mem (s := { k : ℕ | ∃ T : VertexPartitionTree G, T.vertexHeight = k })
    ⟨T₀.vertexHeight, T₀, rfl⟩

/-- `vptMax G` is a lower bound on the vertex height of every VPT of `G`. -/
theorem vptMax_le {V : Type u} [Fintype V] {G : SimpleGraph V} (T : VertexPartitionTree G) :
    vptMax G ≤ T.vertexHeight :=
  Nat.sInf_le ⟨T, rfl⟩

/-- A vertex-partition tree attains `vptSum G` for any finite connected graph `G`. -/
theorem exists_vptSum_eq {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : VertexPartitionTree G, T.vptSum = vptSum G := by
  obtain ⟨T₀⟩ := VertexPartitionTree.nonempty_of_connected hG
  exact Nat.sInf_mem (s := { k : ℕ | ∃ T : VertexPartitionTree G, T.vptSum = k })
    ⟨T₀.vptSum, T₀, rfl⟩

/-- `vptSum G` is a lower bound on the total vertex depth of every VPT of `G`. -/
theorem vptSum_le {V : Type u} [Fintype V] {G : SimpleGraph V} (T : VertexPartitionTree G) :
    vptSum G ≤ T.vptSum :=
  Nat.sInf_le ⟨T, rfl⟩

/-- `vptMax` is invariant under graph isomorphism. -/
theorem vptMax_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : vptMax G = vptMax H := by
  unfold vptMax
  congr 1
  ext k
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.mapIso φ, T.vertexHeight_mapIso φ⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T.mapIso φ.symm, T.vertexHeight_mapIso φ.symm⟩

/-- `vptSum` is invariant under graph isomorphism. -/
theorem vptSum_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : vptSum G = vptSum H := by
  unfold vptSum
  congr 1
  ext k
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.mapIso φ, T.vptSum_mapIso φ⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T.mapIso φ.symm, T.vptSum_mapIso φ.symm⟩

/-- On a connected graph, the unique connected component of `v₀` is isomorphic to `G`. -/
private def connectedComponentIsoOfConnected {V : Type u} {G : SimpleGraph V} (hG : G.Connected)
    (v₀ : V) : (G.connectedComponentMk v₀).toSimpleGraph ≃g G :=
  { toFun := Subtype.val
    invFun := fun v => ⟨v, ConnectedComponent.sound (hG.preconnected v v₀)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }

/-- On a connected graph, the forest extension `vptSumForest G` agrees with `vptSum G`. -/
theorem vptSumForest_eq_vptSum {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    vptSumForest G = vptSum G := by
  classical
  let _ := fintypeConnectedComponent G
  obtain ⟨v₀⟩ := hG.nonempty
  set C₀ := G.connectedComponentMk v₀
  have huniq : ∀ C : G.ConnectedComponent, C = C₀ := fun C =>
    C.ind (fun v => ConnectedComponent.sound (hG.preconnected v v₀))
  unfold vptSumForest
  have hsum : (∑ C : G.ConnectedComponent, vptSum C.toSimpleGraph) = vptSum C₀.toSimpleGraph := by
    rw [Finset.sum_eq_single C₀]
    · intro C _ hne
      exact absurd (huniq C) hne
    · intro h
      exact absurd (Finset.mem_univ C₀) h
  convert hsum.trans ?_ using 1
  exact vptSum_iso (connectedComponentIsoOfConnected hG v₀)

/-- On a connected graph, the forest extension `vptMaxForest G` agrees with `vptMax G`. -/
theorem vptMaxForest_eq_vptMax {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    vptMaxForest G = vptMax G := by
  classical
  let _ := fintypeConnectedComponent G
  obtain ⟨v₀⟩ := hG.nonempty
  set C₀ := G.connectedComponentMk v₀
  have huniq : ∀ C : G.ConnectedComponent, C = C₀ := fun C =>
    C.ind (fun v => ConnectedComponent.sound (hG.preconnected v v₀))
  unfold vptMaxForest
  have hsup : Finset.univ.sup (fun C : G.ConnectedComponent => vptMax C.toSimpleGraph) =
      vptMax C₀.toSimpleGraph := by
    apply le_antisymm
    · refine Finset.sup_le fun C _ => ?_
      rw [huniq C]
    · exact Finset.le_sup (f := fun C : G.ConnectedComponent => vptMax C.toSimpleGraph)
        (Finset.mem_univ C₀)
  convert hsup.trans ?_ using 1
  exact vptMax_iso (connectedComponentIsoOfConnected hG v₀)

/-- A graph `G` is *trivially perfect* (Section 2) if every connected component admits a
generating vertex-partition tree whose ancestor-closure equals that component. -/
def IsTriviallyPerfect {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, ∃ T : VertexPartitionTree C.toSimpleGraph,
    C.toSimpleGraph = T.closureGraph

/-- On a connected graph, `IsTriviallyPerfect G` holds iff `G` has a generating VPT. -/
theorem isTriviallyPerfect_iff_of_connected {V : Type u} {G : SimpleGraph V} (hG : G.Connected) :
    IsTriviallyPerfect G ↔ ∃ T : VertexPartitionTree G, G = T.closureGraph := by
  obtain ⟨v₀⟩ := hG.nonempty
  set C₀ := G.connectedComponentMk v₀
  let φ : C₀.toSimpleGraph ≃g G := connectedComponentIsoOfConnected hG v₀
  constructor
  · intro h
    obtain ⟨T, hT⟩ := h C₀
    refine ⟨T.mapIso φ, ?_⟩
    ext u v
    have h1 : G.Adj u v ↔ C₀.toSimpleGraph.Adj (φ.symm u) (φ.symm v) := φ.symm.map_rel_iff.symm
    have h2 : C₀.toSimpleGraph.Adj (φ.symm u) (φ.symm v) ↔
        T.closureGraph.Adj (φ.symm u) (φ.symm v) :=
      iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hT) (φ.symm u)) (φ.symm v))
    change G.Adj u v ↔ u ≠ v ∧ ((T.mapIso φ).IsAncestor u v ∨ (T.mapIso φ).IsAncestor v u)
    rw [h1, h2]
    change (φ.symm u ≠ φ.symm v ∧
      (T.IsAncestor (φ.symm u) (φ.symm v) ∨ T.IsAncestor (φ.symm v) (φ.symm u))) ↔ _
    have hne : φ.symm u ≠ φ.symm v ↔ u ≠ v := not_congr φ.symm.injective.eq_iff
    have ha1 := VertexPartitionTree.isAncestor_mapIso φ T (φ.symm u) (φ.symm v)
    have ha2 := VertexPartitionTree.isAncestor_mapIso φ T (φ.symm v) (φ.symm u)
    simp only [RelIso.apply_symm_apply] at ha1 ha2
    rw [hne, ha1, ha2]
  · rintro ⟨T, hT⟩ C
    have hC : C = C₀ := C.ind (fun v => ConnectedComponent.sound (hG.preconnected v v₀))
    subst hC
    refine ⟨T.mapIso φ.symm, ?_⟩
    ext u v
    change C₀.toSimpleGraph.Adj u v ↔
      u ≠ v ∧ ((T.mapIso φ.symm).IsAncestor u v ∨ (T.mapIso φ.symm).IsAncestor v u)
    have h1 : C₀.toSimpleGraph.Adj u v ↔ G.Adj (φ u) (φ v) := φ.map_rel_iff.symm
    have h2 : G.Adj (φ u) (φ v) ↔ T.closureGraph.Adj (φ u) (φ v) :=
      iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hT) (φ u)) (φ v))
    rw [h1, h2]
    change (φ u ≠ φ v ∧ (T.IsAncestor (φ u) (φ v) ∨ T.IsAncestor (φ v) (φ u))) ↔ _
    have hne : φ u ≠ φ v ↔ u ≠ v := not_congr φ.injective.eq_iff
    have ha1 := VertexPartitionTree.isAncestor_mapIso φ.symm T (φ u) (φ v)
    have ha2 := VertexPartitionTree.isAncestor_mapIso φ.symm T (φ v) (φ u)
    simp only [RelIso.symm_apply_apply] at ha1 ha2
    rw [hne, ha1, ha2]

/-- A supergraph `G'` of `G` is a *trivially perfect completion of `G` with at most `k` edges*
(Theorem `thm:VPTeqTPC`) if `G ≤ G'`, `G'` is trivially perfect, and `G'` adds at most `k` edges. -/
def IsTriviallyPerfectCompletion {V : Type u} [Fintype V] (G G' : SimpleGraph V) (k : ℕ) : Prop :=
  by
    classical
    exact G ≤ G' ∧ IsTriviallyPerfect G' ∧ G'.edgeFinset.card ≤ G.edgeFinset.card + k

/-! ### Semantic API Lemmas -/

/-- Equation lemma for `EdgePartitionTree.edgeHeight`. -/
theorem EdgePartitionTree.edgeHeight_eq_sup {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : EdgePartitionTree G) : T.edgeHeight = Finset.univ.sup T.edgeDepth := by rfl

/-- Equation lemma for `EdgePartitionTree.eptSum`. -/
theorem EdgePartitionTree.eptSum_eq_sum {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : EdgePartitionTree G) : T.eptSum = ∑ v : V, T.edgeDepth v := by rfl

/-- Equation lemma for `VertexPartitionTree.vertexHeight`. -/
theorem VertexPartitionTree.vertexHeight_eq_sup {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : VertexPartitionTree G) : T.vertexHeight = Finset.univ.sup T.vertexDepth := by rfl

/-- Equation lemma for `VertexPartitionTree.vptSum`. -/
theorem VertexPartitionTree.vptSum_eq_sum {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : VertexPartitionTree G) : T.vptSum = ∑ v : V, T.vertexDepth v := by rfl

/-- Adjacency characterization for `VertexPartitionTree.closureGraph`. -/
theorem VertexPartitionTree.closureGraph_adj {V : Type u} {G : SimpleGraph V}
    (T : VertexPartitionTree G) {u v : V} :
    T.closureGraph.Adj u v ↔ u ≠ v ∧ (T.IsAncestor u v ∨ T.IsAncestor v u) := by exact Iff.rfl

/-- Characterization of `IsTriviallyPerfect`. -/
theorem isTriviallyPerfect_iff {V : Type u} {G : SimpleGraph V} :
    IsTriviallyPerfect G ↔
      ∀ C : G.ConnectedComponent, ∃ T : VertexPartitionTree C.toSimpleGraph,
        C.toSimpleGraph = T.closureGraph := by exact Iff.rfl

/-- Characterization of `IsTriviallyPerfectCompletion`. -/
theorem isTriviallyPerfectCompletion_iff {V : Type u} [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {k : ℕ} :
    IsTriviallyPerfectCompletion G G' k ↔
      G ≤ G' ∧ IsTriviallyPerfect G' ∧ G'.edgeFinset.card ≤ G.edgeFinset.card + k := by
  classical
  simp only [IsTriviallyPerfectCompletion]
  convert Iff.rfl

/-- Equation lemma for `vptSumForest`. -/
theorem vptSumForest_eq_sum {V : Type u} [Fintype V] {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] :
    vptSumForest G =
      ∑ C : G.ConnectedComponent,
        (have : Fintype C := by classical exact Fintype.ofFinite _
         vptSum C.toSimpleGraph) := by
  classical
  unfold vptSumForest
  convert rfl

/-- Equation lemma for `vptMaxForest`. -/
theorem vptMaxForest_eq_sup {V : Type u} [Fintype V] {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] :
    vptMaxForest G =
      Finset.univ.sup (fun C : G.ConnectedComponent =>
        have : Fintype C := by classical exact Fintype.ofFinite _
        vptMax C.toSimpleGraph) := by
  classical
  unfold vptMaxForest
  convert rfl

end Papers.arxiv_2105_12093

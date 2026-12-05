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

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.PartitionTrees
public import Papers.arxiv_2105_12093.TreeStructure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# VPT-Sum Leaf-Last Lemma and Spine-Tree Structure

This module formalizes the `VPT-sum` leaf-last property (`main.tex:588-593`), the spine-vertex
recursive characterization of `VPT-sum` on trees, and the connectedness / tree property of the
spine-tree `G \ L(G)` of `arXiv:2105.12093` under standard Lean axioms.

## Main definitions

* `VertexPartitionTree.IsLeaf`: a vertex `v` is a leaf of a vertex-partition tree `T` if it has no
  strict descendants in `T`.

## Main results

* `spineVertices_nonempty_of_isTree`: every finite tree on at least `3` vertices has at least one
  spine vertex (a vertex of degree at least `2`).
* `spineTree_isTree`: for every finite tree `G` on at least `3` vertices, its spine-tree
  `G \ L(G)` is a tree.
* `exists_optimal_vpt_leaves_are_leaves`: `VPT-sum` leaf-last lemma (`main.tex:588-593`), every
  finite tree `G` on at least `3` vertices admits an optimal VPT `T*` in which every leaf of `G`
  is a leaf of `T*`.
* `vptSum_eq_inf_spine`: recursive characterization of `VPT-sum(G)` over spine vertices for any
  finite tree `G` on at least `3` vertices.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

/-! ### Spine-Tree Properties on Finite Trees -/

/-- Every vertex of a finite tree on at least `2` vertices has positive degree. -/
theorem degree_pos_of_isTree {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTree : G.IsTree) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  classical
  have hlt : 1 < Fintype.card V := by omega
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hlt
  have hex : ∃ w : V, w ≠ v := by
    by_cases hva : v = a
    · exact ⟨b, hva ▸ hab.symm⟩
    · exact ⟨a, Ne.symm hva⟩
  obtain ⟨w, hne⟩ := hex
  obtain ⟨p⟩ := hTree.connected.preconnected v w
  cases p with
  | nil => exact absurd rfl hne.symm
  | @cons _ z _ hvz _ =>
    rw [SimpleGraph.degree, Finset.card_pos]
    exact ⟨z, (G.mem_neighborFinset v z).mpr hvz⟩

/-- In a finite tree on at least `3` vertices, every leaf has a unique neighbor, and that neighbor
has degree at least `2` (hence belongs to `spineVertices G`). -/
theorem exists_unique_spine_neighbor_of_mem_treeLeaves {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    {v : V} (hv : v ∈ treeLeaves G) :
    ∃ u : V, G.Adj u v ∧ (∀ w : V, G.Adj v w → w = u) ∧ 2 ≤ G.degree u ∧
      u ∈ spineVertices G := by
  classical
  have hdegv : G.degree v = 1 := mem_treeLeaves_iff.mp hv
  rw [SimpleGraph.degree, Finset.card_eq_one] at hdegv
  rcases hdegv with ⟨u, hu⟩
  have huv : G.Adj u v :=
    ((G.mem_neighborFinset v u).mp (by rw [hu]; exact Finset.mem_singleton_self u)).symm
  have hv_only : ∀ w : V, G.Adj v w → w = u := fun w hvw =>
    Finset.mem_singleton.mp (hu ▸ (G.mem_neighborFinset v w).mpr hvw)
  have hex_other : ∃ z : V, z ≠ v ∧ z ≠ u := by
    have hcard_pair : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
    have hlt : ({v, u} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨z, hz.1, hz.2⟩
  obtain ⟨z, hzv, hzu⟩ := hex_other
  obtain ⟨p⟩ := hTree.connected.preconnected v z
  have hp := p.toPath.2
  cases hq : p.toPath.1 with
  | nil => exact absurd rfl hzv.symm
  | @cons _ w₁ _ hvw₁ q₁ =>
    have hw₁ : w₁ = u := hv_only w₁ hvw₁
    subst w₁
    cases q₁ with
    | nil => exact absurd rfl hzu.symm
    | @cons _ w₂ _ huw₂ q₂ =>
      have hvw₂ : v ≠ w₂ := by
        intro h; subst h
        rw [hq, Walk.isPath_def] at hp
        simp [Walk.support_cons] at hp
      have hdegu : 2 ≤ G.degree u := by
        have hsub : ({v, w₂} : Finset V) ⊆ G.neighborFinset u := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr huv
          · exact (G.mem_neighborFinset _ _).mpr huw₂
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hvw₂] at hle
        exact hle
      have hu_sp : u ∈ spineVertices G := by
        rw [mem_spineVertices_iff, mem_treeLeaves_iff]
        omega
      exact ⟨u, huv, hv_only, hdegu, hu_sp⟩

/-- Every finite tree on at least `3` vertices has at least one spine vertex. -/
theorem spineVertices_nonempty_of_isTree {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V) : (spineVertices G).Nonempty := by
  classical
  obtain ⟨v₀⟩ := hTree.connected.nonempty
  by_cases hv : v₀ ∈ treeLeaves G
  · obtain ⟨u, _, _, _, hu⟩ := exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hv
    exact ⟨u, hu⟩
  · exact ⟨v₀, mem_spineVertices_iff.mpr hv⟩

/-- For any finite tree `G` on at least `3` vertices, the spine-tree `G \ L(G)` is a tree. -/
theorem spineTree_isTree {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V) : (spineTree G).IsTree := by
  classical
  have hne : Nonempty {v : V // v ∈ spineVertices G} := by
    obtain ⟨v, hv⟩ := spineVertices_nonempty_of_isTree hTree hcard
    exact ⟨⟨v, hv⟩⟩
  have hconn : (spineTree G).Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hTree.connected.preconnected x.1 y.1
    have hpath : p.toPath.1.IsPath := p.toPath.2
    have hall_sp : ∀ {a b : V} (q : G.Walk a b), q.IsPath →
        a ∈ spineVertices G → b ∈ spineVertices G →
        ∀ z ∈ q.support, z ∈ spineVertices G := by
      intro a b q hq ha hb
      induction q with
      | nil =>
        intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ ha
      | @cons a w b haw q' ihq =>
        intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ha
        · cases q' with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hz'
            exact hz' ▸ hb
          | @cons _ w₂ _ hww₂ q'' =>
            have haw₂ : a ≠ w₂ := by
              intro heq; subst heq
              rw [Walk.isPath_def] at hq
              simp [Walk.support_cons] at hq
            have hw_sp : w ∈ spineVertices G := by
              rw [mem_spineVertices_iff, mem_treeLeaves_iff]
              have hsub : ({a, w₂} : Finset V) ⊆ G.neighborFinset w := by
                intro t ht
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact (G.mem_neighborFinset _ _).mpr haw.symm
                · exact (G.mem_neighborFinset _ _).mpr hww₂
              have hle := Finset.card_le_card hsub
              rw [Finset.card_pair haw₂] at hle
              rw [SimpleGraph.degree]
              omega
            have hq'_path : (Walk.cons hww₂ q'').IsPath := by
              rw [Walk.isPath_def] at hq ⊢
              rw [Walk.support_cons, List.nodup_cons] at hq
              exact hq.2
            exact ihq hq'_path hw_sp hb z hz'
    have hlift : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ spineVertices G) (hb : b ∈ spineVertices G),
        (∀ z ∈ q.support, z ∈ spineVertices G) →
        (spineTree G).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons a w b haw q' ihq =>
        intro ha hb hall
        have hw : w ∈ spineVertices G := hall w (by simp [Walk.support_cons])
        have hstep : (spineTree G).Adj ⟨a, ha⟩ ⟨w, hw⟩ := spineTree_adj.mpr haw
        exact hstep.reachable.trans (ihq hw hb fun z hz => hall z (by simp [Walk.support_cons, hz]))
    exact hlift p.toPath.1 x.2 y.2 (hall_sp p.toPath.1 hpath x.2 y.2)
  let emb : spineTree G ↪g G :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := spineTree_adj.symm }
  exact ⟨hconn, hTree.isAcyclic.embedding emb⟩

/-! ### Leaves of a Vertex-Partition Tree -/

/-- A vertex `v` is a *leaf* of a vertex-partition tree `T` if it has no strict descendants in
`T`. -/
def VertexPartitionTree.IsLeaf {V : Type u} {G : SimpleGraph V}
    (T : VertexPartitionTree G) (v : V) : Prop :=
  ∀ w : V, T.IsAncestor v w → w = v

/-- Characterization of `VertexPartitionTree.IsLeaf`. -/
theorem VertexPartitionTree.isLeaf_iff {V : Type u} {G : SimpleGraph V}
    {T : VertexPartitionTree G} {v : V} :
    T.IsLeaf v ↔ ∀ w : V, T.IsAncestor v w → w = v := Iff.rfl

/-- Leaf-ness in a VPT is preserved by graph isomorphisms. -/
theorem VertexPartitionTree.isLeaf_mapIso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (T : VertexPartitionTree G) (v : V) :
    (T.mapIso φ).IsLeaf (φ v) ↔ T.IsLeaf v := by
  constructor
  · intro h w hw
    have h1 := h (φ w) ((VertexPartitionTree.isAncestor_mapIso φ T v w).mpr hw)
    exact φ.injective h1
  · intro h w hw
    have h1 := h (φ.symm w) ((VertexPartitionTree.isAncestor_mapIso φ T v (φ.symm w)).mp
      (by simpa using hw))
    simpa using congrArg φ h1

/-- Every vertex depth in a VPT of a finite graph is at most `|V|`. -/
theorem VertexPartitionTree.vertexDepth_le_card {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : VertexPartitionTree G) (v : V) : T.vertexDepth v ≤ Fintype.card V := by
  classical
  rw [← T.card_ancestors_eq_vertexDepth v]
  exact (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- The root of a VPT on a graph with at least `2` vertices is never a leaf of the VPT. -/
theorem VertexPartitionTree.not_isLeaf_root {V : Type u} [Fintype V] {G : SimpleGraph V}
    (r : V) (hconn : G.Connected)
    (children : ∀ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
      VertexPartitionTree C.toSimpleGraph)
    (hcard : 2 ≤ Fintype.card V) :
    ¬ (VertexPartitionTree.node r hconn children).IsLeaf r := by
  intro hleaf
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  by_cases hra : r = a
  · exact hab.symm (hra ▸ hleaf b (Or.inl rfl))
  · exact hra (hleaf a (Or.inl rfl)).symm

private lemma isAncestor_congr {V : Type u} {G : SimpleGraph V} {T : VertexPartitionTree G}
    {a a' b b' : V} (ha : a = a') (hb : b = b') (h : T.IsAncestor a b) : T.IsAncestor a' b' := by
  subst ha; subst hb; exact h

/-! ### Inserting a Graph-Leaf as a VPT-Leaf Under Its Unique Neighbor -/

/-- Deleting a degree-1 vertex `v` from a connected graph `G` leaves a connected graph `G - v`. -/
private lemma connected_induce_compl_of_deg_one {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) {v u : V} (huv : G.Adj u v) (hv_only : ∀ w, G.Adj v w → w = u) :
    (G.induce ({v}ᶜ : Set V)).Connected := by
  classical
  refine
    { preconnected := fun a b => ?_
      nonempty := ⟨⟨u, huv.ne⟩⟩ }
  obtain ⟨p⟩ := hconn.preconnected a.1 b.1
  have hpath := p.toPath.2
  have hnotv : v ∉ p.toPath.1.support := by
    suffices ∀ {x y : V} (q : G.Walk x y), q.IsPath → x ≠ v → y ≠ v → v ∉ q.support from
      this p.toPath.1 hpath a.2 b.2
    intro x y q hq hx hy
    induction q with
    | nil => simp [hx.symm]
    | @cons x w y hxw q' ihq =>
      rw [Walk.support_cons, List.mem_cons, not_or]
      refine ⟨hx.symm, ?_⟩
      by_cases hwv : w = v
      · subst hwv
        cases q' with
        | nil => exact absurd rfl hy
        | @cons _ z _ hvz q'' =>
          have hxu : x = u := hv_only x hxw.symm
          have hzu : z = u := hv_only z hvz
          have hxz : x = z := hxu.trans hzu.symm
          rw [Walk.isPath_def] at hq
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hq
          exact absurd (hxz ▸ Walk.start_mem_support q'') hq.1.2
      · have hq'_path : q'.IsPath := by
          rw [Walk.isPath_def] at hq ⊢
          rw [Walk.support_cons, List.nodup_cons] at hq
          exact hq.2
        exact ihq hq'_path hwv hy
  have hlift : ∀ {x y : V} (q : G.Walk x y) (hx : x ≠ v) (hy : y ≠ v),
      v ∉ q.support → (G.induce ({v}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | nil => intro _ _ _; exact Reachable.refl _
    | @cons x w y hxw q' ihq =>
      intro hx hy hmem
      have hw : w ≠ v := fun h => hmem (by
        rw [Walk.support_cons, List.mem_cons]; exact Or.inr (h ▸ Walk.start_mem_support q'))
      have hstep : (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨w, hw⟩ := hxw
      exact hstep.reachable.trans (ihq hw hy fun h => hmem (by simp [Walk.support_cons, h]))
  exact hlift p.toPath.1 a.2 b.2 hnotv

/-- Inserting a degree-1 vertex `v` (with unique neighbor `u`) into any VPT `T₀` of `G - v` as a
leaf child directly under `u` yields a VPT `T'` of `G` whose depth on `v` is `1 + vd_{T₀}(u)`,
whose depth on all other vertices equals `T₀`, in which `v` is a leaf, and in which every other
leaf of `T₀` besides `u` remains a leaf. -/
private theorem exists_insertLeaf {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {v u : V} (huv : G.Adj u v) (hv_only : ∀ w, G.Adj v w → w = u)
    (T₀ : VertexPartitionTree (G.induce ({v}ᶜ : Set V))) :
    ∃ T' : VertexPartitionTree G,
      T'.vertexDepth v = 1 + T₀.vertexDepth ⟨u, huv.ne⟩ ∧
      (∀ (w : V) (hw : w ≠ v), T'.vertexDepth w = T₀.vertexDepth ⟨w, hw⟩) ∧
      T'.IsLeaf v ∧
      (∀ (w : V) (hw : w ≠ v), w ≠ u → T₀.IsLeaf ⟨w, hw⟩ → T'.IsLeaf w) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W}, Fintype.card W ≤ n →
      (hconn : H.Connected) → ∀ {v u : W} (huv : H.Adj u v), (∀ w, H.Adj v w → w = u) →
      ∀ (T : VertexPartitionTree (H.induce ({v}ᶜ : Set W))),
      ∃ T' : VertexPartitionTree H,
        T'.vertexDepth v = 1 + T.vertexDepth ⟨u, huv.ne⟩ ∧
        (∀ (w : W) (hw : w ≠ v), T'.vertexDepth w = T.vertexDepth ⟨w, hw⟩) ∧
        T'.IsLeaf v ∧
        (∀ (w : W) (hw : w ≠ v), w ≠ u → T.IsLeaf ⟨w, hw⟩ → T'.IsLeaf w) from
    this (Fintype.card V) le_rfl hconn huv hv_only T₀
  intro n
  induction n with
  | zero =>
    intro W _ H hcard _ v _ _ _ _
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ m ih =>
    intro W _ H hcard hconn v u huv hv_only T
    cases T with
    | node r hconn₀ children₀ =>
      let H_v := H.induce ({v}ᶜ : Set W)
      let H_r := H.induce ({r.1}ᶜ : Set W)
      let H_vr := H_v.induce ({r}ᶜ : Set {w : W // w ∈ ({v}ᶜ : Set W)})
      let Tnode : VertexPartitionTree H_v := .node r hconn₀ children₀
      by_cases hru : r.1 = u
      · -- Case 1: `Tnode` is rooted at `u`; make `v` a singleton child component of `u`
        subst hru
        let v_r : {w : W // w ∈ ({r.1}ᶜ : Set W)} := ⟨v, huv.ne.symm⟩
        let C_v : H_r.ConnectedComponent := H_r.connectedComponentMk v_r
        have hCv_only : ∀ x : {w : W // w ∈ ({r.1}ᶜ : Set W)},
            H_r.connectedComponentMk x = C_v ↔ x = v_r := by
          intro x
          refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
          obtain ⟨p⟩ := ConnectedComponent.exact h
          have hno : ∀ y : {w : W // w ∈ ({r.1}ᶜ : Set W)}, ¬ H_r.Adj v_r y := fun y hy =>
            y.2 (hv_only y.1 hy)
          have hrev := p.reverse
          cases hrev with
          | nil => rfl
          | @cons _ z _ hvz _ => exact absurd hvz (hno z)
        have hC_ne_v : ∀ (C : H_r.ConnectedComponent), C ≠ C_v →
            ∀ x : C, x.1.1 ≠ v := fun C hne x hx =>
          hne (x.2.symm.trans ((hCv_only x.1).mpr (Subtype.ext hx)))
        have hiso_other : ∀ (C : H_r.ConnectedComponent) (hC : C ≠ C_v),
            ∃ (C₀ : H_vr.ConnectedComponent) (φ : C₀.toSimpleGraph ≃g C.toSimpleGraph),
              ∀ x : C₀, (φ x).1.1 = x.1.1.1 := by
          intro C hC
          obtain ⟨x₀⟩ := C.connected_toSimpleGraph.nonempty
          have hx₀_nv : x₀.1.1 ≠ v := hC_ne_v C hC x₀
          have hx₀_nr : (⟨x₀.1.1, hx₀_nv⟩ : {w : W // w ∈ ({v}ᶜ : Set W)}) ≠ r :=
            fun h => x₀.1.2 (congrArg Subtype.val h)
          let z₀ : {w : {w : W // w ∈ ({v}ᶜ : Set W)} // w ∈ ({r}ᶜ : Set _)} :=
            ⟨⟨x₀.1.1, hx₀_nv⟩, hx₀_nr⟩
          let C₀ : H_vr.ConnectedComponent := H_vr.connectedComponentMk z₀
          have hlift_to : ∀ x : C₀,
              H_r.connectedComponentMk ⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩ = C := by
            intro x
            obtain ⟨p⟩ := ConnectedComponent.exact x.2
            let hemb : H_vr →g H_r :=
              { toFun := fun y => ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩
                map_rel' := fun hadj => hadj }
            have hp : H_r.Reachable ⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩ x₀.1 :=
              ⟨(p.map hemb).copy rfl (Subtype.ext rfl)⟩
            exact (ConnectedComponent.sound hp).trans x₀.2
          have hlift_from : ∀ y : C,
              H_vr.connectedComponentMk
                ⟨⟨y.1.1, hC_ne_v C hC y⟩, fun h => y.1.2 (congrArg Subtype.val h)⟩ = C₀ := by
            intro y
            obtain ⟨p⟩ := ConnectedComponent.exact (y.2.trans x₀.2.symm)
            have hwalk_nv : ∀ {a b : {w : W // w ∈ ({r.1}ᶜ : Set W)}} (q : H_r.Walk a b),
                H_r.connectedComponentMk a = C → ∀ w ∈ q.support, w.1 ≠ v := by
              intro a b q ha w hw
              obtain ⟨q₁, _, _⟩ := Walk.mem_support_iff_exists_append.mp hw
              exact hC_ne_v C hC ⟨w, (ConnectedComponent.sound ⟨q₁⟩).symm.trans ha⟩
            have hlift_w : ∀ {a b : {w : W // w ∈ ({r.1}ᶜ : Set W)}} (q : H_r.Walk a b)
                (ha : a.1 ≠ v) (hb : b.1 ≠ v), (∀ w ∈ q.support, w.1 ≠ v) →
                H_vr.Reachable ⟨⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
                  ⟨⟨b.1, hb⟩, fun h => b.2 (congrArg Subtype.val h)⟩ := by
              intro a b q
              induction q with
              | nil => intro _ _ _; exact Reachable.refl _
              | @cons a w b haw q' ihq =>
                intro ha hb hall
                have hw : w.1 ≠ v := hall w (by simp [Walk.support_cons])
                have hstep : H_vr.Adj ⟨⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
                    ⟨⟨w.1, hw⟩, fun h => w.2 (congrArg Subtype.val h)⟩ := haw
                exact hstep.reachable.trans
                  (ihq hw hb fun z hz => hall z (by simp [Walk.support_cons, hz]))
            exact ConnectedComponent.sound
              (hlift_w p (hC_ne_v C hC y) hx₀_nv (hwalk_nv p y.2))
          refine ⟨C₀,
            { toFun := fun x => ⟨⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩, hlift_to x⟩
              invFun := fun y =>
                ⟨⟨⟨y.1.1, hC_ne_v C hC y⟩, fun h => y.1.2 (congrArg Subtype.val h)⟩, hlift_from y⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }, fun _ => rfl⟩
        let leafVPT : VertexPartitionTree C_v.toSimpleGraph :=
          .node ⟨v_r, rfl⟩ C_v.connected_toSimpleGraph (fun D => by
            exfalso
            obtain ⟨⟨⟨x, hx_ne⟩, _⟩⟩ := D.connected_toSimpleGraph.nonempty
            exact hx_ne (Subtype.ext ((hCv_only x.1).mp x.2)))
        let children' : ∀ C : H_r.ConnectedComponent, VertexPartitionTree C.toSimpleGraph :=
          fun C =>
            if hC : C = C_v then hC ▸ leafVPT
            else (children₀ (hiso_other C hC).choose).mapIso (hiso_other C hC).choose_spec.choose
        let T' : VertexPartitionTree H := .node r.1 hconn children'
        have hdepth_v : T'.vertexDepth v = 2 := by
          have h1 : T'.vertexDepth v =
              1 + (children' C_v).vertexDepth ⟨v_r, rfl⟩ := by
            simp only [T', VertexPartitionTree.vertexDepth_node, huv.ne.symm, ↓reduceDIte]
            rfl
          rw [h1]
          simp only [children', ↓reduceDIte, leafVPT, VertexPartitionTree.vertexDepth_node]
        have hdepth_other : ∀ (w : W) (hw : w ≠ v),
            T'.vertexDepth w = Tnode.vertexDepth ⟨w, hw⟩ := by
          intro w hw
          by_cases hwr : w = r.1
          · subst hwr
            simp [T', Tnode, VertexPartitionTree.vertexDepth_node]
          · let C := H_r.connectedComponentMk ⟨w, hwr⟩
            have hC : C ≠ C_v := fun h => hw (congrArg Subtype.val ((hCv_only ⟨w, hwr⟩).mp h))
            have h1 : T'.vertexDepth w = 1 + (children' C).vertexDepth ⟨⟨w, hwr⟩, rfl⟩ := by
              simp only [T', VertexPartitionTree.vertexDepth_node, hwr, ↓reduceDIte]
              rfl
            rw [h1]
            simp only [children', hC, ↓reduceDIte]
            let C₀ := (hiso_other C hC).choose
            let φ := (hiso_other C hC).choose_spec.choose
            have hφ_val : ∀ x : C₀, (φ x).1.1 = x.1.1.1 := (hiso_other C hC).choose_spec.choose_spec
            have hpre_eq : (φ.symm ⟨⟨w, hwr⟩, rfl⟩).1.1.1 = w := by
              have h := hφ_val (φ.symm ⟨⟨w, hwr⟩, rfl⟩)
              rw [RelIso.apply_symm_apply] at h
              exact h.symm
            have hwr' : (⟨w, hw⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) ≠ r :=
              fun h => hwr (congrArg Subtype.val h)
            have hC₀_eq : C₀ = H_vr.connectedComponentMk ⟨⟨w, hw⟩, hwr'⟩ := by
              have hmem := (φ.symm ⟨⟨w, hwr⟩, rfl⟩).2
              have hsub : (φ.symm ⟨⟨w, hwr⟩, rfl⟩).1 = ⟨⟨w, hw⟩, hwr'⟩ :=
                Subtype.ext (Subtype.ext hpre_eq)
              rw [hsub] at hmem
              exact hmem.symm
            have hd_iso := (children₀ C₀).vertexDepth_mapIso φ (φ.symm ⟨⟨w, hwr⟩, rfl⟩)
            rw [RelIso.apply_symm_apply] at hd_iso
            change 1 + ((children₀ C₀).mapIso φ).vertexDepth ⟨⟨w, hwr⟩, rfl⟩ = _
            rw [hd_iso]
            have h2 : Tnode.vertexDepth ⟨w, hw⟩ =
                1 + (children₀ (H_vr.connectedComponentMk ⟨⟨w, hw⟩, hwr'⟩)).vertexDepth
                  ⟨⟨⟨w, hw⟩, hwr'⟩, rfl⟩ := by
              simp only [Tnode, VertexPartitionTree.vertexDepth_node, hwr', ↓reduceDIte]
              rfl
            rw [h2]
            congr 1
            have hrec : ∀ {D₁ D₂ : H_vr.ConnectedComponent} (hD : D₁ = D₂)
                (a : D₁) (b : D₂), a.1 = b.1 →
                (children₀ D₁).vertexDepth a = (children₀ D₂).vertexDepth b := by
              intro D₁ D₂ hD a b hab; subst hD; exact congrArg _ (Subtype.ext hab)
            exact hrec hC₀_eq _ _ (Subtype.ext (Subtype.ext hpre_eq))
        refine ⟨T', ?_, hdepth_other, ?_, ?_⟩
        · rw [hdepth_v]; simp [VertexPartitionTree.vertexDepth_node]
        · intro w hw
          rcases hw with heq | ⟨C, hv_nr, hw_nr, hvC, hwC, _⟩
          · exact absurd heq huv.ne.symm
          · have hCeq : C = C_v := hvC.symm
            subst hCeq
            exact congrArg Subtype.val ((hCv_only ⟨w, hw_nr⟩).mp hwC)
        · intro w hw hwu hleaf z hz
          rcases hz with heq | ⟨C, hw_nr, hz_nr, hwC, hzC, hanc⟩
          · exact absurd heq hwu
          · have hC : C ≠ C_v := fun h =>
              hw (congrArg Subtype.val ((hCv_only ⟨w, hw_nr⟩).mp (hwC.trans h)))
            have hz_nv : z ≠ v := hC_ne_v C hC ⟨⟨z, hz_nr⟩, hzC⟩
            simp only [children', hC, ↓reduceDIte] at hanc
            let C₀ := (hiso_other C hC).choose
            let φ := (hiso_other C hC).choose_spec.choose
            have hφ_val : ∀ x : C₀, (φ x).1.1 = x.1.1.1 := (hiso_other C hC).choose_spec.choose_spec
            have hanc₀ : (children₀ C₀).IsAncestor (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩)
                (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩) := by
              have h := (VertexPartitionTree.isAncestor_mapIso φ (children₀ C₀)
                (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩) (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩)).mp
              rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at h
              exact h hanc
            have hw_eq : (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩).1.1.1 = w := by
              have h := hφ_val (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩)
              rw [RelIso.apply_symm_apply] at h; exact h.symm
            have hz_eq : (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩).1.1.1 = z := by
              have h := hφ_val (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩)
              rw [RelIso.apply_symm_apply] at h; exact h.symm
            have hw_nr' : (⟨w, hw⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) ≠ r :=
              fun h => hw_nr (congrArg Subtype.val h)
            have hz_nr' : (⟨z, hz_nv⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) ≠ r :=
              fun h => hz_nr (congrArg Subtype.val h)
            have hwC₀ :
                (⟨⟨w, hw⟩, hw_nr'⟩ : {x : {y : W // y ∈ ({v}ᶜ : Set W)} // x ∈ ({r}ᶜ : Set _)}) ∈
                  C₀.supp := by
              have hsub : (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩).1 = ⟨⟨w, hw⟩, hw_nr'⟩ :=
                Subtype.ext (Subtype.ext hw_eq)
              exact hsub ▸ (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩).2
            have hzC₀ :
                (⟨⟨z, hz_nv⟩, hz_nr'⟩ : {x : {y : W // y ∈ ({v}ᶜ : Set W)} // x ∈ ({r}ᶜ : Set _)}) ∈
                  C₀.supp := by
              have hsub : (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩).1 = ⟨⟨z, hz_nv⟩, hz_nr'⟩ :=
                Subtype.ext (Subtype.ext hz_eq)
              exact hsub ▸ (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩).2
            have hT₀_anc : Tnode.IsAncestor ⟨w, hw⟩ ⟨z, hz_nv⟩ :=
              Or.inr ⟨C₀, hw_nr', hz_nr', hwC₀, hzC₀,
                isAncestor_congr (Subtype.ext (Subtype.ext (Subtype.ext hw_eq)))
                  (Subtype.ext (Subtype.ext (Subtype.ext hz_eq))) hanc₀⟩
            exact congrArg Subtype.val (hleaf ⟨z, hz_nv⟩ hT₀_anc)
      · -- Case 2: `r.1 ≠ u`; `u` and `v` lie in the same component `C_u` of `H - r.1`
        have hv_nr : v ≠ r.1 := fun h => r.2 h.symm
        have hu_nr : u ≠ r.1 := fun h => hru h.symm
        let u_r : {w : W // w ∈ ({r.1}ᶜ : Set W)} := ⟨u, hu_nr⟩
        let v_r : {w : W // w ∈ ({r.1}ᶜ : Set W)} := ⟨v, hv_nr⟩
        let C_u : H_r.ConnectedComponent := H_r.connectedComponentMk u_r
        have hv_in_Cu : H_r.connectedComponentMk v_r = C_u :=
          ConnectedComponent.sound (?_ : H_r.Adj v_r u_r).reachable
        · have hC_ne_v : ∀ (C : H_r.ConnectedComponent), C ≠ C_u →
              ∀ x : C, x.1.1 ≠ v := fun C hne x hx =>
            hne (x.2.symm.trans (by
              have : x.1 = v_r := Subtype.ext hx
              rw [this]; exact hv_in_Cu))
          have hu_nr' : (⟨u, huv.ne⟩ : {w : W // w ∈ ({v}ᶜ : Set W)}) ≠ r :=
            fun h => hu_nr (congrArg Subtype.val h)
          let u_vr : {w : {w : W // w ∈ ({v}ᶜ : Set W)} // w ∈ ({r}ᶜ : Set _)} :=
            ⟨⟨u, huv.ne⟩, hu_nr'⟩
          let C₀_u : H_vr.ConnectedComponent := H_vr.connectedComponentMk u_vr
          have hCu_compl_conn :
              (C_u.toSimpleGraph.induce ({⟨v_r, hv_in_Cu⟩}ᶜ : Set C_u)).Connected :=
            connected_induce_compl_of_deg_one C_u.connected_toSimpleGraph
              (v := ⟨v_r, hv_in_Cu⟩) (u := ⟨u_r, rfl⟩) huv
              (fun w hw => Subtype.ext (Subtype.ext (hv_only w.1.1 hw)))
          have hCu_to_C₀u : ∀ (x : C_u) (hx : x ≠ ⟨v_r, hv_in_Cu⟩),
              H_vr.connectedComponentMk
                ⟨⟨x.1.1, fun h => hx (Subtype.ext (Subtype.ext h))⟩,
                 fun h => x.1.2 (congrArg Subtype.val h)⟩ = C₀_u := by
            intro x hx
            obtain ⟨p⟩ := hCu_compl_conn.preconnected ⟨x, hx⟩
              ⟨⟨u_r, rfl⟩, fun h => huv.ne (congrArg (fun z : C_u => z.1.1) h)⟩
            let hemb : C_u.toSimpleGraph.induce ({⟨v_r, hv_in_Cu⟩}ᶜ : Set C_u) →g H_vr :=
              { toFun := fun y =>
                  ⟨⟨y.1.1.1, fun h => y.2 (Subtype.ext (Subtype.ext h))⟩,
                   fun h => y.1.1.2 (congrArg Subtype.val h)⟩
                map_rel' := fun hadj => hadj }
            exact ConnectedComponent.sound ⟨(p.map hemb).copy rfl (Subtype.ext (Subtype.ext rfl))⟩
          have hC₀u_to_Cu : ∀ x : C₀_u,
              H_r.connectedComponentMk ⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩ = C_u := by
            intro x
            obtain ⟨p⟩ := ConnectedComponent.exact x.2
            let hemb : H_vr →g H_r :=
              { toFun := fun y => ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩
                map_rel' := fun hadj => hadj }
            exact ConnectedComponent.sound ⟨(p.map hemb).copy rfl (Subtype.ext rfl)⟩
          let ψ : C₀_u.toSimpleGraph ≃g
              C_u.toSimpleGraph.induce ({⟨v_r, hv_in_Cu⟩}ᶜ : Set C_u) :=
            { toFun := fun x =>
                ⟨⟨⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩, hC₀u_to_Cu x⟩,
                 fun h => x.1.1.2 (congrArg (fun z : C_u => z.1.1) h)⟩
              invFun := fun y =>
                ⟨⟨⟨y.1.1.1, fun h => y.2 (Subtype.ext (Subtype.ext h))⟩,
                  fun h => y.1.1.2 (congrArg Subtype.val h)⟩, hCu_to_C₀u y.1 y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          let _ : Fintype C_u := Fintype.ofFinite _
          have hCu_card : Fintype.card C_u ≤ m := by
            have hsub : (Finset.univ.image (fun x : C_u => x.1.1)) ⊆ Finset.univ.erase r.1 := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
              exact Finset.mem_erase.mpr ⟨x.1.2, Finset.mem_univ _⟩
            have hinj : Function.Injective (fun x : C_u => x.1.1) :=
              fun a b h => Subtype.ext (Subtype.ext h)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
              Finset.card_erase_of_mem (Finset.mem_univ r.1), Finset.card_univ] at hle
            omega
          obtain ⟨T'_u, hT'u_v, hT'u_other, hT'u_leafv, hT'u_leafother⟩ :=
            ih hCu_card C_u.connected_toSimpleGraph
              (v := ⟨v_r, hv_in_Cu⟩) (u := ⟨u_r, rfl⟩) huv
              (fun w hw => Subtype.ext (Subtype.ext (hv_only w.1.1 hw)))
              ((children₀ C₀_u).mapIso ψ)
          have hiso_other : ∀ (C : H_r.ConnectedComponent) (hC : C ≠ C_u),
              ∃ (C₀ : H_vr.ConnectedComponent) (φ : C₀.toSimpleGraph ≃g C.toSimpleGraph),
                ∀ x : C₀, (φ x).1.1 = x.1.1.1 := by
            intro C hC
            obtain ⟨x₀⟩ := C.connected_toSimpleGraph.nonempty
            have hx₀_nv : x₀.1.1 ≠ v := hC_ne_v C hC x₀
            have hx₀_nr : (⟨x₀.1.1, hx₀_nv⟩ : {w : W // w ∈ ({v}ᶜ : Set W)}) ≠ r :=
              fun h => x₀.1.2 (congrArg Subtype.val h)
            let z₀ : {w : {w : W // w ∈ ({v}ᶜ : Set W)} // w ∈ ({r}ᶜ : Set _)} :=
              ⟨⟨x₀.1.1, hx₀_nv⟩, hx₀_nr⟩
            let C₀ : H_vr.ConnectedComponent := H_vr.connectedComponentMk z₀
            have hlift_to : ∀ x : C₀,
                H_r.connectedComponentMk ⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩ = C := by
              intro x
              obtain ⟨p⟩ := ConnectedComponent.exact x.2
              let hemb : H_vr →g H_r :=
                { toFun := fun y => ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩
                  map_rel' := fun hadj => hadj }
              have hp : H_r.Reachable ⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩ x₀.1 :=
                ⟨(p.map hemb).copy rfl (Subtype.ext rfl)⟩
              exact (ConnectedComponent.sound hp).trans x₀.2
            have hlift_from : ∀ y : C,
                H_vr.connectedComponentMk
                  ⟨⟨y.1.1, hC_ne_v C hC y⟩, fun h => y.1.2 (congrArg Subtype.val h)⟩ = C₀ := by
              intro y
              obtain ⟨p⟩ := ConnectedComponent.exact (y.2.trans x₀.2.symm)
              have hwalk_nv : ∀ {a b : {w : W // w ∈ ({r.1}ᶜ : Set W)}} (q : H_r.Walk a b),
                  H_r.connectedComponentMk a = C → ∀ w ∈ q.support, w.1 ≠ v := by
                intro a b q ha w hw
                obtain ⟨q₁, _, _⟩ := Walk.mem_support_iff_exists_append.mp hw
                exact hC_ne_v C hC ⟨w, (ConnectedComponent.sound ⟨q₁⟩).symm.trans ha⟩
              have hlift_w : ∀ {a b : {w : W // w ∈ ({r.1}ᶜ : Set W)}} (q : H_r.Walk a b)
                  (ha : a.1 ≠ v) (hb : b.1 ≠ v), (∀ w ∈ q.support, w.1 ≠ v) →
                  H_vr.Reachable ⟨⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
                    ⟨⟨b.1, hb⟩, fun h => b.2 (congrArg Subtype.val h)⟩ := by
                intro a b q
                induction q with
                | nil => intro _ _ _; exact Reachable.refl _
                | @cons a w b haw q' ihq =>
                  intro ha hb hall
                  have hw : w.1 ≠ v := hall w (by simp [Walk.support_cons])
                  have hstep : H_vr.Adj ⟨⟨a.1, ha⟩, fun h => a.2 (congrArg Subtype.val h)⟩
                      ⟨⟨w.1, hw⟩, fun h => w.2 (congrArg Subtype.val h)⟩ := haw
                  exact hstep.reachable.trans
                    (ihq hw hb fun z hz => hall z (by simp [Walk.support_cons, hz]))
              exact ConnectedComponent.sound
                (hlift_w p (hC_ne_v C hC y) hx₀_nv (hwalk_nv p y.2))
            refine ⟨C₀,
              { toFun := fun x => ⟨⟨x.1.1.1, fun h => x.1.2 (Subtype.ext h)⟩, hlift_to x⟩
                invFun := fun y =>
                  ⟨⟨⟨y.1.1, hC_ne_v C hC y⟩, fun h => y.1.2 (congrArg Subtype.val h)⟩, hlift_from y⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }, fun _ => rfl⟩
          let children' : ∀ C : H_r.ConnectedComponent, VertexPartitionTree C.toSimpleGraph :=
            fun C =>
              if hC : C = C_u then hC ▸ T'_u
              else (children₀ (hiso_other C hC).choose).mapIso (hiso_other C hC).choose_spec.choose
          let T' : VertexPartitionTree H := .node r.1 hconn children'
          have hdepth_v : T'.vertexDepth v = 1 + Tnode.vertexDepth ⟨u, huv.ne⟩ := by
            have h1 : T'.vertexDepth v =
                1 + (children' (H_r.connectedComponentMk v_r)).vertexDepth ⟨v_r, rfl⟩ := by
              simp only [T', VertexPartitionTree.vertexDepth_node, hv_nr, ↓reduceDIte]
              rfl
            have h2 : Tnode.vertexDepth ⟨u, huv.ne⟩ =
                1 + (children₀ C₀_u).vertexDepth ⟨u_vr, rfl⟩ := by
              simp only [Tnode, VertexPartitionTree.vertexDepth_node, hu_nr', ↓reduceDIte]
              rfl
            rw [h1, h2]
            have h3 : (children' (H_r.connectedComponentMk v_r)).vertexDepth ⟨v_r, rfl⟩ =
                T'_u.vertexDepth ⟨v_r, hv_in_Cu⟩ := by
              have hrec : ∀ {D₁ D₂ : H_r.ConnectedComponent} (hD : D₁ = D₂)
                  (h1 : v_r ∈ D₁.supp) (h2 : v_r ∈ D₂.supp),
                  (children' D₁).vertexDepth ⟨v_r, h1⟩ = (children' D₂).vertexDepth ⟨v_r, h2⟩ := by
                intro D₁ D₂ hD _ _; subst hD; rfl
              rw [hrec hv_in_Cu rfl hv_in_Cu]
              simp [children']
            rw [h3, hT'u_v]
            have h4 := (children₀ C₀_u).vertexDepth_mapIso ψ ⟨u_vr, rfl⟩
            change 1 + (1 + ((children₀ C₀_u).mapIso ψ).vertexDepth (ψ ⟨u_vr, rfl⟩)) = _
            rw [h4]
          have hdepth_other : ∀ (w : W) (hw : w ≠ v),
              T'.vertexDepth w = Tnode.vertexDepth ⟨w, hw⟩ := by
            intro w hw
            by_cases hwr : w = r.1
            · subst hwr; simp [T', Tnode, VertexPartitionTree.vertexDepth_node]
            · let C := H_r.connectedComponentMk ⟨w, hwr⟩
              have h1 : T'.vertexDepth w = 1 + (children' C).vertexDepth ⟨⟨w, hwr⟩, rfl⟩ := by
                simp only [T', VertexPartitionTree.vertexDepth_node, hwr, ↓reduceDIte]; rfl
              have hwr' : (⟨w, hw⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) ≠ r :=
                fun h => hwr (congrArg Subtype.val h)
              have h2 : Tnode.vertexDepth ⟨w, hw⟩ =
                  1 + (children₀ (H_vr.connectedComponentMk ⟨⟨w, hw⟩, hwr'⟩)).vertexDepth
                    ⟨⟨⟨w, hw⟩, hwr'⟩, rfl⟩ := by
                simp only [Tnode, VertexPartitionTree.vertexDepth_node, hwr', ↓reduceDIte]; rfl
              rw [h1, h2]
              congr 1
              by_cases hC : C = C_u
              · have h3 : (children' C).vertexDepth ⟨⟨w, hwr⟩, rfl⟩ =
                    T'_u.vertexDepth ⟨⟨w, hwr⟩, hC⟩ := by
                  have hrec : ∀ {D₁ D₂ : H_r.ConnectedComponent} (hD : D₁ = D₂)
                      (a : D₁) (b : D₂), a.1 = b.1 →
                      (children' D₁).vertexDepth a = (children' D₂).vertexDepth b := by
                    intro D₁ D₂ hD a b hab; subst hD; exact congrArg _ (Subtype.ext hab)
                  rw [hrec hC ⟨⟨w, hwr⟩, rfl⟩ ⟨⟨w, hwr⟩, hC⟩ rfl]
                  simp [children']
                rw [h3, hT'u_other ⟨⟨w, hwr⟩, hC⟩ (fun h => hw (congrArg (fun z : C_u => z.1.1) h))]
                have h4 := (children₀ C₀_u).vertexDepth_mapIso ψ
                  (ψ.symm ⟨⟨⟨w, hwr⟩, hC⟩, fun h => hw (congrArg (fun z : C_u => z.1.1) h)⟩)
                rw [RelIso.apply_symm_apply] at h4
                rw [h4]
                have hC₀_eq : C₀_u = H_vr.connectedComponentMk ⟨⟨w, hw⟩, hwr'⟩ :=
                  (hCu_to_C₀u ⟨⟨w, hwr⟩, hC⟩ (fun h => hw (congrArg (fun z : C_u => z.1.1) h))).symm
                have hrec : ∀ {D₁ D₂ : H_vr.ConnectedComponent} (hD : D₁ = D₂)
                    (a : D₁) (b : D₂), a.1 = b.1 →
                    (children₀ D₁).vertexDepth a = (children₀ D₂).vertexDepth b := by
                  intro D₁ D₂ hD a b hab; subst hD; exact congrArg _ (Subtype.ext hab)
                exact hrec hC₀_eq _ _ rfl
              · simp only [children', hC, ↓reduceDIte]
                let C₀ := (hiso_other C hC).choose
                let φ := (hiso_other C hC).choose_spec.choose
                have hφ_val : ∀ x : C₀, (φ x).1.1 = x.1.1.1 :=
                  (hiso_other C hC).choose_spec.choose_spec
                have hpre_eq : (φ.symm ⟨⟨w, hwr⟩, rfl⟩).1.1.1 = w := by
                  have h := hφ_val (φ.symm ⟨⟨w, hwr⟩, rfl⟩)
                  rw [RelIso.apply_symm_apply] at h; exact h.symm
                have hC₀_eq : C₀ = H_vr.connectedComponentMk ⟨⟨w, hw⟩, hwr'⟩ := by
                  have hmem := (φ.symm ⟨⟨w, hwr⟩, rfl⟩).2
                  have hsub : (φ.symm ⟨⟨w, hwr⟩, rfl⟩).1 = ⟨⟨w, hw⟩, hwr'⟩ :=
                    Subtype.ext (Subtype.ext hpre_eq)
                  rw [hsub] at hmem; exact hmem.symm
                have hd_iso := (children₀ C₀).vertexDepth_mapIso φ (φ.symm ⟨⟨w, hwr⟩, rfl⟩)
                rw [RelIso.apply_symm_apply] at hd_iso
                change ((children₀ C₀).mapIso φ).vertexDepth ⟨⟨w, hwr⟩, rfl⟩ = _
                rw [hd_iso]
                have hrec : ∀ {D₁ D₂ : H_vr.ConnectedComponent} (hD : D₁ = D₂)
                    (a : D₁) (b : D₂), a.1 = b.1 →
                    (children₀ D₁).vertexDepth a = (children₀ D₂).vertexDepth b := by
                  intro D₁ D₂ hD a b hab; subst hD; exact congrArg _ (Subtype.ext hab)
                exact hrec hC₀_eq _ _ (Subtype.ext (Subtype.ext hpre_eq))
          refine ⟨T', hdepth_v, hdepth_other, ?_, ?_⟩
          · intro z hz
            rcases hz with heq | ⟨C, _, hz_nr, hvC, hzC, hanc⟩
            · exact absurd heq hv_nr
            · have hCeq : C = C_u := hvC.symm.trans hv_in_Cu
              subst hCeq
              simp only [children', ↓reduceDIte] at hanc
              exact congrArg (fun x : C_u => x.1.1) (hT'u_leafv ⟨⟨z, hz_nr⟩, hzC⟩ hanc)
          · intro w hw hwu hleaf z hz
            rcases hz with heq | ⟨C, hw_nr, hz_nr, hwC, hzC, hanc⟩
            · have hreq : (⟨w, hw⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) = r := Subtype.ext heq
              have hu_eq : (⟨u, huv.ne⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) = ⟨w, hw⟩ :=
                hleaf ⟨u, huv.ne⟩ (Or.inl hreq)
              exact absurd (congrArg Subtype.val hu_eq) hwu.symm
            · by_cases hC : C = C_u
              · subst hC
                simp only [children', ↓reduceDIte] at hanc
                have hw_nv' : (⟨⟨w, hw_nr⟩, hwC⟩ : C_u) ≠ ⟨v_r, hv_in_Cu⟩ :=
                  fun h => hw (congrArg (fun x : C_u => x.1.1) h)
                have hw_nu' : (⟨⟨w, hw_nr⟩, hwC⟩ : C_u) ≠ ⟨u_r, rfl⟩ :=
                  fun h => hwu (congrArg (fun x : C_u => x.1.1) h)
                have hleaf_sub :
                    ((children₀ C₀_u).mapIso ψ).IsLeaf ⟨⟨⟨w, hw_nr⟩, hwC⟩, hw_nv'⟩ := by
                  have hleaf_C₀ : (children₀ C₀_u).IsLeaf
                      (ψ.symm ⟨⟨⟨w, hw_nr⟩, hwC⟩, hw_nv'⟩) := by
                    intro y hy
                    have hw_nr' : (⟨w, hw⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) ≠ r :=
                      fun h => hw_nr (congrArg Subtype.val h)
                    have hT₀_anc : Tnode.IsAncestor ⟨w, hw⟩ y.1.1 :=
                      Or.inr ⟨C₀_u, hw_nr', y.1.2,
                        (ψ.symm ⟨⟨⟨w, hw_nr⟩, hwC⟩, hw_nv'⟩).2, y.2, hy⟩
                    exact Subtype.ext (Subtype.ext (hleaf y.1.1 hT₀_anc))
                  have h := (VertexPartitionTree.isLeaf_mapIso ψ (children₀ C₀_u)
                    (ψ.symm ⟨⟨⟨w, hw_nr⟩, hwC⟩, hw_nv'⟩)).mpr hleaf_C₀
                  rwa [RelIso.apply_symm_apply] at h
                exact congrArg (fun x : C_u => x.1.1)
                  (hT'u_leafother ⟨⟨w, hw_nr⟩, hwC⟩ hw_nv' hw_nu' hleaf_sub ⟨⟨z, hz_nr⟩, hzC⟩ hanc)
              · have hz_nv : z ≠ v := hC_ne_v C hC ⟨⟨z, hz_nr⟩, hzC⟩
                simp only [children', hC, ↓reduceDIte] at hanc
                let C₀ := (hiso_other C hC).choose
                let φ := (hiso_other C hC).choose_spec.choose
                have hφ_val : ∀ x : C₀, (φ x).1.1 = x.1.1.1 :=
                  (hiso_other C hC).choose_spec.choose_spec
                have hanc₀ : (children₀ C₀).IsAncestor (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩)
                    (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩) := by
                  have h := (VertexPartitionTree.isAncestor_mapIso φ (children₀ C₀)
                    (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩) (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩)).mp
                  rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at h
                  exact h hanc
                have hw_eq : (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩).1.1.1 = w := by
                  have h := hφ_val (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩)
                  rw [RelIso.apply_symm_apply] at h; exact h.symm
                have hz_eq : (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩).1.1.1 = z := by
                  have h := hφ_val (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩)
                  rw [RelIso.apply_symm_apply] at h; exact h.symm
                have hw_nr' : (⟨w, hw⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) ≠ r :=
                  fun h => hw_nr (congrArg Subtype.val h)
                have hz_nr' : (⟨z, hz_nv⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}) ≠ r :=
                  fun h => hz_nr (congrArg Subtype.val h)
                have hwC₀ : (⟨⟨w, hw⟩, hw_nr'⟩ :
                    {x : {y : W // y ∈ ({v}ᶜ : Set W)} // x ∈ ({r}ᶜ : Set _)}) ∈ C₀.supp := by
                  have hsub : (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩).1 = ⟨⟨w, hw⟩, hw_nr'⟩ :=
                    Subtype.ext (Subtype.ext hw_eq)
                  exact hsub ▸ (φ.symm ⟨⟨w, hw_nr⟩, hwC⟩).2
                have hzC₀ : (⟨⟨z, hz_nv⟩, hz_nr'⟩ :
                    {x : {y : W // y ∈ ({v}ᶜ : Set W)} // x ∈ ({r}ᶜ : Set _)}) ∈ C₀.supp := by
                  have hsub : (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩).1 = ⟨⟨z, hz_nv⟩, hz_nr'⟩ :=
                    Subtype.ext (Subtype.ext hz_eq)
                  exact hsub ▸ (φ.symm ⟨⟨z, hz_nr⟩, hzC⟩).2
                have hT₀_anc : Tnode.IsAncestor ⟨w, hw⟩ ⟨z, hz_nv⟩ :=
                  Or.inr ⟨C₀, hw_nr', hz_nr', hwC₀, hzC₀,
                    isAncestor_congr (Subtype.ext (Subtype.ext (Subtype.ext hw_eq)))
                      (Subtype.ext (Subtype.ext (Subtype.ext hz_eq))) hanc₀⟩
                exact congrArg Subtype.val (hleaf ⟨z, hz_nv⟩ hT₀_anc)
        · exact huv.symm

/-- Moving a single degree-1 vertex `v` (unique neighbor `u`) down to a leaf of a VPT without
increasing `vptSum` and without destroying leaf-ness of any vertex other than `u`. -/
private theorem exists_move_leaf_down {V : Type u} [Fintype V] {G : SimpleGraph V}
    {v u : V} (huv : G.Adj u v) (hv_only : ∀ w, G.Adj v w → w = u)
    (T : VertexPartitionTree G) :
    ∃ T' : VertexPartitionTree G,
      T'.vptSum ≤ T.vptSum ∧ T'.IsLeaf v ∧
      ∀ w : V, w ≠ u → T.IsLeaf w → T'.IsLeaf w := by
  classical
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W}, Fintype.card W ≤ n →
      ∀ {v u : W}, H.Adj u v → (∀ w, H.Adj v w → w = u) →
      ∀ (T : VertexPartitionTree H),
      ∃ T' : VertexPartitionTree H,
        T'.vptSum ≤ T.vptSum ∧ T'.IsLeaf v ∧
        ∀ w : W, w ≠ u → T.IsLeaf w → T'.IsLeaf w from
    this (Fintype.card V) le_rfl huv hv_only T
  intro n
  induction n with
  | zero =>
    intro W _ H hcard v _ _ _ _
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ m ih =>
    intro W _ H hcard v u huv hv_only T
    cases T with
    | node r hconn children =>
      by_cases hvr : v = r
      · subst hvr
        let H_v := H.induce ({v}ᶜ : Set W)
        have hHv_conn : H_v.Connected := connected_induce_compl_of_deg_one hconn huv hv_only
        let C₀ : H_v.ConnectedComponent := H_v.connectedComponentMk ⟨u, huv.ne⟩
        have huniq : ∀ C : H_v.ConnectedComponent, C = C₀ := fun C =>
          C.ind fun w => ConnectedComponent.sound (hHv_conn.preconnected w ⟨u, huv.ne⟩)
        let φ : C₀.toSimpleGraph ≃g H_v :=
          { toFun := Subtype.val
            invFun := fun w => ⟨w, ConnectedComponent.sound (hHv_conn.preconnected w ⟨u, huv.ne⟩)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        let T₀ : VertexPartitionTree H_v := (children C₀).mapIso φ
        obtain ⟨T', hT'v, hT'other, hT'leafv, hT'leafother⟩ :=
          exists_insertLeaf hconn huv hv_only T₀
        refine ⟨T', ?_, hT'leafv, ?_⟩
        · have hcard_Hv : Fintype.card {w : W // w ∈ ({v}ᶜ : Set W)} = Fintype.card W - 1 := by
            have hbij : Fintype.card {w : W // w ∈ ({v}ᶜ : Set W)} =
                (Finset.univ.erase v).card := by
              refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
              · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro w hw
                exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
            rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          have hdep_le : T₀.vertexDepth ⟨u, huv.ne⟩ ≤ Fintype.card W - 1 :=
            (T₀.vertexDepth_le_card ⟨u, huv.ne⟩).trans_eq hcard_Hv
          have hsum_T' : T'.vptSum = T'.vertexDepth v + T₀.vptSum := by
            rw [VertexPartitionTree.vptSum_eq_sum, VertexPartitionTree.vptSum_eq_sum,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
            congr 1
            refine Finset.sum_bij
              (fun w hw => (⟨w, (Finset.mem_erase.mp hw).1⟩ : {x : W // x ∈ ({v}ᶜ : Set W)}))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
              (fun w hw => hT'other w (Finset.mem_erase.mp hw).1)
          let _ : Fintype H_v.ConnectedComponent := fintypeConnectedComponent H_v
          have hsum_T : (VertexPartitionTree.node v hconn children).vptSum =
              Fintype.card W + T₀.vptSum := by
            rw [VertexPartitionTree.vptSum_node,
              Finset.sum_eq_single C₀ (fun C _ hne => absurd (huniq C) hne)
                (fun h => absurd (Finset.mem_univ C₀) h)]
            let _ : Fintype C₀ := Fintype.ofFinite _
            change Fintype.card W + (children C₀).vptSum =
              Fintype.card W + ((children C₀).mapIso φ).vptSum
            rw [(children C₀).vptSum_mapIso φ]
          have hW2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨u, v, huv.ne⟩
          omega
        · intro w hwu hleaf
          by_cases hwv : w = v
          · exact hwv ▸ hT'leafv
          · apply hT'leafother w hwv hwu
            have hleaf_C₀ : (children C₀).IsLeaf (φ.symm ⟨w, hwv⟩) := by
              intro y hy
              have hT_anc : (VertexPartitionTree.node v hconn children).IsAncestor w y.1.1 :=
                Or.inr ⟨C₀, hwv, y.1.2, (φ.symm ⟨w, hwv⟩).2, y.2, hy⟩
              exact Subtype.ext (Subtype.ext (hleaf y.1.1 hT_anc))
            have h := (VertexPartitionTree.isLeaf_mapIso φ (children C₀) (φ.symm ⟨w, hwv⟩)).mpr
              hleaf_C₀
            rwa [RelIso.apply_symm_apply] at h
      · by_cases hur : u = r
        · subst hur
          refine ⟨.node u hconn children, le_rfl, ?_, fun _ _ h => h⟩
          intro z hz
          rcases hz with heq | ⟨C, hv_nu, hz_nu, hvC, hzC, _⟩
          · exact absurd heq huv.ne.symm
          · obtain ⟨p⟩ := ConnectedComponent.exact (hvC.trans hzC.symm)
            cases p with
            | nil => rfl
            | @cons _ y _ hvy _ => exact absurd (hv_only y.1 hvy) y.2
        · let H_r := H.induce ({r}ᶜ : Set W)
          let v_r : {w : W // w ∈ ({r}ᶜ : Set W)} := ⟨v, hvr⟩
          let u_r : {w : W // w ∈ ({r}ᶜ : Set W)} := ⟨u, hur⟩
          let C_v : H_r.ConnectedComponent := H_r.connectedComponentMk v_r
          have hu_in_Cv : H_r.connectedComponentMk u_r = C_v :=
            ConnectedComponent.sound (?_ : H_r.Adj u_r v_r).reachable
          · let _ : Fintype C_v := Fintype.ofFinite _
            have hCv_card : Fintype.card C_v ≤ m := by
              have hsub : (Finset.univ.image (fun x : C_v => x.1.1)) ⊆ Finset.univ.erase r := by
                intro w hw
                rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
                exact Finset.mem_erase.mpr ⟨x.1.2, Finset.mem_univ _⟩
              have hinj : Function.Injective (fun x : C_v => x.1.1) :=
                fun a b h => Subtype.ext (Subtype.ext h)
              have hle := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
                Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hle
              omega
            obtain ⟨T'_v, hT'v_sum, hT'v_leafv, hT'v_leafother⟩ :=
              ih hCv_card (v := ⟨v_r, rfl⟩) (u := ⟨u_r, hu_in_Cv⟩) huv
                (fun w hw => Subtype.ext (Subtype.ext (hv_only w.1.1 hw))) (children C_v)
            let children' : ∀ C : H_r.ConnectedComponent, VertexPartitionTree C.toSimpleGraph :=
              fun C => if hC : C = C_v then hC ▸ T'_v else children C
            let T' : VertexPartitionTree H := .node r hconn children'
            refine ⟨T', ?_, ?_, ?_⟩
            · let _ : Fintype H_r.ConnectedComponent := fintypeConnectedComponent H_r
              rw [VertexPartitionTree.vptSum_node, VertexPartitionTree.vptSum_node]
              refine Nat.add_le_add_left (Finset.sum_le_sum fun C _ => ?_) _
              by_cases hC : C = C_v
              · subst hC; simpa [children'] using hT'v_sum
              · simp [children', hC]
            · intro z hz
              rcases hz with heq | ⟨C, _, hz_nr, hvC, hzC, hanc⟩
              · exact absurd heq hvr
              · have hCeq : C = C_v := hvC.symm
                subst hCeq
                simp only [children', ↓reduceDIte] at hanc
                exact congrArg (fun x : C_v => x.1.1) (hT'v_leafv ⟨⟨z, hz_nr⟩, hzC⟩ hanc)
            · intro w hwu hleaf z hz
              rcases hz with heq | ⟨C, hw_nr, hz_nr, hwC, hzC, hanc⟩
              · exact absurd (hleaf v (Or.inl heq)) (heq ▸ hvr)
              · by_cases hC : C = C_v
                · subst hC
                  simp only [children', ↓reduceDIte] at hanc
                  have hleaf_Cv : (children C_v).IsLeaf ⟨⟨w, hw_nr⟩, hwC⟩ := fun y hy =>
                    Subtype.ext (Subtype.ext (hleaf y.1.1
                      (Or.inr ⟨C_v, hw_nr, y.1.2, hwC, y.2, hy⟩)))
                  have hw_nu' : (⟨⟨w, hw_nr⟩, hwC⟩ : C_v) ≠ ⟨u_r, hu_in_Cv⟩ :=
                    fun h => hwu (congrArg (fun x : C_v => x.1.1) h)
                  exact congrArg (fun x : C_v => x.1.1)
                    (hT'v_leafother ⟨⟨w, hw_nr⟩, hwC⟩ hw_nu' hleaf_Cv ⟨⟨z, hz_nr⟩, hzC⟩ hanc)
                · simp only [children', hC, ↓reduceDIte] at hanc
                  exact hleaf z (Or.inr ⟨C, hw_nr, hz_nr, hwC, hzC, hanc⟩)
          · exact huv

/-! ### VPT-Sum Leaf-Last Theorem and Spine-Vertex Recurrence (`main.tex:588-593`) -/

/-- **VPT-sum leaf-last lemma** (`main.tex:588-593`):
every finite tree `G` on at least `3` vertices admits an optimal vertex-partition tree `T*`
(attaining `vptSum G`) in which every leaf of `G` is also a leaf of `T*`. -/
theorem exists_optimal_vpt_leaves_are_leaves {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V) :
    ∃ T : VertexPartitionTree G, T.vptSum = vptSum G ∧ ∀ v ∈ treeLeaves G, T.IsLeaf v := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_vptSum_eq hTree.connected
  suffices ∀ (k : ℕ) (T : VertexPartitionTree G),
      T.vptSum = vptSum G →
      ((treeLeaves G).filter fun v => ¬ T.IsLeaf v).card ≤ k →
      ∃ T' : VertexPartitionTree G, T'.vptSum = vptSum G ∧ ∀ v ∈ treeLeaves G, T'.IsLeaf v from
    this ((treeLeaves G).filter fun v => ¬ T₀.IsLeaf v).card T₀ hT₀ le_rfl
  intro k
  induction k with
  | zero =>
    intro T hT hk
    refine ⟨T, hT, fun v hv => ?_⟩
    by_contra hnot
    have hmem : v ∈ (treeLeaves G).filter (fun w => ¬ T.IsLeaf w) :=
      Finset.mem_filter.mpr ⟨hv, hnot⟩
    have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  | succ m ih =>
    intro T hT hk
    by_cases hemp : ((treeLeaves G).filter fun v => ¬ T.IsLeaf v) = ∅
    · refine ⟨T, hT, fun v hv => ?_⟩
      by_contra hnot
      have hmem : v ∈ (treeLeaves G).filter (fun w => ¬ T.IsLeaf w) :=
        Finset.mem_filter.mpr ⟨hv, hnot⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty v hmem
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      rcases Finset.mem_filter.mp hv with ⟨hv_leaf, hv_notT⟩
      obtain ⟨u, huv, hv_only, _, hu_sp⟩ :=
        exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hv_leaf
      obtain ⟨T', hT'_le, hT'_leafv, hT'_keep⟩ := exists_move_leaf_down huv hv_only T
      have hT'_eq : T'.vptSum = vptSum G := le_antisymm (hT'_le.trans_eq hT) (vptSum_le T')
      have hsub : ((treeLeaves G).filter fun w => ¬ T'.IsLeaf w) ⊆
          ((treeLeaves G).filter fun w => ¬ T.IsLeaf w).erase v := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hw_leaf, hw_notT'⟩
        refine Finset.mem_erase.mpr ⟨fun h => hw_notT' (h ▸ hT'_leafv),
          Finset.mem_filter.mpr ⟨hw_leaf, fun hwT => hw_notT' (hT'_keep w ?_ hwT)⟩⟩
        intro hwu
        rw [hwu] at hw_leaf
        exact (mem_spineVertices_iff.mp hu_sp) hw_leaf
      have hcard_lt : ((treeLeaves G).filter fun w => ¬ T'.IsLeaf w).card ≤ m := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv] at hle
        omega
      exact ih T' hT'_eq hcard_lt

/-- **Recursive characterization of `VPT-sum` over spine vertices** (`main.tex:588-593`):
for any finite tree `G` on at least `3` vertices,
`VPT-sum(G) = min_{v ∈ V(G \ L(G))} (n(G) + ∑_{C ∈ cc(G - v)} VPT-sum(C))`. -/
theorem vptSum_eq_inf_spine {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V) :
    vptSum G =
      (spineVertices G).inf' (spineVertices_nonempty_of_isTree hTree hcard) (fun v : V =>
        have : Fintype (G.induce ({v}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
        Fintype.card V + ∑ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
          (have : Fintype C := by classical exact Fintype.ofFinite _
           vptSum C.toSimpleGraph)) := by
  classical
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun v _ => ?_
    rw [vptSum_eq_rec hTree.connected]
    exact Finset.inf'_le _ (Finset.mem_univ v)
  · obtain ⟨T, hT, hleaves⟩ := exists_optimal_vpt_leaves_are_leaves hTree hcard
    cases T with
    | node r hconn children =>
      have hr_notleaf : ¬ (VertexPartitionTree.node r hconn children).IsLeaf r :=
        VertexPartitionTree.not_isLeaf_root r hconn children (by omega)
      have hr_sp : r ∈ spineVertices G :=
        mem_spineVertices_iff.mpr fun hrL => hr_notleaf (hleaves r hrL)
      let _ : Fintype (G.induce ({r}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
      calc (spineVertices G).inf' _ _
          ≤ Fintype.card V + ∑ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
              (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph) :=
            Finset.inf'_le _ hr_sp
        _ ≤ Fintype.card V + ∑ C : (G.induce ({r}ᶜ : Set V)).ConnectedComponent,
              (have : Fintype C := Fintype.ofFinite _; (children C).vptSum) := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun C _ => ?_) _
            let _ : Fintype C := Fintype.ofFinite _
            exact vptSum_le (children C)
        _ = (VertexPartitionTree.node r hconn children).vptSum :=
            (VertexPartitionTree.vptSum_node r hconn children).symm
        _ = vptSum G := hT

end Papers.arxiv_2105_12093

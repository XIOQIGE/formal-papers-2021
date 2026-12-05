module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Sanitt, John Talbot, "The density
   Tur\'an problem for hypergraphs", arXiv:2108.13709, https://arxiv.org/abs/2108.13709.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Component
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2108_13709.Defs

/-!
# Skeleton Graph and Skeleton Trees (`arXiv:2108.13709`)

Formalization of the `2`-uniform skeleton graph `H_2 = H.toHypergraph.primalGraph`, connected
non-regularity degree bounds (`two_le_maxDegree_of_connected_not_regular`), and finite trees
`SkeletonTree H` embedded in `H_2` together with leaf deletion (`eraseLeaf`), hyperedge gluing
(`glueEdge`, denoted `T ⊕_v f` in the paper), and smallest-leaf selection (`minLeaf`) from
Section `proof:sec` (lines 307–340) of Adam Sanitt and John Talbot, *"The density Turán problem
for hypergraphs"* (`arXiv:2108.13709`).

## Main declarations

- **Skeleton graph**: `Papers.arxiv_2108_13709.skeletonGraph`,
  `Papers.arxiv_2108_13709.skeletonGraph_eq_primalGraph`,
  `Papers.arxiv_2108_13709.skeletonGraph_adj`,
  `Papers.arxiv_2108_13709.skeletonGraph_connected`,
  `Papers.arxiv_2108_13709.two_le_maxDegree_of_connected_not_regular`.
- **Skeleton trees**: `Papers.arxiv_2108_13709.SkeletonTree`,
  `Papers.arxiv_2108_13709.SkeletonTree.ofConnected`,
  `Papers.arxiv_2108_13709.SkeletonTree.leaves`,
  `Papers.arxiv_2108_13709.SkeletonTree.eraseLeaf`,
  `Papers.arxiv_2108_13709.SkeletonTree.glueEdge`,
  `Papers.arxiv_2108_13709.SkeletonTree.minLeaf`.

## Source correspondence

- `arxiv.tex`:
  - Section `proof:sec` (lines 307–314): `skeletonGraph`, `skeletonGraph_connected`,
    `two_le_maxDegree_of_connected_not_regular`, `SkeletonTree.ofConnected`.
  - Section `proof:sec` (lines 309, 326–340): `SkeletonTree.leaves`, `SkeletonTree.minLeaf`,
    `SkeletonTree.eraseLeaf`, `SkeletonTree.glueEdge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

/-! ### Skeleton graph -/

section SkeletonGraph

variable {k : ℕ} {V : Type*}

/-- The **skeleton graph** `H_2` of a uniform hypergraph `H`: the Gaifman primal `2`-section
`H.toHypergraph.primalGraph`. -/
def skeletonGraph (H : UniformHypergraph k V) : SimpleGraph V :=
  H.toHypergraph.primalGraph

/-- Unfolding of `skeletonGraph H` as the canonical primal graph `H.toHypergraph.primalGraph`. -/
lemma skeletonGraph_eq_primalGraph (H : UniformHypergraph k V) :
    skeletonGraph H = H.toHypergraph.primalGraph := by rfl

/-- Adjacency characterization in `skeletonGraph H`: distinct vertices `u ≠ v` sharing a
hyperedge of `H`. -/
@[simp, grind =]
theorem skeletonGraph_adj {H : UniformHypergraph k V} {u v : V} :
    (skeletonGraph H).Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := by
  rw [skeletonGraph_eq_primalGraph, Hypergraph.primalGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨e, he, hu, hv⟩; rw [toHypergraph_edgeSet] at he
    rcases he with ⟨f, hf, rfl⟩; exact ⟨f, hf, hu, hv⟩
  · rintro ⟨f, hf, hu, hv⟩; exact ⟨(f : Set V), coe_mem_toHypergraph_edgeSet.mpr hf, hu, hv⟩

/-- If `H.toHypergraph` is connected, then `skeletonGraph H` is a connected simple graph. -/
theorem skeletonGraph_connected {H : UniformHypergraph k V} (hconn : H.toHypergraph.IsConnected) :
    (skeletonGraph H).Connected := by
  rw [skeletonGraph_eq_primalGraph]
  have : Nonempty V := let ⟨v, _⟩ := hconn.1; ⟨v⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : H.toHypergraph.VertReachable u v :=
    hconn.2 (H.toHypergraph_vertexSet ▸ Set.mem_univ u)
      (H.toHypergraph_vertexSet ▸ Set.mem_univ v)
  have hind : (H.toHypergraph.primalGraph.induce H.toHypergraph.vertexSet).Reachable
      ⟨u, H.toHypergraph_vertexSet ▸ Set.mem_univ u⟩
      ⟨v, H.toHypergraph_vertexSet ▸ Set.mem_univ v⟩ :=
    Hypergraph.primalGraph_induce_reachable_iff.mpr hreach
  exact hind.map (SimpleGraph.Embedding.induce _).toHom

/-- A connected `k`-uniform hypergraph (`2 ≤ k`) that is not `Δ`-regular has `2 ≤ Δ`, `2 ≤ |V|`,
and at least one hyperedge. -/
theorem two_le_maxDegree_of_connected_not_regular [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 2 ≤ k) (hconn : H.toHypergraph.IsConnected)
    (hnotreg : ∃ v₀ : V, H.degree v₀ < H.maxDegree) :
    2 ≤ H.maxDegree ∧ 2 ≤ Fintype.card V ∧ H.edges.Nonempty := by
  rcases hnotreg with ⟨v₀, hv₀⟩
  have hΔ_pos : 0 < H.maxDegree := Nat.lt_of_le_of_lt (Nat.zero_le _) hv₀
  have hmax_mem : H.maxDegree ∈ Finset.univ.image H.degree :=
    maxDegree_def H ▸ Finset.max'_mem _ (Finset.univ_nonempty.image H.degree)
  rcases Finset.mem_image.mp hmax_mem with ⟨v₁, -, hv₁⟩
  have hdeg₁ : 0 < H.degree v₁ := hv₁.symm ▸ hΔ_pos
  rw [degree_def, Finset.card_pos] at hdeg₁
  rcases hdeg₁ with ⟨e₁, he₁⟩
  rcases mem_incEdges_iff.mp he₁ with ⟨he₁H, -⟩
  have hk_le_card : 2 ≤ Fintype.card V := by
    rw [← H.edge_card e₁ he₁H] at hk; exact hk.trans (Finset.card_le_univ e₁)
  refine ⟨?_, hk_le_card, ⟨e₁, he₁H⟩⟩
  by_contra hlt
  have hΔ_eq : H.maxDegree = 1 := by omega
  have hv₀_zero : H.degree v₀ = 0 := by omega
  have hv₀_ne_v₁ : v₀ ≠ v₁ := fun hEq ↦ by subst hEq; omega
  obtain ⟨w⟩ := (skeletonGraph_connected hconn) v₀ v₁
  have hadj : (skeletonGraph H).Adj v₀ w.snd :=
    w.adj_snd (SimpleGraph.Walk.not_nil_of_ne hv₀_ne_v₁)
  rcases skeletonGraph_adj.mp hadj with ⟨-, e₀, he₀, hv₀e, -⟩
  have hpos : 0 < H.degree v₀ :=
    degree_def H v₀ ▸ Finset.card_pos.mpr ⟨e₀, mem_incEdges_iff.mpr ⟨he₀, hv₀e⟩⟩
  omega

end SkeletonGraph

/-! ### Skeleton trees -/

section SkeletonTree

variable {k : ℕ} {V : Type*}

/-- A tree subgraph `T` inside the skeleton graph `H_2` on a finite nonempty subset `verts ⊆ V`.
-/
structure SkeletonTree (H : UniformHypergraph k V) where
  /-- The finite vertex set of the skeleton tree. -/
  verts : Finset V
  /-- The tree graph structure on `verts`. -/
  graph : SimpleGraph verts
  /-- Witness that `graph` is a tree (connected and acyclic). -/
  isTree : graph.IsTree
  /-- Every edge of `graph` projects to an edge of `skeletonGraph H`. -/
  le_primal : ∀ ⦃u v : verts⦄, graph.Adj u v → (skeletonGraph H).Adj u.1 v.1

namespace SkeletonTree

variable {H : UniformHypergraph k V}

/-- Every `SkeletonTree` has a nonempty vertex set. -/
theorem nonempty_verts (T : SkeletonTree H) : T.verts.Nonempty :=
  let ⟨v⟩ := T.isTree.connected.nonempty; ⟨v.1, v.2⟩

/-- Every `SkeletonTree` has at least one vertex. -/
theorem one_le_card_verts (T : SkeletonTree H) : 1 ≤ #T.verts :=
  Finset.card_pos.mpr T.nonempty_verts

/-- Any spanning tree of `skeletonGraph H` yields a `SkeletonTree` with `verts = Finset.univ`
when `H.toHypergraph` is connected. -/
noncomputable def ofConnected [Fintype V] (H : UniformHypergraph k V)
    (hconn : H.toHypergraph.IsConnected) : SkeletonTree H :=
  let h := (skeletonGraph_connected hconn).exists_isTree_le
  let T₀ := h.choose
  let hspec := h.choose_spec
  let emb : (Finset.univ : Finset V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let iso : T₀.comap emb ≃g T₀ :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  { verts := Finset.univ, graph := T₀.comap emb
    isTree := iso.isTree_iff.mpr hspec.2, le_primal := fun _ _ huv ↦ hspec.1 huv }

/-- The spanning tree `SkeletonTree.ofConnected H hconn` covers all vertices of `V`. -/
@[simp]
theorem ofConnected_verts [Fintype V] (H : UniformHypergraph k V)
    (hconn : H.toHypergraph.IsConnected) : (ofConnected H hconn).verts = Finset.univ := by rfl

/-- The **leaves** of a `SkeletonTree`: vertices `v ∈ T.verts` whose neighborhood in `T.graph`
has cardinality at most `1` (degree `0` when `#T.verts = 1`, degree `1` when `2 ≤ #T.verts`). -/
noncomputable def leaves (T : SkeletonTree H) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ hv : v ∈ T.verts, (T.graph.neighborSet ⟨v, hv⟩).ncard ≤ 1)
    (Classical.decPred _) T.verts

/-- Definitional unfolding of `T.leaves`. -/
lemma leaves_def (T : SkeletonTree H) :
    T.leaves = @Finset.filter V
      (fun v ↦ ∃ hv : v ∈ T.verts, (T.graph.neighborSet ⟨v, hv⟩).ncard ≤ 1)
      (Classical.decPred _) T.verts := by rfl

/-- Membership characterization for `T.leaves`. -/
@[simp, grind =]
theorem mem_leaves_iff {T : SkeletonTree H} {v : V} :
    v ∈ T.leaves ↔ ∃ hv : v ∈ T.verts, (T.graph.neighborSet ⟨v, hv⟩).ncard ≤ 1 := by
  rw [leaves_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every leaf of `T` lies in `T.verts`. -/
theorem leaves_subset_verts (T : SkeletonTree H) : T.leaves ⊆ T.verts :=
  fun _ hv ↦ (mem_leaves_iff.mp hv).1

private lemma two_le_card_iff_nontrivial (s : Finset V) : 2 ≤ #s ↔ Nontrivial s := by
  constructor
  · intro h; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun hEq ↦ hab (congrArg Subtype.val hEq)⟩⟩
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩⟩
    exact Finset.one_lt_card.mpr ⟨a, ha, b, hb, fun hEq ↦ hab (Subtype.ext hEq)⟩

/-- Every `SkeletonTree` with at least two vertices has at least two distinct leaves. -/
theorem exists_ne_mem_leaves_of_two_le_card (T : SkeletonTree H) (h2 : 2 ≤ #T.verts) :
    ∃ u ∈ T.leaves, ∃ v ∈ T.leaves, u ≠ v := by
  classical
  have hnt : Nontrivial T.verts := (two_le_card_iff_nontrivial T.verts).mp h2
  obtain ⟨u, v, huv, hu, hv⟩ := T.isTree.exists_ne_and_degree_eq_one
  refine ⟨u.1, mem_leaves_iff.mpr ⟨u.2, ?_⟩, v.1, mem_leaves_iff.mpr ⟨v.2, ?_⟩,
    fun hEq ↦ huv (Subtype.ext hEq)⟩
  · simpa [SimpleGraph.ncard_neighborSet] using hu.le
  · simpa [SimpleGraph.ncard_neighborSet] using hv.le

/-- Every `SkeletonTree` has at least one leaf. -/
theorem leaves_nonempty (T : SkeletonTree H) : T.leaves.Nonempty := by
  classical
  by_cases h2 : 2 ≤ #T.verts
  · obtain ⟨u, hu, -⟩ := T.exists_ne_mem_leaves_of_two_le_card h2; exact ⟨u, hu⟩
  · obtain ⟨v, hv⟩ := T.nonempty_verts
    have hcard : #T.verts = 1 := Nat.le_antisymm (by omega) T.one_le_card_verts
    have hsub : Subsingleton T.verts :=
      ⟨fun a b ↦ Subtype.ext ((Finset.card_le_one.mp hcard.le) a.1 a.2 b.1 b.2)⟩
    refine ⟨v, mem_leaves_iff.mpr ⟨hv, ?_⟩⟩
    have hdeg := SimpleGraph.degree_eq_zero_of_subsingleton (G := T.graph) ⟨v, hv⟩
    simp

/-- In a `SkeletonTree` with at least two vertices, every leaf has neighborhood cardinality `1`.
-/
theorem ncard_neighborSet_eq_one_of_mem_leaves {T : SkeletonTree H} (h2 : 2 ≤ #T.verts)
    {v : V} (hv : v ∈ T.verts) (hleaf : v ∈ T.leaves) :
    (T.graph.neighborSet ⟨v, hv⟩).ncard = 1 := by
  classical
  have hnt : Nontrivial T.verts := (two_le_card_iff_nontrivial T.verts).mp h2
  have hge : 1 ≤ T.graph.degree ⟨v, hv⟩ :=
    T.isTree.minDegree_eq_one_of_nontrivial ▸ T.graph.minDegree_le_degree ⟨v, hv⟩
  have hle : (T.graph.neighborSet ⟨v, hv⟩).ncard ≤ 1 := (mem_leaves_iff.mp hleaf).2
  rw [SimpleGraph.ncard_neighborSet] at hle ⊢; omega

/-- In a `SkeletonTree` with at least two vertices, every leaf has a unique neighbor in
`T.graph`. -/
theorem existsUnique_adj_of_mem_leaves {T : SkeletonTree H} (h2 : 2 ≤ #T.verts) {v : V}
    (hv : v ∈ T.verts) (hleaf : v ∈ T.leaves) : ∃! p : T.verts, T.graph.Adj ⟨v, hv⟩ p := by
  classical
  have hdeg : T.graph.degree ⟨v, hv⟩ = 1 := by
    simpa [SimpleGraph.ncard_neighborSet] using ncard_neighborSet_eq_one_of_mem_leaves h2 hv hleaf
  exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg

private lemma eraseLeaf_isTree [DecidableEq V] {T : SkeletonTree H} {v : V} (hv : v ∈ T.verts)
    (hdeg1 : (T.graph.neighborSet ⟨v, hv⟩).ncard = 1) :
    let s : Set T.verts := ({⟨v, hv⟩} : Set T.verts)ᶜ
    let e : (T.verts.erase v : Finset V) ≃ s :=
      { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
          fun hEq ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hEq)⟩
        invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr
          ⟨fun hEq ↦ y.2 (Subtype.ext hEq), y.1.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    ((T.graph.induce s).comap e).IsTree := by
  classical
  have hdeg : T.graph.degree ⟨v, hv⟩ = 1 := by simpa [SimpleGraph.ncard_neighborSet] using hdeg1
  let s : Set T.verts := ({⟨v, hv⟩} : Set T.verts)ᶜ
  let e : (T.verts.erase v : Finset V) ≃ s :=
    { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
        fun hEq ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hEq)⟩
      invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨fun hEq ↦ y.2 (Subtype.ext hEq), y.1.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let iso : (T.graph.induce s).comap e ≃g T.graph.induce s :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact iso.isTree_iff.mpr
    ⟨T.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg, T.isTree.isAcyclic.induce s⟩

/-- Deleting a degree-`1` leaf `v` from `T` when `2 ≤ #T.verts` (falling back to `T` otherwise).
-/
noncomputable def eraseLeaf [DecidableEq V] (T : SkeletonTree H) (v : V) : SkeletonTree H :=
  @dite _ (∃ hv : v ∈ T.verts, 2 ≤ #T.verts ∧ (T.graph.neighborSet ⟨v, hv⟩).ncard = 1)
    (Classical.propDecidable _)
    (fun h ↦
      let s : Set T.verts := ({⟨v, h.1⟩} : Set T.verts)ᶜ
      let e : (T.verts.erase v : Finset V) ≃ s :=
        { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
            fun hEq ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hEq)⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr
            ⟨fun hEq ↦ y.2 (Subtype.ext hEq), y.1.2⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      { verts := T.verts.erase v, graph := (T.graph.induce s).comap e
        isTree := eraseLeaf_isTree h.1 h.2.2
        le_primal := fun _ _ huv ↦ T.le_primal huv })
    (fun _ ↦ T)

/-- Erasing a leaf `v ∈ T.leaves` from a tree with `2 ≤ #T.verts` removes `v` from `T.verts`.
-/
theorem eraseLeaf_verts_of_mem_leaves [DecidableEq V] {T : SkeletonTree H} (h2 : 2 ≤ #T.verts)
    {v : V} (hv : v ∈ T.leaves) : (T.eraseLeaf v).verts = T.verts.erase v := by
  have hv_mem : v ∈ T.verts := T.leaves_subset_verts hv
  have hcond : ∃ hv' : v ∈ T.verts, 2 ≤ #T.verts ∧ (T.graph.neighborSet ⟨v, hv'⟩).ncard = 1 :=
    ⟨hv_mem, h2, ncard_neighborSet_eq_one_of_mem_leaves h2 hv_mem hv⟩
  rw [eraseLeaf, dite_eq_left_of_eq_true (eq_true hcond)]

/-- Any vertex `w ∈ T.verts` with `w ≠ v` remains in `(T.eraseLeaf v).verts`. -/
theorem mem_eraseLeaf_verts_of_ne [DecidableEq V] {T : SkeletonTree H} {v w : V}
    (hw : w ∈ T.verts) (hne : w ≠ v) : w ∈ (T.eraseLeaf v).verts := by
  dsimp only [eraseLeaf]
  split_ifs
  · exact Finset.mem_erase.mpr ⟨hne, hw⟩
  · exact hw

private def glueGraph [DecidableEq V] (T : SkeletonTree H) (v : V) (e : Finset V) :
    SimpleGraph (T.verts ∪ e.erase v : Finset V) where
  Adj x y :=
    (∃ (hx : x.1 ∈ T.verts) (hy : y.1 ∈ T.verts), T.graph.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (x.1 = v ∧ y.1 ∈ e.erase v) ∨ (y.1 = v ∧ x.1 ∈ e.erase v)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hx, hy, hadj⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact Or.inr (Or.inl ⟨hy, hx⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hx, _, hadj⟩ | ⟨hx, hxmem⟩ | ⟨hx, hxmem⟩
    · exact T.graph.loopless.irrefl ⟨x.1, hx⟩ hadj
    · rw [hx] at hxmem; exact Finset.notMem_erase v e hxmem
    · rw [hx] at hxmem; exact Finset.notMem_erase v e hxmem⟩

private lemma glueGraph_isTree [DecidableEq V] {T : SkeletonTree H} {v : V} {e : Finset V}
    (hv : v ∈ T.verts) (hdisj : Disjoint (e.erase v) T.verts) :
    (glueGraph T v e).IsTree := by
  classical
  let V' := T.verts ∪ e.erase v
  let G' := glueGraph T v e
  let v' : V' := ⟨v, Finset.mem_union_left _ hv⟩
  have : Nonempty V' := ⟨v'⟩
  let φ : T.graph →g G' :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_union_left _ x.2⟩
      map_rel' := fun {a b} hab ↦ Or.inl ⟨a.2, b.2, hab⟩ }
  have hconn : G'.Connected := ⟨fun x y ↦ by
    have reach_v' : ∀ z : V', G'.Reachable z v' := fun z ↦ by
      rcases Finset.mem_union.mp z.2 with hzT | hzE
      · exact (T.isTree.connected ⟨z.1, hzT⟩ ⟨v, hv⟩).map φ
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, hzE⟩))
    exact (reach_v' x).trans (reach_v' y).symm⟩
  let ιT : T.verts ↪ V' := ⟨fun x ↦ ⟨x.1, Finset.mem_union_left _ x.2⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : V' → V) h)⟩
  let embT : Sym2 T.verts ↪ Sym2 V' := ιT.sym2Map
  let embE : (e.erase v : Finset V) ↪ Sym2 V' :=
    ⟨fun w ↦ s(v', ⟨w.1, Finset.mem_union_right _ w.2⟩), fun w₁ w₂ hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨_, hw⟩ | ⟨hvw, _⟩
      · exact Subtype.ext (congrArg (Subtype.val : V' → V) hw)
      · have hvw' : v = w₂.1 := congrArg (Subtype.val : V' → V) hvw
        have hv_mem : w₂.1 ∈ e.erase v := w₂.2
        rw [← hvw'] at hv_mem
        exact False.elim (Finset.notMem_erase v e hv_mem)⟩
  have hedge_eq : G'.edgeFinset =
      T.graph.edgeFinset.map embT ∪ (Finset.univ : Finset (e.erase v)).map embE := by
    ext ⟨x, y⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_map, Finset.mem_univ, true_and, Sym2.exists]
    constructor
    · rintro (⟨hx, hy, hadj⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩)
      · exact Or.inl ⟨⟨x.1, hx⟩, ⟨y.1, hy⟩, hadj, rfl⟩
      · have hx' : x = v' := Subtype.ext hx; subst hx'
        exact Or.inr ⟨⟨y.1, hy⟩, rfl⟩
      · have hy' : y = v' := Subtype.ext hy; subst hy'
        exact Or.inr ⟨⟨x.1, hx⟩, Sym2.eq_swap⟩
    · rintro (⟨a, b, hab, hEq⟩ | ⟨w, hEq⟩)
      · rcases Sym2.eq_iff.mp (hEq : s(ιT a, ιT b) = s(x, y)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨a.2, b.2, hab⟩
        · exact Or.inl ⟨b.2, a.2, hab.symm⟩
      · rcases Sym2.eq_iff.mp (hEq : s(v', ⟨w.1, Finset.mem_union_right _ w.2⟩) = s(x, y)) with
            ⟨hvx, hwy⟩ | ⟨hvy, hwx⟩
        · exact Or.inr (Or.inl ⟨congrArg Subtype.val hvx.symm, (congrArg Subtype.val hwy) ▸ w.2⟩)
        · exact Or.inr (Or.inr ⟨congrArg Subtype.val hvy.symm, (congrArg Subtype.val hwx) ▸ w.2⟩)
  have hdisj_edge : Disjoint (T.graph.edgeFinset.map embT)
      ((Finset.univ : Finset (e.erase v)).map embE) := by
    rw [Finset.disjoint_left]
    intro s hsT hsE
    rcases Finset.mem_map.mp hsT with ⟨⟨a, b⟩, _, rfl⟩
    rcases Finset.mem_map.mp hsE with ⟨w, -, hEq⟩
    have hmem : (⟨w.1, Finset.mem_union_right _ w.2⟩ : V') ∈ embE w :=
      Sym2.mem_mk_right _ _
    rw [hEq] at hmem
    change (⟨w.1, Finset.mem_union_right _ w.2⟩ : V') ∈ s(ιT a, ιT b) at hmem
    rcases Sym2.mem_iff.mp hmem with hwa | hwb
    · exact Finset.disjoint_left.mp hdisj w.2 ((congrArg Subtype.val hwa) ▸ a.2)
    · exact Finset.disjoint_left.mp hdisj w.2 ((congrArg Subtype.val hwb) ▸ b.2)
  have hcard_edge : #G'.edgeFinset = #T.graph.edgeFinset + #(e.erase v) := by
    rw [hedge_eq, Finset.card_union_of_disjoint hdisj_edge, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_coe]
  have hcard_verts : Fintype.card V' = #T.verts + #(e.erase v) := by
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj.symm]
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  have hT_card := T.isTree.card_edgeFinset
  rw [Fintype.card_coe] at hT_card
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, hcard_edge,
    Nat.card_eq_fintype_card, hcard_verts]
  omega

/-- Gluing a hyperedge `e` onto `T` at vertex `v` (`T ⊕_v e`), attaching each vertex in
`e.erase v` as a new leaf adjacent only to `v` (falling back to `T` when the preconditions fail).
-/
noncomputable def glueEdge [DecidableEq V] (T : SkeletonTree H) (v : V) (e : Finset V) :
    SkeletonTree H :=
  @dite _ (v ∈ T.verts ∧ Disjoint (e.erase v) T.verts ∧
      ∀ w ∈ e.erase v, (skeletonGraph H).Adj v w)
    (Classical.propDecidable _)
    (fun h ↦
      { verts := T.verts ∪ e.erase v
        graph := glueGraph T v e
        isTree := glueGraph_isTree h.1 h.2.1
        le_primal := fun x y hxy ↦ by
          rcases hxy with ⟨hx, hy, hadj⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
          · exact T.le_primal hadj
          · rw [hx]; exact h.2.2 y.1 hy
          · rw [hy]; exact (h.2.2 x.1 hx).symm })
    (fun _ ↦ T)

/-- Gluing a hyperedge never removes vertices from `T.verts`. -/
theorem verts_subset_glueEdge [DecidableEq V] (T : SkeletonTree H) (v : V) (e : Finset V) :
    T.verts ⊆ (T.glueEdge v e).verts := by
  dsimp only [glueEdge]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.rfl

/-- When `v ∈ T.verts`, `v ∈ e ∈ H.edges`, and `e.erase v` is disjoint from `T.verts`,
`(T.glueEdge v e).verts = T.verts ∪ e`. -/
theorem glueEdge_verts_eq [DecidableEq V] {T : SkeletonTree H} {v : V} {e : Finset V}
    (hvT : v ∈ T.verts) (hve : v ∈ e) (heH : e ∈ H.edges) (hdisj : Disjoint (e.erase v) T.verts) :
    (T.glueEdge v e).verts = T.verts ∪ e := by
  have hadj : ∀ w ∈ e.erase v, (skeletonGraph H).Adj v w := fun w hw ↦
    skeletonGraph_adj.mpr ⟨(Finset.mem_erase.mp hw).1.symm, e, heH, hve,
      Finset.mem_of_mem_erase hw⟩
  dsimp only [glueEdge]
  split_ifs with h
  · ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    exact ⟨fun h ↦ h.elim Or.inl fun hx ↦ Or.inr hx.2, fun hx ↦ by
      rcases hx with hxT | hxe
      · exact Or.inl hxT
      · by_cases hxv : x = v
        · exact Or.inl (hxv ▸ hvT)
        · exact Or.inr ⟨hxv, hxe⟩⟩
  · exact False.elim (h ⟨hvT, hdisj, hadj⟩)

section MinLeaf

variable [LinearOrder V]

/-- The **smallest leaf** `minleaf(T)` of a `SkeletonTree` with respect to `[LinearOrder V]`. -/
noncomputable def minLeaf (T : SkeletonTree H) : V := T.leaves.min' T.leaves_nonempty

/-- Definitional unfolding of `T.minLeaf`. -/
lemma minLeaf_def (T : SkeletonTree H) : T.minLeaf = T.leaves.min' T.leaves_nonempty := by rfl

/-- `T.minLeaf` belongs to `T.leaves`. -/
theorem minLeaf_mem_leaves (T : SkeletonTree H) : T.minLeaf ∈ T.leaves :=
  Finset.min'_mem T.leaves T.leaves_nonempty

/-- `T.minLeaf` belongs to `T.verts`. -/
theorem minLeaf_mem_verts (T : SkeletonTree H) : T.minLeaf ∈ T.verts :=
  T.leaves_subset_verts T.minLeaf_mem_leaves

/-- If `top : V` is the maximum element of `V` and `2 ≤ #T.verts`, then `T.minLeaf ≠ top`. -/
theorem minLeaf_ne_top_of_two_le_card {T : SkeletonTree H} {top : V}
    (htop : ∀ v : V, v ≤ top) (h2 : 2 ≤ #T.verts) : T.minLeaf ≠ top := by
  obtain ⟨u, hu, v, hv, huv⟩ := T.exists_ne_mem_leaves_of_two_le_card h2
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · exact ne_of_lt (lt_of_le_of_lt (Finset.min'_le T.leaves u hu) (lt_of_lt_of_le hlt (htop v)))
  · exact ne_of_lt (lt_of_le_of_lt (Finset.min'_le T.leaves v hv) (lt_of_lt_of_le hlt (htop u)))

/-- If `#T.verts = 1` and `top ∈ T.verts`, then `T.verts = {top}` and `T.minLeaf = top`. -/
theorem minLeaf_eq_of_card_verts_eq_one {T : SkeletonTree H} {top : V} (htop : top ∈ T.verts)
    (h1 : #T.verts = 1) : T.minLeaf = top :=
  (Finset.card_le_one.mp h1.le) T.minLeaf T.minLeaf_mem_verts top htop

end MinLeaf

end SkeletonTree

end SkeletonTree

end Papers.arxiv_2108_13709

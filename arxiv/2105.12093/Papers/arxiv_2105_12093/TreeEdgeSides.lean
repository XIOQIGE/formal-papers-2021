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
public import Papers.arxiv_2105_12093.Rotation
public import Papers.arxiv_2105_12093.TreeStructure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# Edge-Deletion Subtrees, Restriction Depth Bounds, and Lemma `lemma:minless`

This module provides the tree edge-deletion partition API (`edgeSide`), binary-tree restriction
depth bounds (`restrict_spec`, `dcCost_eq_sum_depth_of_cut_eq_one`), subgraph monotonicity of
`DC-value` on trees (`dcValue_induce_le_dcValue`, `main.tex:700`), and Lemma `lemma:minless`
(`main.tex:607-626`) of `arXiv:2105.12093` under standard Lean axioms.

## Main definitions

* `edgeSide G u v`: the vertex set of the connected component of `G.deleteEdges {s(u, v)}`
  containing `u`.
* `liftBinTree`: lifts a `BinTree V` supported in `S` to a `BinTree (S : Set V)`.
* `edgeSideInduceIso`: canonical graph isomorphism between a side of `s(u, v)` inside `G.induce Y`
  and `G.induce (edgeSide G u v ∩ Y)`.

## Main results

* `cutMaxCompSize_eq_max_edgeSide`: in a tree `G`, `cutMaxCompSize G s(u, v)` equals
  `max |edgeSide G u v| |edgeSide G v u|`.
* `dcValue_induce_le_dcValue`: subgraph monotonicity `DC-value(G[S]) ≤ DC-value(G)` on trees.
* `dcValue_edgeSide_add_min_le`: Lemma (`lemma:minless`, `main.tex:607-626`),
  `DC-value(G_u) + DC-value(G_v) + min(|G_u|, |G_v|) ≤ DC-value(G)`.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

/-! ### Edge-Deletion Sides in a Tree -/

/-- The vertex set of the component of `G.deleteEdges {s(u, v)}` containing `u`. -/
noncomputable def edgeSide {V : Type u} [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => (G.deleteEdges {s(u, v)}).Reachable u w

/-- Membership characterization for `edgeSide`. -/
theorem mem_edgeSide_iff {V : Type u} [Fintype V] {G : SimpleGraph V} {u v w : V} :
    w ∈ edgeSide G u v ↔ (G.deleteEdges {s(u, v)}).Reachable u w := by
  classical
  simp [edgeSide]

/-- `u` always lies in `edgeSide G u v`. -/
theorem self_mem_edgeSide {V : Type u} [Fintype V] (G : SimpleGraph V) (u v : V) :
    u ∈ edgeSide G u v :=
  mem_edgeSide_iff.mpr (Reachable.refl u)

/-- `edgeSide G u v` is always nonempty. -/
theorem edgeSide_nonempty {V : Type u} [Fintype V] (G : SimpleGraph V) (u v : V) :
    (edgeSide G u v).Nonempty :=
  ⟨u, self_mem_edgeSide G u v⟩

/-- In a tree `G`, deleting edge `s(u, v)` disconnects `u` from `v`. -/
theorem not_reachable_deleteEdge_of_isTree {V : Type u} {G : SimpleGraph V} (hTree : G.IsTree)
    {u v : V} (huv : G.Adj u v) : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := by
  classical
  rintro ⟨p⟩
  let q := p.toPath
  have hsub : G.deleteEdges {s(u, v)} ≤ G := deleteEdges_le _
  let qG : G.Walk u v := q.1.map (Hom.ofLE hsub)
  have hqG_path : qG.IsPath := q.2.map (fun _ _ h => h)
  have hedge_path : (Walk.cons huv Walk.nil).IsPath := by
    rw [Walk.isPath_def]; simp [huv.ne]
  have heq : qG = Walk.cons huv Walk.nil := (hTree.existsUnique_path u v).unique hqG_path hedge_path
  have hmem : s(u, v) ∈ qG.edges := by rw [heq]; simp
  rw [Walk.edges_map] at hmem
  rcases List.mem_map.mp hmem with ⟨e, he, heq'⟩
  cases e using Sym2.ind with
  | _ a b =>
    have he_adj := Walk.adj_of_mem_edges _ he
    have hab_eq : s(a, b) = s(u, v) := heq'
    exact (deleteEdges_adj.mp he_adj).2 (hab_eq ▸ Set.mem_singleton _)

/-- `v` does not lie in `edgeSide G u v` when `G` is a tree and `G.Adj u v`. -/
theorem other_not_mem_edgeSide {V : Type u} [Fintype V] {G : SimpleGraph V} (hTree : G.IsTree)
    {u v : V} (huv : G.Adj u v) : v ∉ edgeSide G u v := by
  rw [mem_edgeSide_iff]
  exact not_reachable_deleteEdge_of_isTree hTree huv

/-- In a tree `G`, the two sides `edgeSide G u v` and `edgeSide G v u` are disjoint. -/
theorem edgeSide_disjoint {V : Type u} [Fintype V] {G : SimpleGraph V} (hTree : G.IsTree)
    {u v : V} (huv : G.Adj u v) : Disjoint (edgeSide G u v) (edgeSide G v u) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [mem_edgeSide_iff] at hwu hwv
  rw [Sym2.eq_swap] at hwv
  exact not_reachable_deleteEdge_of_isTree hTree huv (hwu.trans hwv.symm)

/-- In a tree `G`, every vertex lies in either `edgeSide G u v` or `edgeSide G v u`. -/
theorem mem_edgeSide_or_mem_edgeSide {V : Type u} [Fintype V] {G : SimpleGraph V} (hTree : G.IsTree)
    {u v : V} (w : V) : w ∈ edgeSide G u v ∨ w ∈ edgeSide G v u := by
  have hwalk : ∀ {x y : V}, G.Walk x y →
      ((G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x) →
      ((G.deleteEdges {s(u, v)}).Reachable u y ∨ (G.deleteEdges {s(u, v)}).Reachable v y) := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b _ hab p ih =>
      intro hstart
      apply ih
      by_cases he : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact Or.inr (by rw [hb])
        · exact Or.inl (by rw [hb])
      · have hab' : (G.deleteEdges {s(u, v)}).Adj a b :=
          deleteEdges_adj.mpr ⟨hab, by simpa [Set.mem_singleton_iff] using he⟩
        rcases hstart with hu | hv
        · exact Or.inl (hu.trans hab'.reachable)
        · exact Or.inr (hv.trans hab'.reachable)
  obtain ⟨p⟩ := hTree.connected.preconnected u w
  rcases hwalk p (Or.inl (Reachable.refl u)) with hu | hv
  · exact Or.inl (mem_edgeSide_iff.mpr hu)
  · rw [Sym2.eq_swap] at hv
    exact Or.inr (mem_edgeSide_iff.mpr hv)

/-- In a tree `G`, `edgeSide G u v ∪ edgeSide G v u = Finset.univ`. -/
theorem edgeSide_union_eq_univ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hTree : G.IsTree) {u v : V} : edgeSide G u v ∪ edgeSide G v u = Finset.univ := by
  ext w
  simp [mem_edgeSide_or_mem_edgeSide hTree w]

/-- In a tree `G`, `(edgeSide G u v).card + (edgeSide G v u).card = Fintype.card V`. -/
theorem card_edgeSide_add {V : Type u} [Fintype V] {G : SimpleGraph V} (hTree : G.IsTree)
    {u v : V} (huv : G.Adj u v) :
    (edgeSide G u v).card + (edgeSide G v u).card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (edgeSide_disjoint hTree huv), edgeSide_union_eq_univ hTree,
    Finset.card_univ]

/-- Each side `G[edgeSide G u v]` is connected. -/
theorem edgeSide_connected {V : Type u} [Fintype V] {G : SimpleGraph V} (u v : V) :
    (G.induce (edgeSide G u v : Set V)).Connected := by
  have hstep : ∀ {x y : V} (r : (G.deleteEdges {s(u, v)}).Walk x y) (hx : x ∈ edgeSide G u v),
      (G.induce (edgeSide G u v : Set V)).Reachable ⟨x, hx⟩
        ⟨y, mem_edgeSide_iff.mpr ((mem_edgeSide_iff.mp hx).trans ⟨r⟩)⟩ := by
    intro x y r
    induction r with
    | nil => intro _; exact Reachable.refl _
    | @cons a b _ hab r' ih =>
      intro ha
      have hb : b ∈ edgeSide G u v :=
        mem_edgeSide_iff.mpr ((mem_edgeSide_iff.mp ha).trans hab.reachable)
      have hadj : (G.induce (edgeSide G u v : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
        (deleteEdges_adj.mp hab).1
      exact hadj.reachable.trans (ih hb)
  exact
    { preconnected := fun x y => by
        obtain ⟨px⟩ := mem_edgeSide_iff.mp x.2
        obtain ⟨py⟩ := mem_edgeSide_iff.mp y.2
        exact (hstep px (self_mem_edgeSide G u v)).symm.trans
          (hstep py (self_mem_edgeSide G u v))
      nonempty := ⟨⟨u, self_mem_edgeSide G u v⟩⟩ }

/-- Each side `G[edgeSide G u v]` of a tree `G` is a tree. -/
theorem edgeSide_isTree {V : Type u} [Fintype V] {G : SimpleGraph V} (hTree : G.IsTree)
    (u v : V) : (G.induce (edgeSide G u v : Set V)).IsTree :=
  isTree_induce_of_connected hTree (edgeSide_connected u v)

/-- In a tree `G`, `cutMaxCompSize G s(u, v)` equals `max |edgeSide G u v| |edgeSide G v u|`. -/
theorem cutMaxCompSize_eq_max_edgeSide {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (u v : V) :
    cutMaxCompSize G s(u, v) = max (edgeSide G u v).card (edgeSide G v u).card := by
  classical
  let H := G.deleteEdges {s(u, v)}
  let Cu := H.connectedComponentMk u
  let Cv := H.connectedComponentMk v
  have : Fintype H.ConnectedComponent := by
    have : Finite H.ConnectedComponent :=
      Finite.of_surjective H.connectedComponentMk Quot.exists_rep
    exact Fintype.ofFinite _
  rw [cutMaxCompSize_eq_sup]
  have hcard_u : Fintype.card Cu = (edgeSide G u v).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (x : Cu) _ => x.1) ?_ ?_ ?_
    · intro x _
      exact mem_edgeSide_iff.mpr (ConnectedComponent.exact x.2.symm)
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro w hw
      exact ⟨⟨w, (ConnectedComponent.sound (mem_edgeSide_iff.mp hw)).symm⟩, Finset.mem_univ _, rfl⟩
  have hcard_v : Fintype.card Cv = (edgeSide G v u).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (x : Cv) _ => x.1) ?_ ?_ ?_
    · intro x _
      have hr : H.Reachable v x.1 := ConnectedComponent.exact x.2.symm
      rw [mem_edgeSide_iff, Sym2.eq_swap]
      exact hr
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro w hw
      have hr : H.Reachable v w := by
        have h := mem_edgeSide_iff.mp hw
        rwa [Sym2.eq_swap] at h
      exact ⟨⟨w, (ConnectedComponent.sound hr).symm⟩, Finset.mem_univ _, rfl⟩
  have hcomp_eq : ∀ C : H.ConnectedComponent, C = Cu ∨ C = Cv := by
    intro C
    obtain ⟨w, rfl⟩ := Quot.exists_rep C
    rcases mem_edgeSide_or_mem_edgeSide hTree (u := u) (v := v) w with h | h
    · exact Or.inl (ConnectedComponent.sound (mem_edgeSide_iff.mp h).symm)
    · have hr : H.Reachable v w := by
        have h' := mem_edgeSide_iff.mp h; rwa [Sym2.eq_swap] at h'
      exact Or.inr (ConnectedComponent.sound hr.symm)
  apply le_antisymm
  · refine Finset.sup_le fun C _ => ?_
    rcases hcomp_eq C with rfl | rfl
    · rw [hcard_u]; exact le_max_left _ _
    · rw [hcard_v]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [← hcard_u]; exact Finset.le_sup (f := fun C : H.ConnectedComponent => Fintype.card C)
        (Finset.mem_univ Cu)
    · rw [← hcard_v]; exact Finset.le_sup (f := fun C : H.ConnectedComponent => Fintype.card C)
        (Finset.mem_univ Cv)

/-- In a tree `G`, a connected subset `S` avoiding at least one endpoint of `s(u, v)` lies
entirely in one side of `s(u, v)`. -/
theorem connected_subset_edgeSide {V : Type u} [Fintype V] {G : SimpleGraph V} (hTree : G.IsTree)
    {u v : V} {S : Finset V} (hconn : (G.induce (S : Set V)).Connected)
    (havoid : u ∉ S ∨ v ∉ S) : S ⊆ edgeSide G u v ∨ S ⊆ edgeSide G v u := by
  obtain ⟨⟨s₀, hs₀⟩⟩ := hconn.nonempty
  have hreach : ∀ w ∈ S, (G.deleteEdges {s(u, v)}).Reachable s₀ w := by
    intro w hw
    obtain ⟨p⟩ := hconn.preconnected ⟨s₀, hs₀⟩ ⟨w, hw⟩
    suffices ∀ {x y : (S : Set V)}, (G.induce (S : Set V)).Walk x y →
        (G.deleteEdges {s(u, v)}).Reachable x.1 y.1 from this p
    intro x y q
    induction q with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      have hne : s(a.1, b.1) ≠ s(u, v) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases havoid with hu | hv
          · exact hu (ha ▸ a.2)
          · exact hv (hb ▸ b.2)
        · rcases havoid with hu | hv
          · exact hu (hb ▸ b.2)
          · exact hv (ha ▸ a.2)
      have hadj : (G.deleteEdges {s(u, v)}).Adj a.1 b.1 :=
        deleteEdges_adj.mpr ⟨hab, by simpa [Set.mem_singleton_iff] using hne⟩
      exact hadj.reachable.trans ih
  rcases mem_edgeSide_or_mem_edgeSide hTree (u := u) (v := v) s₀ with h0 | h0
  · left
    intro w hw
    exact mem_edgeSide_iff.mpr ((mem_edgeSide_iff.mp h0).trans (hreach w hw))
  · right
    intro w hw
    have hr := hreach w hw
    rw [Sym2.eq_swap] at hr
    exact mem_edgeSide_iff.mpr ((mem_edgeSide_iff.mp h0).trans hr)

/-- If `A, B` partition a tree `G` into two nonempty connected subgraphs with crossing edge
`G.Adj u v` (`u ∈ A, v ∈ B`), then `A = edgeSide G u v` and `B = edgeSide G v u`. -/
theorem edgeSide_eq_of_connected_partition {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hTree : G.IsTree) {A B : Finset V} {u v : V}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hconnA : (G.induce (A : Set V)).Connected) (hconnB : (G.induce (B : Set V)).Connected)
    (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v) :
    A = edgeSide G u v ∧ B = edgeSide G v u := by
  have hvA : v ∉ A := fun h => Finset.disjoint_left.mp hdisj h hv
  have huB : u ∉ B := fun h => Finset.disjoint_left.mp hdisj hu h
  have hAsub : A ⊆ edgeSide G u v := by
    rcases connected_subset_edgeSide hTree (u := u) (v := v) hconnA (Or.inr hvA) with h | h
    · exact h
    · exact absurd (h hu) (other_not_mem_edgeSide hTree huv.symm)
  have hBsub : B ⊆ edgeSide G v u := by
    rcases connected_subset_edgeSide hTree (u := u) (v := v) hconnB (Or.inl huB) with h | h
    · exact absurd (h hv) (other_not_mem_edgeSide hTree huv)
    · exact h
  have hAeq : A = edgeSide G u v := by
    apply Finset.Subset.antisymm hAsub
    intro w hw
    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ w) with hwA | hwB
    · exact hwA
    · exact absurd (hBsub hwB) (Finset.disjoint_left.mp (edgeSide_disjoint hTree huv) hw)
  have hBeq : B = edgeSide G v u := by
    apply Finset.Subset.antisymm hBsub
    intro w hw
    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ w) with hwA | hwB
    · exact absurd hw (Finset.disjoint_left.mp (edgeSide_disjoint hTree huv) (hAsub hwA))
    · exact hwB
  exact ⟨hAeq, hBeq⟩

/-- In a connected induced subtree `H = G.induce Y` containing an edge `s(u, v)`, the sides of
`s(u, v)` in `H` coincide with the intersections of the sides in `G` with `Y`. -/
theorem mem_edgeSide_induce_iff {V : Type u} [Fintype V] {G : SimpleGraph V} (hTree : G.IsTree)
    {Y : Finset V} (hY : (G.induce (Y : Set V)).Connected) {u v : V}
    (hu : u ∈ Y) (hv : v ∈ Y) (huv : G.Adj u v) (w : (Y : Set V)) :
    w ∈ edgeSide (G.induce (Y : Set V)) ⟨u, hu⟩ ⟨v, hv⟩ ↔ w.1 ∈ edgeSide G u v := by
  let H := G.induce (Y : Set V)
  have hHT : H.IsTree := isTree_induce_of_connected hTree hY
  have huvH : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
  have hfwd : ∀ {a b : (Y : Set V)}, H.Adj a b → ∀ {z : (Y : Set V)},
      z ∈ edgeSide H a b → z.1 ∈ edgeSide G a.1 b.1 := by
    intro a b _ z hz
    rw [mem_edgeSide_iff] at hz ⊢
    obtain ⟨p⟩ := hz
    suffices ∀ {x y : (Y : Set V)}, (H.deleteEdges {s(a, b)}).Walk x y →
        (G.deleteEdges {s(a.1, b.1)}).Reachable x.1 y.1 from this p
    intro x y q
    induction q with
    | nil => exact Reachable.refl _
    | @cons x₁ x₂ _ hx _ ih =>
      have hx' := deleteEdges_adj.mp hx
      have hne : s(x₁.1, x₂.1) ≠ s(a.1, b.1) := by
        intro heq
        apply hx'.2
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
      have hadj : (G.deleteEdges {s(a.1, b.1)}).Adj x₁.1 x₂.1 :=
        deleteEdges_adj.mpr ⟨hx'.1, by simpa [Set.mem_singleton_iff] using hne⟩
      exact hadj.reachable.trans ih
  constructor
  · exact hfwd huvH
  · intro hw
    rcases mem_edgeSide_or_mem_edgeSide hHT (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) w with h | h
    · exact h
    · have hwv : w.1 ∈ edgeSide G v u := hfwd huvH.symm h
      exact absurd hwv (Finset.disjoint_left.mp (edgeSide_disjoint hTree huv) hw)

/-- Isomorphism between a side of `s(u, v)` inside `G.induce Y` and `G.induce (edgeSide G u v ∩ Y)`.
-/
noncomputable def edgeSideInduceIso {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hTree : G.IsTree) {Y : Finset V} (hY : (G.induce (Y : Set V)).Connected)
    {u v : V} (hu : u ∈ Y) (hv : v ∈ Y) (huv : G.Adj u v) :
    (G.induce (Y : Set V)).induce
        (edgeSide (G.induce (Y : Set V)) ⟨u, hu⟩ ⟨v, hv⟩ : Set (Y : Set V)) ≃g
      G.induce ((edgeSide G u v ∩ Y : Finset V) : Set V) where
  toFun x := ⟨x.1.1, Finset.mem_inter.mpr
    ⟨(mem_edgeSide_induce_iff hTree hY hu hv huv x.1).mp x.2, x.1.2⟩⟩
  invFun z := ⟨⟨z.1, (Finset.mem_inter.mp z.2).2⟩,
    (mem_edgeSide_induce_iff hTree hY hu hv huv ⟨z.1, (Finset.mem_inter.mp z.2).2⟩).mpr
      (Finset.mem_inter.mp z.2).1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-! ### `dcCost`, `BinTree.restrict`, and Sum-of-Depths Formulas -/

/-- Mapping a binary tree on `S` into `G` via `Subtype.val` preserves `dcCost`. -/
theorem dcCost_map_induce {V : Type u} {G : SimpleGraph V} {S : Set V}
    (t : BinTree S) : dcCost G (t.map Subtype.val) = dcCost (G.induce S) t := by
  classical
  induction t with
  | leaf _ => simp
  | node l r ihl ihr =>
    simp only [BinTree.map_node, dcCost_node, BinTree.leafSet_map, ihl, ihr]
    have hcard : (l.leafSet.image Subtype.val ∪ r.leafSet.image Subtype.val).card =
        (l.leafSet ∪ r.leafSet).card := by
      rw [← Finset.image_union, Finset.card_image_of_injective _ Subtype.val_injective]
    have hcut : cutEdgeCount G (l.leafSet.image Subtype.val) (r.leafSet.image Subtype.val) =
        cutEdgeCount (G.induce S) l.leafSet r.leafSet := by
      rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]
      refine Finset.card_bij
        (fun p hp =>
          (⟨p.1, by
              rcases Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 with
                ⟨a, _, hae⟩
              exact hae ▸ a.2⟩,
           ⟨p.2, by
              rcases Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 with
                ⟨b, _, hbe⟩
              exact hbe ▸ b.2⟩)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
        rcases hp with ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, hadj⟩
        refine ⟨⟨?_, ?_⟩, hadj⟩
        · have heq : (⟨p.1, hae ▸ a.2⟩ : S) = a := Subtype.ext hae.symm
          exact heq ▸ ha
        · have heq : (⟨p.2, hbe ▸ b.2⟩ : S) = b := Subtype.ext hbe.symm
          exact heq ▸ hb
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
        exact Prod.ext heq.1 heq.2
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨(q.1.1, q.2.1), ?_, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        exact ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, hq.2⟩
    rw [hcard, hcut]

/-- Recursive upper bound for `dcValue G` along any edge `s(u, v)` of a tree `G`. -/
theorem dcValue_le_add_edgeSide {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {u v : V} (huv : G.Adj u v) :
    dcValue G ≤
      dcValue (G.induce (edgeSide G u v : Set V)) +
        dcValue (G.induce (edgeSide G v u : Set V)) + Fintype.card V := by
  classical
  have : Nonempty (edgeSide G u v : Set V) := ⟨⟨u, self_mem_edgeSide G u v⟩⟩
  have : Nonempty (edgeSide G v u : Set V) := ⟨⟨v, self_mem_edgeSide G v u⟩⟩
  obtain ⟨Tu, hTu_opt⟩ := exists_isOptimalClusteringTree (G.induce (edgeSide G u v : Set V))
  obtain ⟨Tv, hTv_opt⟩ := exists_isOptimalClusteringTree (G.induce (edgeSide G v u : Set V))
  have hTu_ct := hTu_opt.isClusteringTree
  have hTv_ct := hTv_opt.isClusteringTree
  let T : BinTree V := .node (Tu.map Subtype.val) (Tv.map Subtype.val)
  have hL : (Tu.map Subtype.val).leafSet = edgeSide G u v := by
    ext w
    simp only [BinTree.leafSet_map, Finset.mem_image, hTu_ct.leafSet_eq_univ, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  have hR : (Tv.map Subtype.val).leafSet = edgeSide G v u := by
    ext w
    simp only [BinTree.leafSet_map, Finset.mem_image, hTv_ct.leafSet_eq_univ, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  have hT_ct : T.IsClusteringTree := by
    rw [BinTree.isClusteringTree_iff]
    refine ⟨?_, ?_⟩
    · rw [BinTree.leafList_node, List.nodup_append]
      refine ⟨(BinTree.leafList_map Subtype.val Tu).symm ▸
          hTu_ct.nodup.map Subtype.val_injective,
        (BinTree.leafList_map Subtype.val Tv).symm ▸
          hTv_ct.nodup.map Subtype.val_injective, ?_⟩
      intro a ha b hb hab
      subst hab
      have ha' : a ∈ edgeSide G u v := hL ▸ BinTree.mem_leafSet.mpr ha
      have hb' : a ∈ edgeSide G v u := hR ▸ BinTree.mem_leafSet.mpr hb
      exact Finset.disjoint_left.mp (edgeSide_disjoint hTree huv) ha' hb'
    · intro w
      rw [← BinTree.mem_leafSet, BinTree.leafSet_node, hL, hR, edgeSide_union_eq_univ hTree]
      exact Finset.mem_univ w
  have hcut : cutEdgeCount G (edgeSide G u v) (edgeSide G v u) = 1 :=
    cutEdgeCount_eq_one_of_isTree_connected_partition hTree
      (edgeSide_nonempty G u v) (edgeSide_nonempty G v u)
      (edgeSide_disjoint hTree huv) (edgeSide_union_eq_univ hTree)
      (edgeSide_connected u v) (edgeSide_connected v u)
  have hle := dcValue_le (G := G) hT_ct
  rw [dcCost_node, hL, hR, hcut, edgeSide_union_eq_univ hTree, Finset.card_univ, one_mul,
    dcCost_map_induce, dcCost_map_induce, hTu_opt.dcCost_eq, hTv_opt.dcCost_eq] at hle
  omega

/-- Lift a `BinTree V` whose leaves all lie in `S` to a `BinTree (S : Set V)`. -/
noncomputable def liftBinTree {V : Type u} {S : Finset V} :
    ∀ (t : BinTree V), (∀ x ∈ t.leafList, x ∈ S) → BinTree (S : Set V)
  | .leaf v, h => .leaf ⟨v, h v List.mem_cons_self⟩
  | .node l r, h => .node
      (liftBinTree l fun x hx => h x (List.mem_append_left _ hx))
      (liftBinTree r fun x hx => h x (List.mem_append_right _ hx))

/-- Mapping `liftBinTree t h` back via `Subtype.val` recovers `t`. -/
theorem map_liftBinTree {V : Type u} {S : Finset V} (t : BinTree V)
    (h : ∀ x ∈ t.leafList, x ∈ S) : (liftBinTree t h).map Subtype.val = t := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [liftBinTree, BinTree.map_node, ihl, ihr]

/-- Lifting a nodup `BinTree V` with `t.leafSet = S` yields a clustering tree of `(S : Set V)`. -/
theorem isClusteringTree_liftBinTree {V : Type u} {S : Finset V}
    {t : BinTree V} (hnodup : t.leafList.Nodup) (hset : t.leafSet = S) :
    (liftBinTree (S := S) t fun _ hx => hset ▸ BinTree.mem_leafSet.mpr hx).IsClusteringTree := by
  let hmem : ∀ x ∈ t.leafList, x ∈ S := fun x hx => hset ▸ BinTree.mem_leafSet.mpr hx
  have hmap := map_liftBinTree (S := S) t hmem
  have hml : (liftBinTree (S := S) t hmem).leafList.map Subtype.val = t.leafList := by
    rw [← BinTree.leafList_map, hmap]
  rw [BinTree.isClusteringTree_iff]
  refine ⟨List.Nodup.of_map Subtype.val (hml.symm ▸ hnodup), fun x => ?_⟩
  have hx : x.1 ∈ t.leafList := BinTree.mem_leafSet.mp (hset.symm ▸ x.2)
  rw [← hml, List.mem_map] at hx
  rcases hx with ⟨y, hy, hyx⟩
  exact Subtype.ext hyx ▸ hy

/-- For any optimal clustering tree `T = .node L R` of a tree `G`, there exists a unique edge
`G.Adj x y` with `L.leafSet = edgeSide G x y`, `R.leafSet = edgeSide G y x`, and
`dcValue G = dcValue G_x + dcValue G_y + Fintype.card V`. -/
theorem dcValue_eq_add_of_optimal_root {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {L R : BinTree V} (hopt : IsOptimalClusteringTree G (.node L R)) :
    ∃ x y : V, G.Adj x y ∧ L.leafSet = edgeSide G x y ∧ R.leafSet = edgeSide G y x ∧
      dcValue G =
        dcValue (G.induce (edgeSide G x y : Set V)) +
          dcValue (G.induce (edgeSide G y x : Set V)) + Fintype.card V := by
  classical
  have hct := hopt.isClusteringTree
  have hLconn : (G.induce (L.leafSet : Set V)).Connected :=
    optimal_subtree_connected hTree.connected hopt (.left .hole R) L rfl
  have hRconn : (G.induce (R.leafSet : Set V)).Connected :=
    optimal_subtree_connected hTree.connected hopt (.right L .hole) R rfl
  have hdisj : Disjoint L.leafSet R.leafSet := BinTree.disjoint_leafSet_of_nodup hct.nodup
  have hcov : L.leafSet ∪ R.leafSet = Finset.univ := by
    have := hct.leafSet_eq_univ
    simpa [BinTree.leafSet_node] using this
  obtain ⟨⟨x, y⟩, ⟨hxL, hyR, hxy⟩, _⟩ :=
    existsUnique_cutEdge_of_isTree_connected_partition hTree
      L.leafSet_nonempty R.leafSet_nonempty hdisj hcov hLconn hRconn
  obtain ⟨hLx, hRy⟩ := edgeSide_eq_of_connected_partition hTree hdisj hcov hLconn hRconn hxL hyR hxy
  have hcut : cutEdgeCount G L.leafSet R.leafSet = 1 :=
    cutEdgeCount_eq_one_of_isTree_connected_partition hTree
      L.leafSet_nonempty R.leafSet_nonempty hdisj hcov hLconn hRconn
  have hLnodup : L.leafList.Nodup := (List.nodup_append.mp hct.nodup).1
  have hRnodup : R.leafList.Nodup := (List.nodup_append.mp hct.nodup).2.1
  let L' := liftBinTree L fun z hz => hLx ▸ BinTree.mem_leafSet.mpr hz
  let R' := liftBinTree R fun z hz => hRy ▸ BinTree.mem_leafSet.mpr hz
  have hL'le : dcValue (G.induce (edgeSide G x y : Set V)) ≤ dcCost G L := by
    have h1 := dcValue_le (G := G.induce (edgeSide G x y : Set V))
      (isClusteringTree_liftBinTree hLnodup hLx)
    rwa [← dcCost_map_induce, map_liftBinTree] at h1
  have hR'le : dcValue (G.induce (edgeSide G y x : Set V)) ≤ dcCost G R := by
    have h1 := dcValue_le (G := G.induce (edgeSide G y x : Set V))
      (isClusteringTree_liftBinTree hRnodup hRy)
    rwa [← dcCost_map_induce, map_liftBinTree] at h1
  have hcost := hopt.dcCost_eq
  rw [dcCost_node, hcut, hcov, Finset.card_univ, one_mul] at hcost
  have hup := dcValue_le_add_edgeSide hTree hxy
  dsimp only at hLx hRy hL'le hR'le hup
  exact ⟨x, y, hxy, hLx, hRy, by omega⟩

/-- If every internal node of a nodup binary tree `t` cuts exactly `1` edge of `G`, then
`dcCost G t = ∑ v ∈ t.leafSet, t.depth v`. -/
theorem dcCost_eq_sum_depth_of_cut_eq_one {V : Type u} {G : SimpleGraph V} {t : BinTree V}
    (hnodup : t.leafList.Nodup)
    (hcut : ∀ (C : BinTreeContext V) (l r : BinTree V), C.plug (.node l r) = t →
      cutEdgeCount G l.leafSet r.leafSet = 1) :
    dcCost G t = ∑ v ∈ t.leafSet, t.depth v := by
  classical
  induction t with
  | leaf v => simp
  | node l r ihl ihr =>
    have hnd := List.nodup_append.mp hnodup
    have hdisj := BinTree.disjoint_leafSet_of_nodup hnodup
    have hroot : cutEdgeCount G l.leafSet r.leafSet = 1 := hcut .hole l r rfl
    have hl := ihl hnd.1 fun C a b h => hcut (.left C r) a b (by simp [h])
    have hr := ihr hnd.2.1 fun C a b h => hcut (.right l C) a b (by simp [h])
    rw [dcCost_node, hroot, one_mul, hl, hr, BinTree.leafSet_node,
      Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj]
    have hsumL : ∑ v ∈ l.leafSet, (BinTree.node l r).depth v =
        l.leafSet.card + ∑ v ∈ l.leafSet, l.depth v := by
      have : ∀ v ∈ l.leafSet, (BinTree.node l r).depth v = 1 + l.depth v := fun v hv => by
        rw [BinTree.depth_node]; simp only [hv, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hsumR : ∑ v ∈ r.leafSet, (BinTree.node l r).depth v =
        r.leafSet.card + ∑ v ∈ r.leafSet, r.depth v := by
      have : ∀ v ∈ r.leafSet, (BinTree.node l r).depth v = 1 + r.depth v := fun v hv => by
        have hnotL : v ∉ l.leafSet := Finset.disjoint_right.mp hdisj hv
        rw [BinTree.depth_node]
        simp only [hnotL, hv, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsumL, hsumR]
    omega

/-- If every internal node of a nodup binary tree `t` cuts at most `1` edge of `G`, then
`dcCost G t ≤ ∑ v ∈ t.leafSet, t.depth v`. -/
theorem dcCost_le_sum_depth_of_cut_le_one {V : Type u} {G : SimpleGraph V} {t : BinTree V}
    (hnodup : t.leafList.Nodup)
    (hcut : ∀ (C : BinTreeContext V) (l r : BinTree V), C.plug (.node l r) = t →
      cutEdgeCount G l.leafSet r.leafSet ≤ 1) :
    dcCost G t ≤ ∑ v ∈ t.leafSet, t.depth v := by
  classical
  induction t with
  | leaf v => simp
  | node l r ihl ihr =>
    have hnd := List.nodup_append.mp hnodup
    have hdisj := BinTree.disjoint_leafSet_of_nodup hnodup
    have hroot : cutEdgeCount G l.leafSet r.leafSet ≤ 1 := hcut .hole l r rfl
    have hl := ihl hnd.1 fun C a b h => hcut (.left C r) a b (by simp [h])
    have hr := ihr hnd.2.1 fun C a b h => hcut (.right l C) a b (by simp [h])
    rw [dcCost_node, BinTree.leafSet_node, Finset.card_union_of_disjoint hdisj,
      Finset.sum_union hdisj]
    have hsumL : ∑ v ∈ l.leafSet, (BinTree.node l r).depth v =
        l.leafSet.card + ∑ v ∈ l.leafSet, l.depth v := by
      have : ∀ v ∈ l.leafSet, (BinTree.node l r).depth v = 1 + l.depth v := fun v hv => by
        rw [BinTree.depth_node]; simp only [hv, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hsumR : ∑ v ∈ r.leafSet, (BinTree.node l r).depth v =
        r.leafSet.card + ∑ v ∈ r.leafSet, r.depth v := by
      have : ∀ v ∈ r.leafSet, (BinTree.node l r).depth v = 1 + r.depth v := fun v hv => by
        have hnotL : v ∉ l.leafSet := Finset.disjoint_right.mp hdisj hv
        rw [BinTree.depth_node]
        simp only [hnotL, hv, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsumL, hsumR]
    have hmul : cutEdgeCount G l.leafSet r.leafSet * (l.leafSet.card + r.leafSet.card) ≤
        1 * (l.leafSet.card + r.leafSet.card) := Nat.mul_le_mul_right _ hroot
    omega

/-- Compose two `BinTreeContext`s: plugging into `compContext C₁ C₂` plugs into `C₂` then `C₁`. -/
private def compContext {V : Type u} : BinTreeContext V → BinTreeContext V → BinTreeContext V
  | .hole, C₂ => C₂
  | .left C₁ r, C₂ => .left (compContext C₁ C₂) r
  | .right l C₁, C₂ => .right l (compContext C₁ C₂)

private lemma plug_compContext {V : Type u} (C₁ C₂ : BinTreeContext V) (t : BinTree V) :
    (compContext C₁ C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ with
  | hole => rfl
  | left C₁ r ih => simp [compContext, ih]
  | right l C₁ ih => simp [compContext, ih]

/-- Every internal node of an optimal clustering tree of a tree `G` cuts exactly `1` edge. -/
theorem optimal_cutEdgeCount_eq_one_of_isTree {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {T : BinTree V} (hopt : IsOptimalClusteringTree G T)
    (C : BinTreeContext V) (l r : BinTree V) (hplug : C.plug (.node l r) = T) :
    cutEdgeCount G l.leafSet r.leafSet = 1 := by
  classical
  have hnd : (BinTree.node l r).leafList.Nodup :=
    nodup_of_plug_nodup C (hplug ▸ hopt.isClusteringTree.nodup)
  have hdisj : Disjoint l.leafSet r.leafSet := BinTree.disjoint_leafSet_of_nodup hnd
  have hlr_conn0 := optimal_subtree_connected hTree.connected hopt C (.node l r) hplug
  have hlr_conn : (G.induce ((l.leafSet ∪ r.leafSet : Finset V) : Set V)).Connected := by
    have hset : (BinTree.node l r).leafSet = l.leafSet ∪ r.leafSet := BinTree.leafSet_node l r
    rwa [hset] at hlr_conn0
  have hl_conn : (G.induce (l.leafSet : Set V)).Connected :=
    optimal_subtree_connected hTree.connected hopt (compContext C (.left .hole r)) l
      (by rw [plug_compContext]; exact hplug)
  have hr_conn : (G.induce (r.leafSet : Set V)).Connected :=
    optimal_subtree_connected hTree.connected hopt (compContext C (.right l .hole)) r
      (by rw [plug_compContext]; exact hplug)
  let U : Finset V := l.leafSet ∪ r.leafSet
  let HU := G.induce (U : Set V)
  have hHU_tree : HU.IsTree := isTree_induce_of_connected hTree hlr_conn
  let Al : Finset (U : Set V) := Finset.univ.filter fun x => x.1 ∈ l.leafSet
  let Br : Finset (U : Set V) := Finset.univ.filter fun x => x.1 ∈ r.leafSet
  have hAl_ne : Al.Nonempty := by
    obtain ⟨a, ha⟩ := l.leafSet_nonempty
    exact ⟨⟨a, Finset.mem_union_left _ ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hBr_ne : Br.Nonempty := by
    obtain ⟨b, hb⟩ := r.leafSet_nonempty
    exact ⟨⟨b, Finset.mem_union_right _ hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have hAB_disj : Disjoint Al Br := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hAB_cov : Al ∪ Br = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Al, Br, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp x.2
  have hAl_conn : (HU.induce (Al : Set (U : Set V))).Connected := by
    let φ : G.induce (l.leafSet : Set V) ≃g HU.induce (Al : Set (U : Set V)) :=
      { toFun := fun x => ⟨⟨x.1, Finset.mem_union_left _ x.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact
      { preconnected := fun a b => by
          simpa [φ.apply_symm_apply] using (hl_conn.preconnected (φ.symm a) (φ.symm b)).map φ.toHom
        nonempty := ⟨φ hl_conn.nonempty.some⟩ }
  have hBr_conn : (HU.induce (Br : Set (U : Set V))).Connected := by
    let φ : G.induce (r.leafSet : Set V) ≃g HU.induce (Br : Set (U : Set V)) :=
      { toFun := fun x => ⟨⟨x.1, Finset.mem_union_right _ x.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact
      { preconnected := fun a b => by
          simpa [φ.apply_symm_apply] using (hr_conn.preconnected (φ.symm a) (φ.symm b)).map φ.toHom
        nonempty := ⟨φ hr_conn.nonempty.some⟩ }
  have h1 := cutEdgeCount_eq_one_of_isTree_connected_partition hHU_tree hAl_ne hBr_ne hAB_disj
    hAB_cov hAl_conn hBr_conn
  have heq_cut : cutEdgeCount G l.leafSet r.leafSet = cutEdgeCount HU Al Br := by
    rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]
    refine Finset.card_bij (fun p hp =>
        (⟨p.1, Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
         ⟨p.2, Finset.mem_union_right _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩))
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Al, Br, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext h.1 h.2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Al, Br, Finset.mem_univ, true_and] at hq
      exact ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.1, hq.1.2⟩, hq.2⟩,
        Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
  rw [heq_cut, h1]

/-- Monotonicity of `cutEdgeCount` under shrinking both sides. -/
private lemma cutEdgeCount_mono {V : Type u} (G : SimpleGraph V) {A₁ A₂ B₁ B₂ : Finset V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : cutEdgeCount G A₁ B₁ ≤ cutEdgeCount G A₂ B₂ := by
  classical
  rw [cutEdgeCount_eq_card, cutEdgeCount_eq_card]
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨hA hp.1.1, hB hp.1.2⟩, hp.2⟩

/-- Full specification of `BinTree.restrict S t` on a nodup binary tree `t`:
1. `t.restrict S = none ↔ Disjoint S t.leafSet`.
2. When `t.restrict S = some t'`, `t'.leafList.Nodup`, `t'.leafSet = S ∩ t.leafSet`,
   `t'.depth x ≤ t.depth x` for all `x ∈ t'.leafSet`, and every internal node of `t'` is dominated
   by an internal node of `t`. -/
theorem restrict_spec {V : Type u} [DecidableEq V] (S : Finset V) (t : BinTree V)
    (hnodup : t.leafList.Nodup) :
    (t.restrict S = none ↔ Disjoint S t.leafSet) ∧
      ∀ t', t.restrict S = some t' →
        t'.leafList.Nodup ∧
        t'.leafSet = S ∩ t.leafSet ∧
        (∀ x ∈ t'.leafSet, t'.depth x ≤ t.depth x) ∧
        (∀ (C' : BinTreeContext V) (a' b' : BinTree V), C'.plug (.node a' b') = t' →
          ∃ (C : BinTreeContext V) (a b : BinTree V), C.plug (.node a b) = t ∧
            a'.leafSet ⊆ a.leafSet ∧ b'.leafSet ⊆ b.leafSet) := by
  induction t with
  | leaf v =>
    refine ⟨?_, ?_⟩
    · rw [BinTree.restrict_leaf]
      split_ifs with hv <;> simp [hv]
    · intro t' ht'
      rw [BinTree.restrict_leaf] at ht'
      split_ifs at ht' with hv
      obtain rfl := Option.some.inj ht'
      refine ⟨by simp, ?_, fun x _ => by simp, fun C' a' b' h => ?_⟩
      · ext x; simp [hv]
      · cases C' <;> simp at h
  | node l r ihl ihr =>
    have hnd := List.nodup_append.mp hnodup
    have hdisj := BinTree.disjoint_leafSet_of_nodup hnodup
    obtain ⟨hl_none, hl_some⟩ := ihl hnd.1
    obtain ⟨hr_none, hr_some⟩ := ihr hnd.2.1
    refine ⟨?_, ?_⟩
    · rw [BinTree.restrict_node, BinTree.leafSet_node, Finset.disjoint_union_right]
      cases hrl : l.restrict S <;> cases hrr : r.restrict S <;>
        simp [hl_none.mp, hr_none.mp, ← hl_none, ← hr_none, hrl, hrr]
    · intro t' ht'
      rw [BinTree.restrict_node] at ht'
      cases hrl : l.restrict S with
      | none =>
        have hdl : Disjoint S l.leafSet := hl_none.mp hrl
        cases hrr : r.restrict S with
        | none => rw [hrl, hrr] at ht'; cases ht'
        | some tr =>
          rw [hrl, hrr] at ht'
          obtain rfl := Option.some.inj ht'
          obtain ⟨hnd_r, hset_r, hdep_r, hnode_r⟩ := hr_some tr hrr
          refine ⟨hnd_r, ?_, ?_, ?_⟩
          · rw [hset_r, BinTree.leafSet_node, Finset.inter_union_distrib_left,
              Finset.disjoint_iff_inter_eq_empty.mp hdl, Finset.empty_union]
          · intro x hx
            have hxr : x ∈ r.leafSet := (Finset.mem_inter.mp (hset_r ▸ hx)).2
            have hnotL : x ∉ l.leafSet := Finset.disjoint_right.mp hdisj hxr
            rw [BinTree.depth_node]
            simp only [hnotL, hxr, ↓reduceIte]
            exact (hdep_r x hx).trans (Nat.le_add_left _ _)
          · intro C' a' b' hplug'
            obtain ⟨C, a, b, hplug, ha, hb⟩ := hnode_r C' a' b' hplug'
            exact ⟨.right l C, a, b, by simp [hplug], ha, hb⟩
      | some tl =>
        cases hrr : r.restrict S with
        | none =>
          have hdr : Disjoint S r.leafSet := hr_none.mp hrr
          rw [hrl, hrr] at ht'
          obtain rfl := Option.some.inj ht'
          obtain ⟨hnd_l, hset_l, hdep_l, hnode_l⟩ := hl_some tl hrl
          refine ⟨hnd_l, ?_, ?_, ?_⟩
          · rw [hset_l, BinTree.leafSet_node, Finset.inter_union_distrib_left,
              Finset.disjoint_iff_inter_eq_empty.mp hdr, Finset.union_empty]
          · intro x hx
            have hxl : x ∈ l.leafSet := (Finset.mem_inter.mp (hset_l ▸ hx)).2
            rw [BinTree.depth_node]
            simp only [hxl, ↓reduceIte]
            exact (hdep_l x hx).trans (Nat.le_add_left _ _)
          · intro C' a' b' hplug'
            obtain ⟨C, a, b, hplug, ha, hb⟩ := hnode_l C' a' b' hplug'
            exact ⟨.left C r, a, b, by simp [hplug], ha, hb⟩
        | some tr =>
          rw [hrl, hrr] at ht'
          obtain rfl := Option.some.inj ht'
          obtain ⟨hnd_l, hset_l, hdep_l, hnode_l⟩ := hl_some tl hrl
          obtain ⟨hnd_r, hset_r, hdep_r, hnode_r⟩ := hr_some tr hrr
          have hdisj_lr : Disjoint tl.leafSet tr.leafSet := by
            rw [hset_l, hset_r]
            exact hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [BinTree.leafList_node, List.nodup_append]
            refine ⟨hnd_l, hnd_r, fun a ha b hb hab => ?_⟩
            subst hab
            exact Finset.disjoint_left.mp hdisj_lr (BinTree.mem_leafSet.mpr ha)
              (BinTree.mem_leafSet.mpr hb)
          · rw [BinTree.leafSet_node, BinTree.leafSet_node, hset_l, hset_r,
              Finset.inter_union_distrib_left]
          · intro x hx
            rw [BinTree.depth_node, BinTree.depth_node]
            rcases BinTree.mem_leafSet_node.mp hx with hxl | hxr
            · have hxL : x ∈ l.leafSet := (Finset.mem_inter.mp (hset_l ▸ hxl)).2
              simp only [hxl, hxL, ↓reduceIte]
              exact Nat.add_le_add_left (hdep_l x hxl) 1
            · have hxR : x ∈ r.leafSet := (Finset.mem_inter.mp (hset_r ▸ hxr)).2
              have hnotL : x ∉ l.leafSet := Finset.disjoint_right.mp hdisj hxR
              have hnottl : x ∉ tl.leafSet := Finset.disjoint_right.mp hdisj_lr hxr
              simp only [hnottl, hxr, hnotL, hxR, ↓reduceIte]
              exact Nat.add_le_add_left (hdep_r x hxr) 1
          · intro C' a' b' hplug'
            cases C' with
            | hole =>
              simp only [BinTreeContext.plug_hole, BinTree.node.injEq] at hplug'
              rcases hplug' with ⟨rfl, rfl⟩
              exact ⟨.hole, l, r, rfl, hset_l ▸ Finset.inter_subset_right,
                hset_r ▸ Finset.inter_subset_right⟩
            | left C₁ r₁ =>
              simp only [BinTreeContext.plug_left, BinTree.node.injEq] at hplug'
              obtain ⟨C, a, b, hplug, ha, hb⟩ := hnode_l C₁ a' b' hplug'.1
              exact ⟨.left C r, a, b, by simp [hplug], ha, hb⟩
            | right l₁ C₁ =>
              simp only [BinTreeContext.plug_right, BinTree.node.injEq] at hplug'
              obtain ⟨C, a, b, hplug, ha, hb⟩ := hnode_r C₁ a' b' hplug'.2
              exact ⟨.right l C, a, b, by simp [hplug], ha, hb⟩

/-- Restricting an optimal clustering tree `T` of a tree `G` to any nonempty subset `S` yields
`dcValue (G.induce S) ≤ ∑ x ∈ S, T.depth x`. -/
theorem dcValue_induce_le_sum_depth {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {T : BinTree V} (hopt : IsOptimalClusteringTree G T)
    {S : Finset V} (hS : S.Nonempty) :
    dcValue (G.induce (S : Set V)) ≤ ∑ x ∈ S, T.depth x := by
  classical
  have hct := hopt.isClusteringTree
  obtain ⟨hnone, hsome⟩ := restrict_spec S T hct.nodup
  have hne : T.restrict S ≠ none := by
    intro h
    rw [hnone] at h
    obtain ⟨v, hv⟩ := hS
    exact Finset.disjoint_left.mp h hv (hct.leafSet_eq_univ ▸ Finset.mem_univ v)
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hnd', hset', hdep', hnode'⟩ := hsome t' ht'
  rw [hct.leafSet_eq_univ, Finset.inter_univ] at hset'
  have hle1 : dcValue (G.induce (S : Set V)) ≤ dcCost G t' := by
    have h := dcValue_le (G := G.induce (S : Set V)) (isClusteringTree_liftBinTree hnd' hset')
    rwa [← dcCost_map_induce, map_liftBinTree] at h
  have hcut' : ∀ (C' : BinTreeContext V) (a' b' : BinTree V), C'.plug (.node a' b') = t' →
      cutEdgeCount G a'.leafSet b'.leafSet ≤ 1 := by
    intro C' a' b' hplug'
    obtain ⟨C, a, b, hplug, ha, hb⟩ := hnode' C' a' b' hplug'
    exact (cutEdgeCount_mono G ha hb).trans
      (optimal_cutEdgeCount_eq_one_of_isTree hTree hopt C a b hplug).le
  have hle2 := dcCost_le_sum_depth_of_cut_le_one hnd' hcut'
  rw [hset'] at hle2
  exact hle1.trans (hle2.trans (Finset.sum_le_sum fun x hx => hdep' x (hset'.symm ▸ hx)))

/-- If `T = .node L R` is optimal for tree `G` and `S ⊆ L.leafSet` is nonempty, then restricting
`L` to `S` saves at least `1` unit of depth per vertex of `S`. -/
private lemma dcValue_induce_add_card_le_sum_depth_left {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hTree : G.IsTree) {L R : BinTree V}
    (hopt : IsOptimalClusteringTree G (.node L R))
    {S : Finset V} (hS : S.Nonempty) (hSL : S ⊆ L.leafSet) :
    dcValue (G.induce (S : Set V)) + S.card ≤ ∑ x ∈ S, (BinTree.node L R).depth x := by
  classical
  have hLnd : L.leafList.Nodup := (List.nodup_append.mp hopt.isClusteringTree.nodup).1
  obtain ⟨hnone, hsome⟩ := restrict_spec S L hLnd
  have hne : L.restrict S ≠ none := by
    intro h
    rw [hnone] at h
    obtain ⟨v, hv⟩ := hS
    exact Finset.disjoint_left.mp h hv (hSL hv)
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hnd', hset', hdep', hnode'⟩ := hsome t' ht'
  rw [Finset.inter_eq_left.mpr hSL] at hset'
  have hle1 : dcValue (G.induce (S : Set V)) ≤ dcCost G t' := by
    have h := dcValue_le (G := G.induce (S : Set V)) (isClusteringTree_liftBinTree hnd' hset')
    rwa [← dcCost_map_induce, map_liftBinTree] at h
  have hcut' : ∀ (C' : BinTreeContext V) (a' b' : BinTree V), C'.plug (.node a' b') = t' →
      cutEdgeCount G a'.leafSet b'.leafSet ≤ 1 := by
    intro C' a' b' hplug'
    obtain ⟨C, a, b, hplug, ha, hb⟩ := hnode' C' a' b' hplug'
    exact (cutEdgeCount_mono G ha hb).trans
      (optimal_cutEdgeCount_eq_one_of_isTree hTree hopt (.left C R) a b
        (by simp [hplug])).le
  have hle2 := dcCost_le_sum_depth_of_cut_le_one hnd' hcut'
  rw [hset'] at hle2
  have hsum : ∑ x ∈ S, (BinTree.node L R).depth x = S.card + ∑ x ∈ S, L.depth x := by
    have : ∀ x ∈ S, (BinTree.node L R).depth x = 1 + L.depth x := fun x hx => by
      rw [BinTree.depth_node]; simp only [hSL hx, ↓reduceIte]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hdep_sum : ∑ x ∈ S, t'.depth x ≤ ∑ x ∈ S, L.depth x :=
    Finset.sum_le_sum fun x hx => hdep' x (hset'.symm ▸ hx)
  omega

/-- **Subgraph monotonicity of `DC-value` on trees** (`main.tex:700`): for any finite tree `G` and
nonempty vertex subset `S`, `DC-value(G[S]) ≤ DC-value(G)`. -/
theorem dcValue_induce_le_dcValue {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {S : Finset V} (hS : S.Nonempty) :
    dcValue (G.induce (S : Set V)) ≤ dcValue G := by
  classical
  have : Nonempty V := hTree.connected.nonempty
  obtain ⟨T, hopt⟩ := exists_isOptimalClusteringTree G
  have h1 := dcValue_induce_le_sum_depth hTree hopt hS
  have h2 : ∑ x ∈ S, T.depth x ≤ ∑ x : V, T.depth x :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have h3 := dcCost_eq_sum_depth_of_cut_eq_one hopt.isClusteringTree.nodup
    (optimal_cutEdgeCount_eq_one_of_isTree hTree hopt)
  rw [hopt.isClusteringTree.leafSet_eq_univ, hopt.dcCost_eq] at h3
  omega

/-! ### Lemma `lemma:minless` (`main.tex:607-626`) -/

/-- **Lemma `lemma:minless`** (`main.tex:607-626`): if `G` is a finite tree and `e = uv ∈ E(G)`,
then `DC-value(G_u) + DC-value(G_v) + min(|G_u|, |G_v|) ≤ DC-value(G)`. -/
theorem dcValue_edgeSide_add_min_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {u v : V} (huv : G.Adj u v) :
    dcValue (G.induce (edgeSide G u v : Set V)) +
      dcValue (G.induce (edgeSide G v u : Set V)) +
      min (edgeSide G u v).card (edgeSide G v u).card ≤ dcValue G := by
  classical
  have : Nonempty V := hTree.connected.nonempty
  obtain ⟨T, hopt⟩ := exists_isOptimalClusteringTree G
  cases T with
  | leaf w =>
    have hu := hopt.isClusteringTree.mem_leafList u
    have hv := hopt.isClusteringTree.mem_leafList v
    simp only [BinTree.leafList_leaf, List.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv.ne
  | node L R =>
    obtain ⟨x, y, hxy, hLx, hRy, hroot_eq⟩ := dcValue_eq_add_of_optimal_root hTree hopt
    by_cases hef : s(u, v) = s(x, y)
    · rw [Sym2.eq_iff] at hef
      have hcard := card_edgeSide_add hTree huv
      rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · rw [add_comm (dcValue (G.induce (edgeSide G u v : Set V)))]
        omega
    · have hsame : (u ∈ L.leafSet ∧ v ∈ L.leafSet) ∨ (u ∈ R.leafSet ∧ v ∈ R.leafSet) := by
        have hct := hopt.isClusteringTree
        have hcov : L.leafSet ∪ R.leafSet = Finset.univ := by
          have := hct.leafSet_eq_univ; simpa [BinTree.leafSet_node] using this
        have hdisj := BinTree.disjoint_leafSet_of_nodup hct.nodup
        have hLconn := optimal_subtree_connected hTree.connected hopt (.left .hole R) L rfl
        have hRconn := optimal_subtree_connected hTree.connected hopt (.right L .hole) R rfl
        obtain ⟨p, _, huniq⟩ := existsUnique_cutEdge_of_isTree_connected_partition hTree
          L.leafSet_nonempty R.leafSet_nonempty hdisj hcov hLconn hRconn
        have hp_eq : p = (x, y) := (huniq (x, y)
          ⟨hLx ▸ self_mem_edgeSide G x y, hRy ▸ self_mem_edgeSide G y x, hxy⟩).symm
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ u) with huL | huR <;>
          rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ v) with hvL | hvR
        · exact Or.inl ⟨huL, hvL⟩
        · have h1 : (u, v) = (x, y) := (huniq (u, v) ⟨huL, hvR, huv⟩).trans hp_eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact absurd rfl hef
        · have h1 : (v, u) = (x, y) := (huniq (v, u) ⟨hvL, huR, huv.symm⟩).trans hp_eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact absurd Sym2.eq_swap hef
        · exact Or.inr ⟨huR, hvR⟩
      have hfrom_left : ∀ {A B : BinTree V}, IsOptimalClusteringTree G (.node A B) →
          u ∈ A.leafSet → v ∈ A.leafSet →
          dcValue (G.induce (edgeSide G u v : Set V)) +
            dcValue (G.induce (edgeSide G v u : Set V)) +
            min (edgeSide G u v).card (edgeSide G v u).card ≤ dcValue G := by
        intro A B hAB huA hvA
        have hct := hAB.isClusteringTree
        have hdisj := BinTree.disjoint_leafSet_of_nodup hct.nodup
        have hcov : A.leafSet ∪ B.leafSet = Finset.univ := by
          have := hct.leafSet_eq_univ; simpa [BinTree.leafSet_node] using this
        have hBconn := optimal_subtree_connected hTree.connected hAB (.right A .hole) B rfl
        have huB : u ∉ B.leafSet := Finset.disjoint_left.mp hdisj huA
        have hsum_all : ∑ w : V, (BinTree.node A B).depth w = dcValue G := by
          have h := dcCost_eq_sum_depth_of_cut_eq_one hct.nodup
            (optimal_cutEdgeCount_eq_one_of_isTree hTree hAB)
          rw [hct.leafSet_eq_univ, hAB.dcCost_eq] at h
          exact h.symm
        have hsum_split : ∑ w : V, (BinTree.node A B).depth w =
            (∑ w ∈ edgeSide G u v, (BinTree.node A B).depth w) +
              (∑ w ∈ edgeSide G v u, (BinTree.node A B).depth w) := by
          rw [← Finset.sum_union (edgeSide_disjoint hTree huv), edgeSide_union_eq_univ hTree]
        rcases connected_subset_edgeSide hTree (u := u) (v := v) hBconn (Or.inl huB) with hBu | hBv
        · have hsub : edgeSide G v u ⊆ A.leafSet := by
            intro w hw
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ w) with hwA | hwB
            · exact hwA
            · exact absurd hw (Finset.disjoint_left.mp (edgeSide_disjoint hTree huv) (hBu hwB))
          have h1 := dcValue_induce_le_sum_depth hTree hAB (edgeSide_nonempty G u v)
          have h2 := dcValue_induce_add_card_le_sum_depth_left hTree hAB
            (edgeSide_nonempty G v u) hsub
          omega
        · have hsub : edgeSide G u v ⊆ A.leafSet := by
            intro w hw
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ w) with hwA | hwB
            · exact hwA
            · exact absurd (hBv hwB) (Finset.disjoint_left.mp (edgeSide_disjoint hTree huv) hw)
          have h1 := dcValue_induce_add_card_le_sum_depth_left hTree hAB
            (edgeSide_nonempty G u v) hsub
          have h2 := dcValue_induce_le_sum_depth hTree hAB (edgeSide_nonempty G v u)
          omega
      rcases hsame with ⟨huL, hvL⟩ | ⟨huR, hvR⟩
      · exact hfrom_left hopt huL hvL
      · have hswap : IsOptimalClusteringTree G (.node R L) := by
          rw [isOptimalClusteringTree_iff, BinTree.isClusteringTree_iff]
          refine ⟨⟨nodup_swap hopt.isClusteringTree.nodup, fun w => ?_⟩, ?_⟩
          · have hw := hopt.isClusteringTree.mem_leafList w
            simp only [BinTree.leafList_node, List.mem_append] at hw ⊢
            exact hw.symm
          · rw [dcCost_swap, hopt.dcCost_eq]
        exact hfrom_left hswap huR hvR

end Papers.arxiv_2105_12093

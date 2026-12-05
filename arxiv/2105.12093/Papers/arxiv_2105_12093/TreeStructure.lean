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
public import Papers.arxiv_2105_12093.Rotation
public import Papers.arxiv_2105_12093.PartitionTrees
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Theorems on Trees for `DC-value` and `VPT-sum`

This module formalizes Lemma `lem:leaveslast` (`main.tex:529-553`), the star closed forms
(`main.tex:562`), and the internal-edge recursive characterization of `DC-value` on non-star trees
of `arXiv:2105.12093` under standard Lean axioms.

## Main results

* `isTree_induce_of_connected`: every connected induced subgraph of a tree is a tree.
* `cutEdgeCount_eq_one_of_isTree_connected_partition`: in a tree, any partition into two
  nonempty connected induced subgraphs is separated by a unique edge.
* `not_isStar_iff_exists_internalEdge`: a finite tree is not a star iff it has an internal edge.
* `dcValue_of_isStar`, `vptSum_of_isStar`: exact closed forms for `DC-value` and `VPT-sum` on
  stars.
* `optimal_internal_children_not_leaf_of_not_isStar`, `optimal_cut_isInternalEdge_of_not_isStar`:
  Lemma (`lem:leaveslast`, `main.tex:529-532`), in an optimal clustering tree of a tree `G`, if
  `G[t]` is not a star then neither child of `t` is a leaf and the cut edge of `t` is an internal
  edge of `G`.
* `dcValue_eq_inf_internalEdges`: recursive minimum over internal edges for non-star trees.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

/-! ### Basic Tree Lemmas -/

/-- Every connected induced subgraph of a tree is a tree. -/
theorem isTree_induce_of_connected {V : Type u} {G : SimpleGraph V} (hTree : G.IsTree)
    {S : Set V} (hconn : (G.induce S).Connected) : (G.induce S).IsTree :=
  ⟨hconn, hTree.isAcyclic.induce S⟩

/-- In a finite tree, if `A` and `B` partition `V` into two nonempty connected induced subgraphs,
then there is a unique edge of `G` between `A` and `B`. -/
theorem existsUnique_cutEdge_of_isTree_connected_partition {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hTree : G.IsTree) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hconnA : (G.induce (A : Set V)).Connected) (hconnB : (G.induce (B : Set V)).Connected) :
    ∃! p : V × V, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨w⟩ := hTree.connected.preconnected a₀ b₀
  have hex : ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := by
    suffices ∀ {x y : V}, G.Walk x y → x ∈ A → y ∈ B → ∃ u ∈ A, ∃ v ∈ B, G.Adj u v from
      this w ha₀ hb₀
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hy (Finset.disjoint_left.mp hdisj hx)
    | @cons x z y hxz q ihq =>
      intro hx hy
      rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ z) with hzA | hzB
      · exact ihq hzA hy
      · exact ⟨x, hx, z, hzB, hxz⟩
  rcases hex with ⟨u₀, hu₀, v₀, hv₀, hadj₀⟩
  refine ⟨(u₀, v₀), ⟨hu₀, hv₀, hadj₀⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, hadj⟩
  -- Build a simple path from `u` to `v` via `G[A]`, the edge `(u₀, v₀)`, and `G[B]`
  obtain ⟨pA⟩ := hconnA.preconnected ⟨u, hu⟩ ⟨u₀, hu₀⟩
  obtain ⟨pB⟩ := hconnB.preconnected ⟨v₀, hv₀⟩ ⟨v, hv⟩
  let qA := pA.toPath
  let qB := pB.toPath
  let wA : G.Walk u u₀ := qA.1.map (Embedding.induce (G := G) (A : Set V)).toHom
  let wB : G.Walk v₀ v := qB.1.map (Embedding.induce (G := G) (B : Set V)).toHom
  have hwA_path : wA.IsPath := qA.2.map (Embedding.induce (G := G) (A : Set V)).injective
  have hwB_path : wB.IsPath := qB.2.map (Embedding.induce (G := G) (B : Set V)).injective
  have hwA_in : ∀ x ∈ wA.support, x ∈ A := by
    intro x hx
    have hsup : wA.support = qA.1.support.map Subtype.val :=
      Walk.support_map (Embedding.induce (G := G) (A : Set V)).toHom qA.1
    rw [hsup, List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    exact a.2
  have hwB_in : ∀ x ∈ wB.support, x ∈ B := by
    intro x hx
    have hsup : wB.support = qB.1.support.map Subtype.val :=
      Walk.support_map (Embedding.induce (G := G) (B : Set V)).toHom qB.1
    rw [hsup, List.mem_map] at hx
    rcases hx with ⟨b, _, rfl⟩
    exact b.2
  let wFull : G.Walk u v := wA.append (Walk.cons hadj₀ wB)
  have hwFull_path : wFull.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hwA_path.support_nodup, hwB_path.support_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact Finset.disjoint_left.mp hdisj (hwA_in x hx) (hwB_in x hy)
  have hEdge_path : (Walk.cons hadj Walk.nil).IsPath := by
    rw [Walk.isPath_def]
    simp [hadj.ne]
  have heq_path : wFull = Walk.cons hadj Walk.nil :=
    (hTree.existsUnique_path u v).unique hwFull_path hEdge_path
  have hlen : wFull.length = 1 := congrArg Walk.length heq_path
  have hlen_sum : wFull.length = wA.length + 1 + wB.length := by
    dsimp only [wFull]
    rw [Walk.length_append, Walk.length_cons]
    omega
  have hA0 : wA.length = 0 := by omega
  have hB0 : wB.length = 0 := by omega
  have hu_eq : u = u₀ := Walk.eq_of_length_eq_zero hA0
  have hv_eq : v₀ = v := Walk.eq_of_length_eq_zero hB0
  exact Prod.ext hu_eq hv_eq.symm

/-- Corollary: in a tree, any partition into two nonempty connected induced subgraphs has
`cutEdgeCount G A B = 1`. -/
theorem cutEdgeCount_eq_one_of_isTree_connected_partition {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hTree : G.IsTree) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hconnA : (G.induce (A : Set V)).Connected) (hconnB : (G.induce (B : Set V)).Connected) :
    cutEdgeCount G A B = 1 := by
  classical
  obtain ⟨p, hp, huniq⟩ :=
    existsUnique_cutEdge_of_isTree_connected_partition hTree hA hB hdisj hcov hconnA hconnB
  rw [cutEdgeCount_eq_card]
  have hfilt : ((A ×ˢ B).filter fun q => G.Adj q.1 q.2) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨fun ⟨⟨h1, h2⟩, hadj⟩ => huniq q ⟨h1, h2, hadj⟩,
      fun h => h ▸ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- A finite tree is not a star if and only if it contains an internal edge (an edge whose both
endpoints have degree at least `2`). -/
theorem not_isStar_iff_exists_internalEdge {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) : ¬ IsStar G ↔ ∃ e : Sym2 V, IsInternalEdge G e := by
  classical
  constructor
  · intro hnotstar
    by_contra hno
    push Not at hno
    apply hnotstar
    rw [isStar_iff]
    by_cases hge2 : ∃ c : V, 2 ≤ G.degree c
    · obtain ⟨c, hc⟩ := hge2
      refine ⟨c, ?_⟩
      -- Every neighbor of `c` has degree `1` (hence is adjacent ONLY to `c`)
      have hnb_deg : ∀ v : V, G.Adj c v → G.degree v = 1 := by
        intro v hcv
        have hnotint := hno s(c, v)
        rw [isInternalEdge_iff] at hnotint
        have hv_lt2 : G.degree v < 2 := by
          by_contra hge
          exact hnotint ⟨hcv, c, v, rfl, hc, by omega⟩
        have hv_pos : 0 < G.degree v := by
          rw [SimpleGraph.degree, Finset.card_pos]
          exact ⟨c, (G.mem_neighborFinset v c).mpr hcv.symm⟩
        omega
      have hnb_only : ∀ v w : V, G.Adj c v → G.Adj v w → w = c := by
        intro v w hcv hvw
        have hcard : (G.neighborFinset v).card = 1 := hnb_deg v hcv
        rw [Finset.card_eq_one] at hcard
        rcases hcard with ⟨z, hz⟩
        have hc_mem : c ∈ G.neighborFinset v := (G.mem_neighborFinset v c).mpr hcv.symm
        have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
        rw [hz, Finset.mem_singleton] at hc_mem hw_mem
        exact hw_mem.trans hc_mem.symm
      -- Every vertex `w ≠ c` must be adjacent to `c` (by induction along a walk from `w` to `c`)
      have hall_adj : ∀ w : V, w ≠ c → G.Adj c w := by
        intro w hwc
        obtain ⟨p⟩ := hTree.connected.preconnected w c
        suffices ∀ {x y : V}, G.Walk x y → y = c → x = c ∨ G.Adj c x from
          (this p rfl).resolve_left hwc
        intro x y q hy
        induction q with
        | nil => exact Or.inl hy
        | @cons a b _ hab q ih =>
          rcases ih hy with rfl | hcb
          · exact Or.inr hab.symm
          · exact Or.inl (hnb_only b a hcb hab.symm)
      ext a b
      rw [SimpleGraph.starGraph_adj]
      constructor
      · intro hab
        refine ⟨hab.ne, ?_⟩
        by_cases hac : a = c
        · exact Or.inl hac
        · exact Or.inr (hnb_only a b (hall_adj a hac) hab)
      · rintro ⟨hne, rfl | rfl⟩
        · exact hall_adj b hne.symm
        · exact (hall_adj a hne).symm
    · push Not at hge2
      obtain ⟨c⟩ := hTree.connected.nonempty
      refine ⟨c, ?_⟩
      -- Every vertex has degree `≤ 1`, so `|V| ≤ 2` and `G = starGraph c`
      have hall : ∀ v : V, v ≠ c → G.Adj c v := by
        intro v hvc
        obtain ⟨p⟩ := hTree.connected.preconnected c v
        have hp := p.toPath.2
        cases hq : p.toPath.1 with
        | nil => exact absurd rfl hvc
        | @cons _ w _ hcw q =>
          cases q with
          | nil => exact hcw
          | @cons _ z _ hwz q' =>
            have hcz : c ≠ z := by
              intro h; subst h
              rw [hq, Walk.isPath_def] at hp
              simp [Walk.support_cons] at hp
            have hsub : ({c, z} : Finset V) ⊆ G.neighborFinset w := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact (G.mem_neighborFinset _ _).mpr hcw.symm
              · exact (G.mem_neighborFinset _ _).mpr hwz
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair hcz] at h2
            have hdegw := hge2 w
            rw [SimpleGraph.degree] at hdegw
            omega
      ext a b
      rw [SimpleGraph.starGraph_adj]
      constructor
      · intro hab
        refine ⟨hab.ne, ?_⟩
        by_cases hac : a = c
        · exact Or.inl hac
        · by_cases hbc : b = c
          · exact Or.inr hbc
          · have hca := hall a hac
            have hcb := hall b hbc
            have hdegc : G.degree c ≤ 1 := Nat.lt_succ_iff.mp (hge2 c)
            have hab_eq : a = b := by
              by_contra hne
              have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset c := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact (G.mem_neighborFinset _ _).mpr hca
                · exact (G.mem_neighborFinset _ _).mpr hcb
              have h2 := Finset.card_le_card hsub
              rw [Finset.card_pair hne] at h2
              rw [SimpleGraph.degree] at hdegc
              omega
            exact absurd hab_eq hab.ne
      · rintro ⟨hne, rfl | rfl⟩
        · exact hall b hne.symm
        · exact (hall a hne).symm
  · rintro ⟨e, he⟩ hstar
    rw [isStar_iff] at hstar
    rcases hstar with ⟨c, rfl⟩
    rcases isInternalEdge_iff.mp he with ⟨hadj, u, v, rfl, hu, hv⟩
    have huv : (SimpleGraph.starGraph c).Adj u v := hadj
    rw [SimpleGraph.starGraph_adj] at huv
    rcases huv.2 with rfl | rfl
    · have := SimpleGraph.degree_starGraph_of_ne_center huv.1.symm; omega
    · have := SimpleGraph.degree_starGraph_of_ne_center huv.1; omega

/-! ### Closed Forms on Stars (`main.tex:562`) -/

/-- **Closed form for `DC-value` on a star** (`main.tex:562`):
for a star graph `G` on `n` vertices, `DC-value(G) = n * (n + 1) / 2 - 1`. -/
theorem dcValue_of_isStar {V : Type u} [Fintype V] {G : SimpleGraph V} (hstar : IsStar G) :
    dcValue G = Fintype.card V * (Fintype.card V + 1) / 2 - 1 := by
  classical
  rcases isStar_iff.mp hstar with ⟨c, rfl⟩
  rw [← eptSum_eq_dcValue (SimpleGraph.connected_starGraph c)]
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (c₀ : W), Fintype.card W = n →
      eptSum (SimpleGraph.starGraph c₀) = n * (n + 1) / 2 - 1 from
    this (Fintype.card V) c rfl
  intro n
  induction n with
  | zero =>
    intro W _ c₀ hcard
    have := Fintype.card_pos_iff.mpr ⟨c₀⟩
    omega
  | succ m ih =>
    intro W _ c₀ hcard
    by_cases hm0 : m = 0
    · subst hm0
      have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have : Nonempty W := ⟨c₀⟩
      rw [eptSum_of_subsingleton]
    · have hne_e : (SimpleGraph.starGraph c₀).edgeFinset.Nonempty := by
        have hgt1 : 1 < Fintype.card W := by omega
        obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card hgt1
        by_cases hx : x = c₀
        · subst hx
          exact ⟨s(x, y), (SimpleGraph.starGraph x).mem_edgeFinset.mpr
            (SimpleGraph.starGraph_adj.mpr ⟨hxy, Or.inl rfl⟩)⟩
        · exact ⟨s(c₀, x), (SimpleGraph.starGraph c₀).mem_edgeFinset.mpr
            (SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hx, Or.inl rfl⟩)⟩
      rw [eptSum_eq_rec (SimpleGraph.connected_starGraph c₀) hne_e]
      have hterm : ∀ e ∈ (SimpleGraph.starGraph c₀).edgeFinset,
          (have : Fintype ((SimpleGraph.starGraph c₀).deleteEdges {e}).ConnectedComponent :=
            fintypeConnectedComponent _
           Fintype.card W + ∑ C : ((SimpleGraph.starGraph c₀).deleteEdges {e}).ConnectedComponent,
             (have : Fintype C := Fintype.ofFinite _
              eptSum C.toSimpleGraph)) = (m + 1) * (m + 2) / 2 - 1 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab := SimpleGraph.starGraph_adj.mp ((SimpleGraph.starGraph c₀).mem_edgeFinset.mp he)
          have hex : ∃ v : W, v ≠ c₀ ∧ s(a, b) = s(c₀, v) := by
            rcases hab.2 with rfl | rfl
            · exact ⟨b, hab.1.symm, rfl⟩
            · exact ⟨a, hab.1, Sym2.eq_swap⟩
          rcases hex with ⟨v, hvc, hse⟩
          rw [hse]
          set H := (SimpleGraph.starGraph c₀).deleteEdges {s(c₀, v)}
          let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent H
          let C_v := H.connectedComponentMk v
          let C_c := H.connectedComponentMk c₀
          have hCv_supp : ∀ w : W, H.connectedComponentMk w = C_v ↔ w = v := by
            intro w
            refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
            obtain ⟨p⟩ := ConnectedComponent.exact h
            cases p with
            | nil => rfl
            | @cons _ z _ hwz q =>
              have hno : ∀ x : W, ¬ H.Adj v x := fun x hx => by
                rw [deleteEdges_adj, SimpleGraph.starGraph_adj, Set.mem_singleton_iff] at hx
                rcases hx.1.2 with h1 | rfl
                · exact hvc h1
                · exact hx.2 Sym2.eq_swap
              have hrev := (Walk.cons hwz q).reverse
              cases hrev with
              | nil => rfl
              | @cons _ z' _ hvz' _ => exact absurd hvz' (hno z')
          have hCc_supp : ∀ w : W, w ≠ v → H.connectedComponentMk w = C_c := by
            intro w hwv
            by_cases hwc : w = c₀
            · subst hwc; rfl
            · apply ConnectedComponent.sound
              refine (?_ : H.Adj w c₀).reachable
              rw [deleteEdges_adj, SimpleGraph.starGraph_adj, Set.mem_singleton_iff]
              refine ⟨⟨hwc, Or.inr rfl⟩, fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hwc h1
              · exact hwv h1
          have hne_comp : C_v ≠ C_c := fun h => hvc ((hCv_supp c₀).mp h.symm).symm
          have huniv_comp : (Finset.univ : Finset H.ConnectedComponent) = {C_v, C_c} := by
            ext C
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            refine C.ind fun w => ?_
            by_cases hwv : w = v
            · exact Or.inl (hwv ▸ rfl)
            · exact Or.inr (hCc_supp w hwv)
          change Fintype.card W + ∑ C : H.ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _; eptSum C.toSimpleGraph) = _
          rw [huniv_comp, Finset.sum_pair hne_comp]
          have hsub_v : Subsingleton C_v := ⟨fun x y =>
            Subtype.ext (((hCv_supp x.1).mp x.2).trans ((hCv_supp y.1).mp y.2).symm)⟩
          have hCv_zero :
              (have : Fintype C_v := Fintype.ofFinite _; eptSum C_v.toSimpleGraph) = 0 := by
            let _ : Fintype C_v := Fintype.ofFinite _
            have : Nonempty C_v := C_v.connected_toSimpleGraph.nonempty
            exact eptSum_of_subsingleton C_v.toSimpleGraph
          have hCc_card : (have : Fintype C_c := Fintype.ofFinite _; Fintype.card C_c) = m := by
            let _ : Fintype C_c := Fintype.ofFinite _
            have hbij : Fintype.card C_c = (Finset.univ.erase v).card := by
              refine Finset.card_bij (fun (x : C_c) _ => x.1) ?_ ?_ ?_
              · intro x _
                refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
                have hx : H.connectedComponentMk x.1 = C_c := x.2
                rw [h] at hx
                exact hne_comp hx
              · intro a _ b _ h; exact Subtype.ext h
              · intro w hw
                exact ⟨⟨w, hCc_supp w (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
            rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
            omega
          let _ : Fintype C_c := Fintype.ofFinite _
          have hCc_star : C_c.toSimpleGraph = SimpleGraph.starGraph (⟨c₀, rfl⟩ : C_c) := by
            ext x y
            change H.Adj x.1 y.1 ↔ _
            rw [deleteEdges_adj, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj,
              Set.mem_singleton_iff]
            have hx_ne : x.1 ≠ v := fun h => by
              have hx : H.connectedComponentMk x.1 = C_c := x.2
              rw [h] at hx; exact hne_comp hx
            have hy_ne : y.1 ≠ v := fun h => by
              have hy : H.connectedComponentMk y.1 = C_c := y.2
              rw [h] at hy; exact hne_comp hy
            constructor
            · rintro ⟨⟨hne, h1 | h1⟩, _⟩
              · exact ⟨fun h => hne (congrArg Subtype.val h), Or.inl (Subtype.ext h1)⟩
              · exact ⟨fun h => hne (congrArg Subtype.val h), Or.inr (Subtype.ext h1)⟩
            · rintro ⟨hne, h1 | h1⟩
              · refine ⟨⟨fun h => hne (Subtype.ext h), Or.inl (congrArg Subtype.val h1)⟩,
                  fun heq => ?_⟩
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
                · exact hy_ne h
                · exact hx_ne h
              · refine ⟨⟨fun h => hne (Subtype.ext h), Or.inr (congrArg Subtype.val h1)⟩,
                  fun heq => ?_⟩
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
                · exact hy_ne h
                · exact hx_ne h
          have hCc_val : eptSum C_c.toSimpleGraph = m * (m + 1) / 2 - 1 := by
            rw [hCc_star]
            exact ih ⟨c₀, rfl⟩ hCc_card
          rw [hCv_zero, zero_add]
          change Fintype.card W + eptSum C_c.toSimpleGraph = _
          rw [hcard, hCc_val]
          have hdiv1 : 2 ∣ m * (m + 1) := by
            simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
          have hdiv2 : 2 ∣ (m + 1) * (m + 2) := by
            simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
          have h1 := Nat.mul_div_cancel' hdiv1
          have h2 := Nat.mul_div_cancel' hdiv2
          have hge1 : 1 ≤ m * (m + 1) / 2 := by
            have hm1 : 1 ≤ m := by omega
            have : 2 ≤ m * (m + 1) := by nlinarith
            omega
          have halg : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
          omega
      apply le_antisymm
      · obtain ⟨e₀, he₀⟩ := hne_e
        exact (Finset.inf'_le _ he₀).trans_eq (hterm e₀ he₀)
      · refine Finset.le_inf' _ _ fun e he => (hterm e he).ge

/-- `VPT-sum` of a single-vertex graph is `1`. -/
private lemma vptSum_of_subsingleton {V : Type u} [Fintype V] [Subsingleton V] [Nonempty V]
    {G : SimpleGraph V} : vptSum G = 1 := by
  classical
  have hconn : G.Connected := ⟨fun u v => Subsingleton.elim u v ▸ Reachable.refl u⟩
  rw [vptSum_eq_rec hconn]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have huniv : (Finset.univ : Finset V) = {v₀} := by
    ext v; simp [Subsingleton.elim v v₀]
  have hterm :
      (have : Fintype (G.induce ({v₀}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
       Fintype.card V + ∑ C : (G.induce ({v₀}ᶜ : Set V)).ConnectedComponent,
         (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph)) = 1 := by
    have hemp : IsEmpty {w : V // w ∈ ({v₀}ᶜ : Set V)} := ⟨fun x => x.2 (Subsingleton.elim x.1 v₀)⟩
    have hempC : IsEmpty (G.induce ({v₀}ᶜ : Set V)).ConnectedComponent :=
      ⟨fun C => C.ind fun x => hemp.false x⟩
    let _ : Fintype (G.induce ({v₀}ᶜ : Set V)).ConnectedComponent := fintypeConnectedComponent _
    change Fintype.card V + ∑ C : (G.induce ({v₀}ᶜ : Set V)).ConnectedComponent, _ = 1
    rw [Finset.sum_eq_zero (fun C _ => hempC.elim C), add_zero,
      Fintype.card_eq_one_iff.mpr ⟨v₀, fun x => Subsingleton.elim x v₀⟩]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ v₀)).trans_eq hterm
  · refine Finset.le_inf' _ _ fun v _ => ?_
    rw [Subsingleton.elim v v₀]
    exact hterm.ge

/-- **Closed form for `VPT-sum` on a star**:
for a star graph `G` on `n` vertices, `VPT-sum(G) = 2 * n - 1`. -/
theorem vptSum_of_isStar {V : Type u} [Fintype V] {G : SimpleGraph V} (hstar : IsStar G) :
    vptSum G = 2 * Fintype.card V - 1 := by
  classical
  rcases isStar_iff.mp hstar with ⟨c, rfl⟩
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (c₀ : W), Fintype.card W = n →
      vptSum (SimpleGraph.starGraph c₀) = 2 * n - 1 from
    this (Fintype.card V) c rfl
  intro n
  induction n with
  | zero =>
    intro W _ c₀ hcard
    have := Fintype.card_pos_iff.mpr ⟨c₀⟩
    omega
  | succ m ih =>
    intro W _ c₀ hcard
    rw [vptSum_eq_rec (SimpleGraph.connected_starGraph c₀)]
    have hcenter :
        (have : Fintype ((SimpleGraph.starGraph c₀).induce ({c₀}ᶜ : Set W)).ConnectedComponent :=
          fintypeConnectedComponent _
         Fintype.card W +
           ∑ C : ((SimpleGraph.starGraph c₀).induce ({c₀}ᶜ : Set W)).ConnectedComponent,
             (have : Fintype C := Fintype.ofFinite _
              vptSum C.toSimpleGraph)) = 2 * (m + 1) - 1 := by
      set H := (SimpleGraph.starGraph c₀).induce ({c₀}ᶜ : Set W)
      let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent H
      have hH_bot : ∀ a b : {w : W // w ∈ ({c₀}ᶜ : Set W)}, ¬ H.Adj a b := fun a b hab => by
        rcases (SimpleGraph.starGraph_adj.mp hab).2 with h1 | h1
        · exact a.2 h1
        · exact b.2 h1
      have hwalk_eq : ∀ {a b : {w : W // w ∈ ({c₀}ᶜ : Set W)}}, H.Walk a b → a = b := by
        intro a b p
        cases p with
        | nil => rfl
        | @cons _ _ _ hadj _ => exact absurd hadj (hH_bot _ _)
      have hC_sub : ∀ C : H.ConnectedComponent, Subsingleton C := fun C => ⟨fun x y => by
        obtain ⟨p⟩ := ConnectedComponent.exact (x.2.trans y.2.symm)
        exact Subtype.ext (hwalk_eq p)⟩
      have hC_val : ∀ C : H.ConnectedComponent,
          (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph) = 1 := fun C => by
        let _ : Fintype C := Fintype.ofFinite _
        have : Subsingleton C := hC_sub C
        have : Nonempty C := C.connected_toSimpleGraph.nonempty
        exact vptSum_of_subsingleton
      have hcomp_card : Fintype.card H.ConnectedComponent = m := by
        have hinj : Function.Injective H.connectedComponentMk := fun a b hab => by
          obtain ⟨p⟩ := ConnectedComponent.exact hab
          exact hwalk_eq p
        have hbij : Function.Bijective H.connectedComponentMk :=
          ⟨hinj, fun C => C.ind fun a => ⟨a, rfl⟩⟩
        rw [← Fintype.card_of_bijective hbij]
        have hcompl : Fintype.card {w : W // w ∈ ({c₀}ᶜ : Set W)} =
            (Finset.univ.erase c₀).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro w hw
            exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, hcard]
        omega
      change Fintype.card W + ∑ C : H.ConnectedComponent, _ = _
      simp_rw [hC_val, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcomp_card, hcard]
      omega
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ c₀)).trans_eq hcenter
    · refine Finset.le_inf' _ _ fun v _ => ?_
      by_cases hvc : v = c₀
      · subst hvc; exact hcenter.ge
      · set H := (SimpleGraph.starGraph c₀).induce ({v}ᶜ : Set W)
        let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent H
        have hH_star : H = SimpleGraph.starGraph
            (⟨c₀, fun h => hvc h.symm⟩ : {w : W // w ∈ ({v}ᶜ : Set W)}) := by
          ext a b
          change (SimpleGraph.starGraph c₀).Adj a.1 b.1 ↔ _
          rw [SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
          constructor
          · rintro ⟨hne, h1 | h1⟩
            · exact ⟨fun h => hne (congrArg Subtype.val h), Or.inl (Subtype.ext h1)⟩
            · exact ⟨fun h => hne (congrArg Subtype.val h), Or.inr (Subtype.ext h1)⟩
          · rintro ⟨hne, h1 | h1⟩
            · exact ⟨fun h => hne (Subtype.ext h), Or.inl (congrArg Subtype.val h1)⟩
            · exact ⟨fun h => hne (Subtype.ext h), Or.inr (congrArg Subtype.val h1)⟩
        have hH_conn : H.Connected := hH_star ▸ SimpleGraph.connected_starGraph _
        let C₀ := H.connectedComponentMk ⟨c₀, fun h => hvc h.symm⟩
        have huniq : ∀ C : H.ConnectedComponent, C = C₀ := fun C =>
          C.ind fun w => ConnectedComponent.sound (hH_conn.preconnected w _)
        have hH_card : Fintype.card {w : W // w ∈ ({v}ᶜ : Set W)} = m := by
          have hcompl : Fintype.card {w : W // w ∈ ({v}ᶜ : Set W)} =
              (Finset.univ.erase v).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro w hw
              exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
          rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          omega
        let φ : C₀.toSimpleGraph ≃g H :=
          { toFun := Subtype.val
            invFun := fun w => ⟨w, ConnectedComponent.sound (hH_conn.preconnected w _)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        change 2 * (m + 1) - 1 ≤ Fintype.card W + ∑ C : H.ConnectedComponent, _
        rw [Finset.sum_eq_single C₀ (fun C _ hne => absurd (huniq C) hne)
          (fun h => absurd (Finset.mem_univ C₀) h)]
        let _ : Fintype C₀ := Fintype.ofFinite _
        change 2 * (m + 1) - 1 ≤ Fintype.card W + vptSum C₀.toSimpleGraph
        rw [vptSum_iso φ, hH_star, ih _ hH_card, hcard]
        have hm1 : 1 ≤ m := by
          have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨v, c₀, hvc⟩
          omega
        omega

/-! ### Lemma `lem:leaveslast` (Leaves Are Cut Last in Optimal Clustering Trees) -/

/-- Depth of the hole inside a binary-tree context. -/
@[expose] def BinTreeContext.depth {V : Type u} : BinTreeContext V → ℕ
  | .hole => 0
  | .left C _ => 1 + C.depth
  | .right _ C => 1 + C.depth

/-- Peeling off the innermost (deepest) parent node of a non-hole context. -/
private lemma BinTreeContext.peel_inner {V : Type u} :
    ∀ {C : BinTreeContext V} {k : ℕ}, C.depth = k + 1 →
      ∃ (C' : BinTreeContext V) (a : BinTree V), C'.depth = k ∧
        ((∀ t, C.plug t = C'.plug (.node t a)) ∨ (∀ t, C.plug t = C'.plug (.node a t))) := by
  intro C
  induction C with
  | hole => intro k hk; simp [BinTreeContext.depth] at hk
  | left C₁ r ih =>
    intro k hk
    cases C₁ with
    | hole =>
      simp only [BinTreeContext.depth] at hk
      exact ⟨.hole, r, by simp [BinTreeContext.depth]; omega, Or.inl fun _ => rfl⟩
    | left C₂ r₂ =>
      simp only [BinTreeContext.depth] at hk
      obtain ⟨C', a, hdep, hplug⟩ := ih (k := k - 1) (by simp [BinTreeContext.depth]; omega)
      refine ⟨.left C' r, a, by simp [BinTreeContext.depth, hdep]; omega, ?_⟩
      rcases hplug with h | h
      · exact Or.inl fun t => congrArg (BinTree.node · r) (h t)
      · exact Or.inr fun t => congrArg (BinTree.node · r) (h t)
    | right l₂ C₂ =>
      simp only [BinTreeContext.depth] at hk
      obtain ⟨C', a, hdep, hplug⟩ := ih (k := k - 1) (by simp [BinTreeContext.depth]; omega)
      refine ⟨.left C' r, a, by simp [BinTreeContext.depth, hdep]; omega, ?_⟩
      rcases hplug with h | h
      · exact Or.inl fun t => congrArg (BinTree.node · r) (h t)
      · exact Or.inr fun t => congrArg (BinTree.node · r) (h t)
  | right l C₁ ih =>
    intro k hk
    cases C₁ with
    | hole =>
      simp only [BinTreeContext.depth] at hk
      exact ⟨.hole, l, by simp [BinTreeContext.depth]; omega, Or.inr fun _ => rfl⟩
    | left C₂ r₂ =>
      simp only [BinTreeContext.depth] at hk
      obtain ⟨C', a, hdep, hplug⟩ := ih (k := k - 1) (by simp [BinTreeContext.depth]; omega)
      refine ⟨.right l C', a, by simp [BinTreeContext.depth, hdep]; omega, ?_⟩
      rcases hplug with h | h
      · exact Or.inl fun t => congrArg (BinTree.node l ·) (h t)
      · exact Or.inr fun t => congrArg (BinTree.node l ·) (h t)
    | right l₂ C₂ =>
      simp only [BinTreeContext.depth] at hk
      obtain ⟨C', a, hdep, hplug⟩ := ih (k := k - 1) (by simp [BinTreeContext.depth]; omega)
      refine ⟨.right l C', a, by simp [BinTreeContext.depth, hdep]; omega, ?_⟩
      rcases hplug with h | h
      · exact Or.inl fun t => congrArg (BinTree.node l ·) (h t)
      · exact Or.inr fun t => congrArg (BinTree.node l ·) (h t)

/-- Predicate: `T` is an internal node whose left or right child is a single leaf. -/
private def HasRootLeafChild {V : Type u} (T : BinTree V) : Prop :=
  ∃ l r : BinTree V, T = .node l r ∧ ((∃ v, l = .leaf v) ∨ (∃ v, r = .leaf v))

/-- Plugging a `.node` into any context always yields a `.node`. -/
private lemma plug_node_ne_leaf {V : Type u} (C : BinTreeContext V) (l r : BinTree V) (v : V) :
    C.plug (.node l r) ≠ .leaf v := by
  cases C <;> simp

/-- In a non-hole context, replacing one `.node` with another preserves `HasRootLeafChild`. -/
private lemma hasRootLeafChild_plug_node_iff {V : Type u} {C : BinTreeContext V}
    (hC : C ≠ .hole) (t₁ t₂ u₁ u₂ : BinTree V) :
    HasRootLeafChild (C.plug (.node t₁ t₂)) ↔ HasRootLeafChild (C.plug (.node u₁ u₂)) := by
  cases C with
  | hole => exact absurd rfl hC
  | left C' r₀ =>
    constructor
    · rintro ⟨l, r, heq, hl | hr⟩
      · simp only [BinTreeContext.plug_left, BinTree.node.injEq] at heq
        rcases hl with ⟨v, hv⟩
        exact absurd (heq.1.trans hv) (plug_node_ne_leaf C' t₁ t₂ v)
      · simp only [BinTreeContext.plug_left, BinTree.node.injEq] at heq
        exact ⟨C'.plug (.node u₁ u₂), r₀, rfl, Or.inr (heq.2 ▸ hr)⟩
    · rintro ⟨l, r, heq, hl | hr⟩
      · simp only [BinTreeContext.plug_left, BinTree.node.injEq] at heq
        rcases hl with ⟨v, hv⟩
        exact absurd (heq.1.trans hv) (plug_node_ne_leaf C' u₁ u₂ v)
      · simp only [BinTreeContext.plug_left, BinTree.node.injEq] at heq
        exact ⟨C'.plug (.node t₁ t₂), r₀, rfl, Or.inr (heq.2 ▸ hr)⟩
  | right l₀ C' =>
    constructor
    · rintro ⟨l, r, heq, hl | hr⟩
      · simp only [BinTreeContext.plug_right, BinTree.node.injEq] at heq
        exact ⟨l₀, C'.plug (.node u₁ u₂), rfl, Or.inl (heq.1 ▸ hl)⟩
      · simp only [BinTreeContext.plug_right, BinTree.node.injEq] at heq
        rcases hr with ⟨v, hv⟩
        exact absurd (heq.2.trans hv) (plug_node_ne_leaf C' t₁ t₂ v)
    · rintro ⟨l, r, heq, hl | hr⟩
      · simp only [BinTreeContext.plug_right, BinTree.node.injEq] at heq
        exact ⟨l₀, C'.plug (.node t₁ t₂), rfl, Or.inl (heq.1 ▸ hl)⟩
      · simp only [BinTreeContext.plug_right, BinTree.node.injEq] at heq
        rcases hr with ⟨v, hv⟩
        exact absurd (heq.2.trans hv) (plug_node_ne_leaf C' u₁ u₂ v)

/-- Every pair of distinct vertices in a binary tree is separated by some internal node. -/
private lemma exists_cut_node_of_mem {V : Type u} {T : BinTree V} (hnodup : T.leafList.Nodup)
    {x y : V} (hx : x ∈ T.leafSet) (hy : y ∈ T.leafSet) (hne : x ≠ y) :
    ∃ (C : BinTreeContext V) (b c : BinTree V), C.plug (.node b c) = T ∧
      ((x ∈ b.leafSet ∧ y ∈ c.leafSet) ∨ (y ∈ b.leafSet ∧ x ∈ c.leafSet)) := by
  induction T with
  | leaf v =>
    rw [BinTree.leafSet_leaf, Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  | node l r ihl ihr =>
    rw [BinTree.leafList_node, List.nodup_append] at hnodup
    rcases BinTree.mem_leafSet_node.mp hx with hxl | hxr <;>
      rcases BinTree.mem_leafSet_node.mp hy with hyl | hyr
    · obtain ⟨C, b, c, hplug, hsep⟩ := ihl hnodup.1 hxl hyl
      exact ⟨.left C r, b, c, by simp [hplug], hsep⟩
    · exact ⟨.hole, l, r, rfl, Or.inl ⟨hxl, hyr⟩⟩
    · exact ⟨.hole, l, r, rfl, Or.inr ⟨hyl, hxr⟩⟩
    · obtain ⟨C, b, c, hplug, hsep⟩ := ihr hnodup.2.1 hxr hyr
      exact ⟨.right l C, b, c, by simp [hplug], hsep⟩

/-- A binary tree with `leafSet.card = 1` and `leafList.Nodup` is a single `.leaf`. -/
private lemma eq_leaf_of_card_eq_one {V : Type u} {t : BinTree V} (hnodup : t.leafList.Nodup)
    (hcard : t.leafSet.card = 1) : ∃ v : V, t = .leaf v := by
  cases t with
  | leaf v => exact ⟨v, rfl⟩
  | node l r =>
    have hdisj := BinTree.disjoint_leafSet_of_nodup hnodup
    have hl := Finset.card_pos.mpr l.leafSet_nonempty
    have hr := Finset.card_pos.mpr r.leafSet_nonempty
    classical
    rw [BinTree.leafSet_node, Finset.card_union_of_disjoint hdisj] at hcard
    omega

/-- Compose two one-hole binary-tree contexts: `(C.comp D).plug t = C.plug (D.plug t)`. -/
@[expose] def BinTreeContext.comp {V : Type u} :
    BinTreeContext V → BinTreeContext V → BinTreeContext V
  | .hole, D => D
  | .left C r, D => .left (C.comp D) r
  | .right l C, D => .right l (C.comp D)

/-- Plugging into a composed context equals nested plugging. -/
theorem BinTreeContext.plug_comp {V : Type u} (C D : BinTreeContext V) (t : BinTree V) :
    (C.comp D).plug t = C.plug (D.plug t) := by
  induction C with
  | hole => rfl
  | left C r ih => simp [comp, plug, ih]
  | right l C ih => simp [comp, plug, ih]

/-- In a tree `G`, if `A` and `B` are disjoint nonempty finsets inducing connected subgraphs and
`G[A ∪ B]` is connected, then there is a unique edge of `G` between `A` and `B`. -/
private theorem existsUnique_cutEdge_of_isTree_connected_sub {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} (hTree : G.IsTree) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hconnAB : (G.induce ((A ∪ B : Finset V) : Set V)).Connected)
    (hconnA : (G.induce (A : Set V)).Connected) (hconnB : (G.induce (B : Set V)).Connected) :
    ∃! p : V × V, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
  set S : Finset V := A ∪ B
  have hTreeS : (G.induce (S : Set V)).IsTree := isTree_induce_of_connected hTree hconnAB
  let A' : Finset {v : V // v ∈ (S : Set V)} := Finset.univ.filter fun x => x.1 ∈ A
  let B' : Finset {v : V // v ∈ (S : Set V)} := Finset.univ.filter fun x => x.1 ∈ B
  have hA' : A'.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hB' : B'.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨b, Finset.mem_union_right A hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
  have hcov' : A' ∪ B' = Finset.univ := by
    ext x
    simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp x.2
  have hconnA' : ((G.induce (S : Set V)).induce (A' : Set _)).Connected := by
    let φ : G.induce (A : Set V) ≃g (G.induce (S : Set V)).induce (A' : Set _) :=
      { toFun := fun x => ⟨⟨x.1, Finset.mem_union_left B x.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact
      { preconnected := fun u v => by
          obtain ⟨p⟩ := hconnA.preconnected (φ.symm u) (φ.symm v)
          exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply u) (φ.apply_symm_apply v)⟩
        nonempty := hconnA.nonempty.map φ }
  have hconnB' : ((G.induce (S : Set V)).induce (B' : Set _)).Connected := by
    let φ : G.induce (B : Set V) ≃g (G.induce (S : Set V)).induce (B' : Set _) :=
      { toFun := fun x => ⟨⟨x.1, Finset.mem_union_right A x.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact
      { preconnected := fun u v => by
          obtain ⟨p⟩ := hconnB.preconnected (φ.symm u) (φ.symm v)
          exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply u) (φ.apply_symm_apply v)⟩
        nonempty := hconnB.nonempty.map φ }
  obtain ⟨⟨u₀, v₀⟩, ⟨hu₀, hv₀, hadj₀⟩, huniq'⟩ :=
    existsUnique_cutEdge_of_isTree_connected_partition hTreeS hA' hB' hdisj' hcov' hconnA' hconnB'
  refine ⟨(u₀.1, v₀.1), ⟨(Finset.mem_filter.mp hu₀).2, (Finset.mem_filter.mp hv₀).2, hadj₀⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, hadj⟩
  let u' : {x : V // x ∈ (S : Set V)} := ⟨u, Finset.mem_union_left B hu⟩
  let v' : {x : V // x ∈ (S : Set V)} := ⟨v, Finset.mem_union_right A hv⟩
  have heq := huniq' (u', v') ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hadj⟩
  exact Prod.ext (congrArg (fun p => p.1.1) heq) (congrArg (fun p => p.2.1) heq)

/-- Corollary: `cutEdgeCount G A B = 1` for any connected subtree split `(A, B)` in a tree `G`. -/
private theorem cutEdgeCount_eq_one_of_isTree_connected_sub {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} (hTree : G.IsTree) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hconnAB : (G.induce ((A ∪ B : Finset V) : Set V)).Connected)
    (hconnA : (G.induce (A : Set V)).Connected) (hconnB : (G.induce (B : Set V)).Connected) :
    cutEdgeCount G A B = 1 := by
  classical
  obtain ⟨p, hp, huniq⟩ :=
    existsUnique_cutEdge_of_isTree_connected_sub hTree hA hB hdisj hconnAB hconnA hconnB
  rw [cutEdgeCount_eq_card]
  have hfilt : ((A ×ˢ B).filter fun q => G.Adj q.1 q.2) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨fun ⟨⟨h1, h2⟩, hadj⟩ => huniq q ⟨h1, h2, hadj⟩,
      fun h => h ▸ ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- In a connected induced subgraph `G[S]` with `|S| ≥ 2`, every vertex of `S` has a neighbor in
`S`. -/
private lemma exists_neighbor_in_of_connected {V : Type u} {G : SimpleGraph V}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) (hcard : 2 ≤ S.card)
    {v : V} (hv : v ∈ S) : ∃ w ∈ S, G.Adj v w := by
  classical
  have hne : (S.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  obtain ⟨u, hu⟩ := hne
  rcases Finset.mem_erase.mp hu with ⟨huv, huS⟩
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hv⟩ ⟨u, huS⟩
  cases p with
  | nil => exact absurd rfl huv.symm
  | @cons _ z _ hvz _ => exact ⟨z.1, z.2, hvz⟩

/-- Root-level form of Lemma `lem:leaveslast`: if a tree `G` is not a star, then no optimal
clustering tree of `G` has a leaf as a child of the root. -/
private theorem optimal_root_not_hasRootLeafChild_of_not_isStar {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hTree : G.IsTree) :
    ∀ (d : ℕ) (T : BinTree V) (C : BinTreeContext V) (b c : BinTree V) (x y : V),
      C.depth = d →
      IsOptimalClusteringTree G T →
      HasRootLeafChild T →
      C.plug (.node b c) = T →
      IsInternalEdge G s(x, y) →
      (x ∈ b.leafSet ∧ y ∈ c.leafSet) ∨ (y ∈ b.leafSet ∧ x ∈ c.leafSet) →
      False := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T C b c x y hdep hopt hroot hplug hint hsep
    have hnodup_T : T.leafList.Nodup := hopt.isClusteringTree.nodup
    have hbc_nodup : (BinTree.node b c).leafList.Nodup := nodup_of_plug_nodup C (hplug ▸ hnodup_T)
    have hbc_disj : Disjoint b.leafSet c.leafSet := BinTree.disjoint_leafSet_of_nodup hbc_nodup
    have hconn_bc : (G.induce ((BinTree.node b c).leafSet : Set V)).Connected :=
      optimal_subtree_connected hTree.connected hopt C (.node b c) hplug
    have hconn_b : (G.induce (b.leafSet : Set V)).Connected :=
      optimal_subtree_connected hTree.connected hopt (C.comp (.left .hole c)) b
        (by rw [BinTreeContext.plug_comp]; exact hplug)
    have hconn_c : (G.induce (c.leafSet : Set V)).Connected :=
      optimal_subtree_connected hTree.connected hopt (C.comp (.right b .hole)) c
        (by rw [BinTreeContext.plug_comp]; exact hplug)
    have hconn_bc' : (G.induce ((b.leafSet ∪ c.leafSet : Finset V) : Set V)).Connected := by
      rwa [BinTree.leafSet_node] at hconn_bc
    have hcut_bc : cutEdgeCount G b.leafSet c.leafSet = 1 :=
      cutEdgeCount_eq_one_of_isTree_connected_sub hTree b.leafSet_nonempty c.leafSet_nonempty
        hbc_disj hconn_bc' hconn_b hconn_c
    rcases isInternalEdge_iff.mp hint with ⟨hxy_edge, u₀, v₀, heq_uv, hu₀_deg, hv₀_deg⟩
    have hxy_deg : 2 ≤ G.degree x ∧ 2 ≤ G.degree y := by
      rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu₀_deg, hv₀_deg⟩
      · exact ⟨hv₀_deg, hu₀_deg⟩
    cases d with
    | zero =>
      cases C with
      | left _ _ => simp [BinTreeContext.depth] at hdep
      | right _ _ => simp [BinTreeContext.depth] at hdep
      | hole =>
        change BinTree.node b c = T at hplug
        subst hplug
        have hcov : b.leafSet ∪ c.leafSet = Finset.univ := by
          rw [← BinTree.leafSet_node]; exact hopt.isClusteringTree.leafSet_eq_univ
        rcases hroot with ⟨l, r, heq, ⟨v, rfl⟩ | ⟨v, rfl⟩⟩
        · simp only [BinTree.node.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          -- `b = .leaf v` has `|b| = 1`, yet `v` is an endpoint of internal edge `s(x, y)`
          have hv_deg : 2 ≤ G.degree v := by
            rcases hsep with ⟨hxb, _⟩ | ⟨hyb, _⟩
            · rw [BinTree.leafSet_leaf, Finset.mem_singleton] at hxb
              exact hxb ▸ hxy_deg.1
            · rw [BinTree.leafSet_leaf, Finset.mem_singleton] at hyb
              exact hyb ▸ hxy_deg.2
          have hsub : (G.neighborFinset v).image (fun w => (v, w)) ⊆
              ((BinTree.leaf v).leafSet ×ˢ c.leafSet).filter (fun p => G.Adj p.1 p.2) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
            have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
            have hwc : w ∈ c.leafSet := by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ w) with h | h
              · rw [BinTree.leafSet_leaf, Finset.mem_singleton] at h
                exact absurd h hvw.ne.symm
              · exact h
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨by simp, hwc⟩, hvw⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)] at hle
          rw [cutEdgeCount_eq_card] at hcut_bc
          rw [SimpleGraph.degree] at hv_deg
          omega
        · simp only [BinTree.node.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hv_deg : 2 ≤ G.degree v := by
            rcases hsep with ⟨_, hyc⟩ | ⟨_, hxc⟩
            · rw [BinTree.leafSet_leaf, Finset.mem_singleton] at hyc
              exact hyc ▸ hxy_deg.2
            · rw [BinTree.leafSet_leaf, Finset.mem_singleton] at hxc
              exact hxc ▸ hxy_deg.1
          have hsub : (G.neighborFinset v).image (fun w => (w, v)) ⊆
              (b.leafSet ×ˢ (BinTree.leaf v).leafSet).filter (fun p => G.Adj p.1 p.2) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
            have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
            have hwb : w ∈ b.leafSet := by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ w) with h | h
              · exact h
              · rw [BinTree.leafSet_leaf, Finset.mem_singleton] at h
                exact absurd h hvw.ne.symm
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hwb, by simp⟩, hvw.symm⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)] at hle
          rw [cutEdgeCount_eq_card] at hcut_bc
          rw [SimpleGraph.degree] at hv_deg
          omega
    | succ k =>
      obtain ⟨C', a, hC'_dep, hpeel⟩ := BinTreeContext.peel_inner hdep
      -- Normalize to `T₁ = C'.plug (.node a (.node b c))` (swapping children at `C'` if needed)
      have hnorm : ∃ T₁ : BinTree V,
          IsOptimalClusteringTree G T₁ ∧ HasRootLeafChild T₁ ∧
          C'.plug (.node a (.node b c)) = T₁ := by
        rcases hpeel with hleft | hright
        · let T₁ := C'.plug (.node a (.node b c))
          have hT_eq : C'.plug (.node (.node b c) a) = T := (hleft (.node b c)).symm.trans hplug
          have hnodup_parent : (BinTree.node (.node b c) a).leafList.Nodup :=
            nodup_of_plug_nodup C' (hT_eq ▸ hnodup_T)
          have hset_sw : (BinTree.node (.node b c) a).leafSet =
              (BinTree.node a (.node b c)).leafSet := by
            simp [BinTree.leafSet_node, Finset.union_comm]
          have hclust₁ : T₁.IsClusteringTree :=
            BinTreeContext.isClusteringTree_plug C' hset_sw (nodup_swap hnodup_parent)
              (hT_eq ▸ hopt.isClusteringTree)
          have hcost₁ : dcCost G T₁ = dcValue G := by
            have hadd := dcCost_plug_add G C' hset_sw
            have hsw := dcCost_swap G (.node b c) a
            have hopt_eq : dcCost G (C'.plug (.node (.node b c) a)) = dcValue G :=
              hT_eq.symm ▸ hopt.dcCost_eq
            dsimp only [T₁]
            omega
          have hroot₁ : HasRootLeafChild T₁ := by
            by_cases hC0 : C' = .hole
            · subst hC0
              change BinTree.node (.node b c) a = T at hT_eq
              subst hT_eq
              rcases hroot with ⟨l, r, heq, ⟨v, hv⟩ | ⟨v, hv⟩⟩
              · simp only [BinTree.node.injEq] at heq
                cases heq.1.trans hv
              · simp only [BinTree.node.injEq] at heq
                exact ⟨a, .node b c, rfl, Or.inl ⟨v, heq.2.trans hv⟩⟩
            · exact (hasRootLeafChild_plug_node_iff hC0 (.node b c) a a (.node b c)).mp
                (hT_eq ▸ hroot)
          exact ⟨T₁, isOptimalClusteringTree_iff.mpr ⟨hclust₁, hcost₁⟩, hroot₁, rfl⟩
        · exact ⟨T, hopt, hroot, (hright (.node b c)).symm.trans hplug⟩
      rcases hnorm with ⟨T₁, hopt₁, hroot₁, hplug₁⟩
      have hnodup₁ : (BinTree.node a (.node b c)).leafList.Nodup :=
        nodup_of_plug_nodup C' (hplug₁ ▸ hopt₁.isClusteringTree.nodup)
      have ha_bc_disj : Disjoint a.leafSet (b.leafSet ∪ c.leafSet) := by
        simpa [BinTree.leafSet_node] using BinTree.disjoint_leafSet_of_nodup hnodup₁
      have hab_disj : Disjoint a.leafSet b.leafSet := (Finset.disjoint_union_right.mp ha_bc_disj).1
      have hac_disj : Disjoint a.leafSet c.leafSet := (Finset.disjoint_union_right.mp ha_bc_disj).2
      have hconn_abc : (G.induce ((BinTree.node a (.node b c)).leafSet : Set V)).Connected :=
        optimal_subtree_connected hTree.connected hopt₁ C' (.node a (.node b c)) hplug₁
      have hconn_abc' :
          (G.induce ((a.leafSet ∪ (b.leafSet ∪ c.leafSet) : Finset V) : Set V)).Connected := by
        rwa [BinTree.leafSet_node, BinTree.leafSet_node] at hconn_abc
      have hconn_a : (G.induce (a.leafSet : Set V)).Connected :=
        optimal_subtree_connected hTree.connected hopt₁ (C'.comp (.left .hole (.node b c))) a
          (by rw [BinTreeContext.plug_comp]; exact hplug₁)
      -- Unique edge `(u_a, v_a)` between `a` and `b ∪ c`
      obtain ⟨⟨u_a, v_a⟩, ⟨hu_a, hv_a, hadj_a⟩, huniq_a⟩ :=
        existsUnique_cutEdge_of_isTree_connected_sub hTree a.leafSet_nonempty
          (by simpa [BinTree.leafSet_node] using (BinTree.node b c).leafSet_nonempty) ha_bc_disj
          hconn_abc' hconn_a hconn_bc'
      have hcut_a_bc : cutEdgeCount G a.leafSet (b.leafSet ∪ c.leafSet) = 1 :=
        cutEdgeCount_eq_one_of_isTree_connected_sub hTree a.leafSet_nonempty
          (by simpa [BinTree.leafSet_node] using (BinTree.node b c).leafSet_nonempty) ha_bc_disj
          hconn_abc' hconn_a hconn_bc'
      -- `v_a` has degree `≥ 2` in `G` (adjacent to `u_a` and to a neighbor in `b ∪ c`)
      have hva_deg : 2 ≤ G.degree v_a := by
        have hbc_card2 : 2 ≤ (b.leafSet ∪ c.leafSet).card := by
          rw [Finset.card_union_of_disjoint hbc_disj]
          have hb1 := Finset.card_pos.mpr b.leafSet_nonempty
          have hc1 := Finset.card_pos.mpr c.leafSet_nonempty
          omega
        obtain ⟨w, hw_bc, hvw⟩ := exists_neighbor_in_of_connected hconn_bc' hbc_card2 hv_a
        have hne_uw : u_a ≠ w := fun h =>
          Finset.disjoint_left.mp ha_bc_disj hu_a (h ▸ hw_bc)
        have hsub : ({u_a, w} : Finset V) ⊆ G.neighborFinset v_a := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr hadj_a.symm
          · exact (G.mem_neighborFinset _ _).mpr hvw
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne_uw] at hle
        exact hle
      -- By IH at depth `k < k + 1`, `s(u_a, v_a)` cannot be an internal edge of `G`
      have hua_lt2 : G.degree u_a < 2 := by
        by_contra hge2
        have hint_a : IsInternalEdge G s(u_a, v_a) :=
          isInternalEdge_iff.mpr ⟨hadj_a, u_a, v_a, rfl, by omega, hva_deg⟩
        exact ih k (Nat.lt_succ_self k) T₁ C' a (.node b c) u_a v_a hC'_dep hopt₁ hroot₁ hplug₁
          hint_a (Or.inl ⟨hu_a, by simpa [BinTree.leafSet_node] using hv_a⟩)
      -- Hence `a.leafSet.card = 1` (so `a = .leaf u_a`)
      have ha_card1 : a.leafSet.card = 1 := by
        by_contra hne1
        have ha_pos := Finset.card_pos.mpr a.leafSet_nonempty
        have ha_ge2 : 2 ≤ a.leafSet.card := by omega
        obtain ⟨w, hw_a, huw⟩ := exists_neighbor_in_of_connected hconn_a ha_ge2 hu_a
        have hne_vw : v_a ≠ w := fun h =>
          Finset.disjoint_left.mp ha_bc_disj hw_a (h ▸ hv_a)
        have hsub : ({v_a, w} : Finset V) ⊆ G.neighborFinset u_a := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr hadj_a
          · exact (G.mem_neighborFinset _ _).mpr huw
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne_vw] at hle
        rw [SimpleGraph.degree] at hua_lt2
        omega
      -- WLOG `v_a ∈ b.leafSet` (swap `b` and `c` inside `T₁` if `v_a ∈ c.leafSet`)
      have hstep : ∀ (b' c' : BinTree V) (T₂ : BinTree V),
          IsOptimalClusteringTree G T₂ → HasRootLeafChild T₂ →
          C'.plug (.node a (.node b' c')) = T₂ →
          cutEdgeCount G b'.leafSet c'.leafSet = 1 →
          v_a ∈ b'.leafSet →
          (x ∈ b'.leafSet ∧ y ∈ c'.leafSet) ∨ (y ∈ b'.leafSet ∧ x ∈ c'.leafSet) →
          False := by
        intro b' c' T₂ hopt₂ hroot₂ hplug₂ hcut_b'c' hva_b' hsep'
        have hnodup₂ : (BinTree.node a (.node b' c')).leafList.Nodup :=
          nodup_of_plug_nodup C' (hplug₂ ▸ hopt₂.isClusteringTree.nodup)
        have ha_b'c'_disj : Disjoint a.leafSet (b'.leafSet ∪ c'.leafSet) := by
          simpa [BinTree.leafSet_node] using BinTree.disjoint_leafSet_of_nodup hnodup₂
        have hb'c'_disj : Disjoint b'.leafSet c'.leafSet := by
          rw [BinTree.leafList_node, List.nodup_append] at hnodup₂
          exact BinTree.disjoint_leafSet_of_nodup hnodup₂.2.1
        have hcut_a_b' : cutEdgeCount G a.leafSet b'.leafSet = 1 := by
          have hpos : 0 < cutEdgeCount G a.leafSet b'.leafSet :=
            cutEdgeCount_pos_iff.mpr ⟨u_a, hu_a, v_a, hva_b', hadj_a⟩
          have hsum := cutEdgeCount_union_right G a.leafSet b'.leafSet c'.leafSet hb'c'_disj
          have htot : cutEdgeCount G a.leafSet (b'.leafSet ∪ c'.leafSet) = 1 := by
            have hconn_b'c' := optimal_subtree_connected hTree.connected hopt₂
              (C'.comp (.right a .hole)) (.node b' c')
              (by rw [BinTreeContext.plug_comp]; exact hplug₂)
            have hconn_ab'c' := optimal_subtree_connected hTree.connected hopt₂
              C' (.node a (.node b' c')) hplug₂
            rw [BinTree.leafSet_node] at hconn_b'c'
            rw [BinTree.leafSet_node, BinTree.leafSet_node] at hconn_ab'c'
            exact cutEdgeCount_eq_one_of_isTree_connected_sub hTree a.leafSet_nonempty
              (by simpa [BinTree.leafSet_node] using (BinTree.node b' c').leafSet_nonempty)
              ha_b'c'_disj hconn_ab'c' hconn_a hconn_b'c'
          omega
        -- Apply left rotation: `T_rot = C'.plug (.node (.node a b') c')`
        let T_rot := C'.plug (.node (.node a b') c')
        have hclust_rot : T_rot.IsClusteringTree :=
          BinTreeContext.isClusteringTree_plug C' (leafSet_rotate_left a b' c')
            (nodup_rotate_left hnodup₂) (hplug₂ ▸ hopt₂.isClusteringTree)
        have hrot := rotation_lemma_nat G C' a b' c' hnodup₂
        rw [hplug₂, hopt₂.dcCost_eq, ha_card1, hcut_b'c', hcut_a_b'] at hrot
        have hle_rot : dcValue G ≤ dcCost G T_rot := dcValue_le hclust_rot
        by_cases hc'1 : c'.leafSet.card = 1
        · -- Subcase 2: `c' = .leaf z_c`, swap children at `C'` and invoke IH at depth `k < k + 1`!
          have hnodup_c' : c'.leafList.Nodup := by
            rw [BinTree.leafList_node, List.nodup_append] at hnodup₂
            rw [BinTree.leafList_node, List.nodup_append] at hnodup₂
            exact hnodup₂.2.1.2.1
          obtain ⟨z_c, rfl⟩ := eq_leaf_of_card_eq_one hnodup_c' hc'1
          let T_sw := C'.plug (.node (.leaf z_c) (.node a b'))
          have hset_sw : (BinTree.node (.node a b') (.leaf z_c)).leafSet =
              (BinTree.node (.leaf z_c) (.node a b')).leafSet := by
            simp [BinTree.leafSet_node, Finset.union_comm]
          have hclust_sw : T_sw.IsClusteringTree :=
            BinTreeContext.isClusteringTree_plug C' hset_sw
              (nodup_swap (nodup_rotate_left hnodup₂)) hclust_rot
          have hcost_sw : dcCost G T_sw = dcValue G := by
            have hadd := dcCost_plug_add G C' hset_sw
            have hsw := dcCost_swap G (.node a b') (.leaf z_c)
            change dcCost G (C'.plug (.node (.leaf z_c) (.node a b'))) = dcValue G
            change dcCost G (C'.plug (.node (.node a b') (.leaf z_c))) + _ = _ at hadd
            rw [BinTree.leafSet_leaf, Finset.card_singleton] at hrot
            omega
          have hroot_sw : HasRootLeafChild T_sw := by
            by_cases hC0 : C' = .hole
            · subst hC0
              exact ⟨.leaf z_c, .node a b', rfl, Or.inl ⟨z_c, rfl⟩⟩
            · exact (hasRootLeafChild_plug_node_iff hC0 a (.node b' (.leaf z_c))
                (.leaf z_c) (.node a b')).mp (hplug₂ ▸ hroot₂)
          have hsep_sw : (x ∈ (BinTree.leaf z_c).leafSet ∧ y ∈ (BinTree.node a b').leafSet) ∨
              (y ∈ (BinTree.leaf z_c).leafSet ∧ x ∈ (BinTree.node a b').leafSet) := by
            rcases hsep' with ⟨hxb', hyc'⟩ | ⟨hyb', hxc'⟩
            · exact Or.inr ⟨hyc', BinTree.mem_leafSet_node.mpr (Or.inr hxb')⟩
            · exact Or.inl ⟨hxc', BinTree.mem_leafSet_node.mpr (Or.inr hyb')⟩
          exact ih k (Nat.lt_succ_self k) T_sw C' (.leaf z_c) (.node a b') x y hC'_dep
            (isOptimalClusteringTree_iff.mpr ⟨hclust_sw, hcost_sw⟩) hroot_sw rfl hint hsep_sw
        · -- Subcase 1: `2 ≤ c'.leafSet.card`, strict decrease contradicts optimality!
          have hc'_pos := Finset.card_pos.mpr c'.leafSet_nonempty
          dsimp only [T_rot] at hle_rot
          omega
      rcases Finset.mem_union.mp hv_a with hva_b | hva_c
      · exact hstep b c T₁ hopt₁ hroot₁ hplug₁ hcut_bc hva_b hsep
      · -- Swap `b` and `c` inside `C'.comp (.right a .hole)`
        let D := C'.comp (.right a .hole)
        let T₂ := C'.plug (.node a (.node c b))
        have hT₁_D : D.plug (.node b c) = T₁ := by
          rw [BinTreeContext.plug_comp]; exact hplug₁
        have hT₂_D : D.plug (.node c b) = T₂ := by
          rw [BinTreeContext.plug_comp]; rfl
        have hset_bc : (BinTree.node b c).leafSet = (BinTree.node c b).leafSet := by
          simp [BinTree.leafSet_node, Finset.union_comm]
        have hclust₂ : T₂.IsClusteringTree := hT₂_D ▸
          BinTreeContext.isClusteringTree_plug D hset_bc (nodup_swap hbc_nodup)
            (hT₁_D ▸ hopt₁.isClusteringTree)
        have hcost₂ : dcCost G T₂ = dcValue G := by
          have hadd := dcCost_plug_add G D hset_bc
          have hsw := dcCost_swap G b c
          rw [hT₁_D, hT₂_D, hopt₁.dcCost_eq] at hadd
          omega
        have hroot₂ : HasRootLeafChild T₂ := by
          by_cases hC0 : C' = .hole
          · subst hC0
            change BinTree.node a (.node b c) = T₁ at hplug₁
            subst hplug₁
            rcases hroot₁ with ⟨l, r, heq, ⟨v, hv⟩ | ⟨v, hv⟩⟩
            · simp only [BinTree.node.injEq] at heq
              exact ⟨a, .node c b, rfl, Or.inl ⟨v, heq.1.trans hv⟩⟩
            · simp only [BinTree.node.injEq] at heq
              cases heq.2.trans hv
          · exact (hasRootLeafChild_plug_node_iff hC0 a (.node b c) a (.node c b)).mp
              (hplug₁ ▸ hroot₁)
        have hcut_cb : cutEdgeCount G c.leafSet b.leafSet = 1 := by
          rw [cutEdgeCount_comm]; exact hcut_bc
        have hsep_cb : (x ∈ c.leafSet ∧ y ∈ b.leafSet) ∨ (y ∈ c.leafSet ∧ x ∈ b.leafSet) := by
          rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        exact hstep c b T₂ (isOptimalClusteringTree_iff.mpr ⟨hclust₂, hcost₂⟩) hroot₂ rfl
          hcut_cb hva_c hsep_cb

/-- **Lemma** (`lem:leaveslast`, part 1, `main.tex:529-532`):
in an optimal clustering tree `T` of a finite tree `G`, for any internal node `t = node l r` of `T`
such that the induced subgraph `G[t]` is not a star, neither `l` nor `r` is a leaf of `T`. -/
theorem optimal_internal_children_not_leaf_of_not_isStar {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hTree : G.IsTree) {T : BinTree V} (hopt : IsOptimalClusteringTree G T)
    (C : BinTreeContext V) (l r : BinTree V) (hplug : C.plug (.node l r) = T)
    (hnotstar : ¬ IsStar (G.induce ((BinTree.node l r).leafSet : Set V))) :
    (∀ v : V, l ≠ .leaf v) ∧ (∀ v : V, r ≠ .leaf v) := by
  classical
  set S : Set V := ((BinTree.node l r).leafSet : Set V)
  have hconnS : (G.induce S).Connected :=
    optimal_subtree_connected hTree.connected hopt C (.node l r) hplug
  have hTreeS : (G.induce S).IsTree := isTree_induce_of_connected hTree hconnS
  have hsub_opt := IsOptimalClusteringTree.subtree (C := C) (t := .node l r) (hplug ▸ hopt)
  obtain ⟨e, he⟩ := (not_isStar_iff_exists_internalEdge hTreeS).mp hnotstar
  induction e using Sym2.ind with
  | _ x y =>
    have hxy_ne : x ≠ y := fun h => (isInternalEdge_iff.mp he).1.ne (congrArg Subtype.val h)
    have hnodupS := hsub_opt.isClusteringTree.nodup
    have hx_mem : x ∈ (liftSubtree S (.node l r)
        (fun w hw => BinTree.mem_leafSet.mpr hw)).leafSet := by
      rw [hsub_opt.isClusteringTree.leafSet_eq_univ]; exact Finset.mem_univ x
    have hy_mem : y ∈ (liftSubtree S (.node l r)
        (fun w hw => BinTree.mem_leafSet.mpr hw)).leafSet := by
      rw [hsub_opt.isClusteringTree.leafSet_eq_univ]; exact Finset.mem_univ y
    obtain ⟨C₀, b₀, c₀, hplug₀, hsep₀⟩ := exists_cut_node_of_mem hnodupS hx_mem hy_mem hxy_ne
    have hnotroot : ¬ HasRootLeafChild (liftSubtree S (.node l r)
        (fun w hw => BinTree.mem_leafSet.mpr hw)) := fun hroot =>
      optimal_root_not_hasRootLeafChild_of_not_isStar hTreeS C₀.depth _ C₀ b₀ c₀ x y rfl
        hsub_opt hroot hplug₀ he hsep₀
    constructor
    · intro v hl
      apply hnotroot
      refine ⟨liftSubtree S l _, liftSubtree S r _, rfl, Or.inl ?_⟩
      subst hl
      exact ⟨⟨v, BinTree.mem_leafSet.mpr (by simp)⟩, rfl⟩
    · intro v hr
      apply hnotroot
      refine ⟨liftSubtree S l _, liftSubtree S r _, rfl, Or.inr ?_⟩
      subst hr
      exact ⟨⟨v, BinTree.mem_leafSet.mpr (by simp)⟩, rfl⟩

/-- **Lemma** (`lem:leaveslast`, part 2, `main.tex:529-532`):
in an optimal clustering tree `T` of a finite tree `G`, if an internal node `t = node l r` induces a
non-star `G[t]`, then the unique edge of `G` cut between `l` and `r` is an internal edge of `G[t]`
and hence also an internal edge of `G`. -/
theorem optimal_cut_isInternalEdge_of_not_isStar {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hTree : G.IsTree) {T : BinTree V} (hopt : IsOptimalClusteringTree G T)
    (C : BinTreeContext V) (l r : BinTree V) (hplug : C.plug (.node l r) = T)
    (hnotstar : ¬ IsStar (G.induce ((BinTree.node l r).leafSet : Set V))) :
    ∃ u ∈ l.leafSet, ∃ v ∈ r.leafSet,
      (∀ u' ∈ l.leafSet, ∀ v' ∈ r.leafSet, G.Adj u' v' → u' = u ∧ v' = v) ∧
      IsInternalEdge G s(u, v) := by
  classical
  have hnotleaf := optimal_internal_children_not_leaf_of_not_isStar hTree hopt C l r hplug hnotstar
  have hnodup := nodup_of_plug_nodup C (hplug ▸ hopt.isClusteringTree.nodup)
  have hdisj := BinTree.disjoint_leafSet_of_nodup hnodup
  have hconn_lr := optimal_subtree_connected hTree.connected hopt C (.node l r) hplug
  rw [BinTree.leafSet_node] at hconn_lr
  have hconn_l := optimal_subtree_connected hTree.connected hopt (C.comp (.left .hole r)) l
    (by rw [BinTreeContext.plug_comp]; exact hplug)
  have hconn_r := optimal_subtree_connected hTree.connected hopt (C.comp (.right l .hole)) r
    (by rw [BinTreeContext.plug_comp]; exact hplug)
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, huniq⟩ := existsUnique_cutEdge_of_isTree_connected_sub hTree
    l.leafSet_nonempty r.leafSet_nonempty hdisj hconn_lr hconn_l hconn_r
  have hnodup_l : l.leafList.Nodup := by
    rw [BinTree.leafList_node, List.nodup_append] at hnodup; exact hnodup.1
  have hnodup_r : r.leafList.Nodup := by
    rw [BinTree.leafList_node, List.nodup_append] at hnodup; exact hnodup.2.1
  have hl_ge2 : 2 ≤ l.leafSet.card := by
    have hpos := Finset.card_pos.mpr l.leafSet_nonempty
    by_contra hlt
    obtain ⟨w, hw⟩ := eq_leaf_of_card_eq_one hnodup_l (by omega)
    exact hnotleaf.1 w hw
  have hr_ge2 : 2 ≤ r.leafSet.card := by
    have hpos := Finset.card_pos.mpr r.leafSet_nonempty
    by_contra hlt
    obtain ⟨w, hw⟩ := eq_leaf_of_card_eq_one hnodup_r (by omega)
    exact hnotleaf.2 w hw
  obtain ⟨u', hu', huu'⟩ := exists_neighbor_in_of_connected hconn_l hl_ge2 hu
  obtain ⟨v', hv', hvv'⟩ := exists_neighbor_in_of_connected hconn_r hr_ge2 hv
  have hdeg_u : 2 ≤ G.degree u := by
    have hne : v ≠ u' := fun h => Finset.disjoint_left.mp hdisj hu' (h ▸ hv)
    have hsub : ({v, u'} : Finset V) ⊆ G.neighborFinset u := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr huv
      · exact (G.mem_neighborFinset _ _).mpr huu'
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    exact hle
  have hdeg_v : 2 ≤ G.degree v := by
    have hne : u ≠ v' := fun h => Finset.disjoint_left.mp hdisj (h ▸ hu) hv'
    have hsub : ({u, v'} : Finset V) ⊆ G.neighborFinset v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr huv.symm
      · exact (G.mem_neighborFinset _ _).mpr hvv'
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    exact hle
  refine ⟨u, hu, v, hv, fun u₁ hu₁ v₁ hv₁ hadj => ?_,
    isInternalEdge_iff.mpr ⟨huv, u, v, rfl, hdeg_u, hdeg_v⟩⟩
  have heq := huniq (u₁, v₁) ⟨hu₁, hv₁, hadj⟩
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- **Recursive characterization of `DC-value` over internal edges for non-star trees**:
for any finite non-star tree `G`,
`DC-value(G) = min_{e internal} (n(G) + ∑_{C ∈ cc(G - e)} DC-value(C))`. -/
theorem dcValue_eq_inf_internalEdges {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidablePred (IsInternalEdge G)]
    (hTree : G.IsTree) (hnotstar : ¬ IsStar G) :
    dcValue G =
      (G.edgeFinset.filter (IsInternalEdge G)).inf'
        (by
          obtain ⟨e, he⟩ := (not_isStar_iff_exists_internalEdge hTree).mp hnotstar
          exact ⟨e, Finset.mem_filter.mpr
            ⟨G.mem_edgeFinset.mpr (isInternalEdge_iff.mp he).1, he⟩⟩)
        (fun e =>
          have : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
          Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
            (have : Fintype C := by classical exact Fintype.ofFinite _
             dcValue C.toSimpleGraph)) := by
  classical
  have hne_int : (G.edgeFinset.filter (IsInternalEdge G)).Nonempty := by
    obtain ⟨e, he⟩ := (not_isStar_iff_exists_internalEdge hTree).mp hnotstar
    exact ⟨e, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (isInternalEdge_iff.mp he).1, he⟩⟩
  have hne_e : G.edgeFinset.Nonempty := by
    obtain ⟨e, he⟩ := hne_int
    exact ⟨e, (Finset.mem_filter.mp he).1⟩
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun e he => ?_
    rw [← eptSum_eq_dcValue hTree.connected, eptSum_eq_rec hTree.connected hne_e]
    have hle := Finset.inf'_le (f := fun e =>
      have : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
      Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _
         eptSum C.toSimpleGraph)) (Finset.mem_filter.mp he).1
    refine hle.trans_eq ?_
    let _ : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
    change Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; eptSum C.toSimpleGraph) =
      Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)
    congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    let _ : Fintype C := Fintype.ofFinite _
    exact eptSum_eq_dcValue C.connected_toSimpleGraph
  · have : Nonempty V := hTree.connected.nonempty
    obtain ⟨T, hopt⟩ := exists_isOptimalClusteringTree G
    cases T with
    | leaf v =>
      exfalso
      apply hnotstar
      have hsub : Subsingleton V := ⟨fun a b => by
        have ha := hopt.isClusteringTree.mem_leafList a
        have hb := hopt.isClusteringTree.mem_leafList b
        simp only [BinTree.leafList_leaf, List.mem_singleton] at ha hb
        exact ha.trans hb.symm⟩
      refine isStar_iff.mpr ⟨v, ?_⟩
      ext a b
      simp [Subsingleton.elim a b]
    | node l r =>
      have hcov : l.leafSet ∪ r.leafSet = Finset.univ := by
        rw [← BinTree.leafSet_node]; exact hopt.isClusteringTree.leafSet_eq_univ
      have hnotstar_ind : ¬ IsStar (G.induce ((BinTree.node l r).leafSet : Set V)) := by
        intro hst
        rcases isStar_iff.mp hst with ⟨c, hc⟩
        apply hnotstar
        refine isStar_iff.mpr ⟨c.1, ?_⟩
        ext a b
        have ha : a ∈ (BinTree.node l r).leafSet := by
          rw [hopt.isClusteringTree.leafSet_eq_univ]; exact Finset.mem_univ a
        have hb : b ∈ (BinTree.node l r).leafSet := by
          rw [hopt.isClusteringTree.leafSet_eq_univ]; exact Finset.mem_univ b
        have heq := iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hc) ⟨a, ha⟩) ⟨b, hb⟩)
        change G.Adj a b ↔ (SimpleGraph.starGraph c).Adj ⟨a, ha⟩ ⟨b, hb⟩ at heq
        rw [heq, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
        simp [Subtype.ext_iff]
      obtain ⟨u, hu, v, hv, huniq, hint⟩ :=
        optimal_cut_isInternalEdge_of_not_isStar hTree hopt .hole l r rfl hnotstar_ind
      set e := s(u, v)
      have he_mem : e ∈ G.edgeFinset.filter (IsInternalEdge G) :=
        Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (isInternalEdge_iff.mp hint).1, hint⟩
      refine (Finset.inf'_le _ he_mem).trans ?_
      have hdisj : Disjoint l.leafSet r.leafSet :=
        BinTree.disjoint_leafSet_of_nodup hopt.isClusteringTree.nodup
      have hconn_l := optimal_subtree_connected hTree.connected hopt (.left .hole r) l rfl
      have hconn_r := optimal_subtree_connected hTree.connected hopt (.right l .hole) r rfl
      set H := G.deleteEdges {e}
      let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent H
      let C_l := H.connectedComponentMk u
      let C_r := H.connectedComponentMk v
      have hno_cross : ∀ a ∈ l.leafSet, ∀ b ∈ r.leafSet, ¬ H.Adj a b := fun a ha b hb hadj => by
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
        obtain ⟨rfl, rfl⟩ := huniq a ha b hb hadj.1
        exact hadj.2 rfl
      have hCl_mem : ∀ w : V, w ∈ l.leafSet → H.connectedComponentMk w = C_l := fun w hw => by
        obtain ⟨p⟩ := hconn_l.preconnected ⟨w, hw⟩ ⟨u, hu⟩
        apply ConnectedComponent.sound
        let emb : G.induce (l.leafSet : Set V) →g H :=
          { toFun := Subtype.val
            map_rel' := fun {a b} hab => by
              rw [deleteEdges_adj, Set.mem_singleton_iff]
              refine ⟨hab, fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Finset.disjoint_left.mp hdisj b.2 (h2 ▸ hv)
              · exact Finset.disjoint_left.mp hdisj a.2 (h1 ▸ hv) }
        exact ⟨p.map emb⟩
      have hCr_mem : ∀ w : V, w ∈ r.leafSet → H.connectedComponentMk w = C_r := fun w hw => by
        obtain ⟨p⟩ := hconn_r.preconnected ⟨w, hw⟩ ⟨v, hv⟩
        apply ConnectedComponent.sound
        let emb : G.induce (r.leafSet : Set V) →g H :=
          { toFun := Subtype.val
            map_rel' := fun {a b} hab => by
              rw [deleteEdges_adj, Set.mem_singleton_iff]
              refine ⟨hab, fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp hdisj (h1 ▸ hu) a.2
              · exact Finset.disjoint_left.mp hdisj (h2 ▸ hu) b.2 }
        exact ⟨p.map emb⟩
      have hne_lr : C_l ≠ C_r := by
        intro heq
        obtain ⟨p⟩ := ConnectedComponent.exact heq
        suffices ∀ {a b : V} (q : H.Walk a b), a ∈ l.leafSet → b ∈ r.leafSet → False from
          this p hu hv
        intro a b q ha hb
        induction q with
        | nil => exact Finset.disjoint_left.mp hdisj ha hb
        | @cons a z b haz q ihq =>
          rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ z) with hzL | hzR
          · exact ihq hzL hb
          · exact hno_cross a ha z hzR haz
      have huniv_H : (Finset.univ : Finset H.ConnectedComponent) = {C_l, C_r} := by
        ext C
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        refine C.ind fun w => ?_
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ w) with hwL | hwR
        · exact Or.inl (hCl_mem w hwL)
        · exact Or.inr (hCr_mem w hwR)
      let φ_l : C_l.toSimpleGraph ≃g G.induce (l.leafSet : Set V) :=
        { toFun := fun x => ⟨x.1, by
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x.1) with h | h
            · exact h
            · exact absurd (x.2.symm.trans (hCr_mem x.1 h)) hne_lr⟩
          invFun := fun x => ⟨x.1, hCl_mem x.1 x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {a b} => by
            change G.Adj a.1 b.1 ↔ H.Adj a.1 b.1
            rw [deleteEdges_adj, Set.mem_singleton_iff]
            refine ⟨fun h => ⟨h, fun heq => ?_⟩, fun h => h.1⟩
            have haL : a.1 ∈ l.leafSet := by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ a.1) with h' | h'
              · exact h'
              · exact absurd (a.2.symm.trans (hCr_mem a.1 h')) hne_lr
            have hbL : b.1 ∈ l.leafSet := by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ b.1) with h' | h'
              · exact h'
              · exact absurd (b.2.symm.trans (hCr_mem b.1 h')) hne_lr
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Finset.disjoint_left.mp hdisj hbL (h2 ▸ hv)
            · exact Finset.disjoint_left.mp hdisj haL (h1 ▸ hv) }
      let φ_r : C_r.toSimpleGraph ≃g G.induce (r.leafSet : Set V) :=
        { toFun := fun x => ⟨x.1, by
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x.1) with h | h
            · exact absurd ((hCl_mem x.1 h).symm.trans x.2) hne_lr
            · exact h⟩
          invFun := fun x => ⟨x.1, hCr_mem x.1 x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {a b} => by
            change G.Adj a.1 b.1 ↔ H.Adj a.1 b.1
            rw [deleteEdges_adj, Set.mem_singleton_iff]
            refine ⟨fun h => ⟨h, fun heq => ?_⟩, fun h => h.1⟩
            have haR : a.1 ∈ r.leafSet := by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ a.1) with h' | h'
              · exact absurd ((hCl_mem a.1 h').symm.trans a.2) hne_lr
              · exact h'
            have hbR : b.1 ∈ r.leafSet := by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ b.1) with h' | h'
              · exact absurd ((hCl_mem b.1 h').symm.trans b.2) hne_lr
              · exact h'
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Finset.disjoint_left.mp hdisj (h1 ▸ hu) haR
            · exact Finset.disjoint_left.mp hdisj (h2 ▸ hu) hbR }
      change Fintype.card V + ∑ C : H.ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph) ≤ dcValue G
      rw [huniv_H, Finset.sum_pair hne_lr]
      let _ : Fintype C_l := Fintype.ofFinite _
      let _ : Fintype C_r := Fintype.ofFinite _
      change Fintype.card V + (dcValue C_l.toSimpleGraph + dcValue C_r.toSimpleGraph) ≤ dcValue G
      have hdl : dcValue C_l.toSimpleGraph = dcCost G l := by
        rw [dcValue_iso φ_l]
        have hl_opt := IsOptimalClusteringTree.subtree (C := .left .hole r) (t := l) hopt
        rw [← hl_opt.dcCost_eq, dcCost_induce_map_val, map_val_liftSubtree]
      have hdr : dcValue C_r.toSimpleGraph = dcCost G r := by
        rw [dcValue_iso φ_r]
        have hr_opt := IsOptimalClusteringTree.subtree (C := .right l .hole) (t := r) hopt
        rw [← hr_opt.dcCost_eq, dcCost_induce_map_val, map_val_liftSubtree]
      have hcut1 : cutEdgeCount G l.leafSet r.leafSet = 1 :=
        cutEdgeCount_eq_one_of_isTree_connected_partition hTree l.leafSet_nonempty
          r.leafSet_nonempty hdisj hcov hconn_l hconn_r
      rw [hdl, hdr, ← hopt.dcCost_eq, dcCost_node, hcut1, one_mul, hcov, Finset.card_univ]
      omega

end Papers.arxiv_2105_12093

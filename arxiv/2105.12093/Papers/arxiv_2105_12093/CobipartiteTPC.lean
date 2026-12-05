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

public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.PartitionTrees
public import Papers.arxiv_2105_12093.TriviallyPerfect
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Co-Bipartite Trivially Perfect Supergraphs and Clique Reduction Primitives

Supporting structural lemmas and polynomial-time reduction definitions for Corollary `cor:nphard`
(`main.tex:506-508`) of `arXiv:2105.12093`.

## Main results

* `vptSumForest_eq_vptSum_of_connected`: on any connected finite graph, `vptSumForest G = vptSum G`.
* `cobipartite_triviallyPerfect_structure`: every connected trivially perfect graph partitioned
  into two cliques `V₁, V₂` equals the complete graph minus a biclique `S × F₀` with `S ⊆ V₁`,
  `F₀ ⊆ V₂`.
* `complete_delete_biclique_isTriviallyPerfect`: conversely, deleting any disjoint biclique
  `S × F₀` from the complete graph produces a trivially perfect graph.
* `card_edgeFinset_complete_delete_biclique`: exact edge count `m(K_W - S×F₀) + |S|·|F₀| = C(W,2)`.
* `cubic_max_le`, `eq_two_mul_of_cubic_max_eq`: unique maximum of `(3r - t) · C(t, 2)` at `t = 2r`.
* `computableInPolyTime_cliqueToTpc`: polynomial-time certificate for the Clique-to-TPC reduction.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

universe u

/-! ### Connected `vptSumForest` and Strict-Pair Counting -/

/-- On a connected finite graph, `vptSumForest G = vptSum G`. -/
theorem vptSumForest_eq_vptSum_of_connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : vptSumForest G = vptSum G := by
  classical
  let _ : Fintype G.ConnectedComponent := fintypeConnectedComponent G
  rw [vptSumForest_eq_sum]
  obtain ⟨v₀⟩ := hG.nonempty
  set C₀ := G.connectedComponentMk v₀
  have huniq : ∀ C : G.ConnectedComponent, C = C₀ := fun C =>
    C.ind fun w => ConnectedComponent.sound (hG.preconnected w v₀)
  rw [Finset.sum_eq_single C₀]
  · let _ : Fintype C₀ := Fintype.ofFinite _
    let φ : C₀.toSimpleGraph ≃g G :=
      { toFun := Subtype.val
        invFun := fun w => ⟨w, ConnectedComponent.sound (hG.preconnected w v₀)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact vptSum_iso φ
  · intro C _ hne; exact absurd (huniq C) hne
  · intro h; exact absurd (Finset.mem_univ C₀) h

/-- The number of strictly ordered pairs `(a, b) ∈ S × S` with `a < b` equals
`S.card * (S.card - 1) / 2`. -/
theorem card_lt_pairs_eq_choose2 (S : Finset ℕ) :
    ((S ×ˢ S).filter fun p => p.1 < p.2).card = S.card * (S.card - 1) / 2 := by
  let ltS := (S ×ˢ S).filter fun p => p.1 < p.2
  let gtS := (S ×ˢ S).filter fun p => p.2 < p.1
  have hdisj : Disjoint ltS gtS := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hswap : gtS.card = ltS.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro ⟨a, b⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩, rfl⟩
  have hunion : ltS ∪ gtS = (S ×ˢ S).filter fun p => p.1 ≠ p.2 := by
    ext ⟨a, b⟩
    simp only [ltS, gtS, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
    · rintro ⟨h, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hne_card : ((S ×ˢ S).filter fun p => p.1 ≠ p.2).card = S.card * (S.card - 1) := by
    rw [Finset.card_filter, Finset.sum_product]
    have hrow : ∀ u ∈ S, ∑ v ∈ S, (if u ≠ v then 1 else 0) = S.card - 1 := fun u hu => by
      rw [← Finset.card_filter]
      have : S.filter (fun v => u ≠ v) = S.erase u := by
        ext v; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [this, Finset.card_erase_of_mem hu]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  have h2 : 2 * ltS.card = S.card * (S.card - 1) := by
    rw [← hne_card, ← hunion, Finset.card_union_of_disjoint hdisj, hswap]
    omega
  change ltS.card = S.card * (S.card - 1) / 2
  omega

/-! ### Co-Bipartite Trivially Perfect Supergraphs -/

/-- Every connected trivially perfect graph whose vertices are partitioned into two cliques
`V₁` and `V₂` is obtained from the complete graph by deleting all edges between some
`S ⊆ V₁` and `F₀ ⊆ V₂`. -/
theorem cobipartite_triviallyPerfect_structure {W : Type u} [Fintype W] [DecidableEq W]
    {H' : SimpleGraph W} (T : VertexPartitionTree H') (hH' : H' = T.closureGraph)
    (V₁ V₂ : Finset W) (hdisj : Disjoint V₁ V₂) (hcov : V₁ ∪ V₂ = Finset.univ)
    (hcl₁ : H'.IsClique (V₁ : Set W)) (hcl₂ : H'.IsClique (V₂ : Set W)) :
    ∃ S F₀ : Finset W, S ⊆ V₁ ∧ F₀ ⊆ V₂ ∧
      ∀ x y : W, H'.Adj x y ↔ x ≠ y ∧ ¬((x ∈ S ∧ y ∈ F₀) ∨ (y ∈ S ∧ x ∈ F₀)) := by
  classical
  suffices ∀ (n : ℕ) {U : Type u} [Fintype U] [DecidableEq U] {G : SimpleGraph U}
      (T : VertexPartitionTree G) (_hG : G = T.closureGraph)
      (V₁ V₂ : Finset U) (_hdisj : Disjoint V₁ V₂) (_hcov : V₁ ∪ V₂ = Finset.univ)
      (_hcl₁ : G.IsClique (V₁ : Set U)) (_hcl₂ : G.IsClique (V₂ : Set U))
      (_hn : Fintype.card U ≤ n),
      ∃ S F₀ : Finset U, S ⊆ V₁ ∧ F₀ ⊆ V₂ ∧
        ∀ x y : U, G.Adj x y ↔ x ≠ y ∧ ¬((x ∈ S ∧ y ∈ F₀) ∨ (y ∈ S ∧ x ∈ F₀)) from
    this (Fintype.card W) T hH' V₁ V₂ hdisj hcov hcl₁ hcl₂ le_rfl
  intro n
  induction n with
  | zero =>
    intro U _ _ G T _ V₁ V₂ _ _ _ _ hn
    obtain ⟨u⟩ := T.connected.nonempty
    have := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  | succ n ih =>
    intro U _ _ G T hG V₁ V₂ hdisj hcov hcl₁ hcl₂ hn
    cases T with
    | node r hconn children =>
      have hruniv : ∀ x : U, x ≠ r → G.Adj r x := by
        intro x hxr
        rw [hG, VertexPartitionTree.closureGraph_adj]
        exact ⟨hxr.symm, Or.inl (Or.inl rfl)⟩
      by_cases h1 : (V₁.erase r).Nonempty
      · by_cases h2 : (V₂.erase r).Nonempty
        · obtain ⟨u₀, hu₀⟩ := h1
          obtain ⟨v₀, hv₀⟩ := h2
          have hu₀_ne : u₀ ≠ r := (Finset.mem_erase.mp hu₀).1
          have hv₀_ne : v₀ ≠ r := (Finset.mem_erase.mp hv₀).1
          set C₁ := (G.induce ({r}ᶜ : Set U)).connectedComponentMk ⟨u₀, hu₀_ne⟩
          set C₂ := (G.induce ({r}ᶜ : Set U)).connectedComponentMk ⟨v₀, hv₀_ne⟩
          have hV1_in : ∀ u (hu : u ∈ V₁.erase r),
              (G.induce ({r}ᶜ : Set U)).connectedComponentMk ⟨u, (Finset.mem_erase.mp hu).1⟩ =
                C₁ := by
            intro u hu
            by_cases heq : u = u₀
            · subst heq; rfl
            · have hadj : (G.induce ({r}ᶜ : Set U)).Adj ⟨u, (Finset.mem_erase.mp hu).1⟩
                  ⟨u₀, hu₀_ne⟩ :=
                hcl₁ (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu₀).2 heq
              exact ConnectedComponent.sound hadj.reachable
          have hV2_in : ∀ v (hv : v ∈ V₂.erase r),
              (G.induce ({r}ᶜ : Set U)).connectedComponentMk ⟨v, (Finset.mem_erase.mp hv).1⟩ =
                C₂ := by
            intro v hv
            by_cases heq : v = v₀
            · subst heq; rfl
            · have hadj : (G.induce ({r}ᶜ : Set U)).Adj ⟨v, (Finset.mem_erase.mp hv).1⟩
                  ⟨v₀, hv₀_ne⟩ :=
                hcl₂ (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv₀).2 heq
              exact ConnectedComponent.sound hadj.reachable
          by_cases hCeq : C₁ = C₂
          · have hC1_all : ∀ x : {w : U // w ∈ ({r}ᶜ : Set U)}, x ∈ C₁.supp := fun x => by
              have hmem : x.1 ∈ V₁ ∪ V₂ := hcov ▸ Finset.mem_univ x.1
              rcases Finset.mem_union.mp hmem with hx₁ | hx₂
              · exact hV1_in x.1 (Finset.mem_erase.mpr ⟨x.2, hx₁⟩)
              · exact (hV2_in x.1 (Finset.mem_erase.mpr ⟨x.2, hx₂⟩)).trans hCeq.symm
            let _ : Fintype C₁ := Fintype.ofFinite _
            have hC1_eq : C₁.toSimpleGraph = (children C₁).closureGraph := by
              ext a b
              have h1' : C₁.toSimpleGraph.Adj a b ↔ G.Adj a.1.1 b.1.1 := Iff.rfl
              have h2' : G.Adj a.1.1 b.1.1 ↔
                  (VertexPartitionTree.node r hconn children).closureGraph.Adj a.1.1 b.1.1 :=
                iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hG) a.1.1) b.1.1)
              rw [h1', h2', VertexPartitionTree.closureGraph_adj,
                VertexPartitionTree.closureGraph_adj]
              have hne : a.1.1 ≠ b.1.1 ↔ a ≠ b :=
                ⟨fun h heq => h (congrArg (fun z => z.1.1) heq),
                 fun h heq => h (Subtype.ext (Subtype.ext heq))⟩
              have hanc_iff : ∀ x y : C₁,
                  (VertexPartitionTree.node r hconn children).IsAncestor x.1.1 y.1.1 ↔
                    (children C₁).IsAncestor x y := by
                intro x y
                rw [VertexPartitionTree.isAncestor_node]
                constructor
                · rintro (hx | ⟨D, _, _, hxD, hyD, h⟩)
                  · exact absurd hx x.1.2
                  · have hD : D = C₁ := hxD.symm.trans x.2
                    subst hD; exact h
                · intro h; exact Or.inr ⟨C₁, x.1.2, y.1.2, x.2, y.2, h⟩
              rw [hne, hanc_iff a b, hanc_iff b a]
            let W₁ : Finset C₁ := Finset.univ.filter (fun x : C₁ => x.1.1 ∈ V₁)
            let W₂ : Finset C₁ := Finset.univ.filter (fun x : C₁ => x.1.1 ∈ V₂)
            have hW_disj : Disjoint W₁ W₂ := by
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
            have hW_cov : W₁ ∪ W₂ = Finset.univ := by
              ext x
              simp only [W₁, W₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true]
              exact Finset.mem_union.mp (hcov ▸ Finset.mem_univ x.1.1)
            have hW_cl₁ : C₁.toSimpleGraph.IsClique (W₁ : Set C₁) := fun a ha b hb hab =>
              hcl₁ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
                (fun h => hab (Subtype.ext (Subtype.ext h)))
            have hW_cl₂ : C₁.toSimpleGraph.IsClique (W₂ : Set C₁) := fun a ha b hb hab =>
              hcl₂ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
                (fun h => hab (Subtype.ext (Subtype.ext h)))
            have hcard_C1 : Fintype.card C₁ ≤ n := by
              have hle1 : Fintype.card C₁ ≤ Fintype.card {w : U // w ∈ ({r}ᶜ : Set U)} :=
                Fintype.card_subtype_le _
              have h2' : Fintype.card {w : U // w ∈ ({r}ᶜ : Set U)} = Fintype.card U - 1 := by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fintype.card_subtype_compl,
                  Fintype.card_unique]
              have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨r⟩
              omega
            obtain ⟨S', F₀', hS'sub, hF'sub, hadj'⟩ :=
              ih (children C₁) hC1_eq W₁ W₂ hW_disj hW_cov hW_cl₁ hW_cl₂ hcard_C1
            refine ⟨S'.image (fun x : C₁ => x.1.1), F₀'.image (fun x : C₁ => x.1.1), ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
              exact (Finset.mem_filter.mp (hS'sub ha)).2
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
              exact (Finset.mem_filter.mp (hF'sub ha)).2
            · intro x y
              by_cases hxr : x = r
              · subst hxr
                constructor
                · intro hadj
                  refine ⟨hadj.ne, fun h => ?_⟩
                  rcases h with ⟨hrS, _⟩ | ⟨_, hrF⟩
                  · rcases Finset.mem_image.mp hrS with ⟨a, _, ha⟩
                    exact a.1.2 (Set.mem_singleton_iff.mpr ha)
                  · rcases Finset.mem_image.mp hrF with ⟨a, _, ha⟩
                    exact a.1.2 (Set.mem_singleton_iff.mpr ha)
                · rintro ⟨hne, _⟩; exact hruniv y hne.symm
              · by_cases hyr : y = r
                · subst hyr
                  constructor
                  · intro hadj
                    refine ⟨hadj.ne, fun h => ?_⟩
                    rcases h with ⟨_, hrF⟩ | ⟨hrS, _⟩
                    · rcases Finset.mem_image.mp hrF with ⟨a, _, ha⟩
                      exact a.1.2 (Set.mem_singleton_iff.mpr ha)
                    · rcases Finset.mem_image.mp hrS with ⟨a, _, ha⟩
                      exact a.1.2 (Set.mem_singleton_iff.mpr ha)
                  · rintro ⟨hne, _⟩; exact (hruniv x hne).symm
                · let ax : C₁ := ⟨⟨x, hxr⟩, hC1_all ⟨x, hxr⟩⟩
                  let ay : C₁ := ⟨⟨y, hyr⟩, hC1_all ⟨y, hyr⟩⟩
                  have hax : x ∈ S'.image (fun z : C₁ => z.1.1) ↔ ax ∈ S' := by
                    simp only [Finset.mem_image]
                    exact ⟨fun ⟨a, ha, h⟩ => by
                      have : a = ax := Subtype.ext (Subtype.ext h)
                      exact this ▸ ha, fun h => ⟨ax, h, rfl⟩⟩
                  have hay : y ∈ S'.image (fun z : C₁ => z.1.1) ↔ ay ∈ S' := by
                    simp only [Finset.mem_image]
                    exact ⟨fun ⟨a, ha, h⟩ => by
                      have : a = ay := Subtype.ext (Subtype.ext h)
                      exact this ▸ ha, fun h => ⟨ay, h, rfl⟩⟩
                  have hfx : x ∈ F₀'.image (fun z : C₁ => z.1.1) ↔ ax ∈ F₀' := by
                    simp only [Finset.mem_image]
                    exact ⟨fun ⟨a, ha, h⟩ => by
                      have : a = ax := Subtype.ext (Subtype.ext h)
                      exact this ▸ ha, fun h => ⟨ax, h, rfl⟩⟩
                  have hfy : y ∈ F₀'.image (fun z : C₁ => z.1.1) ↔ ay ∈ F₀' := by
                    simp only [Finset.mem_image]
                    exact ⟨fun ⟨a, ha, h⟩ => by
                      have : a = ay := Subtype.ext (Subtype.ext h)
                      exact this ▸ ha, fun h => ⟨ay, h, rfl⟩⟩
                  have hne_iff : x ≠ y ↔ ax ≠ ay :=
                    ⟨fun h heq => h (congrArg (fun z => z.1.1) heq),
                     fun h heq => h (Subtype.ext (Subtype.ext heq))⟩
                  have hadj_xy : G.Adj x y ↔ C₁.toSimpleGraph.Adj ax ay := Iff.rfl
                  rw [hadj_xy, hadj' ax ay, hne_iff, hax, hay, hfx, hfy]
          · refine ⟨V₁.erase r, V₂.erase r, Finset.erase_subset _ _, Finset.erase_subset _ _, ?_⟩
            intro x y
            by_cases hxr : x = r
            · subst hxr
              constructor
              · intro hadj
                exact ⟨hadj.ne, fun h => by rcases h with ⟨h', _⟩ | ⟨_, h'⟩ <;> simp at h'⟩
              · rintro ⟨hne, _⟩; exact hruniv y hne.symm
            · by_cases hyr : y = r
              · subst hyr
                constructor
                · intro hadj
                  exact ⟨hadj.ne, fun h => by rcases h with ⟨_, h'⟩ | ⟨h', _⟩ <;> simp at h'⟩
                · rintro ⟨hne, _⟩; exact (hruniv x hne).symm
              · constructor
                · intro hadj
                  refine ⟨hadj.ne, fun h => ?_⟩
                  have hrC : (G.induce ({r}ᶜ : Set U)).connectedComponentMk ⟨x, hxr⟩ =
                      (G.induce ({r}ᶜ : Set U)).connectedComponentMk ⟨y, hyr⟩ :=
                    ConnectedComponent.sound (Adj.reachable (show (G.induce ({r}ᶜ : Set U)).Adj
                      ⟨x, hxr⟩ ⟨y, hyr⟩ from hadj))
                  rcases h with ⟨hx₁, hy₂⟩ | ⟨hy₁, hx₂⟩
                  · exact hCeq ((hV1_in x hx₁).symm.trans (hrC.trans (hV2_in y hy₂)))
                  · exact hCeq ((hV1_in y hy₁).symm.trans (hrC.symm.trans (hV2_in x hx₂)))
                · rintro ⟨hne, hnot⟩
                  rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with hx₁ | hx₂ <;>
                    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ y) with hy₁ | hy₂
                  · exact hcl₁ hx₁ hy₁ hne
                  · exact absurd (Or.inl ⟨Finset.mem_erase.mpr ⟨hxr, hx₁⟩,
                      Finset.mem_erase.mpr ⟨hyr, hy₂⟩⟩) hnot
                  · exact absurd (Or.inr ⟨Finset.mem_erase.mpr ⟨hyr, hy₁⟩,
                      Finset.mem_erase.mpr ⟨hxr, hx₂⟩⟩) hnot
                  · exact hcl₂ hx₂ hy₂ hne
        · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, fun x y => ?_⟩
          simp only [Finset.notMem_empty, and_false, or_self, not_false_eq_true,
            and_true]
          refine ⟨fun h => h.ne, fun hne => ?_⟩
          by_cases hxr : x = r
          · subst hxr; exact hruniv y hne.symm
          · by_cases hyr : y = r
            · subst hyr; exact (hruniv x hne).symm
            · have hx₁ : x ∈ V₁ := by
                rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with h | h
                · exact h
                · exact absurd ⟨x, Finset.mem_erase.mpr ⟨hxr, h⟩⟩ h2
              have hy₁ : y ∈ V₁ := by
                rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ y) with h | h
                · exact h
                · exact absurd ⟨y, Finset.mem_erase.mpr ⟨hyr, h⟩⟩ h2
              exact hcl₁ hx₁ hy₁ hne
      · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, fun x y => ?_⟩
        simp only [Finset.notMem_empty, and_false, or_self, not_false_eq_true,
          and_true]
        refine ⟨fun h => h.ne, fun hne => ?_⟩
        by_cases hxr : x = r
        · subst hxr; exact hruniv y hne.symm
        · by_cases hyr : y = r
          · subst hyr; exact (hruniv x hne).symm
          · have hx₂ : x ∈ V₂ := by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with h | h
              · exact absurd ⟨x, Finset.mem_erase.mpr ⟨hxr, h⟩⟩ h1
              · exact h
            have hy₂ : y ∈ V₂ := by
              rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ y) with h | h
              · exact absurd ⟨y, Finset.mem_erase.mpr ⟨hyr, h⟩⟩ h1
              · exact h
            exact hcl₂ hx₂ hy₂ hne

/-- Deleting a disjoint biclique `S × F₀` from the complete graph always yields a trivially
perfect graph. -/
theorem complete_delete_biclique_isTriviallyPerfect {W : Type u} [Finite W]
    (S F₀ : Finset W) (hdisj : Disjoint S F₀) :
    IsTriviallyPerfect (
      { Adj := fun x y => x ≠ y ∧ ¬((x ∈ S ∧ y ∈ F₀) ∨ (y ∈ S ∧ x ∈ F₀))
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun h' => h h'.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ } : SimpleGraph W) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  suffices ∀ (n : ℕ) {U : Type u} [Fintype U] (S F₀ : Finset U)
      (_hdisj : Disjoint S F₀) (_hn : Fintype.card U ≤ n),
      IsTriviallyPerfect (
        { Adj := fun x y => x ≠ y ∧ ¬((x ∈ S ∧ y ∈ F₀) ∨ (y ∈ S ∧ x ∈ F₀))
          symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun h' => h h'.symm⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ } : SimpleGraph U) from
    this (Fintype.card W) S F₀ hdisj le_rfl
  intro n
  induction n with
  | zero =>
    intro U _ S F₀ _ hn
    rw [isTriviallyPerfect_iff]
    intro C
    have := Fintype.card_pos_iff.mpr ⟨C.out⟩
    omega
  | succ n ih =>
    intro U _ S F₀ hdisj hn
    have hcomplete : ∀ {A : Type u} [Fintype A] (K : SimpleGraph A),
        (∀ a b : A, K.Adj a b ↔ a ≠ b) → Nonempty A →
        ∃ T : VertexPartitionTree K, K = T.closureGraph := by
      intro A _ K hK hne
      suffices ∀ (m : ℕ) {B : Type u} [Fintype B] (K : SimpleGraph B),
          (∀ a b : B, K.Adj a b ↔ a ≠ b) → Nonempty B → Fintype.card B ≤ m →
          ∃ T : VertexPartitionTree K, K = T.closureGraph from
        this (Fintype.card A) K hK hne le_rfl
      intro m
      induction m with
      | zero =>
        intro B _ _ _ hne hm
        have := Fintype.card_pos_iff.mpr hne
        omega
      | succ m ihm =>
        intro B _ K hK hne hm
        obtain ⟨r⟩ := hne
        have hconnK : K.Connected :=
          { preconnected := fun a b => by
              by_cases hab : a = b
              · subst hab; exact Reachable.refl _
              · exact ((hK a b).mpr hab).reachable
            nonempty := ⟨r⟩ }
        have hch : ∀ C : (K.induce ({r}ᶜ : Set B)).ConnectedComponent,
            ∃ TC : VertexPartitionTree C.toSimpleGraph, C.toSimpleGraph = TC.closureGraph := by
          intro C
          let _ : Fintype C := Fintype.ofFinite _
          have hcardC : Fintype.card C ≤ m := by
            have h1 : Fintype.card C ≤ Fintype.card {w : B // w ∈ ({r}ᶜ : Set B)} :=
              Fintype.card_subtype_le _
            have h2 : Fintype.card {w : B // w ∈ ({r}ᶜ : Set B)} = Fintype.card B - 1 := by
              simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fintype.card_subtype_compl,
                Fintype.card_unique]
            have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨r⟩
            omega
          refine ihm C.toSimpleGraph (fun a b => ?_) C.connected_toSimpleGraph.nonempty hcardC
          change K.Adj a.1.1 b.1.1 ↔ a ≠ b
          rw [hK]
          exact ⟨fun h heq => h (congrArg (fun z => z.1.1) heq),
            fun h heq => h (Subtype.ext (Subtype.ext heq))⟩
        refine ⟨.node r hconnK (fun C => (hch C).choose), ?_⟩
        ext a b
        rw [hK, VertexPartitionTree.closureGraph_adj]
        constructor
        · intro hne
          refine ⟨hne, ?_⟩
          by_cases har : a = r
          · exact Or.inl (Or.inl har)
          · by_cases hbr : b = r
            · exact Or.inr (Or.inl hbr)
            · set C := (K.induce ({r}ᶜ : Set B)).connectedComponentMk ⟨a, har⟩
              have hbC : (⟨b, hbr⟩ : {w : B // w ∈ ({r}ᶜ : Set B)}) ∈ C.supp := by
                have hadj : (K.induce ({r}ᶜ : Set B)).Adj ⟨b, hbr⟩ ⟨a, har⟩ := (hK b a).mpr hne.symm
                exact ConnectedComponent.sound hadj.reachable
              have hadjC : C.toSimpleGraph.Adj ⟨⟨a, har⟩, rfl⟩ ⟨⟨b, hbr⟩, hbC⟩ := (hK a b).mpr hne
              rw [(hch C).choose_spec, VertexPartitionTree.closureGraph_adj] at hadjC
              rcases hadjC.2 with h1 | h2
              · exact Or.inl (Or.inr ⟨C, har, hbr, rfl, hbC, h1⟩)
              · exact Or.inr (Or.inr ⟨C, hbr, har, hbC, rfl, h2⟩)
        · exact And.left
    rw [isTriviallyPerfect_iff]
    intro C
    let _ : Fintype C := Fintype.ofFinite _
    by_cases hU : ∃ u : C, u.1 ∉ S ∧ u.1 ∉ F₀
    · obtain ⟨r, hrS, hrF⟩ := hU
      have hch : ∀ D : (C.toSimpleGraph.induce ({r}ᶜ : Set C)).ConnectedComponent,
          ∃ TD : VertexPartitionTree D.toSimpleGraph, D.toSimpleGraph = TD.closureGraph := by
        let _ : Fintype {w : C // w ∈ ({r}ᶜ : Set C)} := Fintype.ofFinite _
        have hcard_del : Fintype.card {w : C // w ∈ ({r}ᶜ : Set C)} ≤ n := by
          have h1 : Fintype.card {w : C // w ∈ ({r}ᶜ : Set C)} = Fintype.card C - 1 := by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fintype.card_subtype_compl,
              Fintype.card_unique]
          have h2 : Fintype.card C ≤ Fintype.card U := Fintype.card_subtype_le _
          have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨r⟩
          omega
        let S' : Finset {w : C // w ∈ ({r}ᶜ : Set C)} :=
          Finset.univ.filter (fun w => w.1.1 ∈ S)
        let F₀' : Finset {w : C // w ∈ ({r}ᶜ : Set C)} :=
          Finset.univ.filter (fun w => w.1.1 ∈ F₀)
        have hdisj' : Disjoint S' F₀' := by
          rw [Finset.disjoint_left]
          intro x hxS hxF
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hxF).2
        have hTP' := ih S' F₀' hdisj' hcard_del
        have hG'_eq : C.toSimpleGraph.induce ({r}ᶜ : Set C) =
            ({ Adj := fun x y => x ≠ y ∧ ¬((x ∈ S' ∧ y ∈ F₀') ∨ (y ∈ S' ∧ x ∈ F₀'))
               symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun h' => h h'.symm⟩⟩
               loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ } :
              SimpleGraph {w : C // w ∈ ({r}ᶜ : Set C)}) := by
          ext a b
          simp only [S', F₀', Finset.mem_filter, Finset.mem_univ, true_and]
          change (a.1.1 ≠ b.1.1 ∧ ¬((a.1.1 ∈ S ∧ b.1.1 ∈ F₀) ∨ (b.1.1 ∈ S ∧ a.1.1 ∈ F₀))) ↔ _
          have hne : a.1.1 ≠ b.1.1 ↔ a ≠ b :=
            ⟨fun h heq => h (congrArg (fun z => z.1.1) heq),
             fun h heq => h (Subtype.ext (Subtype.ext heq))⟩
          rw [hne]
        rw [← hG'_eq, isTriviallyPerfect_iff] at hTP'
        exact hTP'
      refine ⟨.node r C.connected_toSimpleGraph (fun D => (hch D).choose), ?_⟩
      ext a b
      rw [VertexPartitionTree.closureGraph_adj]
      by_cases har : a = r
      · subst har
        constructor
        · intro hadj; exact ⟨hadj.ne, Or.inl (Or.inl rfl)⟩
        · rintro ⟨hne, _⟩
          exact ⟨fun h => hne (Subtype.ext h), fun h => by
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hrS h1
            · exact hrF h2⟩
      · by_cases hbr : b = r
        · subst hbr
          constructor
          · intro hadj; exact ⟨hadj.ne, Or.inr (Or.inl rfl)⟩
          · rintro ⟨hne, _⟩
            exact ⟨fun h => hne (Subtype.ext h), fun h => by
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hrF h2
              · exact hrS h1⟩
        · constructor
          · intro hadj
            set D := (C.toSimpleGraph.induce ({r}ᶜ : Set C)).connectedComponentMk ⟨a, har⟩
            have hbD : (⟨b, hbr⟩ : {w : C // w ∈ ({r}ᶜ : Set C)}) ∈ D.supp :=
              ConnectedComponent.sound (Adj.reachable (show (C.toSimpleGraph.induce
                ({r}ᶜ : Set C)).Adj ⟨b, hbr⟩ ⟨a, har⟩ from hadj.symm))
            have hadjD : D.toSimpleGraph.Adj ⟨⟨a, har⟩, rfl⟩ ⟨⟨b, hbr⟩, hbD⟩ := hadj
            rw [(hch D).choose_spec, VertexPartitionTree.closureGraph_adj] at hadjD
            refine ⟨hadj.ne, ?_⟩
            rcases hadjD.2 with h1 | h2
            · exact Or.inl (Or.inr ⟨D, har, hbr, rfl, hbD, h1⟩)
            · exact Or.inr (Or.inr ⟨D, hbr, har, hbD, rfl, h2⟩)
          · rintro ⟨hne, h | h⟩
            · rcases h with rfl | ⟨D, _, _, haD, hbD, hanc⟩
              · exact absurd rfl har
              · have hadjT : ((hch D).choose).closureGraph.Adj ⟨⟨a, har⟩, haD⟩ ⟨⟨b, hbr⟩, hbD⟩ :=
                  (VertexPartitionTree.closureGraph_adj _).mpr
                    ⟨fun heq => hne (congrArg (fun z => z.1.1) heq), Or.inl hanc⟩
                rw [← (hch D).choose_spec] at hadjT
                exact hadjT
            · rcases h with rfl | ⟨D, _, _, hbD, haD, hanc⟩
              · exact absurd rfl hbr
              · have hadjT : ((hch D).choose).closureGraph.Adj ⟨⟨a, har⟩, haD⟩ ⟨⟨b, hbr⟩, hbD⟩ :=
                  (VertexPartitionTree.closureGraph_adj _).mpr
                    ⟨fun heq => hne (congrArg (fun z => z.1.1) heq), Or.inr hanc⟩
                rw [← (hch D).choose_spec] at hadjT
                exact hadjT
    · push Not at hU
      have hC_complete : ∀ a b : C, C.toSimpleGraph.Adj a b ↔ a ≠ b := by
        intro a b
        refine ⟨fun h => h.ne, fun hne => ?_⟩
        refine ⟨fun h => hne (Subtype.ext h), fun h => ?_⟩
        obtain ⟨p⟩ := C.connected_toSimpleGraph.preconnected a b
        have hsame : ∀ {x y : C}, C.toSimpleGraph.Walk x y → (x.1 ∈ S ↔ y.1 ∈ S) := by
          intro x y q
          induction q with
          | nil => exact Iff.rfl
          | @cons x y z hxy q ihq =>
            have hstep : x.1 ∈ S ↔ y.1 ∈ S := by
              constructor
              · intro hxS
                by_contra hyS
                have hyF : y.1 ∈ F₀ := hU y hyS
                exact hxy.2 (Or.inl ⟨hxS, hyF⟩)
              · intro hyS
                by_contra hxS
                have hxF : x.1 ∈ F₀ := hU x hxS
                exact hxy.2 (Or.inr ⟨hyS, hxF⟩)
            exact hstep.trans ihq
        have habS : a.1 ∈ S ↔ b.1 ∈ S := hsame p
        rcases h with ⟨haS, hbF⟩ | ⟨hbS, haF⟩
        · exact Finset.disjoint_left.mp hdisj (habS.mp haS) hbF
        · exact Finset.disjoint_left.mp hdisj (habS.mpr hbS) haF
      exact hcomplete C.toSimpleGraph hC_complete C.connected_toSimpleGraph.nonempty

/-- Edge count of the complete graph minus a disjoint biclique `S × F₀`. -/
theorem card_edgeFinset_complete_delete_biclique {W : Type u} [Fintype W]
    (H' : SimpleGraph W) [DecidableRel H'.Adj] (S F₀ : Finset W) (hdisj : Disjoint S F₀)
    (hH' : ∀ x y : W, H'.Adj x y ↔ x ≠ y ∧ ¬((x ∈ S ∧ y ∈ F₀) ∨ (y ∈ S ∧ x ∈ F₀))) :
    H'.edgeFinset.card + S.card * F₀.card = Fintype.card W * (Fintype.card W - 1) / 2 := by
  classical
  let topG : SimpleGraph W := ⊤
  have htop_card : topG.edgeFinset.card = Fintype.card W * (Fintype.card W - 1) / 2 := by
    have h2 : 2 * topG.edgeFinset.card = Fintype.card W * (Fintype.card W - 1) := by
      have hdeg := topG.sum_degrees_eq_twice_card_edges
      have heach : ∀ v : W, topG.degree v = Fintype.card W - 1 := fun v => by
        rw [SimpleGraph.degree]
        have hset : topG.neighborFinset v = Finset.univ.erase v := by
          ext w
          simp [topG, ne_comm]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      simp_rw [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdeg
      omega
    omega
  rw [← htop_card]
  let miss : Finset (Sym2 W) := (S ×ˢ F₀).image (fun p => s(p.1, p.2))
  have hmiss_card : miss.card = S.card * F₀.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hs₁, hf₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hs₂, hf₂⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hs₁) (fun h => Finset.disjoint_left.mp hdisj h hf₂)
  have hpart_disj : Disjoint H'.edgeFinset miss := by
    rw [Finset.disjoint_left]
    intro e heH heM
    rcases Finset.mem_image.mp heM with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨haS, hbF⟩
    exact ((hH' a b).mp (H'.mem_edgeFinset.mp heH)).2 (Or.inl ⟨haS, hbF⟩)
  have hpart_union : H'.edgeFinset ∪ miss = topG.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        miss, Finset.mem_image, Finset.mem_product, topG, SimpleGraph.top_adj]
      rw [hH' a b]
      constructor
      · rintro (⟨hne, _⟩ | ⟨⟨x, y⟩, ⟨hxS, hyF⟩, heq⟩)
        · exact hne
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact fun h => Finset.disjoint_left.mp hdisj hxS (h ▸ hyF)
          · exact fun h => Finset.disjoint_left.mp hdisj hxS (h.symm ▸ hyF)
      · intro hne
        by_cases hSF : (a ∈ S ∧ b ∈ F₀) ∨ (b ∈ S ∧ a ∈ F₀)
        · right
          rcases hSF with ⟨haS, hbF⟩ | ⟨hbS, haF⟩
          · exact ⟨(a, b), ⟨haS, hbF⟩, rfl⟩
          · exact ⟨(b, a), ⟨hbS, haF⟩, Sym2.eq_swap⟩
        · exact Or.inl ⟨hne, hSF⟩
  rw [← hpart_union, Finset.card_union_of_disjoint hpart_disj, hmiss_card]

/-! ### Cubic Unique Maximum Lemma -/

/-- For `r ≥ 1` and `0 ≤ t ≤ 3r`, `(3r - t) * (t * (t - 1) / 2) ≤ r² * (2r - 1)`. -/
theorem cubic_max_le {r t : ℕ} (hr : 1 ≤ r) (ht : t ≤ 3 * r) :
    (3 * r - t) * (t * (t - 1) / 2) ≤ r * r * (2 * r - 1) := by
  have heven : 2 ∣ t * (t - 1) := by
    cases t with
    | zero => simp
    | succ m => simpa [Nat.mul_comm] using Nat.even_mul_succ_self m |>.two_dvd
  have hmul : 2 * ((3 * r - t) * (t * (t - 1) / 2)) = (3 * r - t) * (t * (t - 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 * r - t), Nat.mul_assoc, Nat.mul_div_cancel' heven]
  suffices (3 * r - t) * (t * (t - 1)) ≤ 2 * (r * r * (2 * r - 1)) by omega
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · zify [ht, ht_pos, show 1 ≤ 2 * r by omega]
    by_cases hcmp : 2 * (r : ℤ) ≤ (t : ℤ)
    · have hfactor : 2 * ((r : ℤ) * r * (2 * r - 1)) - (3 * r - t) * (t * (t - 1)) =
          ((t : ℤ) - 2 * r) * (((t : ℤ) - 2 * r) ^ 2 + (3 * r - 1) * ((t : ℤ) - 2 * r) - r) := by
        ring
      by_cases hd0 : (t : ℤ) - 2 * r = 0
      · rw [show (t : ℤ) = 2 * r by omega]; ring_nf; exact le_rfl
      · have hd1 : 1 ≤ (t : ℤ) - 2 * r := by omega
        have hpos : 0 ≤ ((t : ℤ) - 2 * r) ^ 2 + (3 * r - 1) * ((t : ℤ) - 2 * r) - r := by
          nlinarith
        nlinarith
    · have hs : 1 ≤ 2 * (r : ℤ) - t := by omega
      have hs_le : 2 * (r : ℤ) - t ≤ 2 * r := by omega
      have hfactor : 2 * ((r : ℤ) * r * (2 * r - 1)) - (3 * r - t) * (t * (t - 1)) =
          (2 * (r : ℤ) - t) *
            ((2 * (r : ℤ) - t) * (3 * r - 1 - (2 * r - t)) + r) := by ring
      have hinner : 0 ≤ (2 * (r : ℤ) - t) * (3 * r - 1 - (2 * r - t)) + r := by nlinarith
      nlinarith

/-- Equality in `cubic_max_le` forces `t = 2r`. -/
theorem eq_two_mul_of_cubic_max_eq {r t : ℕ} (hr : 1 ≤ r) (ht : t ≤ 3 * r)
    (heq : (3 * r - t) * (t * (t - 1) / 2) = r * r * (2 * r - 1)) : t = 2 * r := by
  have heven : 2 ∣ t * (t - 1) := by
    cases t with
    | zero => simp
    | succ m => simpa [Nat.mul_comm] using Nat.even_mul_succ_self m |>.two_dvd
  have hmul : (3 * r - t) * (t * (t - 1)) = 2 * (r * r * (2 * r - 1)) := by
    have h1 : 2 * ((3 * r - t) * (t * (t - 1) / 2)) = (3 * r - t) * (t * (t - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 * r - t), Nat.mul_assoc, Nat.mul_div_cancel' heven]
    omega
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [Nat.zero_mul, Nat.mul_zero] at hmul
    have : 0 < r * r * (2 * r - 1) := Nat.mul_pos (Nat.mul_pos hr hr) (by omega)
    omega
  · by_contra hne
    have hmulZ : ((3 * r - t : ℕ) : ℤ) * ((t : ℤ) * ((t - 1 : ℕ) : ℤ)) =
        2 * ((r : ℤ) * r * ((2 * r - 1 : ℕ) : ℤ)) := by exact_mod_cast hmul
    rw [Nat.cast_sub ht, Nat.cast_sub ht_pos, Nat.cast_sub (show 1 ≤ 2 * r by omega)] at hmulZ
    push_cast at hmulZ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs : 1 ≤ 2 * (r : ℤ) - t := by omega
      have hfactor : 2 * ((r : ℤ) * r * (2 * r - 1)) - (3 * r - t) * (t * (t - 1)) =
          (2 * (r : ℤ) - t) *
            ((2 * (r : ℤ) - t) * (3 * r - 1 - (2 * r - t)) + r) := by ring
      have hinner : 1 ≤ (2 * (r : ℤ) - t) * (3 * r - 1 - (2 * r - t)) + r := by nlinarith
      nlinarith
    · have hd1 : 1 ≤ (t : ℤ) - 2 * r := by omega
      have hfactor : 2 * ((r : ℤ) * r * (2 * r - 1)) - (3 * r - t) * (t * (t - 1)) =
          ((t : ℤ) - 2 * r) * (((t : ℤ) - 2 * r) ^ 2 + (3 * r - 1) * ((t : ℤ) - 2 * r) - r) := by
        ring
      have hinner : 1 ≤ ((t : ℤ) - 2 * r) ^ 2 + (3 * r - 1) * ((t : ℤ) - 2 * r) - r := by
        nlinarith
      nlinarith

/-! ### Reduction Gadget Definitions & Polynomial-Time Certificates -/

/-- The 4-vertex path `P₄` (canonical NO-instance for 0-edge trivially perfect completion). -/
@[expose] def p4Graph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩

/-- Vertex list of `p4Graph`. -/
theorem p4Graph_vertices : p4Graph.vertices = [0, 1, 2, 3] := rfl

/-- Edge list of `p4Graph`. -/
theorem p4Graph_edges : p4Graph.edges = [(0, 1), (1, 2), (2, 3)] := rfl

/-- The 1-vertex graph `K₁` (canonical YES-instance for 0-edge trivially perfect completion). -/
@[expose] def k1Graph : Cslib.Complexity.Graph :=
  ⟨[0], []⟩

/-- Vertex list of `k1Graph`. -/
theorem k1Graph_vertices : k1Graph.vertices = [0] := rfl

/-- Edge list of `k1Graph`. -/
theorem k1Graph_edges : k1Graph.edges = [] := rfl

/-- Unary copy of `x.m` whenever `x.m ≤ x.graph.distinctVertices.length`. -/
@[expose] def cliqueKUnary (x : CliqueInstance) : ℕ :=
  (List.range x.graph.distinctVertices.length).countP fun i => decide (i < x.m)

/-- When `x.m ≤ x.graph.distinctVertices.length`, `cliqueKUnary x = x.m`. -/
theorem cliqueKUnary_eq {x : CliqueInstance}
    (hle : x.m ≤ x.graph.distinctVertices.length) : cliqueKUnary x = x.m := by
  unfold cliqueKUnary
  have haux : ∀ n k : ℕ, k ≤ n → (List.range n).countP (fun i => decide (i < k)) = k := by
    intro n
    induction n with
    | zero => intro k hk; simp [Nat.eq_zero_of_le_zero hk]
    | succ n ih =>
      intro k hk
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
      by_cases hkn : k ≤ n
      · have hnot : decide (n < k) = false := decide_eq_false (by omega)
        rw [hnot, ih k hkn]
        simp
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        have hlt : decide (n < n + 1) = true := decide_eq_true (Nat.lt_succ_self n)
        have h1 : (List.range n).countP (fun i => decide (i < n + 1)) = n := by
          have : ∀ i ∈ List.range n, decide (i < n + 1) = true := fun i hi =>
            decide_eq_true (by have := List.mem_range.mp hi; omega)
          rw [List.countP_eq_length.mpr this, List.length_range]
        rw [hlt, h1]
        simp
  exact haux _ _ hle

/-- Adjacency predicate of the padded graph `G⁺` on `{0, ..., 3r - 1}` where `r = n + 2`. -/
@[expose] def paddedAdj (x : CliqueInstance) (i j : ℕ) : Bool :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  let k := cliqueKUnary x
  let r := n + 2
  let uA := n + (2 * r - k)
  decide (i ≠ j) &&
    ((decide (i < n) && decide (j < n) && x.graph.adjBool (vs.getD i 0) (vs.getD j 0)) ||
     (decide (i < n) && decide (n ≤ j) && decide (j < uA)) ||
     (decide (j < n) && decide (n ≤ i) && decide (i < uA)) ||
     (decide (n ≤ i) && decide (i < uA) && decide (n ≤ j) && decide (j < uA)))

/-- Ordered edge pairs `(i, j)` (`i < j`) of `G⁺`. -/
@[expose] def paddedEdgePairs (x : CliqueInstance) : List (ℕ × ℕ) :=
  let N := 3 * (x.graph.distinctVertices.length + 2)
  (List.range N).flatMap fun i =>
    ((List.range N).filter fun j => decide (i < j) && paddedAdj x i j).map fun j => (i, j)

/-- Vertex identifier of an edge pair `(i, j)` in the co-bipartite graph `H`. -/
@[expose] def edgeVertexId (N : ℕ) (p : ℕ × ℕ) : ℕ :=
  N + p.1 * N + p.2

/-- The co-bipartite incidence graph `H` constructed from a `CliqueInstance` (for `1 ≤ k ≤ n`). -/
@[expose] def cobipGraph (x : CliqueInstance) : Cslib.Complexity.Graph :=
  let N := 3 * (x.graph.distinctVertices.length + 2)
  let E := paddedEdgePairs x
  let vVerts := List.range N
  let eVerts := E.map (edgeVertexId N)
  let cliqueV := (List.range N).flatMap fun i =>
    ((List.range N).filter fun j => decide (i < j)).map fun j => (i, j)
  let cliqueE := eVerts.flatMap fun u =>
    (eVerts.filter fun v => decide (u < v)).map fun v => (u, v)
  let incEdges := E.flatMap fun p =>
    [(p.1, edgeVertexId N p), (p.2, edgeVertexId N p)]
  ⟨vVerts ++ eVerts, cliqueV ++ cliqueE ++ incEdges⟩

/-- Compute `m * (m - 1) / 2` in unary without division. -/
@[expose] def choose2Unary (m : ℕ) : ℕ :=
  ((List.range m).flatMap List.range).length

/-- `choose2Unary m = m * (m - 1) / 2`. -/
theorem choose2Unary_eq (m : ℕ) : choose2Unary m = m * (m - 1) / 2 := by
  unfold choose2Unary
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_range]
    have heven : 2 ∣ m * (m - 1) := by
      cases m with
      | zero => simp
      | succ k => simpa [Nat.mul_comm] using Nat.even_mul_succ_self k |>.two_dvd
    have heven' : 2 ∣ (m + 1) * m := by
      simpa [Nat.mul_comm] using Nat.even_mul_succ_self m |>.two_dvd
    have h1 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' heven
    have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' heven'
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at h1 ⊢
      have h3 : (k + 1) * k + 2 * (k + 1) = (k + 1 + 1) * (k + 1) := by ring
      omega

/-- Target number of added edges for `cobipGraph x`. -/
@[expose] def cobipTarget (x : CliqueInstance) : ℕ :=
  let r := x.graph.distinctVertices.length + 2
  let N := 3 * r
  let M := (paddedEdgePairs x).length
  let W := N + M
  (choose2Unary W - r * r * (2 * r - 1)) - (choose2Unary N + choose2Unary M + 2 * M)

/-- Reduction mapping a `CliqueInstance` to a Trivially Perfect Completion instance. -/
@[expose] def cliqueToTpc (x : CliqueInstance) : Cslib.Complexity.Graph × ℕ :=
  if decide (x.m = 0) then (k1Graph, 0)
  else if decide (x.graph.distinctVertices.length < x.m) then (p4Graph, 0)
  else (cobipGraph x, cobipTarget x)

/-- Formula for `paddedAdj`. -/
theorem paddedAdj_eq (x : CliqueInstance) (i j : ℕ) :
    paddedAdj x i j =
      let vs := x.graph.distinctVertices
      let n := vs.length
      let k := cliqueKUnary x
      let r := n + 2
      let uA := n + (2 * r - k)
      decide (i ≠ j) &&
        ((decide (i < n) && decide (j < n) && x.graph.adjBool (vs.getD i 0) (vs.getD j 0)) ||
         (decide (i < n) && decide (n ≤ j) && decide (j < uA)) ||
         (decide (j < n) && decide (n ≤ i) && decide (i < uA)) ||
         (decide (n ≤ i) && decide (i < uA) && decide (n ≤ j) && decide (j < uA))) := rfl

/-- Formula for `paddedEdgePairs`. -/
theorem paddedEdgePairs_eq (x : CliqueInstance) :
    paddedEdgePairs x =
      let N := 3 * (x.graph.distinctVertices.length + 2)
      (List.range N).flatMap fun i =>
        ((List.range N).filter fun j => decide (i < j) && paddedAdj x i j).map fun j =>
          (i, j) := rfl

/-- Formula for `edgeVertexId`. -/
theorem edgeVertexId_eq (N : ℕ) (p : ℕ × ℕ) : edgeVertexId N p = N + p.1 * N + p.2 := rfl

/-- Formula for `cobipTarget`. -/
theorem cobipTarget_eq (x : CliqueInstance) :
    cobipTarget x =
      let r := x.graph.distinctVertices.length + 2
      let N := 3 * r
      let M := (paddedEdgePairs x).length
      let W := N + M
      (choose2Unary W - r * r * (2 * r - 1)) -
        (choose2Unary N + choose2Unary M + 2 * M) := rfl

/-- Formula for `cliqueToTpc`. -/
theorem cliqueToTpc_eq (x : CliqueInstance) :
    cliqueToTpc x =
      if decide (x.m = 0) then (k1Graph, 0)
      else if decide (x.graph.distinctVertices.length < x.m) then (p4Graph, 0)
      else (cobipGraph x, cobipTarget x) := rfl

/-- The vertex-count parameter `n + 2` is polynomial-time computable in unary. -/
private theorem computableInPolyTime_cliqueOrderPlusTwo :
    ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length + 2)
      encCliqueInstance encUnary := by
  have hn : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  exact ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)

/-- The padded graph size `3 * (n + 2)` is polynomial-time computable in unary. -/
private theorem computableInPolyTime_paddedOrder :
    ComputableInPolyTime (fun x : CliqueInstance => 3 * (x.graph.distinctVertices.length + 2))
      encCliqueInstance encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
    computableInPolyTime_cliqueOrderPlusTwo

/-- `cliqueKUnary` is polynomial-time computable in unary. -/
private theorem computableInPolyTime_cliqueKUnary :
    ComputableInPolyTime cliqueKUnary encCliqueInstance encUnary := by
  unfold cliqueKUnary
  have hlen : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary := by
    have hg : ComputableInPolyTime (fun x : CliqueInstance => x.graph)
        encCliqueInstance encGraph := by fun_prop
    exact (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hg)
  have hrange : ComputableInPolyTime
      (fun x : CliqueInstance => List.range x.graph.distinctVertices.length)
      encCliqueInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  refine ComputableInPolyTime.countPWithInput hrange ?_
  have hi : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.2)
      (encPair encCliqueInstance encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encCliqueInstance encUnary)
  have hm : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.1.m)
      (encPair encCliqueInstance encUnary) encNat := by fun_prop
  exact ComputableInPolyTime.binary_lt.comp (hi.prod hm)

private theorem computableInPolyTime_paddedAdj :
    ComputableInPolyTime (fun p : (CliqueInstance × ℕ) × ℕ => paddedAdj p.1.1 p.1.2 p.2)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool := by
  have hx : ComputableInPolyTime (fun p : (CliqueInstance × ℕ) × ℕ => p.1.1)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encCliqueInstance := by fun_prop
  have hi : ComputableInPolyTime (fun p : (CliqueInstance × ℕ) × ℕ => p.1.2)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encUnary := by fun_prop
  have hj : ComputableInPolyTime (fun p : (CliqueInstance × ℕ) × ℕ => p.2)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encUnary := by fun_prop
  have hvs : ComputableInPolyTime (fun p : (CliqueInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices)
      (encPair (encPair encCliqueInstance encUnary) encUnary) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)
  have hn : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices.length)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  have hk : ComputableInPolyTime (fun p : (CliqueInstance × ℕ) × ℕ => cliqueKUnary p.1.1)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encUnary :=
    computableInPolyTime_cliqueKUnary.comp hx
  have hr : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices.length + 2)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 2)
  have huA : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ =>
        p.1.1.graph.distinctVertices.length +
          (2 * (p.1.1.graph.distinctVertices.length + 2) - cliqueKUnary p.1.1))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hn
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr) hk)
  have hgi : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices.getD p.1.2 0)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hvs hi 0
  have hgj : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ => p.1.1.graph.distinctVertices.getD p.2 0)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hvs hj 0
  have hadjG : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ =>
        p.1.1.graph.adjBool (p.1.1.graph.distinctVertices.getD p.1.2 0)
          (p.1.1.graph.distinctVertices.getD p.2 0))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
    Graph.computableInPolyTime_adjBool_comp (by fun_prop) hgi hgj
  have hne : ComputableInPolyTime (fun p : (CliqueInstance × ℕ) × ℕ => decide (p.1.2 ≠ p.2))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool := by fun_prop
  have hiln : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ => decide (p.1.2 < p.1.1.graph.distinctVertices.length))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt' hi hn
  have hjln : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ => decide (p.2 < p.1.1.graph.distinctVertices.length))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt' hj hn
  have hnil : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ => decide (p.1.1.graph.distinctVertices.length ≤ p.1.2))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_le' hn hi
  have hnjl : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ => decide (p.1.1.graph.distinctVertices.length ≤ p.2))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_le' hn hj
  have hiuA : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ =>
        decide (p.1.2 < p.1.1.graph.distinctVertices.length +
          (2 * (p.1.1.graph.distinctVertices.length + 2) - cliqueKUnary p.1.1)))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt' hi huA
  have hjuA : ComputableInPolyTime
      (fun p : (CliqueInstance × ℕ) × ℕ =>
        decide (p.2 < p.1.1.graph.distinctVertices.length +
          (2 * (p.1.1.graph.distinctVertices.length + 2) - cliqueKUnary p.1.1)))
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt' hj huA
  unfold paddedAdj
  dsimp only
  fun_prop

private theorem computableInPolyTime_paddedEdgePairs :
    ComputableInPolyTime paddedEdgePairs encCliqueInstance
      (encList (encPair encUnary encUnary)) := by
  have hN := computableInPolyTime_paddedOrder
  unfold paddedEdgePairs
  dsimp only
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN) ?_
  have hlist : ComputableInPolyTime
      (fun p : CliqueInstance × ℕ =>
        (List.range (3 * (p.1.graph.distinctVertices.length + 2))).filter fun j =>
          decide (p.2 < j) && paddedAdj p.1 p.2 j)
      (encPair encCliqueInstance encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp
        (hN.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))) ?_
    have hlt : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
    have hadj := computableInPolyTime_paddedAdj
    fun_prop
  refine ComputableInPolyTime.mapWithInput hlist ?_
  exact (ComputableInPolyTime.snd encCliqueInstance encUnary |>.comp
    (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)).prod
    (ComputableInPolyTime.snd (encPair encCliqueInstance encUnary) encUnary)

private theorem computableInPolyTime_choose2Unary :
    ComputableInPolyTime choose2Unary encUnary encUnary := by
  unfold choose2Unary
  have hflat : ComputableInPolyTime (fun m : ℕ => (List.range m).flatMap List.range)
      encUnary (encList encUnary) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    exact ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.length_list encUnary).comp hflat

private theorem computableInPolyTime_cobipGraph :
    ComputableInPolyTime cobipGraph encCliqueInstance encGraph := by
  have hN := computableInPolyTime_paddedOrder
  have hE := computableInPolyTime_paddedEdgePairs
  have hvVerts : ComputableInPolyTime
      (fun x : CliqueInstance => List.range (3 * (x.graph.distinctVertices.length + 2)))
      encCliqueInstance (encList encNat) := by
    have hr := ComputableInPolyTime.range.comp hN
    have hmap : ComputableInPolyTime
        (fun x : CliqueInstance =>
          (List.range (3 * (x.graph.distinctVertices.length + 2))).map id)
        encCliqueInstance (encList encNat) :=
      ComputableInPolyTime.mapWithInput hr
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encCliqueInstance encUnary))
    simpa only [List.map_id] using hmap
  have heId : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) =>
        edgeVertexId (3 * (q.1.graph.distinctVertices.length + 2)) q.2)
      (encPair encCliqueInstance (encPair encUnary encUnary)) encNat := by
    unfold edgeVertexId
    have hNq := hN.comp (ComputableInPolyTime.fst encCliqueInstance (encPair encUnary encUnary))
    have hp1 : ComputableInPolyTime (fun q : CliqueInstance × (ℕ × ℕ) => q.2.1)
        (encPair encCliqueInstance (encPair encUnary encUnary)) encUnary := by fun_prop
    have hp2 : ComputableInPolyTime (fun q : CliqueInstance × (ℕ × ℕ) => q.2.2)
        (encPair encCliqueInstance (encPair encUnary encUnary)) encUnary := by fun_prop
    have hu : ComputableInPolyTime
        (fun q : CliqueInstance × (ℕ × ℕ) =>
          3 * (q.1.graph.distinctVertices.length + 2) +
            q.2.1 * (3 * (q.1.graph.distinctVertices.length + 2)) + q.2.2)
        (encPair encCliqueInstance (encPair encUnary encUnary)) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hNq (ComputableInPolyTime.unary_mul' hp1 hNq)) hp2
    exact ComputableInPolyTime.unary_to_binary.comp hu
  have heVerts : ComputableInPolyTime
      (fun x : CliqueInstance =>
        (paddedEdgePairs x).map (edgeVertexId (3 * (x.graph.distinctVertices.length + 2))))
      encCliqueInstance (encList encNat) :=
    ComputableInPolyTime.mapWithInput hE heId
  have hverts : ComputableInPolyTime
      (fun x : CliqueInstance =>
        List.range (3 * (x.graph.distinctVertices.length + 2)) ++
          (paddedEdgePairs x).map (edgeVertexId (3 * (x.graph.distinctVertices.length + 2))))
      encCliqueInstance (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (hvVerts.prod heVerts)
  have hclV : ComputableInPolyTime
      (fun x : CliqueInstance =>
        (List.range (3 * (x.graph.distinctVertices.length + 2))).flatMap fun i =>
          ((List.range (3 * (x.graph.distinctVertices.length + 2))).filter fun j =>
            decide (i < j)).map fun j => (i, j))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN) ?_
    have hfilt : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          (List.range (3 * (p.1.graph.distinctVertices.length + 2))).filter fun j =>
            decide (p.2 < j))
        (encPair encCliqueInstance encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp
          (hN.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))) ?_
      exact ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encCliqueInstance encUnary).comp
        (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encCliqueInstance encUnary) encUnary))
  have hclE : ComputableInPolyTime
      (fun x : CliqueInstance =>
        ((paddedEdgePairs x).map (edgeVertexId (3 * (x.graph.distinctVertices.length + 2)))).flatMap
          fun u =>
            (((paddedEdgePairs x).map
              (edgeVertexId (3 * (x.graph.distinctVertices.length + 2)))).filter
                fun v => decide (u < v)).map fun v => (u, v))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput heVerts ?_
    have hfilt : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          ((paddedEdgePairs p.1).map
            (edgeVertexId (3 * (p.1.graph.distinctVertices.length + 2)))).filter
              fun v => decide (p.2 < v))
        (encPair encCliqueInstance encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (heVerts.comp (ComputableInPolyTime.fst encCliqueInstance encNat)) ?_
      exact ComputableInPolyTime.binary_lt.comp
        (((ComputableInPolyTime.snd encCliqueInstance encNat).comp
          (ComputableInPolyTime.fst (encPair encCliqueInstance encNat) encNat)).prod
          (ComputableInPolyTime.snd (encPair encCliqueInstance encNat) encNat))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ((ComputableInPolyTime.snd encCliqueInstance encNat).comp
      (ComputableInPolyTime.fst (encPair encCliqueInstance encNat) encNat)).prod
      (ComputableInPolyTime.snd (encPair encCliqueInstance encNat) encNat)
  have hinc : ComputableInPolyTime
      (fun x : CliqueInstance =>
        (paddedEdgePairs x).flatMap fun p =>
          [(p.1, edgeVertexId (3 * (x.graph.distinctVertices.length + 2)) p),
           (p.2, edgeVertexId (3 * (x.graph.distinctVertices.length + 2)) p)])
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hE ?_
    have hp1 : ComputableInPolyTime (fun q : CliqueInstance × (ℕ × ℕ) => q.2.1)
        (encPair encCliqueInstance (encPair encUnary encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hp2 : ComputableInPolyTime (fun q : CliqueInstance × (ℕ × ℕ) => q.2.2)
        (encPair encCliqueInstance (encPair encUnary encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hpair1 := hp1.prod heId
    have hpair2 := hp2.prod heId
    have hnil : ComputableInPolyTime
        (fun _ : CliqueInstance × (ℕ × ℕ) => ([] : List (ℕ × ℕ)))
        (encPair encCliqueInstance (encPair encUnary encUnary)) (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.const []
    have hlist2 := hpair2.cons' hnil
    exact hpair1.cons' hlist2
  have hedges : ComputableInPolyTime
      (fun x : CliqueInstance => (cobipGraph x).edges)
      encCliqueInstance (encList (encPair encNat encNat)) := by
    have h12 := hclV.listAppend' hclE
    exact h12.listAppend' hinc
  have hpair := hverts.prod hedges
  have hmk : ComputableInPolyTime
      (fun p : List ℕ × List (ℕ × ℕ) => Cslib.Complexity.Graph.mk p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat))) encGraph := by fun_prop
  change ComputableInPolyTime
    ((fun p : List ℕ × List (ℕ × ℕ) => Cslib.Complexity.Graph.mk p.1 p.2) ∘
      fun x : CliqueInstance => ((cobipGraph x).vertices, (cobipGraph x).edges))
    encCliqueInstance encGraph
  exact hmk.comp hpair

private theorem computableInPolyTime_cobipTarget :
    ComputableInPolyTime cobipTarget encCliqueInstance encNat := by
  have hr := computableInPolyTime_cliqueOrderPlusTwo
  have hN := computableInPolyTime_paddedOrder
  have hM : ComputableInPolyTime (fun x : CliqueInstance => (paddedEdgePairs x).length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      computableInPolyTime_paddedEdgePairs
  have hW : ComputableInPolyTime
      (fun x : CliqueInstance =>
        3 * (x.graph.distinctVertices.length + 2) + (paddedEdgePairs x).length)
      encCliqueInstance encUnary :=
    ComputableInPolyTime.unary_add' hN hM
  have hcW := computableInPolyTime_choose2Unary.comp hW
  have hcN := computableInPolyTime_choose2Unary.comp hN
  have hcM := computableInPolyTime_choose2Unary.comp hM
  have hcub : ComputableInPolyTime
      (fun x : CliqueInstance =>
        (x.graph.distinctVertices.length + 2) * (x.graph.distinctVertices.length + 2) *
          (2 * (x.graph.distinctVertices.length + 2) - 1))
      encCliqueInstance encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' hr hr)
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr)
        (ComputableInPolyTime.const 1))
  have hmH : ComputableInPolyTime
      (fun x : CliqueInstance =>
        choose2Unary (3 * (x.graph.distinctVertices.length + 2)) +
          choose2Unary (paddedEdgePairs x).length + 2 * (paddedEdgePairs x).length)
      encCliqueInstance encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hcN hcM)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hM)
  have hu : ComputableInPolyTime cobipTarget encCliqueInstance encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_sub' hcW hcub) hmH
  exact ComputableInPolyTime.unary_to_binary.comp hu

/-- The Clique-to-TPC reduction `cliqueToTpc` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToTpc :
    ComputableInPolyTime cliqueToTpc encCliqueInstance (encPair encGraph encNat) := by
  unfold cliqueToTpc
  have hc1 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 0))
      encCliqueInstance encBool := by fun_prop
  have hn_bin : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)))
  have hm_bin : ComputableInPolyTime (fun x : CliqueInstance => x.m)
      encCliqueInstance encNat := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun x : CliqueInstance => decide (x.graph.distinctVertices.length < x.m))
      encCliqueInstance encBool :=
    ComputableInPolyTime.binary_lt.comp (hn_bin.prod hm_bin)
  have hmain : ComputableInPolyTime (fun x : CliqueInstance => (cobipGraph x, cobipTarget x))
      encCliqueInstance (encPair encGraph encNat) :=
    computableInPolyTime_cobipGraph.prod computableInPolyTime_cobipTarget
  exact hc1.ite (ComputableInPolyTime.const (k1Graph, 0))
    (hc2.ite (ComputableInPolyTime.const (p4Graph, 0)) hmain)

end Papers.arxiv_2105_12093

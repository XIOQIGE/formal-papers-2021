module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitava Bhattacharya, Aloysius Godinho,
   Pritam Majumder, Navin Singhi, "Reconstruction of hypergraphs from line graphs and degree
   sequences", arXiv:2104.14863, https://arxiv.org/abs/2104.14863. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14863.Defs

import Mathlib.Combinatorics.Pigeonhole

/-!
# Claws, Common Neighbors, and Large Cliques in Multi-Hypergraph Line Graphs

This module formalizes the necessary induced-subgraph and clique-structure properties of the line
graph class $L_k^{(p)}$ of $k$-uniform multi-hypergraphs of maximum pair degree at most $p$:
freeness from $(k+1)$-claws, the $p k^2$ common-neighbor bound for non-adjacent vertices,
monochromatic star incidence for cliques of size at least $p k^2 + (p - 2)k + 2$, the $p k$ external
neighbor bound for maximal cliques above this threshold, and freeness from the finite forbidden
family $\mathcal{F}(p, k)$.

## Main declarations

- `Papers.arxiv_2104_14863.isInducedSubgraphFree_claw_of_inLineGraphClass`: every graph in
  $L_k^{(p)}$ is $(k + 1)$-claw-free.
- `Papers.arxiv_2104_14863.card_commonNeighbors_pair_le_of_inLineGraphClass`: non-adjacent
  distinct vertices $a \neq b$ in a graph in $L_k^{(p)}$ have at most $p k^2$ common neighbors.
- `Papers.arxiv_2104_14863.exists_mem_inc_of_isClique_large`: every clique of size at least
  `cliqueThreshold k p` in the line graph of a $k$-uniform multi-hypergraph ($k \ge 2$) of pair
  degree at most $p$ ($p \ge 1$) lies in a single vertex star.
- `Papers.arxiv_2104_14863.card_adj_le_of_isMaximalClique_notMem`: any vertex outside a maximal
  clique of size at least `cliqueThreshold k p` is adjacent to at most $p k$ vertices of the clique.
- `Papers.arxiv_2104_14863.hasNoForbiddenInduced_of_inLineGraphClass`: every graph in
  $L_k^{(p)}$ ($k \ge 2$, $p \ge 1$) avoids all forbidden induced subgraphs in $\mathcal{F}(p, k)$.

## Source correspondence

- `main.tex` (arXiv:2104.14863):
  - Section 2, Lemma 2.1: `isInducedSubgraphFree_claw_of_inLineGraphClass`.
  - Section 2, Lemma 2.2 (``): `card_commonNeighbors_pair_le_of_inLineGraphClass`.
  - Section 2, Lemma 2.3 (``): `exists_mem_inc_of_isClique_large`.
  - Section 2, Lemma 2.4 (``): `card_adj_le_of_isMaximalClique_notMem`.
  - Section 2, Lemma 2.5 (``): `hasNoForbiddenInduced_of_inLineGraphClass`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2104_14863

public section

open scoped Finset

/-! ### Private pigeonhole and clique helpers -/

private lemma mul_sub_one_add_one_lt_cliqueThreshold {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    k * (p * k - 1) + 1 < cliqueThreshold k p := by
  have hpk : 1 ≤ p * k := Nat.mul_pos hp (by omega)
  zify [hpk]
  rw [cliqueThreshold_coe_int (by omega : 1 ≤ k) hp]
  nlinarith

private lemma card_le_mul_of_mem_inc_of_notMem_inc {X E : Type*} {H : MultiHypergraph X E}
    {k p : ℕ} (hunif : H.IsUniform k) (hpair : H.maxPairDegree ≤ p)
    {x : X} {y : H.edges} (hxy : x ∉ H.inc y.1) {L : Finset H.edges}
    (hxL : ∀ u ∈ L, x ∈ H.inc u.1)
    (hinter : ∀ u ∈ L, ∃ z : X, z ∈ H.inc y.1 ∧ z ∈ H.inc u.1) :
    L.card ≤ p * k := by
  classical
  by_contra hlt
  push Not at hlt
  let f : H.edges → X := fun u ↦
    if hu : u ∈ L then Classical.choose (hinter u hu) else x
  have hmaps : ∀ u ∈ L, f u ∈ H.inc y.1 := fun u hu ↦ by
    dsimp [f]
    split_ifs
    exact (Classical.choose_spec (hinter u hu)).1
  have hlt' : #(H.inc y.1) * p < L.card := by
    rw [hunif y.1 y.2, mul_comm]
    exact hlt
  obtain ⟨z, hz_mem, hz_gt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt'
  have hzx : x ≠ z := fun heq ↦ hxy (heq ▸ hz_mem)
  have hcard_le : #{u ∈ L | f u = z} ≤ #(H.pairIncEdges x z) := by
    refine Finset.card_le_card_of_injOn (fun u ↦ (u : E)) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      rcases hu with ⟨huL, hfu⟩
      have hzu : z ∈ H.inc u.1 := by
        have hspec := (Classical.choose_spec (hinter u huL)).2
        have hfval : f u = Classical.choose (hinter u huL) := by
          dsimp [f]
          split_ifs
          rfl
        exact hfu ▸ hfval ▸ hspec
      exact MultiHypergraph.mem_pairIncEdges_iff.mpr ⟨u.2, hxL u huL, hzu⟩
    · intro u₁ _ u₂ _ heq
      exact Subtype.ext heq
  have hdeg : #(H.pairIncEdges x z) ≤ p := by
    rw [← MultiHypergraph.pairDegree_def]
    exact (MultiHypergraph.pairDegree_le_maxPairDegree hzx).trans hpair
  omega

private lemma isClique_map_embedding {U V : Type*} {F : SimpleGraph U} {G : SimpleGraph V}
    (g : F ↪g G) {K : Finset U} (hK : F.IsClique (K : Set U)) :
    G.IsClique ((K.map g.toEmbedding : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
  rcases ha with ⟨u, hu, rfl⟩
  rcases hb with ⟨v, hv, rfl⟩
  exact g.map_rel_iff.mpr (hK hu hv fun huv ↦ hab (congrArg g huv))

/-! ### Claws and common neighbors in `L_k^{(p)}` -/

/-- Every graph in the line graph class `InLineGraphClass · k p` is free of induced
`(k + 1)`-claws. -/
theorem isInducedSubgraphFree_claw_of_inLineGraphClass {V : Type*} {G : SimpleGraph V} {k p : ℕ}
    (hG : InLineGraphClass G k p) :
    G.IsInducedSubgraphFree (clawGraph (k + 1)) := by
  classical
  rcases hG with ⟨X, E, H, hunif, _, ⟨iso⟩⟩
  rw [isInducedSubgraphFree_clawGraph_iff]
  rintro ⟨x, y, hadj, hnonadj⟩
  have hinter : ∀ i : Fin (k + 1), ∃ v : X, v ∈ H.inc (iso x).1 ∧ v ∈ H.inc (iso (y i)).1 :=
    fun i ↦ (MultiHypergraph.lineGraph_adj_iff_exists.mp (iso.map_rel_iff.mpr (hadj i))).2
  let φ : Fin (k + 1) → X := fun i ↦ Classical.choose (hinter i)
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hyne : iso (y i) ≠ iso (y j) := iso.injective.ne (y.injective.ne hne)
    have hvi : φ i ∈ H.inc (iso (y i)).1 := (Classical.choose_spec (hinter i)).2
    have hvj : φ i ∈ H.inc (iso (y j)).1 := hij ▸ (Classical.choose_spec (hinter j)).2
    have hadj_H : H.lineGraph.Adj (iso (y i)) (iso (y j)) :=
      MultiHypergraph.lineGraph_adj_iff_exists.mpr ⟨hyne, φ i, hvi, hvj⟩
    exact hnonadj i j hne (iso.map_rel_iff.mp hadj_H)
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card ≤ (H.inc (iso x).1).card :=
    Finset.card_le_card_of_injOn φ
      (fun i _ ↦ (Classical.choose_spec (hinter i)).1)
      (fun i _ j _ hij ↦ hφ_inj hij)
  rw [Finset.card_fin, hunif _ (iso x).2] at hcard
  omega

/-- Any two distinct non-adjacent vertices `a ≠ b` in a finite graph belonging to
`InLineGraphClass · k p` have at most `p * k ^ 2` common neighbors. -/
theorem card_commonNeighbors_pair_le_of_inLineGraphClass {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k p : ℕ}
    (hG : InLineGraphClass G k p) {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    #(commonNeighbors G {a, b}) ≤ p * k ^ 2 := by
  classical
  rcases hG with ⟨X, E, H, hunif, hpair, ⟨iso⟩⟩
  let S := commonNeighbors G {a, b}
  have ha_inc : ∀ v : {v : V // v ∈ S},
      ∃ x : X, x ∈ H.inc (iso a).1 ∧ x ∈ H.inc (iso v.1).1 := fun v ↦ by
    have hadj : G.Adj a v.1 := (mem_commonNeighbors_iff.mp v.2) a (by simp)
    exact (MultiHypergraph.lineGraph_adj_iff_exists.mp (iso.map_rel_iff.mpr hadj)).2
  have hb_inc : ∀ v : {v : V // v ∈ S},
      ∃ y : X, y ∈ H.inc (iso b).1 ∧ y ∈ H.inc (iso v.1).1 := fun v ↦ by
    have hadj : G.Adj b v.1 := (mem_commonNeighbors_iff.mp v.2) b (by simp)
    exact (MultiHypergraph.lineGraph_adj_iff_exists.mp (iso.map_rel_iff.mpr hadj)).2
  let φ : {v : V // v ∈ S} → X × X := fun v ↦
    (Classical.choose (ha_inc v), Classical.choose (hb_inc v))
  have hmaps : ∀ v ∈ S.attach, φ v ∈ H.inc (iso a).1 ×ˢ H.inc (iso b).1 := fun v _ ↦
    Finset.mem_product.mpr
      ⟨(Classical.choose_spec (ha_inc v)).1, (Classical.choose_spec (hb_inc v)).1⟩
  have hsum : #S = ∑ xy ∈ H.inc (iso a).1 ×ˢ H.inc (iso b).1, #{v ∈ S.attach | φ v = xy} := by
    rw [← Finset.card_attach (s := S)]
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ xy ∈ H.inc (iso a).1 ×ˢ H.inc (iso b).1,
      #{v ∈ S.attach | φ v = xy} ≤ p := by
    rintro ⟨x, y⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hne : x ≠ y := by
      intro heq
      subst heq
      have hadj_H : H.lineGraph.Adj (iso a) (iso b) :=
        MultiHypergraph.lineGraph_adj_iff_exists.mpr ⟨iso.injective.ne hab, x, hx, hy⟩
      exact hnadj (iso.map_rel_iff.mp hadj_H)
    have hcard_le : #{v ∈ S.attach | φ v = (x, y)} ≤ #(H.pairIncEdges x y) := by
      refine Finset.card_le_card_of_injOn (fun v ↦ ((iso v.1 : H.edges) : E)) ?_ ?_
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_filter] at hv
        have hφ : φ v = (x, y) := hv.2
        have hxv : x ∈ H.inc (iso v.1).1 := by
          have h1 : Classical.choose (ha_inc v) = x := congrArg Prod.fst hφ
          exact h1 ▸ (Classical.choose_spec (ha_inc v)).2
        have hyv : y ∈ H.inc (iso v.1).1 := by
          have h2 : Classical.choose (hb_inc v) = y := congrArg Prod.snd hφ
          exact h2 ▸ (Classical.choose_spec (hb_inc v)).2
        exact MultiHypergraph.mem_pairIncEdges_iff.mpr ⟨(iso v.1).2, hxv, hyv⟩
      · intro v₁ _ v₂ _ heq
        exact Subtype.ext (iso.injective (Subtype.ext heq))
    have hdeg : #(H.pairIncEdges x y) ≤ p := by
      rw [← MultiHypergraph.pairDegree_def]
      exact (MultiHypergraph.pairDegree_le_maxPairDegree hne).trans hpair
    exact hcard_le.trans hdeg
  calc
    #S = ∑ xy ∈ H.inc (iso a).1 ×ˢ H.inc (iso b).1, #{v ∈ S.attach | φ v = xy} := hsum
    _ ≤ ∑ _xy ∈ H.inc (iso a).1 ×ˢ H.inc (iso b).1, p := Finset.sum_le_sum hfiber
    _ = #(H.inc (iso a).1 ×ˢ H.inc (iso b).1) * p := by rw [Finset.sum_const, smul_eq_mul]
    _ = p * k ^ 2 := by
        rw [Finset.card_product, hunif _ (iso a).2, hunif _ (iso b).2]
        ring

/-! ### Large cliques and forbidden induced subgraphs -/

/-- Every clique `K` of size at least `cliqueThreshold k p` in the line graph of a `k`-uniform
multi-hypergraph (`2 ≤ k`) of maximum pair degree at most `p` (`1 ≤ p`) is contained in the
incident-edge star of a single vertex `x ∈ H.verts`. -/
theorem exists_mem_inc_of_isClique_large {X E : Type*} {H : MultiHypergraph X E} {k p : ℕ}
    (hunif : H.IsUniform k) (hpair : H.maxPairDegree ≤ p) (hk : 2 ≤ k) (hp : 1 ≤ p)
    {K : Finset H.edges} (hK : H.lineGraph.IsClique (K : Set H.edges))
    (hcard : cliqueThreshold k p ≤ K.card) :
    ∃ x ∈ H.verts, ∀ e ∈ K, x ∈ H.inc e.1 := by
  classical
  have h4 : 4 ≤ cliqueThreshold k p := four_le_cliqueThreshold hk hp
  have hKpos : 0 < K.card := by omega
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hKpos
  have he₀_pos : 0 < #(H.inc e₀.1) := by
    rw [hunif e₀.1 e₀.2]
    omega
  obtain ⟨x₀, _⟩ := Finset.card_pos.mp he₀_pos
  let K' : Finset H.edges := K.erase e₀
  have hK'card : K'.card = K.card - 1 := Finset.card_erase_of_mem he₀
  have hinter : ∀ e ∈ K', ∃ x : X, x ∈ H.inc e₀.1 ∧ x ∈ H.inc e.1 := fun e he ↦ by
    rcases Finset.mem_erase.mp he with ⟨hne, heK⟩
    exact (MultiHypergraph.lineGraph_adj_iff_exists.mp (hK he₀ heK hne.symm)).2
  let φ : H.edges → X := fun e ↦ if he : e ∈ K' then Classical.choose (hinter e he) else x₀
  have hmaps : ∀ e ∈ K', φ e ∈ H.inc e₀.1 := fun e he ↦ by
    dsimp [φ]
    split_ifs
    exact (Classical.choose_spec (hinter e he)).1
  have hlt : #(H.inc e₀.1) * (p * k - 1) < K'.card := by
    have hthr := mul_sub_one_add_one_lt_cliqueThreshold hk hp
    rw [hunif e₀.1 e₀.2, hK'card]
    omega
  obtain ⟨x, hx_mem, hx_gt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  have hpk : 1 ≤ p * k := Nat.mul_pos hp (by omega)
  let L : Finset H.edges := K.filter (fun e ↦ x ∈ H.inc e.1)
  have hLcard : p * k + 1 ≤ L.card := by
    let F : Finset H.edges := K'.filter (fun e ↦ φ e = x)
    have he₀F : e₀ ∉ F := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hsub : insert e₀ F ⊆ L := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | heF
      · exact Finset.mem_filter.mpr ⟨he₀, hx_mem⟩
      · rcases Finset.mem_filter.mp heF with ⟨heK', hφe⟩
        have hxe : x ∈ H.inc e.1 := by
          have hspec := (Classical.choose_spec (hinter e heK')).2
          have hfval : φ e = Classical.choose (hinter e heK') := by
            dsimp [φ]
            split_ifs
            rfl
          exact hφe ▸ hfval ▸ hspec
        exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp heK').2, hxe⟩
    have hins : (insert e₀ F).card = F.card + 1 := Finset.card_insert_of_notMem he₀F
    have hle : (insert e₀ F).card ≤ L.card := Finset.card_le_card hsub
    have hFge : p * k ≤ F.card := by
      change p * k - 1 < F.card at hx_gt
      omega
    omega
  refine ⟨x, H.inc_subset_verts e₀.2 hx_mem, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨y, hyK, hyx⟩ := hnot
  have hinter_y : ∀ u ∈ L, ∃ z : X, z ∈ H.inc y.1 ∧ z ∈ H.inc u.1 := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨huK, hxu⟩
    have hne : y ≠ u := fun heq ↦ hyx (heq ▸ hxu)
    exact (MultiHypergraph.lineGraph_adj_iff_exists.mp (hK hyK huK hne)).2
  have hL_le := card_le_mul_of_mem_inc_of_notMem_inc (L := L) hunif hpair hyx
    (fun _ hu ↦ (Finset.mem_filter.mp hu).2) hinter_y
  omega

/-- Any edge `v ∉ K` outside a maximal clique `K` of size at least `cliqueThreshold k p` in
`H.lineGraph` (`H.IsUniform k`, `H.maxPairDegree ≤ p`, `2 ≤ k`, `1 ≤ p`) is adjacent to at most
`p * k` edges of `K`. -/
theorem card_adj_le_of_isMaximalClique_notMem {X E : Type*} {H : MultiHypergraph X E}
    [DecidableRel H.lineGraph.Adj] {k p : ℕ} (hunif : H.IsUniform k)
    (hpair : H.maxPairDegree ≤ p) (hk : 2 ≤ k) (hp : 1 ≤ p) {K : Finset H.edges}
    (hK : IsMaximalClique H.lineGraph K) (hcard : cliqueThreshold k p ≤ K.card)
    {v : H.edges} (hv : v ∉ K) :
    #(K.filter (fun u ↦ H.lineGraph.Adj v u)) ≤ p * k := by
  obtain ⟨x, _, hxK⟩ := exists_mem_inc_of_isClique_large hunif hpair hk hp hK.1 hcard
  obtain ⟨u₀, hu₀K, hnadj⟩ := hK.exists_not_adj_of_notMem hv
  have hxv : x ∉ H.inc v.1 := by
    intro hmem
    have hne : v ≠ u₀ := fun heq ↦ hv (heq ▸ hu₀K)
    exact hnadj (MultiHypergraph.lineGraph_adj_iff_exists.mpr ⟨hne, x, hmem, hxK u₀ hu₀K⟩)
  refine card_le_mul_of_mem_inc_of_notMem_inc hunif hpair hxv ?_ ?_
  · intro u hu
    exact hxK u (Finset.mem_filter.mp hu).1
  · intro u hu
    exact (MultiHypergraph.lineGraph_adj_iff_exists.mp (Finset.mem_filter.mp hu).2).2

/-- Every graph in `InLineGraphClass · k p` with `2 ≤ k` and `1 ≤ p` has no induced subgraph in
`forbiddenFamily p k`. -/
theorem hasNoForbiddenInduced_of_inLineGraphClass {V : Type*} {G : SimpleGraph V} {k p : ℕ}
    (hk : 2 ≤ k) (hp : 1 ≤ p) (hG : InLineGraphClass G k p) :
    HasNoForbiddenInduced p k G := by
  classical
  rw [hasNoForbiddenInduced_iff]
  refine ⟨?_, ?_, ?_, isInducedSubgraphFree_claw_of_inLineGraphClass hG⟩
  · intro U _ F hF
    rw [SimpleGraph.isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have : Finite V := by
      rcases hG with ⟨_, _, H, _, _, ⟨iso⟩⟩
      exact Finite.of_equiv H.edges iso.toEquiv.symm
    let _ : Fintype V := Fintype.ofFinite V
    rcases hF with ⟨hcard, u, v, huv, hnadj, hall⟩
    have hne : f u ≠ f v := f.injective.ne huv
    have hfnadj : ¬ G.Adj (f u) (f v) := fun h ↦ hnadj (f.map_rel_iff.mp h)
    have hle := card_commonNeighbors_pair_le_of_inLineGraphClass hG hne hfnadj
    let S : Finset U := (Finset.univ.erase u).erase v
    have hScard : S.card = p * k ^ 2 + 1 := by
      have hv_mem : v ∈ (Finset.univ : Finset U).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, hcard]
      omega
    have hS_le : S.card ≤ #(commonNeighbors G {f u, f v}) := by
      refine Finset.card_le_card_of_injOn f ?_ (fun a _ b _ hab ↦ f.injective hab)
      intro w hw
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hw
      have hadj_uw := hall w hw.2.1 hw.1
      rw [Finset.mem_coe, mem_commonNeighbors_iff]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact f.map_rel_iff.mpr hadj_uw.1
      · exact f.map_rel_iff.mpr hadj_uw.2
    omega
  · intro U _ F hF
    rw [SimpleGraph.isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    rcases hG with ⟨X, E, H, hunif, hpair, ⟨iso⟩⟩
    let g : F ↪g H.lineGraph := iso.toEmbedding.comp f
    rw [isF2Graph_iff] at hF
    rcases hF with ⟨_, K, v, hKmax, hKcard, hvK, hdeg⟩
    let KH : Finset H.edges := K.map g.toEmbedding
    obtain ⟨K', hKK', hK'max⟩ :=
      exists_superset_isMaximalClique (isClique_map_embedding g hKmax.1)
    have hK'card : cliqueThreshold k p ≤ K'.card := by
      have hKHcard : KH.card = cliqueThreshold k p := by simpa [KH] using hKcard
      exact hKHcard ▸ Finset.card_le_card hKK'
    have hgv_notMem : g v ∉ K' := by
      obtain ⟨u₀, hu₀K, hnadj⟩ := hKmax.exists_not_adj_of_notMem hvK
      intro hmem
      have hu₀_mem : g u₀ ∈ K' := hKK' (Finset.mem_map.mpr ⟨u₀, hu₀K, rfl⟩)
      have hne : g v ≠ g u₀ := fun h ↦ hvK (g.injective h ▸ hu₀K)
      exact hnadj (g.map_rel_iff.mp (hK'max.1 hmem hu₀_mem hne))
    have hle := card_adj_le_of_isMaximalClique_notMem hunif hpair hk hp hK'max hK'card hgv_notMem
    have hfilt_sub : (K.filter (fun u ↦ F.Adj v u)).map g.toEmbedding ⊆
        K'.filter (fun u ↦ H.lineGraph.Adj (g v) u) := by
      intro w hw
      rw [Finset.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hKK' (Finset.mem_map.mpr ⟨u, hu.1, rfl⟩), g.map_rel_iff.mpr hu.2⟩
    have hge : p * k + 1 ≤ (K'.filter (fun u ↦ H.lineGraph.Adj (g v) u)).card := by
      calc
        p * k + 1 ≤ (K.filter (fun u ↦ F.Adj v u)).card := hdeg
        _ = ((K.filter (fun u ↦ F.Adj v u)).map g.toEmbedding).card := by
            rw [Finset.card_map]
        _ ≤ (K'.filter (fun u ↦ H.lineGraph.Adj (g v) u)).card :=
            Finset.card_le_card hfilt_sub
    omega
  · intro U _ F hF
    rw [SimpleGraph.isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    rcases hG with ⟨X, E, H, hunif, hpair, ⟨iso⟩⟩
    let g : F ↪g H.lineGraph := iso.toEmbedding.comp f
    rw [isF3Graph_iff] at hF
    rcases hF with ⟨_, K₁, K₂, hK₁max, hK₂max, hne, hc₁, hc₂, hinter⟩
    let K₁H : Finset H.edges := K₁.map g.toEmbedding
    let K₂H : Finset H.edges := K₂.map g.toEmbedding
    obtain ⟨M₁, hK₁M₁, hM₁max⟩ :=
      exists_superset_isMaximalClique (isClique_map_embedding g hK₁max.1)
    obtain ⟨M₂, hK₂M₂, hM₂max⟩ :=
      exists_superset_isMaximalClique (isClique_map_embedding g hK₂max.1)
    have hM₁card : cliqueThreshold k p ≤ M₁.card := by
      have h1 : K₁H.card = cliqueThreshold k p := by simpa [K₁H] using hc₁
      exact h1 ▸ Finset.card_le_card hK₁M₁
    have hM₂card : cliqueThreshold k p ≤ M₂.card := by
      have h2 : K₂H.card = cliqueThreshold k p := by simpa [K₂H] using hc₂
      exact h2 ▸ Finset.card_le_card hK₂M₂
    have hMne : M₁ ≠ M₂ := by
      intro hMeq
      have hnot_sub : ¬ (K₂ ⊆ K₁) := fun hsub ↦ hne (hK₂max.2 K₁ hK₁max.1 hsub)
      obtain ⟨v, hvK₂, hvK₁⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨u₀, hu₀K₁, hnadj⟩ := hK₁max.exists_not_adj_of_notMem hvK₁
      have hvM₁ : g v ∈ M₁ := hMeq ▸ hK₂M₂ (Finset.mem_map.mpr ⟨v, hvK₂, rfl⟩)
      have hu₀M₁ : g u₀ ∈ M₁ := hK₁M₁ (Finset.mem_map.mpr ⟨u₀, hu₀K₁, rfl⟩)
      have hne_vu : g v ≠ g u₀ := fun h ↦ hvK₁ (g.injective h ▸ hu₀K₁)
      exact hnadj (g.map_rel_iff.mp (hM₁max.1 hvM₁ hu₀M₁ hne_vu))
    obtain ⟨x₁, _, hx₁⟩ :=
      exists_mem_inc_of_isClique_large hunif hpair hk hp hM₁max.1 hM₁card
    obtain ⟨x₂, _, hx₂⟩ :=
      exists_mem_inc_of_isClique_large hunif hpair hk hp hM₂max.1 hM₂card
    have hxne : x₁ ≠ x₂ := by
      intro heq
      subst heq
      have hunion_cl : H.lineGraph.IsClique ((M₁ ∪ M₂ : Finset H.edges) : Set H.edges) := by
        intro e₁ he₁ e₂ he₂ hee
        have h1 : x₁ ∈ H.inc e₁.1 := by
          rcases Finset.mem_union.mp he₁ with h | h <;> [exact hx₁ e₁ h; exact hx₂ e₁ h]
        have h2 : x₁ ∈ H.inc e₂.1 := by
          rcases Finset.mem_union.mp he₂ with h | h <;> [exact hx₁ e₂ h; exact hx₂ e₂ h]
        exact MultiHypergraph.lineGraph_adj_iff_exists.mpr ⟨hee, x₁, h1, h2⟩
      have h1 : M₁ ∪ M₂ = M₁ := hM₁max.2 (M₁ ∪ M₂) hunion_cl Finset.subset_union_left
      have h2 : M₁ ∪ M₂ = M₂ := hM₂max.2 (M₁ ∪ M₂) hunion_cl Finset.subset_union_right
      exact hMne (h1.symm.trans h2)
    have hcard_le : (K₁ ∩ K₂).card ≤ #(H.pairIncEdges x₁ x₂) := by
      refine Finset.card_le_card_of_injOn (fun w ↦ ((g w : H.edges) : E)) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_inter] at hw
        have hwM₁ : g w ∈ M₁ := hK₁M₁ (Finset.mem_map.mpr ⟨w, hw.1, rfl⟩)
        have hwM₂ : g w ∈ M₂ := hK₂M₂ (Finset.mem_map.mpr ⟨w, hw.2, rfl⟩)
        exact MultiHypergraph.mem_pairIncEdges_iff.mpr ⟨(g w).2, hx₁ (g w) hwM₁, hx₂ (g w) hwM₂⟩
      · intro w₁ _ w₂ _ heq
        exact g.injective (Subtype.ext heq)
    have hdeg : #(H.pairIncEdges x₁ x₂) ≤ p := by
      rw [← MultiHypergraph.pairDegree_def]
      exact (MultiHypergraph.pairDegree_le_maxPairDegree hxne).trans hpair
    omega

end

end Papers.arxiv_2104_14863

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Bulavka, Martin Tancer, Mykhaylo
   Tyomkyn, "Weak Saturation of Multipartite Hypergraphs", arXiv:2109.03703v1,
   https://arxiv.org/abs/2109.03703v1, DOI: https://doi.org/10.1007/s00493-023-00049-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PatternWeakSaturation
public import PaperLib.Combinatorics.Hypergraph.Multipartite
public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic.FinCases

/-!
# Bipartite Tensoring and Limiting Constants for Weak Saturation

This module formalizes the bipartite half of Section 5 and the first statement of Theorem
`t:tensor` (Equation `e:limconst`) from Bulavka–Tancer–Tyomkyn (`arXiv:2109.03703`), entirely under
standard Lean axioms:

1. **Bipartite host bridge**: canonical hypergraph isomorphism
   `completeBipartiteGraphIsoEquipartiteComplete` identifying
   `(completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph` with
   `equipartiteComplete 2 2 n`.
2. **Clique-over-bipartite bound (`e:biptrick1`)**:
   `wsatNumber_complete_two_mul_le`, showing
   `wsat(K_{2n}, H) ≤ wsat(K_{n,n}, H) + |V(H)|^2` for any simple graph `H` with an edge and
   `|V(H)| ≤ n`.
3. **Bipartite tensoring bound (`e:biptrick2`)**:
   `wsatNumber_bipartite_le_two_mul`, showing
   `wsat(K_{n,n}, H) ≤ 2 * wsat(K_n, H)` for any bipartite simple graph `H` with an edge and
   `|V(H)| ≤ n`.
4. **Alon's subadditivity and limiting constants (`e:limconst`, Theorem `t:tensor` part 1)**:
   `posSubadditive_wsatNumber_complete_two`, `posSubadditive_wsatNumber_bipartite`, and
   `tendsto_wsatNumber_complete_two_eq_bipartite`, proving that `wsat(K_n, H) / n` and
   `wsat(K_{n,n}, H) / (2n)` converge to the same finite limit `c` for every bipartite simple
   graph `H` with at least one edge.
5. **Non-vacuity and sharpness witnesses**: explicit evaluation and active bounds on
   `H = completeBipartiteGraph (Fin 1) (Fin 2)` and `n = 3`, plus sharpness of the
   `H.edgeSet.Nonempty` guard in `tendsto_wsatNumber_complete_two_eq_bipartite`
   (`not_tendsto_wsatNumber_complete_two_of_edgeSet_empty`).

## Main declarations

- `Papers.arxiv_2109_03703.completeBipartiteGraphIsoEquipartiteComplete`
- `Papers.arxiv_2109_03703.wsatNumber_completeBipartiteGraph_eq_equipartiteComplete`
- `Papers.arxiv_2109_03703.wsatNumber_complete_two_mul_le`
- `Papers.arxiv_2109_03703.wsatNumber_bipartite_le_two_mul`
- `Papers.arxiv_2109_03703.posSubadditive_wsatNumber_complete_two`
- `Papers.arxiv_2109_03703.posSubadditive_wsatNumber_bipartite`
- `Papers.arxiv_2109_03703.tendsto_wsatNumber_complete_two_eq_bipartite`
- `Papers.arxiv_2109_03703.not_tendsto_wsatNumber_complete_two_of_edgeSet_empty`
- `Papers.arxiv_2109_03703.bipartite_tensor_witness_k12`

## Source correspondence

- `main.tex` (`arXiv:2109.03703`):
  - Theorem `t:tensor`, Equation `e:limconst` (lines 320–324):
    `tendsto_wsatNumber_complete_two_eq_bipartite` and sharpness witness
    `not_tendsto_wsatNumber_complete_two_of_edgeSet_empty`.
  - Section 5, Equation `e:biptrick1` (lines 1096–1099):
    `wsatNumber_complete_two_mul_le`.
  - Section 5, Equation `e:biptrick2` (lines 1100–1120):
    `wsatNumber_bipartite_le_two_mul`.
  - Section 1 & Section 5, Alon's subadditivity and limiting comparison (lines 313–315,
    1121–1124): `posSubadditive_wsatNumber_complete_two`, `posSubadditive_wsatNumber_bipartite`,
    `tendsto_wsatNumber_complete_two_eq_bipartite`.
-/

public section

namespace Papers.arxiv_2109_03703

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-- Decidability of adjacency in `completeBipartiteGraph A B`. -/
local instance instDecidableRelCompleteBipartiteGraph (A B : Type*) :
    DecidableRel (completeBipartiteGraph A B).Adj :=
  fun u v ↦ by rw [completeBipartiteGraph_adj]; infer_instance

/-! ### 1. Graph–Hypergraph Bridges and Helper Lemmas -/

section Bridges

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private def pushEmb {q : ℕ} {U V : Type*}
    (ι : U ↪ V) (G : UniformHypergraph q U) : UniformHypergraph q V :=
  ⟨G.edges.map (Finset.mapEmbedding ι).toEmbedding, fun e he ↦ by
    rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩
    simpa using G.edge_card e₀ he₀⟩

private lemma pair_mem_pushEmb {U V : Type*} [DecidableEq U] [DecidableEq V]
    {ι : U ↪ V} {G : UniformHypergraph 2 U} {u v : U} (huv : ({u, v} : Finset U) ∈ G.edges) :
    ({ι u, ι v} : Finset V) ∈ (pushEmb ι G).edges := by
  refine mem_map.mpr ⟨{u, v}, huv, ?_⟩
  ext x
  simp [Finset.mapEmbedding]

private def unionGraph {q : ℕ} {V : Type*} [DecidableEq V]
    (F₁ F₂ : UniformHypergraph q V) : UniformHypergraph q V :=
  ⟨F₁.edges ∪ F₂.edges, fun e he ↦
    (mem_union.mp he).elim (F₁.edge_card e) (F₂.edge_card e)⟩

private def completeIsoOfEquiv {q : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] (φ : U ≃ V) :
    (complete q U).Iso (complete q V) where
  toEquiv := φ
  mem_edges_iff _ _ := by simp [mem_edges_complete]

private def completeBipartiteIsoOfEquiv {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    (eA : A₁ ≃ A₂) (eB : B₁ ≃ B₂) :
    (completeBipartiteGraph A₁ B₁).toUniformHypergraph.Iso
      (completeBipartiteGraph A₂ B₂).toUniformHypergraph where
  toEquiv := Equiv.sumCongr eA eB
  mem_edges_iff e he := by
    rcases card_eq_two.mp he with ⟨u, v, huv, rfl⟩
    have hmap : ({u, v} : Finset (A₁ ⊕ B₁)).map (Equiv.sumCongr eA eB).toEmbedding =
        {Equiv.sumCongr eA eB u, Equiv.sumCongr eA eB v} := by
      ext x; simp
    rw [hmap, SimpleGraph.insert_mem_toUniformHypergraph_edges,
      SimpleGraph.insert_mem_toUniformHypergraph_edges]
    cases u <;> cases v <;> simp

/-- Canonical hypergraph isomorphism between `(completeBipartiteGraph (Fin n) (Fin n))` viewed as a
`2`-uniform hypergraph on `Fin n ⊕ Fin n` and `equipartiteComplete 2 2 n` on `Fin n × Fin 2`. -/
@[expose] def completeBipartiteGraphIsoEquipartiteComplete (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.Iso
      (equipartiteComplete 2 2 n) where
  toEquiv :=
    { toFun := Sum.elim (fun x ↦ (x, (0 : Fin 2))) (fun y ↦ (y, (1 : Fin 2)))
      invFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      left_inv := fun s ↦ by cases s <;> simp
      right_inv := fun ⟨x, i⟩ ↦ by fin_cases i <;> rfl }
  mem_edges_iff e he := by
    rcases card_eq_two.mp he with ⟨u, v, huv, rfl⟩
    let φ : Fin n ⊕ Fin n ≃ Fin n × Fin 2 :=
      { toFun := Sum.elim (fun x ↦ (x, (0 : Fin 2))) (fun y ↦ (y, (1 : Fin 2)))
        invFun := fun p ↦ if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
        left_inv := fun s ↦ by cases s <;> simp
        right_inv := fun ⟨x, i⟩ ↦ by fin_cases i <;> rfl }
    have hmap : ({u, v} : Finset (Fin n ⊕ Fin n)).map φ.toEmbedding = {φ u, φ v} := by
      ext p; simp
    change ({u, v} : Finset (Fin n ⊕ Fin n)) ∈
        (completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.edges ↔
      ({u, v} : Finset (Fin n ⊕ Fin n)).map φ.toEmbedding ∈ (equipartiteComplete 2 2 n).edges
    rw [hmap, SimpleGraph.insert_mem_toUniformHypergraph_edges,
      mem_edges_equipartiteComplete_iff_injOn]
    have hcard : #({φ u, φ v} : Finset (Fin n × Fin 2)) = 2 :=
      card_pair (fun h ↦ huv (φ.injective h))
    simp only [hcard, true_and]
    cases u <;> cases v
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
        and_false, false_and, or_self, false_iff]
      intro hinj
      have hEq := hinj (mem_coe.mpr (mem_insert_self _ _))
        (mem_coe.mpr (mem_insert_of_mem (mem_singleton_self _))) rfl
      exact huv (congrArg Sum.inl (Prod.mk.inj hEq).1)
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or,
        true_iff]
      intro p hp q hq hEq
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rfl
      · simp [φ] at hEq
      · simp [φ] at hEq
      · rfl
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
        Sum.isLeft_inl, and_self, or_true, true_iff]
      intro p hp q hq hEq
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rfl
      · simp [φ] at hEq
      · simp [φ] at hEq
      · rfl
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
        false_and, and_false, or_self, false_iff]
      intro hinj
      have hEq := hinj (mem_coe.mpr (mem_insert_self _ _))
        (mem_coe.mpr (mem_insert_of_mem (mem_singleton_self _))) rfl
      exact huv (congrArg Sum.inr (Prod.mk.inj hEq).1)

/-- The weak saturation number of `completeBipartiteGraph (Fin n) (Fin n)` coincides with that of
`equipartiteComplete 2 2 n`. -/
theorem wsatNumber_completeBipartiteGraph_eq_equipartiteComplete (n : ℕ)
    {W : Type*} (H : UniformHypergraph 2 W) :
    (completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.wsatNumber H =
      (equipartiteComplete 2 2 n).wsatNumber H :=
  wsatNumber_eq_of_iso (completeBipartiteGraphIsoEquipartiteComplete n) (Iso.refl H)

private lemma exists_adj_of_edgeSet_nonempty {W : Type*} {H : SimpleGraph W}
    (hH : H.edgeSet.Nonempty) : ∃ a b : W, H.Adj a b := by
  rcases hH with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, b, he⟩

private lemma toUniformHypergraph_edges_nonempty {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty) :
    H.toUniformHypergraph.edges.Nonempty := by
  rcases exists_adj_of_edgeSet_nonempty hH with ⟨a, b, hab⟩
  exact ⟨{a, b}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab⟩

private lemma exists_adj_coloring_zero_one {W : Type*} {H : SimpleGraph W}
    (hH : H.edgeSet.Nonempty) (c : H.Coloring (Fin 2)) :
    ∃ a b : W, H.Adj a b ∧ c a = 0 ∧ c b = 1 := by
  rcases exists_adj_of_edgeSet_nonempty hH with ⟨a, b, hab⟩
  have hne : c a ≠ c b := c.valid hab
  rcases fin_two_eq_zero_or_one (c a) with ha0 | ha1 <;>
    rcases fin_two_eq_zero_or_one (c b) with hb0 | hb1
  · exact absurd (ha0.trans hb0.symm) hne
  · exact ⟨a, b, hab, ha0, hb1⟩
  · exact ⟨b, a, hab.symm, hb0, ha1⟩
  · exact absurd (ha1.trans hb1.symm) hne

private lemma isHom_complete_two_of_coloring {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) :
    H.toUniformHypergraph.IsHom (complete 2 (Fin 2)) c := by
  rw [← SimpleGraph.toUniformHypergraph_top (Fin 2), SimpleGraph.isHom_toUniformHypergraph_iff]
  intro a b hab
  exact c.valid hab

end Bridges

/-! ### 2. Clique-over-Bipartite Upper Bound (`e:biptrick1`) -/

section BipartiteTrickOne

private def cliqueOn {V : Type*} (A : Finset V) : UniformHypergraph 2 V where
  edges := A.powersetCard 2
  edge_card _ he := (mem_powersetCard.mp he).2

private lemma mem_edges_cliqueOn {V : Type*} {A : Finset V} {e : Finset V} :
    e ∈ (cliqueOn A).edges ↔ e ⊆ A ∧ #e = 2 :=
  mem_powersetCard

private lemma card_edges_cliqueOn {V : Type*} (A : Finset V) :
    #(cliqueOn A).edges = (#A).choose 2 :=
  card_powersetCard 2 A

private lemma choose_two_add_choose_two_le_sq (w : ℕ) :
    (w - 2).choose 2 + (w - 2).choose 2 ≤ w ^ 2 := by
  have h1 : (w - 2).choose 2 ≤ w.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le w 2)
  have h2 : 2 * w.choose 2 ≤ w * (w - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_le (w * (w - 1)) 2
  have h3 : w * (w - 1) ≤ w * w := Nat.mul_le_mul_left w (Nat.sub_le w 1)
  calc (w - 2).choose 2 + (w - 2).choose 2
      = 2 * (w - 2).choose 2 := by ring
    _ ≤ 2 * w.choose 2 := Nat.mul_le_mul_left 2 h1
    _ ≤ w * (w - 1) := h2
    _ ≤ w * w := h3
    _ = w ^ 2 := (sq w).symm

private lemma isWeaklySaturatedIn_complete_sum_of_cliques {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty) {n : ℕ}
    (S : Finset (Fin n)) (hS : #S = Fintype.card W - 2) :
    let K := (completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph
    let C := unionGraph (cliqueOn (S.image Sum.inl)) (cliqueOn (S.image Sum.inr))
    (complete 2 (Fin n ⊕ Fin n)).IsWeaklySaturatedIn (unionGraph K C) H.toUniformHypergraph := by
  classical
  intro K C
  rcases exists_adj_of_edgeSet_nonempty hH with ⟨a₀, b₀, hab₀⟩
  have hab₀_ne : a₀ ≠ b₀ := H.ne_of_adj hab₀
  let W' : Finset W := univ \ ({a₀, b₀} : Finset W)
  have hW'_card : #W' = Fintype.card W - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab₀_ne]
  let φ : W' ≃ S := (W'.equivFinOfCardEq hW'_card).trans (S.equivFinOfCardEq hS).symm
  let M := unionGraph K C
  have hM_sub : M.edges ⊆ (complete 2 (Fin n ⊕ Fin n)).edges := fun e he ↦
    mem_edges_complete.mpr (M.edge_card e he)
  let L : List (Finset (Fin n ⊕ Fin n)) := ((complete 2 (Fin n ⊕ Fin n)).edges \ M.edges).toList
  have hcanAdd : ∀ e ∈ L, ∃ he : #e = 2, ∃ f : W → Fin n ⊕ Fin n,
      H.toUniformHypergraph.IsEmbed ⟨insert e M.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ he) (M.edge_card f')⟩ f ∧
      ∃ e₀ ∈ H.toUniformHypergraph.edges, e₀.image f = e := by
    intro e heL
    rcases mem_sdiff.mp (Finset.mem_toList.mp heL) with ⟨he_comp, he_notM⟩
    have he_card : #e = 2 := mem_edges_complete.mp he_comp
    rcases card_eq_two.mp he_card with ⟨x, y, hxy, rfl⟩
    have hnotK : ({x, y} : Finset (Fin n ⊕ Fin n)) ∉ K.edges := fun h ↦
      he_notM (mem_union_left _ h)
    have hnotAdj : ¬ (completeBipartiteGraph (Fin n) (Fin n)).Adj x y := fun h ↦
      hnotK (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr h)
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
        let f : W → Fin n ⊕ Fin n := fun w ↦
          if h1 : w = a₀ then Sum.inl u
          else if h2 : w = b₀ then Sum.inl v
          else Sum.inr (φ ⟨w, mem_sdiff.mpr ⟨mem_univ w, by
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩⟩⟩).1
        have hfinj : Function.Injective f := by
          intro w₁ w₂ hEq
          dsimp only [f] at hEq
          split_ifs at hEq
          all_goals first
            | exact ‹w₁ = a₀›.trans ‹w₂ = a₀›.symm
            | exact ‹w₁ = b₀›.trans ‹w₂ = b₀›.symm
            | exact absurd (Sum.inl_injective hEq) huv
            | exact absurd (Sum.inl_injective hEq).symm huv
            | exact congrArg Subtype.val (φ.injective (Subtype.ext (Sum.inr_injective hEq)))
        have hf_ab : ({a₀, b₀} : Finset W).image f = {Sum.inl u, Sum.inl v} := by
          rw [image_insert, image_singleton]
          simp [f, hab₀_ne.symm]
        refine ⟨he_card, f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e₁ he₁ ↦ ?_⟩,
          {a₀, b₀}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab₀, hf_ab⟩
        rcases card_eq_two.mp (H.toUniformHypergraph.edge_card e₁ he₁) with ⟨w₁, w₂, hwne, rfl⟩
        change ({w₁, w₂} : Finset W).image f ∈ insert {Sum.inl u, Sum.inl v} M.edges
        rw [image_insert, image_singleton]
        by_cases h1a : w₁ = a₀
        · by_cases h2a : w₂ = a₀
          · exact absurd (h1a.trans h2a.symm) hwne
          · by_cases h2b : w₂ = b₀
            · rw [h1a, h2b, show f a₀ = Sum.inl u by simp [f],
                show f b₀ = Sum.inl v by simp [f, hab₀_ne.symm]]
              exact mem_insert_self _ _
            · have hf1 : f w₁ = Sum.inl u := by rw [h1a]; simp [f]
              have hf2 : ∃ z, f w₂ = Sum.inr z := by
                simp only [f, h2a, h2b, ↓reduceDIte]; exact ⟨_, rfl⟩
              rcases hf2 with ⟨z, hz⟩
              rw [hf1, hz]
              exact mem_insert_of_mem (mem_union_left _
                (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
        · by_cases h1b : w₁ = b₀
          · by_cases h2a : w₂ = a₀
            · rw [h1b, h2a, show f b₀ = Sum.inl v by simp [f, hab₀_ne.symm],
                show f a₀ = Sum.inl u by simp [f], pair_comm]
              exact mem_insert_self _ _
            · by_cases h2b : w₂ = b₀
              · exact absurd (h1b.trans h2b.symm) hwne
              · have hf1 : f w₁ = Sum.inl v := by rw [h1b]; simp [f, hab₀_ne.symm]
                have hf2 : ∃ z, f w₂ = Sum.inr z := by
                  simp only [f, h2a, h2b, ↓reduceDIte]; exact ⟨_, rfl⟩
                rcases hf2 with ⟨z, hz⟩
                rw [hf1, hz]
                exact mem_insert_of_mem (mem_union_left _
                  (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
          · by_cases h2a : w₂ = a₀
            · have hf2 : f w₂ = Sum.inl u := by rw [h2a]; simp [f]
              have hf1 : ∃ z, f w₁ = Sum.inr z := by
                simp only [f, h1a, h1b, ↓reduceDIte]; exact ⟨_, rfl⟩
              rcases hf1 with ⟨z, hz⟩
              rw [hz, hf2]
              exact mem_insert_of_mem (mem_union_left _
                (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
            · by_cases h2b : w₂ = b₀
              · have hf2 : f w₂ = Sum.inl v := by rw [h2b]; simp [f, hab₀_ne.symm]
                have hf1 : ∃ z, f w₁ = Sum.inr z := by
                  simp only [f, h1a, h1b, ↓reduceDIte]; exact ⟨_, rfl⟩
                rcases hf1 with ⟨z, hz⟩
                rw [hz, hf2]
                exact mem_insert_of_mem (mem_union_left _
                  (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
              · refine mem_insert_of_mem (mem_union_right _ (mem_union_right _ ?_))
                rw [mem_edges_cliqueOn]
                refine ⟨?_, card_pair (fun h ↦ hwne (hfinj h))⟩
                intro p hp
                rcases mem_insert.mp hp with rfl | hp2
                · simp only [f, h1a, h1b, ↓reduceDIte]; exact mem_image_of_mem Sum.inr (φ _).2
                · rw [mem_singleton.mp hp2]
                  simp only [f, h2a, h2b, ↓reduceDIte]; exact mem_image_of_mem Sum.inr (φ _).2
      | inr v => exact absurd (by simp) hnotAdj
    | inr u =>
      cases y with
      | inl v => exact absurd (by simp) hnotAdj
      | inr v =>
        have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inr h)
        let f : W → Fin n ⊕ Fin n := fun w ↦
          if h1 : w = a₀ then Sum.inr u
          else if h2 : w = b₀ then Sum.inr v
          else Sum.inl (φ ⟨w, mem_sdiff.mpr ⟨mem_univ w, by
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩⟩⟩).1
        have hfinj : Function.Injective f := by
          intro w₁ w₂ hEq
          dsimp only [f] at hEq
          split_ifs at hEq
          all_goals first
            | exact ‹w₁ = a₀›.trans ‹w₂ = a₀›.symm
            | exact ‹w₁ = b₀›.trans ‹w₂ = b₀›.symm
            | exact absurd (Sum.inr_injective hEq) huv
            | exact absurd (Sum.inr_injective hEq).symm huv
            | exact congrArg Subtype.val (φ.injective (Subtype.ext (Sum.inl_injective hEq)))
        have hf_ab : ({a₀, b₀} : Finset W).image f = {Sum.inr u, Sum.inr v} := by
          rw [image_insert, image_singleton]
          simp [f, hab₀_ne.symm]
        refine ⟨he_card, f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e₁ he₁ ↦ ?_⟩,
          {a₀, b₀}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab₀, hf_ab⟩
        rcases card_eq_two.mp (H.toUniformHypergraph.edge_card e₁ he₁) with ⟨w₁, w₂, hwne, rfl⟩
        change ({w₁, w₂} : Finset W).image f ∈ insert {Sum.inr u, Sum.inr v} M.edges
        rw [image_insert, image_singleton]
        by_cases h1a : w₁ = a₀
        · by_cases h2a : w₂ = a₀
          · exact absurd (h1a.trans h2a.symm) hwne
          · by_cases h2b : w₂ = b₀
            · rw [h1a, h2b, show f a₀ = Sum.inr u by simp [f],
                show f b₀ = Sum.inr v by simp [f, hab₀_ne.symm]]
              exact mem_insert_self _ _
            · have hf1 : f w₁ = Sum.inr u := by rw [h1a]; simp [f]
              have hf2 : ∃ z, f w₂ = Sum.inl z := by
                simp only [f, h2a, h2b, ↓reduceDIte]; exact ⟨_, rfl⟩
              rcases hf2 with ⟨z, hz⟩
              rw [hf1, hz]
              exact mem_insert_of_mem (mem_union_left _
                (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
        · by_cases h1b : w₁ = b₀
          · by_cases h2a : w₂ = a₀
            · rw [h1b, h2a, show f b₀ = Sum.inr v by simp [f, hab₀_ne.symm],
                show f a₀ = Sum.inr u by simp [f], pair_comm]
              exact mem_insert_self _ _
            · by_cases h2b : w₂ = b₀
              · exact absurd (h1b.trans h2b.symm) hwne
              · have hf1 : f w₁ = Sum.inr v := by rw [h1b]; simp [f, hab₀_ne.symm]
                have hf2 : ∃ z, f w₂ = Sum.inl z := by
                  simp only [f, h2a, h2b, ↓reduceDIte]; exact ⟨_, rfl⟩
                rcases hf2 with ⟨z, hz⟩
                rw [hf1, hz]
                exact mem_insert_of_mem (mem_union_left _
                  (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
          · by_cases h2a : w₂ = a₀
            · have hf2 : f w₂ = Sum.inr u := by rw [h2a]; simp [f]
              have hf1 : ∃ z, f w₁ = Sum.inl z := by
                simp only [f, h1a, h1b, ↓reduceDIte]; exact ⟨_, rfl⟩
              rcases hf1 with ⟨z, hz⟩
              rw [hz, hf2]
              exact mem_insert_of_mem (mem_union_left _
                (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
            · by_cases h2b : w₂ = b₀
              · have hf2 : f w₂ = Sum.inr v := by rw [h2b]; simp [f, hab₀_ne.symm]
                have hf1 : ∃ z, f w₁ = Sum.inl z := by
                  simp only [f, h1a, h1b, ↓reduceDIte]; exact ⟨_, rfl⟩
                rcases hf1 with ⟨z, hz⟩
                rw [hz, hf2]
                exact mem_insert_of_mem (mem_union_left _
                  (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
              · refine mem_insert_of_mem (mem_union_right _ (mem_union_left _ ?_))
                rw [mem_edges_cliqueOn]
                refine ⟨?_, card_pair (fun h ↦ hwne (hfinj h))⟩
                intro p hp
                rcases mem_insert.mp hp with rfl | hp2
                · simp only [f, h1a, h1b, ↓reduceDIte]; exact mem_image_of_mem Sum.inl (φ _).2
                · rw [mem_singleton.mp hp2]
                  simp only [f, h2a, h2b, ↓reduceDIte]; exact mem_image_of_mem Sum.inl (φ _).2
  exact isWeaklySaturatedIn_of_weakSaturatingList hM_sub
    (fun e he ↦ (mem_sdiff.mp (Finset.mem_toList.mp he)).1)
    (fun e he ↦ List.mem_toFinset.mpr (Finset.mem_toList.mpr he))
    (weakSaturatingList_of_forall_canAdd hcanAdd)

/-- **Equation `e:biptrick1`** (`arXiv:2109.03703`, Section 5): for any simple graph `H` on a finite
vertex set `W` with at least one edge and any `n ≥ |W|`,
`wsat(K_{2n}, H) ≤ wsat(K_{n,n}, H) + |W|^2`. -/
theorem wsatNumber_complete_two_mul_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty) {n : ℕ}
    (hn : Fintype.card W ≤ n) :
    (complete 2 (Fin (2 * n))).wsatNumber H.toUniformHypergraph ≤
      (completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.wsatNumber
        H.toUniformHypergraph + (Fintype.card W) ^ 2 := by
  let K := (completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph
  let eSum : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (two_mul n).symm)
  rw [← wsatNumber_eq_of_iso (completeIsoOfEquiv eSum) (Iso.refl H.toUniformHypergraph)]
  obtain ⟨G, hG, hGcard⟩ :=
    exists_isWeaklySaturatedIn_card_eq_wsatNumber K H.toUniformHypergraph
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq
    (show Fintype.card W - 2 ≤ #(univ : Finset (Fin n)) by
      rw [card_univ, Fintype.card_fin]; omega)
  let CL := cliqueOn (S.image (Sum.inl : Fin n → Fin n ⊕ Fin n))
  let CR := cliqueOn (S.image (Sum.inr : Fin n → Fin n ⊕ Fin n))
  let C := unionGraph CL CR
  have hphase1 : (unionGraph K C).IsWeaklySaturatedIn (unionGraph G C) H.toUniformHypergraph :=
    hG.union (isWeaklySaturatedIn_self C H.toUniformHypergraph)
  have hphase2 :
      (complete 2 (Fin n ⊕ Fin n)).IsWeaklySaturatedIn (unionGraph K C) H.toUniformHypergraph :=
    isWeaklySaturatedIn_complete_sum_of_cliques H hH S hS
  have hCL_card : #CL.edges = (Fintype.card W - 2).choose 2 := by
    rw [card_edges_cliqueOn, card_image_of_injective S Sum.inl_injective, hS]
  have hCR_card : #CR.edges = (Fintype.card W - 2).choose 2 := by
    rw [card_edges_cliqueOn, card_image_of_injective S Sum.inr_injective, hS]
  calc (complete 2 (Fin n ⊕ Fin n)).wsatNumber H.toUniformHypergraph
      ≤ #(unionGraph G C).edges := wsatNumber_le_of_isWeaklySaturatedIn (hphase2.trans hphase1)
    _ ≤ #G.edges + #C.edges := card_union_le G.edges C.edges
    _ ≤ #G.edges + (#CL.edges + #CR.edges) :=
        Nat.add_le_add_left (card_union_le CL.edges CR.edges) _
    _ = K.wsatNumber H.toUniformHypergraph +
          ((Fintype.card W - 2).choose 2 + (Fintype.card W - 2).choose 2) := by
        rw [hGcard, hCL_card, hCR_card]
    _ ≤ K.wsatNumber H.toUniformHypergraph + (Fintype.card W) ^ 2 :=
        Nat.add_le_add_left (choose_two_add_choose_two_le_sq (Fintype.card W)) _

end BipartiteTrickOne

/-! ### 3. Bipartite Tensoring Upper Bound (`e:biptrick2`) -/

section BipartiteTrickTwo

private lemma isWeaklySaturatedIn_equipartiteComplete_tensorProd {W : Type*} [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty)
    (c : H.Coloring (Fin 2)) {n : ℕ} (hn : Fintype.card W ≤ n) :
    (equipartiteComplete 2 2 n).IsWeaklySaturatedIn
      ((complete 2 (Fin n)).tensorProd (complete 2 (Fin 2))) H.toUniformHypergraph := by
  classical
  rcases exists_adj_coloring_zero_one hH c with ⟨a₀, b₀, hab₀, ha₀, hb₀⟩
  have hab₀_ne : a₀ ≠ b₀ := H.ne_of_adj hab₀
  let W' : Finset W := univ \ ({a₀, b₀} : Finset W)
  have hW'_card : #W' = Fintype.card W - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab₀_ne]
  let T := (complete 2 (Fin n)).tensorProd (complete 2 (Fin 2))
  let E := equipartiteComplete 2 2 n
  have hsub : T.edges ⊆ E.edges := tensorProd_complete_edges_subset_equipartiteComplete 2 n
  let L : List (Finset (Fin n × Fin 2)) := (E.edges \ T.edges).toList
  have hcanAdd : ∀ e ∈ L, ∃ he : #e = 2, ∃ f : W → Fin n × Fin 2,
      H.toUniformHypergraph.IsEmbed ⟨insert e T.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ he) (T.edge_card f')⟩ f ∧
      ∃ e₀ ∈ H.toUniformHypergraph.edges, e₀.image f = e := by
    intro e heL
    rcases mem_sdiff.mp (Finset.mem_toList.mp heL) with ⟨heE, heT⟩
    rcases mem_edges_equipartiteComplete_iff_injOn.mp heE with ⟨he_card, hsnd_inj⟩
    rcases card_eq_two.mp he_card with ⟨p, q, hpq, rfl⟩
    have hpq2 : p.2 ≠ q.2 := fun h ↦ hpq (hsnd_inj (by simp) (by simp) h)
    have hfst_eq : p.1 = q.1 := by
      by_contra hne
      apply heT
      rw [mem_edges_tensorProd_iff]
      refine ⟨he_card, ?_, ?_⟩
      · rw [mem_edges_complete, image_insert, image_singleton]
        exact card_pair hne
      · rw [mem_edges_complete, image_insert, image_singleton]
        exact card_pair hpq2
    let k : Fin n := p.1
    have he_eq_k : ({p, q} : Finset (Fin n × Fin 2)) = {(k, (0 : Fin 2)), (k, (1 : Fin 2))} := by
      rcases fin_two_eq_zero_or_one p.2 with hp0 | hp1 <;>
        rcases fin_two_eq_zero_or_one q.2 with hq0 | hq1
      · exact absurd (hp0.trans hq0.symm) hpq2
      · have hp' : p = (k, 0) := Prod.ext rfl hp0
        have hq' : q = (k, 1) := Prod.ext hfst_eq.symm hq1
        rw [hp', hq']
      · have hp' : p = (k, 1) := Prod.ext rfl hp1
        have hq' : q = (k, 0) := Prod.ext hfst_eq.symm hq0
        rw [hp', hq', pair_comm]
      · exact absurd (hp1.trans hq1.symm) hpq2
    have hW_ge2 : 2 ≤ Fintype.card W := by
      calc 2 = #({a₀, b₀} : Finset W) := (card_pair hab₀_ne).symm
        _ ≤ #(univ : Finset W) := card_le_univ _
        _ = Fintype.card W := card_univ
    obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_card_eq
      (show #W' ≤ #(univ.erase k : Finset (Fin n)) by
        rw [hW'_card, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]; omega)
    let φ : W' ≃ I := (W'.equivFinOfCardEq rfl).trans (I.equivFinOfCardEq hI_card).symm
    let f : W → Fin n × Fin 2 := fun w ↦
      if h1 : w = a₀ then (k, 0)
      else if h2 : w = b₀ then (k, 1)
      else ((φ ⟨w, mem_sdiff.mpr ⟨mem_univ w, by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩⟩⟩).1, c w)
    have hf_snd : ∀ w : W, (f w).2 = c w := fun w ↦ by
      by_cases h1 : w = a₀
      · subst h1; simp [f, ha₀]
      · by_cases h2 : w = b₀
        · subst h2; simp [f, h1, hb₀]
        · simp [f, h1, h2]
    have hf_fst_ne_k : ∀ w : W, w ≠ a₀ → w ≠ b₀ → (f w).1 ≠ k := fun w h1 h2 ↦ by
      simp only [f, h1, h2, ↓reduceDIte]
      exact (mem_erase.mp (hI_sub (φ _).2)).1
    have hfinj : Function.Injective f := by
      intro w₁ w₂ hEq
      have hfst : (f w₁).1 = (f w₂).1 := congrArg Prod.fst hEq
      have hsnd : (f w₁).2 = (f w₂).2 := congrArg Prod.snd hEq
      by_cases h1a : w₁ = a₀
      · by_cases h2a : w₂ = a₀
        · exact h1a.trans h2a.symm
        · by_cases h2b : w₂ = b₀
          · exfalso; rw [h1a, h2b] at hsnd; simp [f, hab₀_ne.symm] at hsnd
          · exfalso; exact hf_fst_ne_k w₂ h2a h2b (by rw [← hfst, h1a]; simp [f])
      · by_cases h1b : w₁ = b₀
        · by_cases h2a : w₂ = a₀
          · exfalso; rw [h1b, h2a] at hsnd; simp [f, hab₀_ne.symm] at hsnd
          · by_cases h2b : w₂ = b₀
            · exact h1b.trans h2b.symm
            · exfalso; exact hf_fst_ne_k w₂ h2a h2b (by rw [← hfst, h1b]; simp [f, hab₀_ne.symm])
        · by_cases h2a : w₂ = a₀
          · exfalso; exact hf_fst_ne_k w₁ h1a h1b (by rw [hfst, h2a]; simp [f])
          · by_cases h2b : w₂ = b₀
            · exfalso; exact hf_fst_ne_k w₁ h1a h1b (by rw [hfst, h2b]; simp [f, hab₀_ne.symm])
            · simp only [f, h1a, h1b, h2a, h2b, ↓reduceDIte] at hfst
              exact congrArg Subtype.val (φ.injective (Subtype.ext hfst))
    have hf_ab : ({a₀, b₀} : Finset W).image f = {p, q} := by
      rw [he_eq_k, image_insert, image_singleton]
      simp [f, hab₀_ne.symm]
    refine ⟨he_card, f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e₁ he₁ ↦ ?_⟩,
      {a₀, b₀}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab₀, hf_ab⟩
    rcases card_eq_two.mp (H.toUniformHypergraph.edge_card e₁ he₁) with ⟨w₁, w₂, hwne, rfl⟩
    have hadj12 : H.Adj w₁ w₂ := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he₁
    rw [image_insert, image_singleton]
    by_cases hpair : ({w₁, w₂} : Finset W) = {a₀, b₀}
    · rw [← image_singleton, ← image_insert, hpair, hf_ab]
      exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_edges_tensorProd_iff.mpr ⟨card_pair (fun h ↦ hwne (hfinj h)),
        ?_, ?_⟩)
      · rw [mem_edges_complete, image_insert, image_singleton]
        refine card_pair fun hfst12 ↦ ?_
        by_cases h1a : w₁ = a₀
        · by_cases h2a : w₂ = a₀
          · exact hwne (h1a.trans h2a.symm)
          · by_cases h2b : w₂ = b₀
            · exact hpair (by rw [h1a, h2b])
            · exact hf_fst_ne_k w₂ h2a h2b (by rw [← hfst12, h1a]; simp [f])
        · by_cases h1b : w₁ = b₀
          · by_cases h2a : w₂ = a₀
            · exact hpair (by rw [h1b, h2a, pair_comm])
            · by_cases h2b : w₂ = b₀
              · exact hwne (h1b.trans h2b.symm)
              · exact hf_fst_ne_k w₂ h2a h2b (by rw [← hfst12, h1b]; simp [f, hab₀_ne.symm])
          · by_cases h2a : w₂ = a₀
            · exact hf_fst_ne_k w₁ h1a h1b (by rw [hfst12, h2a]; simp [f])
            · by_cases h2b : w₂ = b₀
              · exact hf_fst_ne_k w₁ h1a h1b (by rw [hfst12, h2b]; simp [f, hab₀_ne.symm])
              · simp only [f, h1a, h1b, h2a, h2b, ↓reduceDIte] at hfst12
                exact hwne (congrArg Subtype.val (φ.injective (Subtype.ext hfst12)))
      · rw [mem_edges_complete, image_insert, image_singleton, hf_snd w₁, hf_snd w₂]
        exact card_pair (c.valid hadj12)
  exact isWeaklySaturatedIn_of_weakSaturatingList hsub
    (fun e he ↦ (mem_sdiff.mp (Finset.mem_toList.mp he)).1)
    (fun e he ↦ List.mem_toFinset.mpr (Finset.mem_toList.mpr he))
    (weakSaturatingList_of_forall_canAdd hcanAdd)

/-- **Equation `e:biptrick2`** (`arXiv:2109.03703`, Section 5): for any bipartite simple graph `H`
on a finite vertex set `W` with at least one edge and any `n ≥ |W|`,
`wsat(K_{n,n}, H) ≤ 2 * wsat(K_n, H)`. -/
theorem wsatNumber_bipartite_le_two_mul {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty)
    (hBip : H.IsBipartite) {n : ℕ} (hn : Fintype.card W ≤ n) :
    (completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.wsatNumber
        H.toUniformHypergraph ≤
      2 * (complete 2 (Fin n)).wsatNumber H.toUniformHypergraph := by
  obtain ⟨c⟩ := hBip
  rw [wsatNumber_completeBipartiteGraph_eq_equipartiteComplete]
  let T := (complete 2 (Fin n)).tensorProd (complete 2 (Fin 2))
  obtain ⟨G, hG, hGcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber T H.toUniformHypergraph
  have hET := isWeaklySaturatedIn_equipartiteComplete_tensorProd H hH c hn
  have hle_T : (equipartiteComplete 2 2 n).wsatNumber H.toUniformHypergraph ≤
      T.wsatNumber H.toUniformHypergraph :=
    hGcard ▸ wsatNumber_le_of_isWeaklySaturatedIn (hET.trans hG)
  have hT_le : T.wsatNumber H.toUniformHypergraph ≤
      (2 : ℕ).factorial * (complete 2 (Fin n)).wsatNumber H.toUniformHypergraph :=
    wsatNumber_tensorProd_complete_le (complete 2 (Fin n)) H.toUniformHypergraph
      ⟨c, isHom_complete_two_of_coloring c⟩
  exact hle_T.trans (by simpa using hT_le)

end BipartiteTrickTwo

/-! ### 4. Alon's Subadditivity and Limiting Constants (`e:limconst`) -/

section AlonSubadditivityAndLimit

private lemma wsatNumber_complete_two_add_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty) (m n : ℕ) :
    let k := Fintype.card W - 2
    (complete 2 (Fin (m + n + k))).wsatNumber H.toUniformHypergraph ≤
      (complete 2 (Fin (m + k))).wsatNumber H.toUniformHypergraph +
        (complete 2 (Fin (n + k))).wsatNumber H.toUniformHypergraph := by
  classical
  intro k
  let V := (Fin m ⊕ Fin n) ⊕ Fin k
  let V₁ := Fin m ⊕ Fin k
  let V₂ := Fin n ⊕ Fin k
  let eV : V ≃ Fin (m + n + k) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let eV₁ : V₁ ≃ Fin (m + k) := finSumFinEquiv
  let eV₂ : V₂ ≃ Fin (n + k) := finSumFinEquiv
  rw [← wsatNumber_eq_of_iso (completeIsoOfEquiv eV) (Iso.refl H.toUniformHypergraph),
    ← wsatNumber_eq_of_iso (completeIsoOfEquiv eV₁) (Iso.refl H.toUniformHypergraph),
    ← wsatNumber_eq_of_iso (completeIsoOfEquiv eV₂) (Iso.refl H.toUniformHypergraph)]
  let ι₁ : V₁ ↪ V :=
    ⟨Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) Sum.inr, by
      intro a b h
      cases a <;> cases b <;> cases h
      · rfl
      · rfl⟩
  let ι₂ : V₂ ↪ V :=
    ⟨Sum.elim (fun y ↦ Sum.inl (Sum.inr y)) Sum.inr, by
      intro a b h
      cases a <;> cases b <;> cases h
      · rfl
      · rfl⟩
  obtain ⟨G₁, hG₁, hc₁⟩ :=
    exists_isWeaklySaturatedIn_card_eq_wsatNumber (complete 2 V₁) H.toUniformHypergraph
  obtain ⟨G₂, hG₂, hc₂⟩ :=
    exists_isWeaklySaturatedIn_card_eq_wsatNumber (complete 2 V₂) H.toUniformHypergraph
  let F₁ := pushEmb ι₁ (complete 2 V₁)
  let F₂ := pushEmb ι₂ (complete 2 V₂)
  let M := unionGraph F₁ F₂
  have hphase1 : M.IsWeaklySaturatedIn (unionGraph (pushEmb ι₁ G₁) (pushEmb ι₂ G₂))
      H.toUniformHypergraph := (hG₁.mapEmb ι₁).union (hG₂.mapEmb ι₂)
  rcases exists_adj_of_edgeSet_nonempty hH with ⟨a₀, b₀, hab₀⟩
  have hab₀_ne : a₀ ≠ b₀ := H.ne_of_adj hab₀
  let W' : Finset W := univ \ ({a₀, b₀} : Finset W)
  have hW'_card : #W' = k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab₀_ne]
  let φ : W' ≃ Fin k := W'.equivFinOfCardEq hW'_card
  have hM_sub : M.edges ⊆ (complete 2 V).edges := fun e he ↦
    mem_edges_complete.mpr (M.edge_card e he)
  let L : List (Finset V) := ((complete 2 V).edges \ M.edges).toList
  have hcanAdd : ∀ e ∈ L, ∃ he : #e = 2, ∃ f : W → V,
      H.toUniformHypergraph.IsEmbed ⟨insert e M.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ he) (M.edge_card f')⟩ f ∧
      ∃ e₀ ∈ H.toUniformHypergraph.edges, e₀.image f = e := by
    intro e heL
    rcases mem_sdiff.mp (Finset.mem_toList.mp heL) with ⟨he_comp, he_notM⟩
    have he_card : #e = 2 := mem_edges_complete.mp he_comp
    rcases card_eq_two.mp he_card with ⟨u, v, huv, rfl⟩
    have hnot1 : ∀ (a b : V₁), a ≠ b → ({ι₁ a, ι₁ b} : Finset V) ∈ M.edges := fun a b hab ↦
      mem_union_left _ (pair_mem_pushEmb (mem_edges_complete.mpr (card_pair hab)))
    have hnot2 : ∀ (a b : V₂), a ≠ b → ({ι₂ a, ι₂ b} : Finset V) ∈ M.edges := fun a b hab ↦
      mem_union_right _ (pair_mem_pushEmb (mem_edges_complete.mpr (card_pair hab)))
    have hcross : ∃ (x : Fin m) (y : Fin n),
        ({u, v} : Finset V) = {Sum.inl (Sum.inl x), Sum.inl (Sum.inr y)} := by
      rcases u with (x | y) | z <;> rcases v with (x' | y') | z'
      · exact absurd (hnot1 (Sum.inl x) (Sum.inl x') (fun h ↦ huv (by cases h; rfl))) he_notM
      · exact ⟨x, y', rfl⟩
      · exact absurd (hnot1 (Sum.inl x) (Sum.inr z') (by simp)) he_notM
      · exact ⟨x', y, pair_comm _ _⟩
      · exact absurd (hnot2 (Sum.inl y) (Sum.inl y') (fun h ↦ huv (by cases h; rfl))) he_notM
      · exact absurd (hnot2 (Sum.inl y) (Sum.inr z') (by simp)) he_notM
      · exact absurd (hnot1 (Sum.inr z) (Sum.inl x') (by simp)) he_notM
      · exact absurd (hnot2 (Sum.inr z) (Sum.inl y') (by simp)) he_notM
      · exact absurd (hnot1 (Sum.inr z) (Sum.inr z') (fun h ↦ huv (by cases h; rfl))) he_notM
    rcases hcross with ⟨x, y, hxy_eq⟩
    let f : W → V := fun w ↦
      if h1 : w = a₀ then Sum.inl (Sum.inl x)
      else if h2 : w = b₀ then Sum.inl (Sum.inr y)
      else Sum.inr (φ ⟨w, mem_sdiff.mpr ⟨mem_univ w, by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩⟩⟩)
    have hfinj : Function.Injective f := by
      intro w₁ w₂ hEq
      dsimp only [f] at hEq
      split_ifs at hEq
      all_goals first
        | exact ‹w₁ = a₀›.trans ‹w₂ = a₀›.symm
        | exact ‹w₁ = b₀›.trans ‹w₂ = b₀›.symm
        | exact congrArg Subtype.val (φ.injective (Sum.inr_injective hEq))
        | (cases Sum.inl_injective hEq)
    have hf_ab : ({a₀, b₀} : Finset W).image f = {u, v} := by
      rw [hxy_eq, image_insert, image_singleton]
      simp [f, hab₀_ne.symm]
    have hι₁_inl : ∀ a : Fin m, ι₁ (Sum.inl a) = Sum.inl (Sum.inl a) := fun _ ↦ rfl
    have hι₁_inr : ∀ z : Fin k, ι₁ (Sum.inr z) = Sum.inr z := fun _ ↦ rfl
    have hι₂_inl : ∀ b : Fin n, ι₂ (Sum.inl b) = Sum.inl (Sum.inr b) := fun _ ↦ rfl
    have hι₂_inr : ∀ z : Fin k, ι₂ (Sum.inr z) = Sum.inr z := fun _ ↦ rfl
    refine ⟨he_card, f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e₁ he₁ ↦ ?_⟩,
      {a₀, b₀}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab₀, hf_ab⟩
    rcases card_eq_two.mp (H.toUniformHypergraph.edge_card e₁ he₁) with ⟨w₁, w₂, hwne, rfl⟩
    change ({w₁, w₂} : Finset W).image f ∈ insert {u, v} M.edges
    rw [image_insert, image_singleton]
    by_cases h1a : w₁ = a₀
    · by_cases h2a : w₂ = a₀
      · exact absurd (h1a.trans h2a.symm) hwne
      · by_cases h2b : w₂ = b₀
        · rw [h1a, h2b, show f a₀ = Sum.inl (Sum.inl x) by simp [f],
            show f b₀ = Sum.inl (Sum.inr y) by simp [f, hab₀_ne.symm], ← hxy_eq]
          exact mem_insert_self _ _
        · have hf1 : f w₁ = ι₁ (Sum.inl x) := by rw [h1a, hι₁_inl]; simp [f]
          have hf2 : ∃ z, f w₂ = ι₁ (Sum.inr z) := by
            simp only [hι₁_inr, f, h2a, h2b, ↓reduceDIte]; exact ⟨_, rfl⟩
          rcases hf2 with ⟨z, hz⟩
          rw [hf1, hz]
          exact mem_insert_of_mem (hnot1 _ _ (by simp))
    · by_cases h1b : w₁ = b₀
      · by_cases h2a : w₂ = a₀
        · rw [h1b, h2a, show f b₀ = Sum.inl (Sum.inr y) by simp [f, hab₀_ne.symm],
            show f a₀ = Sum.inl (Sum.inl x) by simp [f],
            pair_comm (Sum.inl (Sum.inr y)) (Sum.inl (Sum.inl x)), ← hxy_eq]
          exact mem_insert_self _ _
        · by_cases h2b : w₂ = b₀
          · exact absurd (h1b.trans h2b.symm) hwne
          · have hf1 : f w₁ = ι₂ (Sum.inl y) := by
              rw [h1b, hι₂_inl]; simp [f, hab₀_ne.symm]
            have hf2 : ∃ z, f w₂ = ι₂ (Sum.inr z) := by
              simp only [hι₂_inr, f, h2a, h2b, ↓reduceDIte]; exact ⟨_, rfl⟩
            rcases hf2 with ⟨z, hz⟩
            rw [hf1, hz]
            exact mem_insert_of_mem (hnot2 _ _ (by simp))
      · by_cases h2a : w₂ = a₀
        · have hf2 : f w₂ = ι₁ (Sum.inl x) := by rw [h2a, hι₁_inl]; simp [f]
          have hf1 : ∃ z, f w₁ = ι₁ (Sum.inr z) := by
            simp only [hι₁_inr, f, h1a, h1b, ↓reduceDIte]; exact ⟨_, rfl⟩
          rcases hf1 with ⟨z, hz⟩
          rw [hz, hf2]
          exact mem_insert_of_mem (hnot1 _ _ (by simp))
        · by_cases h2b : w₂ = b₀
          · have hf2 : f w₂ = ι₂ (Sum.inl y) := by
              rw [h2b, hι₂_inl]; simp [f, hab₀_ne.symm]
            have hf1 : ∃ z, f w₁ = ι₂ (Sum.inr z) := by
              simp only [hι₂_inr, f, h1a, h1b, ↓reduceDIte]; exact ⟨_, rfl⟩
            rcases hf1 with ⟨z, hz⟩
            rw [hz, hf2]
            exact mem_insert_of_mem (hnot2 _ _ (by simp))
          · have hf1 : f w₁ = ι₁ (Sum.inr (φ ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1a, h1b⟩⟩⟩)) := by
                rw [hι₁_inr]; simp [f, h1a, h1b]
            have hf2 : f w₂ = ι₁ (Sum.inr (φ ⟨w₂, mem_sdiff.mpr ⟨mem_univ w₂, by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨h2a, h2b⟩⟩⟩)) := by
                rw [hι₁_inr]; simp [f, h2a, h2b]
            rw [hf1, hf2]
            exact mem_insert_of_mem (hnot1 _ _ (fun h ↦ hwne
              (congrArg Subtype.val (φ.injective (Sum.inr_injective h)))))
  have hphase2 : (complete 2 V).IsWeaklySaturatedIn M H.toUniformHypergraph :=
    isWeaklySaturatedIn_of_weakSaturatingList hM_sub
      (fun e he ↦ (mem_sdiff.mp (Finset.mem_toList.mp he)).1)
      (fun e he ↦ List.mem_toFinset.mpr (Finset.mem_toList.mpr he))
      (weakSaturatingList_of_forall_canAdd hcanAdd)
  calc (complete 2 V).wsatNumber H.toUniformHypergraph
      ≤ #(unionGraph (pushEmb ι₁ G₁) (pushEmb ι₂ G₂)).edges :=
        wsatNumber_le_of_isWeaklySaturatedIn (hphase2.trans hphase1)
    _ ≤ #(pushEmb ι₁ G₁).edges + #(pushEmb ι₂ G₂).edges := card_union_le _ _
    _ = #G₁.edges + #G₂.edges := by simp [pushEmb]
    _ = (complete 2 V₁).wsatNumber H.toUniformHypergraph +
          (complete 2 V₂).wsatNumber H.toUniformHypergraph := by rw [hc₁, hc₂]

/-- **Alon's subadditivity for complete hosts**: for any simple graph `H` with at least one edge,
`s ↦ wsat(K_{s + (|W| - 2)}, H)` is positive-index subadditive. -/
theorem posSubadditive_wsatNumber_complete_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty) :
    Subadditive.PosSubadditive
      (fun s : ℕ ↦
        ((complete 2 (Fin (s + (Fintype.card W - 2)))).wsatNumber H.toUniformHypergraph : ℝ)) := by
  intro m n _ _
  have hle := wsatNumber_complete_two_add_le H hH m n
  dsimp only at hle ⊢
  exact_mod_cast hle

private lemma wsatNumber_bipartite_add_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty)
    (hBip : H.IsBipartite) (m n : ℕ) :
    let w := Fintype.card W
    (completeBipartiteGraph (Fin (m + n + w)) (Fin (m + n + w))).toUniformHypergraph.wsatNumber
        H.toUniformHypergraph ≤
      (completeBipartiteGraph (Fin (m + w)) (Fin (m + w))).toUniformHypergraph.wsatNumber
        H.toUniformHypergraph +
      (completeBipartiteGraph (Fin (n + w)) (Fin (n + w))).toUniformHypergraph.wsatNumber
        H.toUniformHypergraph := by
  classical
  intro w
  obtain ⟨c⟩ := hBip
  rcases exists_adj_coloring_zero_one hH c with ⟨a₀, b₀, hab₀, ha₀, hb₀⟩
  have hab₀_ne : a₀ ≠ b₀ := H.ne_of_adj hab₀
  let P := (Fin m ⊕ Fin n) ⊕ Fin w
  let P₁ := Fin m ⊕ Fin w
  let P₂ := Fin n ⊕ Fin w
  let eP : P ≃ Fin (m + n + w) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let eP₁ : P₁ ≃ Fin (m + w) := finSumFinEquiv
  let eP₂ : P₂ ≃ Fin (n + w) := finSumFinEquiv
  rw [← wsatNumber_eq_of_iso (completeBipartiteIsoOfEquiv eP eP) (Iso.refl H.toUniformHypergraph),
    ← wsatNumber_eq_of_iso (completeBipartiteIsoOfEquiv eP₁ eP₁) (Iso.refl H.toUniformHypergraph),
    ← wsatNumber_eq_of_iso (completeBipartiteIsoOfEquiv eP₂ eP₂) (Iso.refl H.toUniformHypergraph)]
  let emb₁ : P₁ ↪ P :=
    ⟨Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) Sum.inr, by
      intro a b h
      cases a <;> cases b <;> cases h
      · rfl
      · rfl⟩
  let emb₂ : P₂ ↪ P :=
    ⟨Sum.elim (fun y ↦ Sum.inl (Sum.inr y)) Sum.inr, by
      intro a b h
      cases a <;> cases b <;> cases h
      · rfl
      · rfl⟩
  let ι₁ : P₁ ⊕ P₁ ↪ P ⊕ P :=
    ⟨Sum.map emb₁ emb₁, Sum.map_injective.mpr ⟨emb₁.injective, emb₁.injective⟩⟩
  let ι₂ : P₂ ⊕ P₂ ↪ P ⊕ P :=
    ⟨Sum.map emb₂ emb₂, Sum.map_injective.mpr ⟨emb₂.injective, emb₂.injective⟩⟩
  let K := (completeBipartiteGraph P P).toUniformHypergraph
  let K₁ := (completeBipartiteGraph P₁ P₁).toUniformHypergraph
  let K₂ := (completeBipartiteGraph P₂ P₂).toUniformHypergraph
  obtain ⟨G₁, hG₁, hc₁⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber K₁ H.toUniformHypergraph
  obtain ⟨G₂, hG₂, hc₂⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber K₂ H.toUniformHypergraph
  let F₁ := pushEmb ι₁ K₁
  let F₂ := pushEmb ι₂ K₂
  let M := unionGraph F₁ F₂
  have hphase1 : M.IsWeaklySaturatedIn (unionGraph (pushEmb ι₁ G₁) (pushEmb ι₂ G₂))
      H.toUniformHypergraph := (hG₁.mapEmb ι₁).union (hG₂.mapEmb ι₂)
  have hM_sub : M.edges ⊆ K.edges := by
    intro e he
    rcases mem_union.mp he with h1 | h2
    · rcases mem_map.mp h1 with ⟨e₀, he₀, rfl⟩
      rcases card_eq_two.mp (K₁.edge_card e₀ he₀) with ⟨u, v, -, rfl⟩
      have hadj : (completeBipartiteGraph P₁ P₁).Adj u v :=
        SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he₀
      have hmap : ({u, v} : Finset (P₁ ⊕ P₁)).map ι₁ = {ι₁ u, ι₁ v} := by ext z; simp
      change ({u, v} : Finset (P₁ ⊕ P₁)).map ι₁ ∈ K.edges
      rw [hmap, SimpleGraph.insert_mem_toUniformHypergraph_edges]
      cases u <;> cases v <;> simp_all [ι₁]
    · rcases mem_map.mp h2 with ⟨e₀, he₀, rfl⟩
      rcases card_eq_two.mp (K₂.edge_card e₀ he₀) with ⟨u, v, -, rfl⟩
      have hadj : (completeBipartiteGraph P₂ P₂).Adj u v :=
        SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he₀
      have hmap : ({u, v} : Finset (P₂ ⊕ P₂)).map ι₂ = {ι₂ u, ι₂ v} := by ext z; simp
      change ({u, v} : Finset (P₂ ⊕ P₂)).map ι₂ ∈ K.edges
      rw [hmap, SimpleGraph.insert_mem_toUniformHypergraph_edges]
      cases u <;> cases v <;> simp_all [ι₂]
  have hmem1 : ∀ (l r : P₁), ({Sum.inl (emb₁ l), Sum.inr (emb₁ r)} : Finset (P ⊕ P)) ∈ M.edges :=
    fun l r ↦ mem_union_left _
      (pair_mem_pushEmb (u := Sum.inl l) (v := Sum.inr r)
        (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
  have hmem2 : ∀ (l r : P₂), ({Sum.inl (emb₂ l), Sum.inr (emb₂ r)} : Finset (P ⊕ P)) ∈ M.edges :=
    fun l r ↦ mem_union_right _
      (pair_mem_pushEmb (u := Sum.inl l) (v := Sum.inr r)
        (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (by simp)))
  let ψ : W ≃ Fin w := Fintype.equivFin W
  let L : List (Finset (P ⊕ P)) := (K.edges \ M.edges).toList
  have hcanAdd : ∀ e ∈ L, ∃ he : #e = 2, ∃ f : W → P ⊕ P,
      H.toUniformHypergraph.IsEmbed ⟨insert e M.edges, fun f' hf' ↦
        (mem_insert.mp hf').elim (· ▸ he) (M.edge_card f')⟩ f ∧
      ∃ e₀ ∈ H.toUniformHypergraph.edges, e₀.image f = e := by
    intro e heL
    rcases mem_sdiff.mp (Finset.mem_toList.mp heL) with ⟨heK, he_notM⟩
    have he_card : #e = 2 := K.edge_card e heK
    rcases card_eq_two.mp he_card with ⟨u, v, -, rfl⟩
    have hadj : (completeBipartiteGraph P P).Adj u v :=
      SimpleGraph.insert_mem_toUniformHypergraph_edges.mp heK
    have hlr : ∃ l r : P, ({u, v} : Finset (P ⊕ P)) = {Sum.inl l, Sum.inr r} := by
      cases u with
      | inl l => cases v with
        | inl _ => simp at hadj
        | inr r => exact ⟨l, r, rfl⟩
      | inr r => cases v with
        | inl l => exact ⟨l, r, pair_comm _ _⟩
        | inr _ => simp at hadj
    rcases hlr with ⟨l, r, hlr_eq⟩
    have hnotM_lr : ({Sum.inl l, Sum.inr r} : Finset (P ⊕ P)) ∉ M.edges := hlr_eq ▸ he_notM
    have hpq : ∃ p q : Fin m ⊕ Fin n, l = Sum.inl p ∧ r = Sum.inl q := by
      cases l with
      | inl p => cases r with
        | inl q => exact ⟨p, q, rfl, rfl⟩
        | inr z =>
          cases p with
          | inl x => exact absurd (hmem1 (Sum.inl x) (Sum.inr z)) hnotM_lr
          | inr y => exact absurd (hmem2 (Sum.inl y) (Sum.inr z)) hnotM_lr
      | inr z => cases r with
        | inl q =>
          cases q with
          | inl x => exact absurd (hmem1 (Sum.inr z) (Sum.inl x)) hnotM_lr
          | inr y => exact absurd (hmem2 (Sum.inr z) (Sum.inl y)) hnotM_lr
        | inr z' => exact absurd (hmem1 (Sum.inr z) (Sum.inr z')) hnotM_lr
    rcases hpq with ⟨p, q, rfl, rfl⟩
    let f : W → P ⊕ P := fun x ↦
      if x = a₀ then Sum.inl (Sum.inl p)
      else if x = b₀ then Sum.inr (Sum.inl q)
      else if c x = 0 then Sum.inl (Sum.inr (ψ x))
      else Sum.inr (Sum.inr (ψ x))
    have hfinj : Function.Injective f := by
      intro x₁ x₂ hEq
      dsimp only [f] at hEq
      split_ifs at hEq
      all_goals first
        | exact ‹x₁ = a₀›.trans ‹x₂ = a₀›.symm
        | exact ‹x₁ = b₀›.trans ‹x₂ = b₀›.symm
        | exact ψ.injective (Sum.inr_injective (Sum.inl_injective hEq))
        | exact ψ.injective (Sum.inr_injective (Sum.inr_injective hEq))
        | (simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hEq)
    have hf_ab : ({a₀, b₀} : Finset W).image f = {u, v} := by
      rw [hlr_eq, image_insert, image_singleton]
      simp [f, hab₀_ne.symm]
    have hpair_mem : ∀ w₁ w₂ : W, c w₁ = 0 → c w₂ = 1 →
        ({f w₁, f w₂} : Finset (P ⊕ P)) ∈ insert {u, v} M.edges := by
      intro w₁ w₂ h1 h2
      have hw1_neb : w₁ ≠ b₀ := fun h ↦ by rw [h, hb₀] at h1; exact (by decide : (1 : Fin 2) ≠ 0) h1
      have hw2_nea : w₂ ≠ a₀ := fun h ↦ by rw [h, ha₀] at h2; exact (by decide : (0 : Fin 2) ≠ 1) h2
      have h2_ne0 : c w₂ ≠ 0 := by rw [h2]; decide
      by_cases hw1a : w₁ = a₀ <;> by_cases hw2b : w₂ = b₀
      · rw [hw1a, hw2b, show f a₀ = Sum.inl (Sum.inl p) by simp [f],
          show f b₀ = Sum.inr (Sum.inl q) by simp [f, hab₀_ne.symm], ← hlr_eq]
        exact mem_insert_self _ _
      · rw [hw1a, show f a₀ = Sum.inl (Sum.inl p) by simp [f],
          show f w₂ = Sum.inr (Sum.inr (ψ w₂)) by simp [f, hw2_nea, hw2b, h2_ne0]]
        cases p with
        | inl x => exact mem_insert_of_mem (hmem1 (Sum.inl x) (Sum.inr (ψ w₂)))
        | inr y => exact mem_insert_of_mem (hmem2 (Sum.inl y) (Sum.inr (ψ w₂)))
      · rw [hw2b, show f w₁ = Sum.inl (Sum.inr (ψ w₁)) by simp [f, hw1a, hw1_neb, h1],
          show f b₀ = Sum.inr (Sum.inl q) by simp [f, hab₀_ne.symm]]
        cases q with
        | inl x => exact mem_insert_of_mem (hmem1 (Sum.inr (ψ w₁)) (Sum.inl x))
        | inr y => exact mem_insert_of_mem (hmem2 (Sum.inr (ψ w₁)) (Sum.inl y))
      · rw [show f w₁ = Sum.inl (Sum.inr (ψ w₁)) by simp [f, hw1a, hw1_neb, h1],
          show f w₂ = Sum.inr (Sum.inr (ψ w₂)) by simp [f, hw2_nea, hw2b, h2_ne0]]
        exact mem_insert_of_mem (hmem1 (Sum.inr (ψ w₁)) (Sum.inr (ψ w₂)))
    refine ⟨he_card, f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e₁ he₁ ↦ ?_⟩,
      {a₀, b₀}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab₀, hf_ab⟩
    rcases card_eq_two.mp (H.toUniformHypergraph.edge_card e₁ he₁) with ⟨w₁, w₂, -, rfl⟩
    have hadj12 : H.Adj w₁ w₂ := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he₁
    have hc12 : c w₁ ≠ c w₂ := c.valid hadj12
    change ({w₁, w₂} : Finset W).image f ∈ insert {u, v} M.edges
    rw [image_insert, image_singleton]
    rcases fin_two_eq_zero_or_one (c w₁) with h10 | h11 <;>
      rcases fin_two_eq_zero_or_one (c w₂) with h20 | h21
    · exact absurd (h10.trans h20.symm) hc12
    · exact hpair_mem w₁ w₂ h10 h21
    · rw [pair_comm (f w₁) (f w₂)]; exact hpair_mem w₂ w₁ h20 h11
    · exact absurd (h11.trans h21.symm) hc12
  have hphase2 : K.IsWeaklySaturatedIn M H.toUniformHypergraph :=
    isWeaklySaturatedIn_of_weakSaturatingList hM_sub
      (fun e he ↦ (mem_sdiff.mp (Finset.mem_toList.mp he)).1)
      (fun e he ↦ List.mem_toFinset.mpr (Finset.mem_toList.mpr he))
      (weakSaturatingList_of_forall_canAdd hcanAdd)
  calc K.wsatNumber H.toUniformHypergraph
      ≤ #(unionGraph (pushEmb ι₁ G₁) (pushEmb ι₂ G₂)).edges :=
        wsatNumber_le_of_isWeaklySaturatedIn (hphase2.trans hphase1)
    _ ≤ #(pushEmb ι₁ G₁).edges + #(pushEmb ι₂ G₂).edges := card_union_le _ _
    _ = #G₁.edges + #G₂.edges := by simp [pushEmb]
    _ = K₁.wsatNumber H.toUniformHypergraph + K₂.wsatNumber H.toUniformHypergraph := by
        rw [hc₁, hc₂]

/-- **Alon's subadditivity for balanced complete bipartite hosts**: for any bipartite simple graph
`H` with at least one edge, `s ↦ wsat(K_{s + |W|, s + |W|}, H)` is positive-index subadditive. -/
theorem posSubadditive_wsatNumber_bipartite {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty)
    (hBip : H.IsBipartite) :
    Subadditive.PosSubadditive
      (fun s : ℕ ↦
        ((completeBipartiteGraph (Fin (s + Fintype.card W))
            (Fin (s + Fintype.card W))).toUniformHypergraph.wsatNumber
          H.toUniformHypergraph : ℝ)) := by
  intro m n _ _
  have hle := wsatNumber_bipartite_add_le H hH hBip m n
  dsimp only at hle ⊢
  exact_mod_cast hle

private lemma tendsto_div_of_tendsto_shift_div {u : ℕ → ℝ} {k : ℕ} {L : ℝ}
    (h : Filter.Tendsto (fun s : ℕ ↦ u (s + k) / (s : ℝ)) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) Filter.atTop (nhds L) := by
  rw [← Filter.tendsto_add_atTop_iff_nat k]
  have hshift_atTop : Filter.Tendsto (fun s : ℕ ↦ ((s + k : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat k)
  have hratio : Filter.Tendsto (fun s : ℕ ↦ (s : ℝ) / ((s + k : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun s : ℕ ↦ (1 : ℝ) - (k : ℝ) / ((s + k : ℕ) : ℝ))
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hshift_atTop)
    rw [sub_zero] at hsub
    refine hsub.congr' ((eventually_ge_atTop 1).mono fun s hs ↦ ?_)
    have hne : ((s + k : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]
    ring
  have hmul : Filter.Tendsto (fun s : ℕ ↦ (u (s + k) / (s : ℝ)) * ((s : ℝ) / ((s + k : ℕ) : ℝ)))
      Filter.atTop (nhds (L * 1)) := h.mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ((eventually_ge_atTop 1).mono fun s hs ↦ ?_)
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  field_simp [hs_ne]

/-- **Theorem `t:tensor` (first statement, Equation `e:limconst`)** (`arXiv:2109.03703`): for every
bipartite simple graph `H` on a finite vertex set with at least one edge, `wsat(K_n, H) / n` and
`wsat(K_{n,n}, H) / (2n)` converge to the same finite limit `c`. -/
theorem tendsto_wsatNumber_complete_two_eq_bipartite {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hBip : H.IsBipartite)
    (hH : H.edgeSet.Nonempty) :
    ∃ c : ℝ,
      Filter.Tendsto
        (fun n : ℕ ↦ ((complete 2 (Fin n)).wsatNumber H.toUniformHypergraph : ℝ) / n)
        Filter.atTop (nhds c) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.wsatNumber
          H.toUniformHypergraph : ℝ) / (2 * n))
        Filter.atTop (nhds c) := by
  let w := Fintype.card W
  let k := w - 2
  let δ := H.toUniformHypergraph.minPosCodegree
  let f : ℕ → ℝ := fun n ↦ ((complete 2 (Fin n)).wsatNumber H.toUniformHypergraph : ℝ)
  let g : ℕ → ℝ := fun n ↦
    ((completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.wsatNumber
      H.toUniformHypergraph : ℝ)
  have hH' : H.toUniformHypergraph.edges.Nonempty := toUniformHypergraph_edges_nonempty hH
  have hf_faudree : ∀ m : ℕ, f m ≤ ((δ - 1 : ℕ) : ℝ) * (m : ℝ) + (w.choose 2 : ℝ) := fun m ↦ by
    dsimp only [f, δ, w]
    exact_mod_cast wsatNumber_complete_two_le_of_minPosCodegree H.toUniformHypergraph hH' m
  let C₁ : ℝ := ((δ - 1 : ℕ) : ℝ) * (1 + (k : ℝ)) + (w.choose 2 : ℝ)
  have hf_bdd : ∀ s : ℕ, 1 ≤ s → 0 ≤ f (s + k) ∧ f (s + k) ≤ C₁ * (s : ℝ) := by
    intro s hs
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    have hlin := hf_faudree (s + k)
    push_cast at hlin
    have hd_nonneg : (0 : ℝ) ≤ ((δ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc_nonneg : (0 : ℝ) ≤ (w.choose 2 : ℝ) := Nat.cast_nonneg _
    have hsk : (s : ℝ) + (k : ℝ) ≤ (1 + (k : ℝ)) * (s : ℝ) := by nlinarith
    have hchoose : (w.choose 2 : ℝ) ≤ (w.choose 2 : ℝ) * (s : ℝ) := by nlinarith
    calc f (s + k) ≤ ((δ - 1 : ℕ) : ℝ) * ((s : ℝ) + (k : ℝ)) + (w.choose 2 : ℝ) := hlin
      _ ≤ ((δ - 1 : ℕ) : ℝ) * ((1 + (k : ℝ)) * (s : ℝ)) + (w.choose 2 : ℝ) * (s : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hsk hd_nonneg) hchoose
      _ = C₁ * (s : ℝ) := by dsimp only [C₁]; ring
  obtain ⟨c₁, -, hc₁_shift⟩ := Subadditive.tendsto_div_of_pos
    (posSubadditive_wsatNumber_complete_two H hH) hf_bdd
  have hc₁ : Filter.Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) Filter.atTop (nhds c₁) :=
    tendsto_div_of_tendsto_shift_div hc₁_shift
  let C₂ : ℝ := 2 * (((δ - 1 : ℕ) : ℝ) * (1 + (w : ℝ)) + (w.choose 2 : ℝ))
  have hg_bdd : ∀ s : ℕ, 1 ≤ s → 0 ≤ g (s + w) ∧ g (s + w) ≤ C₂ * (s : ℝ) := by
    intro s hs
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    have h2 : g (s + w) ≤ 2 * f (s + w) := by
      dsimp only [f, g]
      exact_mod_cast wsatNumber_bipartite_le_two_mul H hH hBip (Nat.le_add_left w s)
    have hlin := hf_faudree (s + w)
    push_cast at hlin
    have hd_nonneg : (0 : ℝ) ≤ ((δ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc_nonneg : (0 : ℝ) ≤ (w.choose 2 : ℝ) := Nat.cast_nonneg _
    have hsw : (s : ℝ) + (w : ℝ) ≤ (1 + (w : ℝ)) * (s : ℝ) := by nlinarith
    have hchoose : (w.choose 2 : ℝ) ≤ (w.choose 2 : ℝ) * (s : ℝ) := by nlinarith
    have hf_le : f (s + w) ≤ (((δ - 1 : ℕ) : ℝ) * (1 + (w : ℝ)) + (w.choose 2 : ℝ)) * (s : ℝ) := by
      calc f (s + w) ≤ ((δ - 1 : ℕ) : ℝ) * ((s : ℝ) + (w : ℝ)) + (w.choose 2 : ℝ) := hlin
        _ ≤ ((δ - 1 : ℕ) : ℝ) * ((1 + (w : ℝ)) * (s : ℝ)) + (w.choose 2 : ℝ) * (s : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hsw hd_nonneg) hchoose
        _ = (((δ - 1 : ℕ) : ℝ) * (1 + (w : ℝ)) + (w.choose 2 : ℝ)) * (s : ℝ) := by ring
    dsimp only [C₂]
    linarith
  obtain ⟨L₂, -, hL₂_shift⟩ := Subadditive.tendsto_div_of_pos
    (posSubadditive_wsatNumber_bipartite H hH hBip) hg_bdd
  have hL₂ : Filter.Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) Filter.atTop (nhds L₂) :=
    tendsto_div_of_tendsto_shift_div hL₂_shift
  let c₂ : ℝ := L₂ / 2
  have hc₂ : Filter.Tendsto (fun n : ℕ ↦ g n / (2 * (n : ℝ))) Filter.atTop (nhds c₂) := by
    have hdiv := hL₂.div_const (2 : ℝ)
    refine hdiv.congr fun n ↦ ?_
    rw [div_div, mul_comm (n : ℝ) 2]
  have hc₂_le_c₁ : c₂ ≤ c₁ := by
    refine le_of_tendsto_of_tendsto hc₂ hc₁
      ((eventually_ge_atTop (max w 1)).mono fun n hn ↦ ?_)
    have hnw : w ≤ n := (le_max_left w 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right w 1).trans hn
    have hgn : g n ≤ 2 * f n := by
      dsimp only [f, g]
      exact_mod_cast wsatNumber_bipartite_le_two_mul H hH hBip hnw
    have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hstep : g n / (2 * (n : ℝ)) ≤ (2 * f n) / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right hgn hpos.le
    rwa [mul_div_mul_left (f n) (n : ℝ) (by norm_num : (2 : ℝ) ≠ 0)] at hstep
  have h2n_atTop : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hc₁_even : Filter.Tendsto (fun n : ℕ ↦ f (2 * n) / (2 * (n : ℝ)))
      Filter.atTop (nhds c₁) := by
    refine (hc₁.comp h2n_atTop).congr fun n ↦ ?_
    simp
  have herr_zero : Filter.Tendsto (fun n : ℕ ↦ (w : ℝ) ^ 2 / (2 * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h2nR : Filter.Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp h2n_atTop).congr fun n ↦ by simp
    exact tendsto_const_nhds.div_atTop h2nR
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ f (2 * n) / (2 * (n : ℝ)) - (w : ℝ) ^ 2 / (2 * (n : ℝ)))
        Filter.atTop (nhds c₁) := by
      simpa [sub_zero] using hc₁_even.sub herr_zero
    refine le_of_tendsto_of_tendsto hsub hc₂
      ((eventually_ge_atTop (max w 1)).mono fun n hn ↦ ?_)
    have hnw : w ≤ n := (le_max_left w 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right w 1).trans hn
    have hfn : f (2 * n) ≤ g n + (w : ℝ) ^ 2 := by
      dsimp only [f, g, w]
      exact_mod_cast wsatNumber_complete_two_mul_le H hH hnw
    have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hstep : (f (2 * n) - (w : ℝ) ^ 2) / (2 * (n : ℝ)) ≤ g n / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    rwa [sub_div] at hstep
  have hceq : c₁ = c₂ := le_antisymm hc₁_le_c₂ hc₂_le_c₁
  exact ⟨c₁, hc₁, hceq ▸ hc₂⟩

/-- Sharpness of the `H.edgeSet.Nonempty` guard in
`tendsto_wsatNumber_complete_two_eq_bipartite`: if `H` has no edges, then
`wsat(K_n, H) = n.choose 2` and `wsat(K_n, H) / n` has no finite limit as `n → ∞`. -/
theorem not_tendsto_wsatNumber_complete_two_of_edgeSet_empty
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : ¬ H.edgeSet.Nonempty) :
    ¬ ∃ c : ℝ,
      Filter.Tendsto
        (fun n : ℕ ↦ ((complete 2 (Fin n)).wsatNumber H.toUniformHypergraph : ℝ) / n)
        Filter.atTop (nhds c) := by
  have hH_empty : H.toUniformHypergraph.edges = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases card_eq_two.mp (H.toUniformHypergraph.edge_card e he) with ⟨u, v, _, rfl⟩
    exact hH ⟨s(u, v), SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he⟩
  have hwsat : ∀ n : ℕ, (complete 2 (Fin n)).wsatNumber H.toUniformHypergraph = n.choose 2 := by
    intro n
    rw [wsatNumber_of_edges_empty _ hH_empty, card_edges_complete, Fintype.card_fin]
  rintro ⟨c, hc⟩
  rcases Metric.tendsto_atTop.mp hc 1 one_pos with ⟨N, hN⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * |c| + 4)
  let n : ℕ := max N (max M 1)
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := (le_max_right M 1).trans (le_max_right N _)
  have hnM : M ≤ n := (le_max_left M 1).trans (le_max_right N _)
  have h2choose : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
    have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1] at hcast
    norm_num at hcast
    exact hcast
  have hval : ((complete 2 (Fin n)).wsatNumber H.toUniformHypergraph : ℝ) / n =
      ((n : ℝ) - 1) / 2 := by
    rw [hwsat]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
    linarith [h2choose]
  have hdist : |((n : ℝ) - 1) / 2 - c| < 1 := by
    have h := hN n hnN
    rwa [hval, Real.dist_eq] at h
  have hM_le_n : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM
  linarith [(abs_lt.mp hdist).2, le_abs_self c]

end AlonSubadditivityAndLimit

/-! ### 5. Non-Vacuity Witness on `K_{1,2}` and `n = 3` -/

section Witness

/-- Concrete non-vacuity witness on `H = completeBipartiteGraph (Fin 1) (Fin 2)` and `n = 3`:
`H` is bipartite with nonempty edge set, `wsat(K_3, H) = 1`, `1 ≤ wsat(K_{3,3}, H) ≤ 2`,
`wsat(K_6, H) ≤ wsat(K_{3,3}, H) + 9`, and the normalized weak saturation sequences converge to a
common limit. -/
theorem bipartite_tensor_witness_k12 :
    let H := completeBipartiteGraph (Fin 1) (Fin 2)
    H.IsBipartite ∧
      H.edgeSet.Nonempty ∧
      (complete 2 (Fin 3)).wsatNumber H.toUniformHypergraph = 1 ∧
      1 ≤ (completeBipartiteGraph (Fin 3) (Fin 3)).toUniformHypergraph.wsatNumber
        H.toUniformHypergraph ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).toUniformHypergraph.wsatNumber
        H.toUniformHypergraph ≤ 2 ∧
      (complete 2 (Fin 6)).wsatNumber H.toUniformHypergraph ≤
        (completeBipartiteGraph (Fin 3) (Fin 3)).toUniformHypergraph.wsatNumber
          H.toUniformHypergraph + 9 ∧
      ∃ c : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦ ((complete 2 (Fin n)).wsatNumber H.toUniformHypergraph : ℝ) / n)
          Filter.atTop (nhds c) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ((completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.wsatNumber
            H.toUniformHypergraph : ℝ) / (2 * n))
          Filter.atTop (nhds c) := by
  intro H
  have hBip : H.IsBipartite := SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 1) (Fin 2)
  have hH : H.edgeSet.Nonempty := ⟨s(Sum.inl 0, Sum.inr 0), by simp [H]⟩
  have hcardW : Fintype.card (Fin 1 ⊕ Fin 2) = 3 := by decide
  let φ : H.toUniformHypergraph.Iso path2Fin3 :=
    { toEquiv :=
        { toFun := Sum.elim (fun _ ↦ (1 : Fin 3)) (fun i ↦ if i = 0 then (0 : Fin 3) else 2)
          invFun := ![Sum.inr 0, Sum.inl 0, Sum.inr 1]
          left_inv := fun s ↦ by
            cases s with
            | inl x => fin_cases x; rfl
            | inr y => fin_cases y <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      mem_edges_iff := fun e he ↦ by
        rcases card_eq_two.mp he with ⟨u, v, huv, rfl⟩
        have hmap : ({u, v} : Finset (Fin 1 ⊕ Fin 2)).map
            ({ toFun := Sum.elim (fun _ ↦ (1 : Fin 3)) (fun i ↦ if i = 0 then (0 : Fin 3) else 2)
               invFun := ![Sum.inr 0, Sum.inl 0, Sum.inr 1]
               left_inv := fun s ↦ by
                 cases s with
                 | inl x => fin_cases x; rfl
                 | inr y => fin_cases y <;> rfl
               right_inv := fun i ↦ by fin_cases i <;> rfl } : Fin 1 ⊕ Fin 2 ≃ Fin 3).toEmbedding =
            {Sum.elim (fun _ ↦ (1 : Fin 3)) (fun i ↦ if i = 0 then (0 : Fin 3) else 2) u,
             Sum.elim (fun _ ↦ (1 : Fin 3)) (fun i ↦ if i = 0 then (0 : Fin 3) else 2) v} := by
          ext x; simp
        change ({u, v} : Finset (Fin 1 ⊕ Fin 2)) ∈ H.toUniformHypergraph.edges ↔ _
        rw [hmap, SimpleGraph.insert_mem_toUniformHypergraph_edges, edges_path2Fin3]
        cases u with
        | inl x => cases v with
          | inl y => fin_cases x; fin_cases y; exact absurd rfl huv
          | inr y => fin_cases x; fin_cases y <;> decide
        | inr x => cases v with
          | inl y => fin_cases x <;> fin_cases y <;> decide
          | inr y =>
            fin_cases x <;> fin_cases y
            · exact absurd rfl huv
            · decide
            · decide
            · exact absurd rfl huv }
  have hwsat3 : (complete 2 (Fin 3)).wsatNumber H.toUniformHypergraph = 1 := by
    rw [wsatNumber_eq_of_iso (Iso.refl _) φ]
    exact exists_weakSaturation_witnesses.2.2.2.2.1
  have hcardH : #H.toUniformHypergraph.edges = 2 := by
    rw [φ.card_edges_eq, edges_path2Fin3]; decide
  have hcardK33 : #(completeBipartiteGraph (Fin 3) (Fin 3)).toUniformHypergraph.edges = 9 := by
    rw [(completeBipartiteGraphIsoEquipartiteComplete 3).card_edges_eq,
      card_edges_equipartiteComplete]
    decide
  have hlb : 1 ≤ (completeBipartiteGraph (Fin 3) (Fin 3)).toUniformHypergraph.wsatNumber
      H.toUniformHypergraph := by
    have hm := min_card_edges_sub_one_le_wsatNumber
      (completeBipartiteGraph (Fin 3) (Fin 3)).toUniformHypergraph H.toUniformHypergraph
    rw [hcardK33, hcardH] at hm
    omega
  have hub : (completeBipartiteGraph (Fin 3) (Fin 3)).toUniformHypergraph.wsatNumber
      H.toUniformHypergraph ≤ 2 := by
    have hle := wsatNumber_bipartite_le_two_mul H hH hBip (n := 3) (by rw [hcardW])
    omega
  have hb1 : (complete 2 (Fin 6)).wsatNumber H.toUniformHypergraph ≤
      (completeBipartiteGraph (Fin 3) (Fin 3)).toUniformHypergraph.wsatNumber
        H.toUniformHypergraph + 9 := by
    have hle := wsatNumber_complete_two_mul_le H hH (n := 3) (by rw [hcardW])
    simpa [hcardW] using hle
  exact ⟨hBip, hH, hwsat3, hlb, hub, hb1,
    tendsto_wsatNumber_complete_two_eq_bipartite H hBip hH⟩

end Witness

end Papers.arxiv_2109_03703

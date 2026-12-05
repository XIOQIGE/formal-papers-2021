module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Papers.arxiv_2108_01443.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graph-Theoretic Preliminaries for Inertia Indices of Unit Gain Graphs

Graph-theoretic lemmas on matching numbers, cyclomatic numbers, and vertex deletion for Lu and Wu
(*Inertia indices of a complex unit gain graph in terms of matching number*, `arXiv:2108.01443v1`),
all inside `Papers.arxiv_2108_01443`.

## Main declarations

1. **Matching-number bridge, component additivity, and Lemmas 2.1–2.3**:
   `maxMatchingSize_eq_matchingNumber`, `isMatchingSet_filter`, `isMatchingSet_map_emb`,
   `card_le_maxMatchingSize_induce`, `exists_matching_induce_subset`,
   `disjoint_finset_sym2_of_verts`, `isMatchingSet_biUnion_of_disjoint`,
   `isMatchingSet_union_of_disjoint`, `maxMatchingSize_induce_le`, `maxMatchingSize_sum`,
   `maxMatchingSize_eq_sum_connectedComponents`, `cyclomaticNumber_sum`,
   `cyclomaticNumber_eq_sum_connectedComponents`, `maxMatchingSize_cycleGraph`,
   `maxMatchingSize_pathGraph`, `cycleGraph_induce_compl_singleton_iso_pathGraph`,
   `maxMatchingSize_induce_compl_le`, `maxMatchingSize_le_induce_compl_add_one`, `lemma_2_1`,
   `maxMatchingSize_joinByEdge_of_even_cycle`, `lemma_2_2`, `lemma_2_3`.
2. **Vertex deletion, cyclomatic number, Lemma 2.6, repair, and theta-branch rescue**:
   `three_le_length_of_isCycle`, `eq_of_isCycle_getVert_eq`, `exists_cycle_walk_start_eq`,
   `cyclomaticNumber_induce_compl_singleton_add_degree`, `lemma_2_6_a`, `lemma_2_6_b`,
   `lemma_2_6_c_counterexample`, `lemma_2_6_c_repaired_structural`, `lemma_2_6_c_repaired`,
   `exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint`.

## Source correspondence

Corresponds to Lemmas 2.1–2.3 (`\label{le:2.1}`–`\label{le:2.3}`) and Lemma 2.6
in `main.tex` (lines 92–103 and 120–130).

## Formalization notes

Lemma 2.6(c) (`main.tex:128`) asserts `c(G - x) <= c(G) - 2` when `x` lies on two distinct
cycles, false for `K_4 - e` (`lemma_2_6_c_counterexample`). Sharp repairs
(`lemma_2_6_c_repaired_structural`, `lemma_2_6_c_repaired`) and
`exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint` restore downstream args.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Matching-Number Bridge, Component Additivity, Paths/Cycles, and Lemmas 2.1–2.3 -/

section MatchingAndCyclomaticBasics

private abbrev mapSym2Emb {V W : Type*} (f : V ↪ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

private lemma subgraph_coe_edgeSet_ncard {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) :
    S.coe.edgeSet.ncard = S.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; refine Nat.card_congr (Equiv.ofBijective
    (fun ⟨e, he⟩ ↦ ⟨Sym2.map Subtype.val e, by induction e using Sym2.ind; exact he⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h)),
     fun ⟨e, he⟩ ↦ by
       induction e using Sym2.ind
       exact ⟨⟨s(⟨_, S.edge_vert he⟩, ⟨_, S.edge_vert he.symm⟩), he⟩, rfl⟩⟩)

/-- Bridge between `SimpleGraph.maxMatchingSize` and `SimpleGraph.matchingNumber`. -/
theorem maxMatchingSize_eq_matchingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.maxMatchingSize = G.matchingNumber := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨S, hSm, hSe⟩ := hM.exists_subgraph_isMatching
    have hMc : S.coe.edgeSet.ncard = M.card := by rw [subgraph_coe_edgeSet_ncard, hSe]; simp
    exact hcard ▸ hMc ▸ hSm.ncard_coe_edgeSet_le_matchingNumber
  · obtain ⟨S, hSm, _, hSc⟩ := cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (cliqueUnion_two_isContained_matchingNumber G)
    have hMc : S.edgeSet.toFinset.card = G.matchingNumber := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← subgraph_coe_edgeSet_ncard, hSc]
    exact hMc ▸ (by simpa using hSm.isMatchingSet_edgeSet :
      G.IsMatchingSet (S.edgeSet.toFinset : Set (Sym2 V))).card_le_maxMatchingSize

/-- Filtering a matching finset preserves `SimpleGraph.IsMatchingSet`. -/
theorem isMatchingSet_filter {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) (P : Sym2 V → Prop) [DecidablePred P] :
    G.IsMatchingSet ((M.filter P : Finset (Sym2 V)) : Set (Sym2 V)) :=
  ⟨fun _ h ↦ hM.1 (Finset.mem_filter.mp h).1,
    fun _ h₁ _ h₂ ↦ hM.2 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1⟩

/-- Mapping a matching finset along a graph embedding preserves `SimpleGraph.IsMatchingSet`. -/
theorem isMatchingSet_map_emb {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    H.IsMatchingSet ((M.map (⟨Sym2.map f.toEmbedding, Sym2.map.injective f.injective⟩ :
        Sym2 V ↪ Sym2 W) : Finset (Sym2 W)) : Set (Sym2 W)) :=
  ⟨fun _ he ↦ let ⟨e', he', h⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
      by subst h; induction e' using Sym2.ind; exact f.map_rel_iff.mpr (hM.1 he'),
   fun _ he₁ _ he₂ hne ↦ Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
    obtain ⟨_, he₁', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
    obtain ⟨_, he₂', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
    obtain ⟨_, hv₁', rfl⟩ := Sym2.mem_map.mp hv₁; obtain ⟨_, hv₂', h⟩ := Sym2.mem_map.mp hv₂
    exact Set.disjoint_left.mp (hM.2 he₁' he₂' fun h ↦ hne (congrArg _ h))
      hv₁' ((f.injective h.symm) ▸ hv₂')⟩

private lemma card_le_maxMatchingSize_of_emb {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {N : Finset (Sym2 W)}
    (hN : H.IsMatchingSet (N : Set (Sym2 W))) (hmem : ∀ e ∈ N, ∀ v ∈ e, v ∈ Set.range f) :
    N.card ≤ G.maxMatchingSize := by
  classical
  let g := mapSym2Emb f.toEmbedding; let N' := Finset.univ.filter fun e : Sym2 V ↦ g e ∈ N
  have hN' : G.IsMatchingSet (N' : Set (Sym2 V)) := ⟨fun e he ↦ by
      induction e using Sym2.ind; exact f.map_rel_iff.mp (hN.1 (Finset.mem_filter.mp he).2),
    fun _ he₁ _ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ Set.disjoint_left.mp
      (hN.2 (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2 (g.injective.ne hne))
      (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)⟩
  have hcard : N'.card = N.card := Finset.card_bij (fun e _ ↦ g e)
    (fun _ he ↦ (Finset.mem_filter.mp he).2) (fun _ _ _ _ h ↦ g.injective h) fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨a', ha'⟩ := hmem _ he a (Sym2.mem_mk_left _ _)
      obtain ⟨b', hb'⟩ := hmem _ he b (Sym2.mem_mk_right _ _)
      exact ⟨s(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [g, ha', hb'] using he⟩,
        by simp [g, ha', hb']⟩
  exact hcard ▸ hN'.card_le_maxMatchingSize

/-- A matching supported inside `s` has cardinality at most `(G.induce s).maxMatchingSize`. -/
theorem card_le_maxMatchingSize_induce {V : Type*} {G : SimpleGraph V} (s : Set V)
    [Fintype s] {N : Finset (Sym2 V)} (hN : G.IsMatchingSet (N : Set (Sym2 V)))
    (hs : ∀ e ∈ N, ∀ v ∈ e, v ∈ s) : N.card ≤ (G.induce s).maxMatchingSize :=
  card_le_maxMatchingSize_of_emb (Embedding.induce s) hN fun e he v hv ↦ ⟨⟨v, hs e he v hv⟩, rfl⟩

/-- Every induced subgraph `G.induce s` admits a matching of size `(G.induce s).maxMatchingSize`
whose edges have all endpoints in `s`. -/
theorem exists_matching_induce_subset {V : Type*} (G : SimpleGraph V) (s : Set V)
    [Fintype s] : ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧
      M.card = (G.induce s).maxMatchingSize ∧ ∀ e ∈ M, ∀ v ∈ e, v ∈ s := by
  classical
  obtain ⟨M', hM', hcard⟩ := (G.induce s).exists_isMatchingSet_card_eq_maxMatchingSize
  exact ⟨M'.map (mapSym2Emb (Embedding.induce s).toEmbedding),
    isMatchingSet_map_emb (Embedding.induce s) hM', by rw [Finset.card_map, hcard],
    fun _ he _ hv ↦ let ⟨_, _, h1⟩ := Finset.mem_map.mp he
      let ⟨u, _, h2⟩ := Sym2.mem_map.mp (h1 ▸ hv); h2 ▸ u.2⟩

/-- Two edge finsets with no shared incident vertex are disjoint. -/
theorem disjoint_finset_sym2_of_verts {V : Type*} {M₁ M₂ : Finset (Sym2 V)}
    (hdisj : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₂, ∀ v ∈ e₁, v ∉ e₂) : Disjoint M₁ M₂ :=
  Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    induction e using Sym2.ind
    exact hdisj _ he₁ _ he₂ _ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)

/-- Indexed biUnion of vertex-disjoint matchings is a matching. -/
theorem isMatchingSet_biUnion_of_disjoint {V ι : Type*} [DecidableEq V] {G : SimpleGraph V}
    (s : Finset ι) (M : ι → Finset (Sym2 V)) (hM : ∀ i ∈ s, G.IsMatchingSet (M i : Set _))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ e₁ ∈ M i, ∀ e₂ ∈ M j, ∀ v ∈ e₁, v ∉ e₂) :
    G.IsMatchingSet ((s.biUnion M : Finset (Sym2 V)) : Set (Sym2 V)) :=
  ⟨fun _ he ↦ let ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he); (hM i hi).1 hei,
   fun _ he₁ _ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₁)
    obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₂)
    exact (em (i = j)).elim (fun h ↦ Set.disjoint_left.mp ((hM i hi).2 hei (h ▸ hej) hne) hv₁ hv₂)
      fun h ↦ hdisj i hi j hj h _ hei _ hej v hv₁ hv₂⟩

/-- Union of two vertex-disjoint matchings is a matching. -/
theorem isMatchingSet_union_of_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M₁ M₂ : Finset (Sym2 V)} (h₁ : G.IsMatchingSet (M₁ : Set (Sym2 V)))
    (h₂ : G.IsMatchingSet (M₂ : Set _)) (hdisj : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₂, ∀ v ∈ e₁, v ∉ e₂) :
    G.IsMatchingSet ((M₁ ∪ M₂ : Finset (Sym2 V)) : Set (Sym2 V)) :=
  ⟨fun _ he ↦ (Finset.mem_union.mp (Finset.mem_coe.mp he)).elim (fun h ↦ h₁.1 h) (fun h ↦ h₂.1 h),
   fun _ he₁ _ he₂ hne ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with a | a <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with b | b <;> first
        | exact h₁.2 a b hne | exact Set.disjoint_left.mpr (hdisj _ a _ b)
        | exact Set.disjoint_right.mpr (hdisj _ b _ a) | exact h₂.2 a b hne⟩

/-- Restricting to an induced subgraph does not increase `maxMatchingSize`. -/
theorem maxMatchingSize_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) [Fintype s] : (G.induce s).maxMatchingSize ≤ G.maxMatchingSize := by
  classical
  obtain ⟨M, hM, hcard⟩ := (G.induce s).exists_isMatchingSet_card_eq_maxMatchingSize
  simpa [hcard] using (isMatchingSet_map_emb (Embedding.induce s) hM).card_le_maxMatchingSize

/-- Disjoint union of two finite simple graphs acts additively on `maxMatchingSize`. -/
theorem maxMatchingSize_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).maxMatchingSize = G₁.maxMatchingSize + G₂.maxMatchingSize := by
  classical
  let e₁ : G₁ ↪g (G₁ ⊕g G₂) := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
  let e₂ : G₂ ↪g (G₁ ⊕g G₂) := ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := (G₁ ⊕g G₂).exists_isMatchingSet_card_eq_maxMatchingSize
    let N₁ := M.filter fun e ↦ ∀ v ∈ e, v ∈ Set.range e₁
    let N₂ := M.filter fun e ↦ ∀ v ∈ e, v ∈ Set.range e₂
    have hsub : M ⊆ N₁ ∪ N₂ := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      have hadj := hM.1 he; cases a <;> cases b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨he, fun _ h ↦ (Sym2.mem_iff.mp h).elim (· ▸ ⟨_, rfl⟩) (· ▸ ⟨_, rfl⟩)⟩)
      · simp at hadj
      · simp at hadj
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨he, fun _ h ↦ (Sym2.mem_iff.mp h).elim (· ▸ ⟨_, rfl⟩) (· ▸ ⟨_, rfl⟩)⟩)
    have h1 := card_le_maxMatchingSize_of_emb e₁ (isMatchingSet_filter hM _)
      fun _ h ↦ (Finset.mem_filter.mp h).2
    have h2 := card_le_maxMatchingSize_of_emb e₂ (isMatchingSet_filter hM _)
      fun _ h ↦ (Finset.mem_filter.mp h).2
    have hle := hcard ▸ (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    dsimp only [N₁, N₂] at hle; omega
  · obtain ⟨M₁, hM₁, hc₁⟩ := G₁.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨M₂, hM₂, hc₂⟩ := G₂.exists_isMatchingSet_card_eq_maxMatchingSize
    have hdisj : ∀ a ∈ M₁.map (mapSym2Emb e₁.toEmbedding),
        ∀ b ∈ M₂.map (mapSym2Emb e₂.toEmbedding), ∀ v ∈ a, v ∉ b := fun _ ha _ hb _ hva hvb ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨_, _, h1⟩ := Sym2.mem_map.mp hva; obtain ⟨_, _, h2⟩ := Sym2.mem_map.mp hvb
      cases h1.trans h2.symm
    have hle := (isMatchingSet_union_of_disjoint (isMatchingSet_map_emb e₁ hM₁)
      (isMatchingSet_map_emb e₂ hM₂) hdisj).card_le_maxMatchingSize
    rwa [Finset.card_union_of_disjoint (disjoint_finset_sym2_of_verts hdisj),
      Finset.card_map, Finset.card_map, hc₁, hc₂] at hle

/-- `maxMatchingSize` is additive over connected components of a finite simple graph. -/
theorem maxMatchingSize_eq_sum_connectedComponents {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c] :
    G.maxMatchingSize = ∑ c : G.ConnectedComponent, c.toSimpleGraph.maxMatchingSize := by
  classical
  let embHom : ∀ c : G.ConnectedComponent, c.toSimpleGraph ↪g G := fun c ↦
    ⟨⟨Subtype.val, Subtype.val_injective⟩, fun {a b} ↦ (c.toSimpleGraph_adj a.2 b.2).symm⟩
  let emb : ∀ c : G.ConnectedComponent, Sym2 c ↪ Sym2 V := fun c ↦ mapSym2Emb (embHom c).toEmbedding
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    let compOf : Sym2 V → G.ConnectedComponent := fun e ↦ G.connectedComponentMk (Quot.out e).1
    rw [← hcard, Finset.card_eq_sum_card_fiberwise (f := compOf)
      (t := (Finset.univ : Finset G.ConnectedComponent)) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_le_sum fun c _ ↦
      card_le_maxMatchingSize_of_emb (embHom c) (isMatchingSet_filter hM _) fun e he v hv ↦ ?_
    obtain ⟨heM, rfl⟩ := Finset.mem_filter.mp he; induction e using Sym2.ind with | _ a b =>
    have hca : G.connectedComponentMk a = compOf s(a, b) := (Sym2.mem_iff.mp
      (Sym2.out_fst_mem s(a, b))).elim (fun h ↦ by simp [compOf, h])
      fun h ↦ ConnectedComponent.sound (h.symm ▸ (hM.1 heM)).reachable
    exact (Sym2.mem_iff.mp hv).elim (fun h ↦ ⟨⟨_, h ▸ hca⟩, rfl⟩)
      fun h ↦ ⟨⟨_, h ▸ (ConnectedComponent.sound (hM.1 heM).reachable).symm.trans hca⟩, rfl⟩
  · choose M hM hcard using fun c : G.ConnectedComponent ↦
      c.toSimpleGraph.exists_isMatchingSet_card_eq_maxMatchingSize
    have hcomp_v : ∀ {c e v}, e ∈ (M c).map (emb c) → v ∈ e → G.connectedComponentMk v = c :=
      fun he hv ↦ let ⟨_, _, h1⟩ := Finset.mem_map.mp he
        let ⟨a, _, h2⟩ := Sym2.mem_map.mp (h1 ▸ hv); h2 ▸ a.2
    have hdisj : ∀ c₁ ∈ Finset.univ, ∀ c₂ ∈ Finset.univ, c₁ ≠ c₂ →
        ∀ e₁ ∈ (M c₁).map (emb c₁), ∀ e₂ ∈ (M c₂).map (emb c₂), ∀ v ∈ e₁, v ∉ e₂ :=
      fun _ _ _ _ hne _ he₁ _ he₂ _ hv₁ hv₂ ↦ hne ((hcomp_v he₁ hv₁).symm.trans (hcomp_v he₂ hv₂))
    have hle := (isMatchingSet_biUnion_of_disjoint Finset.univ (fun c ↦ (M c).map (emb c))
      (fun c _ ↦ isMatchingSet_map_emb (embHom c) (hM c)) hdisj).card_le_maxMatchingSize
    rw [Finset.card_biUnion fun c₁ hc₁ c₂ hc₂ hne ↦
      disjoint_finset_sym2_of_verts (hdisj c₁ hc₁ c₂ hc₂ hne)] at hle
    simpa [Finset.card_map, hcard] using hle

/-- Disjoint union of two finite simple graphs acts additively on `cyclomaticNumber`. -/
theorem cyclomaticNumber_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] [Fintype (G₁ ⊕g G₂).edgeSet] :
    (G₁ ⊕g G₂).cyclomaticNumber = G₁.cyclomaticNumber + G₂.cyclomaticNumber := by
  classical
  let f₁ : Sym2 V₁ ↪ Sym2 (V₁ ⊕ V₂) := mapSym2Emb ⟨Sum.inl, Sum.inl_injective⟩
  let f₂ : Sym2 V₂ ↪ Sym2 (V₁ ⊕ V₂) := mapSym2Emb ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint (G₁.edgeFinset.map f₁) (G₂.edgeFinset.map f₂) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨e₁, -, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨e₂, -, h⟩ := Finset.mem_map.mp h2
      induction e₁ using Sym2.ind; induction e₂ using Sym2.ind; simp [f₁, f₂] at h
  have heq : (G₁ ⊕g G₂).edgeFinset = G₁.edgeFinset.map f₁ ∪ G₂.edgeFinset.map f₂ := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_union, Finset.mem_map, mem_edgeFinset, mem_edgeSet, f₁, f₂,
      Function.Embedding.coeFn_mk]
    refine ⟨fun h ↦ ?_, ?_⟩
    · cases a <;> cases b <;> [exact Or.inl ⟨s(_, _), h, rfl⟩; simp at h; simp at h;
        exact Or.inr ⟨s(_, _), h, rfl⟩]
    · rintro (⟨e₁, he₁, h⟩ | ⟨e₂, he₂, h⟩) <;>
        [induction e₁ using Sym2.ind; induction e₂ using Sym2.ind] <;>
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact he₁ | exact he₁.symm | exact he₂ | exact he₂.symm
  have hComp : Nat.card (G₁ ⊕g G₂).ConnectedComponent =
      Nat.card G₁.ConnectedComponent + Nat.card G₂.ConnectedComponent := by
    let inv : V₁ ⊕ V₂ → G₁.ConnectedComponent ⊕ G₂.ConnectedComponent := Sum.elim
      (fun v ↦ .inl (G₁.connectedComponentMk v)) (fun v ↦ .inr (G₂.connectedComponentMk v))
    have hinv_wd : ∀ {a b : V₁ ⊕ V₂}, (G₁ ⊕g G₂).Reachable a b → inv a = inv b := by
      rintro a b ⟨p⟩; induction p with | nil => rfl | @cons u v _ huv _ ih =>
      refine Eq.trans ?_ ih; cases u <;> cases v <;> first
        | exact congrArg Sum.inl (ConnectedComponent.sound (Adj.reachable (G := G₁) huv))
        | exact congrArg Sum.inr (ConnectedComponent.sound (Adj.reachable (G := G₂) huv))
        | simp at huv
    rw [← Nat.card_congr (⟨Sum.elim (ConnectedComponent.map ⟨Sum.inl, fun h ↦ h⟩)
        (ConnectedComponent.map ⟨Sum.inr, fun h ↦ h⟩), Quot.lift inv (fun _ _ h ↦ hinv_wd h),
        by rintro (c | c) <;> exact c.ind fun _ ↦ rfl, Quot.ind fun v ↦ by cases v <;> rfl⟩ :
      G₁.ConnectedComponent ⊕ G₂.ConnectedComponent ≃ (G₁ ⊕g G₂).ConnectedComponent), Nat.card_sum]
  have := G₁.cyclomaticNumber_add_card_verts; have := G₂.cyclomaticNumber_add_card_verts
  have hsum := (G₁ ⊕g G₂).cyclomaticNumber_add_card_verts
  rw [Fintype.card_sum, heq, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_map, hComp] at hsum; omega

/-- `cyclomaticNumber` is additive over connected components of a finite simple graph. -/
theorem cyclomaticNumber_eq_sum_connectedComponents {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c]
    [∀ c : G.ConnectedComponent, Fintype c.toSimpleGraph.edgeSet] :
    G.cyclomaticNumber = ∑ c : G.ConnectedComponent, c.toSimpleGraph.cyclomaticNumber := by
  classical
  have hVert : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V := by
    simpa [ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card] using
      G.sum_connectedComponent_ncard_supp
  have hEdge : ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card = G.edgeFinset.card := by
    simpa [← coe_edgeFinset, Set.ncard_coe_finset] using G.sum_connectedComponent_ncard_edgeSet
  have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset G.ConnectedComponent)) rfl
    fun c _ ↦ c.connected_toSimpleGraph.cyclomaticNumber_add_card_verts
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hVert, hEdge] at hSum
  have hG := G.cyclomaticNumber_add_card_verts; rw [Nat.card_eq_fintype_card] at hG; omega

private lemma maxMatchingSize_eq_div_two_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (hadj : ∀ i : Fin (n / 2), G.Adj ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩) :
    G.maxMatchingSize = n / 2 := by
  refine le_antisymm (by have := Fintype.card_fin n ▸ G.two_mul_maxMatchingSize_le_card; omega) ?_
  let f : Fin (n / 2) → Sym2 (Fin n) := fun i ↦ s(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext (by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> [have := congrArg Fin.val h1;
      (have := congrArg Fin.val h1; have := congrArg Fin.val h2)] <;> dsimp at * <;> omega)
  have hM : G.IsMatchingSet ((Finset.univ.image f : Finset _) : Set _) :=
    ⟨fun _ he ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); hi ▸ hadj i,
     fun _ he₁ _ he₂ hne ↦ Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      rcases Sym2.mem_iff.mp hv₁ with h₁ | h₁ <;> rcases Sym2.mem_iff.mp hv₂ with h₂ | h₂ <;>
        · have hv := (congrArg Fin.val h₁).symm.trans (congrArg Fin.val h₂)
          dsimp [f] at hv; exact hne (congrArg f (Fin.ext (by omega)))⟩
  simpa [Finset.card_image_of_injective _ hf_inj] using hM.card_le_maxMatchingSize

/-- Exact matching number of `cycleGraph n`: `n / 2`. -/
theorem maxMatchingSize_cycleGraph (n : ℕ) : (cycleGraph n).maxMatchingSize = n / 2 := by
  rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
  · have := Fintype.card_fin n ▸ (cycleGraph n).two_mul_maxMatchingSize_le_card; omega
  · exact maxMatchingSize_eq_div_two_of_adj (cycleGraph 2) fun i ↦ by fin_cases i; decide
  · refine maxMatchingSize_eq_div_two_of_adj (cycleGraph n) fun i ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [cycleGraph_adj]; right; ext; simp only [Fin.val_sub, Fin.val_one]
    rw [show m + 2 - 2 * i.1 + (2 * i.1 + 1) = (m + 2) + 1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Exact matching number of `pathGraph n`: `n / 2`. -/
theorem maxMatchingSize_pathGraph (n : ℕ) : (pathGraph n).maxMatchingSize = n / 2 :=
  maxMatchingSize_eq_div_two_of_adj (pathGraph n) fun _ ↦ pathGraph_adj.mpr (Or.inl rfl)

/-- Deleting a single vertex from `cycleGraph n` (`3 ≤ n`) yields a graph isomorphic to
`pathGraph (n - 1)`. -/
theorem cycleGraph_induce_compl_singleton_iso_pathGraph {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    Nonempty ((cycleGraph n).induce ({u}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1)) := by
  let _ : NeZero n := ⟨by omega⟩
  have hpos : ∀ a : ({u}ᶜ : Set (Fin n)), 0 < (a.1 - u).val := fun a ↦
    Nat.pos_iff_ne_zero.mpr fun h0 ↦ a.2 (sub_eq_zero.mp (Fin.ext h0))
  let toFun : ({u}ᶜ : Set (Fin n)) → Fin (n - 1) :=
    fun x ↦ ⟨(x.1 - u).val - 1, by have := (x.1 - u).isLt; have := hpos x; omega⟩
  let invFun : Fin (n - 1) → ({u}ᶜ : Set (Fin n)) := fun i ↦ ⟨u + ⟨i.1 + 1, by omega⟩,
    fun hmem ↦ by have hv := congrArg Fin.val (add_eq_left.mp hmem); simp at hv⟩
  refine ⟨⟨⟨toFun, invFun, fun ⟨x, hx⟩ ↦ Subtype.ext (by
    dsimp [invFun, toFun]; have hx0 : 0 < (x - u).val := hpos ⟨x, hx⟩; have := (x - u).isLt
    rw [show (⟨(x - u).val - 1 + 1, by omega⟩ : Fin n) = x - u from Fin.ext (by dsimp; omega),
      add_sub_cancel]), fun i ↦ Fin.ext (by dsimp [invFun, toFun]; rw [add_sub_cancel_left]; simp)⟩,
    fun {x y} ↦ ?_⟩⟩
  have hone : (1 : Fin n).val = 1 := Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)
  have hsucc : ∀ a b : ({u}ᶜ : Set (Fin n)), (toFun a).1 + 1 = (toFun b).1 ↔ b.1 = a.1 + 1 := by
    intro a b; have ha0 := hpos a; have hb0 := hpos b
    have hba : b.1 = a.1 + 1 ↔ b.1 - u = a.1 - u + 1 := by
      rw [sub_eq_iff_eq_add, add_right_comm, sub_add_cancel]
    rw [hba, Fin.ext_iff]; dsimp [toFun]; simp only [Fin.val_add, hone]
    have hlt := (a.1 - u).isLt; have hltb := (b.1 - u).isLt; constructor <;> intro h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rcases lt_or_eq_of_le (by omega : (a.1 - u).val + 1 ≤ n) with hw | hw <;>
        [rw [Nat.mod_eq_of_lt hw] at h; rw [hw, Nat.mod_self] at h] <;> omega
  exact pathGraph_adj.trans ⟨fun h ↦ show (cycleGraph n).Adj x.1 y.1 from
      h.elim (fun hxy ↦ (hsucc x y).mp hxy ▸ TauCeti.cycleGraph_adj_add_one hn x.1)
        (fun hyx ↦ ((hsucc y x).mp hyx ▸ TauCeti.cycleGraph_adj_add_one hn y.1).symm),
    fun hadj ↦ (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).elim
      (fun h ↦ Or.inl ((hsucc x y).mpr h)) (fun h ↦ Or.inr ((hsucc y x).mpr h))⟩

/-- Deleting a vertex cannot increase `maxMatchingSize`. -/
theorem maxMatchingSize_induce_compl_le {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype ({v}ᶜ : Set V)] : (G.induce ({v}ᶜ : Set V)).maxMatchingSize ≤ G.maxMatchingSize :=
  maxMatchingSize_induce_le G {v}ᶜ

/-- Deleting a vertex decreases `maxMatchingSize` by at most `1`. -/
theorem maxMatchingSize_le_induce_compl_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) [Fintype ({v}ᶜ : Set V)] :
    G.maxMatchingSize ≤ (G.induce ({v}ᶜ : Set V)).maxMatchingSize + 1 := by
  classical
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  have := Finset.card_filter_add_card_filter_not (s := M) fun e ↦ v ∉ e
  have hMout_le : (M.filter fun e ↦ ¬ v ∉ e).card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
    hM.eq_of_mem (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
      (not_not.mp (Finset.mem_filter.mp he₁).2) (not_not.mp (Finset.mem_filter.mp he₂).2)
  have hMin_le := card_le_maxMatchingSize_induce ({v}ᶜ : Set V) (N := M.filter fun e ↦ v ∉ e)
    (isMatchingSet_filter hM _) fun e he u hu hux ↦ (Finset.mem_filter.mp he).2 (hux ▸ hu)
  omega

/-- **Lemma 2.1** of Lu–Wu: `m(G) - 1 ≤ m(G - v) ≤ m(G)`. -/
theorem lemma_2_1 {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype ({v}ᶜ : Set V)] :
    (G.maxMatchingSize : ℤ) - 1 ≤ ((G.induce ({v}ᶜ : Set V)).maxMatchingSize : ℤ) ∧
      (G.induce ({v}ᶜ : Set V)).maxMatchingSize ≤ G.maxMatchingSize :=
  ⟨by have := maxMatchingSize_le_induce_compl_add_one G v; omega,
    maxMatchingSize_induce_compl_le G v⟩

/-- **Generalized Lemma 2.2**: joining a vertex `u` of an even cycle `C` by an
edge to any vertex `v` of an arbitrary finite graph `H` yields `m(C + uv + H) = m(C) + m(H)`. -/
theorem maxMatchingSize_joinByEdge_of_even_cycle {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (C : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (hC : Nonempty (C ≃g cycleGraph n)) :
    (joinByEdge C H u v).maxMatchingSize = C.maxMatchingSize + H.maxMatchingSize := by
  classical
  obtain ⟨eC⟩ := hC
  have hC_card : C.maxMatchingSize = n / 2 :=
    (maxMatchingSize_congr eC).trans (maxMatchingSize_cycleGraph n)
  have hCu_card : (C.induce ({u}ᶜ : Set V₁)).maxMatchingSize = (n - 1) / 2 := by
    let eCu : C.induce ({u}ᶜ : Set V₁) ≃g (cycleGraph n).induce ({eC u}ᶜ : Set (Fin n)) :=
      ⟨⟨fun ⟨x, hx⟩ ↦ ⟨eC x, fun h ↦ hx (eC.injective h)⟩,
        fun ⟨y, hy⟩ ↦ ⟨eC.symm y, fun h ↦ hy (by simpa using congrArg eC h)⟩,
        fun _ ↦ Subtype.ext (eC.symm_apply_apply _), fun _ ↦ Subtype.ext (eC.apply_symm_apply _)⟩,
        eC.map_rel_iff⟩
    obtain ⟨eP⟩ := cycleGraph_induce_compl_singleton_iso_pathGraph hn (eC u)
    rw [maxMatchingSize_congr (eCu.trans eP), maxMatchingSize_pathGraph]
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := (joinByEdge C H u v).exists_isMatchingSet_card_eq_maxMatchingSize
    by_cases hbridge : s(Sum.inl u, Sum.inr v) ∈ M
    · let M' := M.erase s(Sum.inl u, Sum.inr v)
      have hcard' : M.card = M'.card + 1 := (Finset.card_erase_add_one hbridge).symm
      have hM' : (joinByEdge C H u v).IsMatchingSet (M' : Set _) :=
        ⟨fun _ he ↦ hM.1 (Finset.mem_erase.mp he).2,
          fun _ h₁ _ h₂ ↦ hM.2 (Finset.mem_erase.mp h₁).2 (Finset.mem_erase.mp h₂).2⟩
      have hno : ∀ {e}, e ∈ M' → Sum.inl u ∉ e ∧ Sum.inr v ∉ e := fun {e} he ↦
        ⟨fun hm ↦ (Finset.mem_erase.mp he).1 (hM.eq_of_mem (Finset.mem_erase.mp he).2 hbridge
          hm (Sym2.mem_mk_left _ _)), fun hm ↦ (Finset.mem_erase.mp he).1
          (hM.eq_of_mem (Finset.mem_erase.mp he).2 hbridge hm (Sym2.mem_mk_right _ _))⟩
      let emb₁ : C.induce ({u}ᶜ : Set V₁) ↪g joinByEdge C H u v :=
        ⟨⟨fun a ↦ .inl a.1, Sum.inl_injective.comp Subtype.val_injective⟩,
          fun {a b} ↦ joinByEdge_adj_inl_inl C H u v a.1 b.1⟩
      let emb₂ : H.induce ({v}ᶜ : Set V₂) ↪g joinByEdge C H u v :=
        ⟨⟨fun b ↦ .inr b.1, Sum.inr_injective.comp Subtype.val_injective⟩,
          fun {a b} ↦ joinByEdge_adj_inr_inr C H u v a.1 b.1⟩
      have hsplit : ∀ e ∈ M', (∀ z ∈ e, z ∈ Set.range emb₁) ∨ (∀ z ∈ e, z ∈ Set.range emb₂) :=
        fun e he ↦ by
          induction e using Sym2.ind with | _ p q =>
          have hadj := hM'.1 he; cases p <;> cases q
          · exact Or.inl fun _ hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
              exact ⟨⟨_, fun h ↦ (hno he).1 (congrArg Sum.inl h ▸ hz)⟩, rfl⟩
          · exact absurd ((joinByEdge_adj_inl_inr _ _ _ _ _ _).mp hadj).1
              fun h ↦ (hno he).1 (h ▸ Sym2.mem_mk_left _ _)
          · exact absurd ((joinByEdge_adj_inr_inl _ _ _ _ _ _).mp hadj).1
              fun h ↦ (hno he).2 (h ▸ Sym2.mem_mk_left _ _)
          · exact Or.inr fun _ hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
              exact ⟨⟨_, fun h ↦ (hno he).2 (congrArg Sum.inr h ▸ hz)⟩, rfl⟩
      have h1 := card_le_maxMatchingSize_of_emb emb₁ (isMatchingSet_filter hM' _)
        fun _ h ↦ (Finset.mem_filter.mp h).2
      have h2 := (card_le_maxMatchingSize_of_emb emb₂ (isMatchingSet_filter hM' _)
        fun _ h ↦ (Finset.mem_filter.mp h).2).trans (maxMatchingSize_induce_compl_le H v)
      have := (Finset.card_le_card (fun e he ↦ (hsplit e he).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩))
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)))).trans
        (Finset.card_union_le _ _)
      rcases heven with ⟨k, rfl⟩; rw [hCu_card] at h1; rw [hC_card, ← hcard, hcard']; omega
    · have hM_sum : (C ⊕g H).IsMatchingSet (M : Set (Sym2 (V₁ ⊕ V₂))) := ⟨fun e he ↦ by
          induction e using Sym2.ind with | _ a b =>
          have hadj : (joinByEdge C H u v).Adj a b := hM.1 he; cases a <;> cases b
          · exact (joinByEdge_adj_inl_inl C H u v _ _).mp hadj
          · rw [joinByEdge_adj_inl_inr] at hadj; exact absurd (hadj.1 ▸ hadj.2 ▸ he) hbridge
          · rw [joinByEdge_adj_inr_inl] at hadj
            exact absurd (hadj.1 ▸ hadj.2 ▸ Sym2.eq_swap.symm ▸ he) hbridge
          · exact (joinByEdge_adj_inr_inr C H u v _ _).mp hadj, hM.2⟩
      rw [← hcard, ← maxMatchingSize_sum C H]; exact hM_sum.card_le_maxMatchingSize
  · rw [← maxMatchingSize_sum C H]
    exact maxMatchingSize_mono fun a b hab ↦ by rw [joinByEdge_def]; exact Or.inl hab

/-- **Lemma 2.2** of Lu–Wu, without requiring `H.Connected`. -/
theorem lemma_2_2 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (C : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (hC : Nonempty (C ≃g cycleGraph n)) :
    (joinByEdge C H u v).maxMatchingSize = C.maxMatchingSize + H.maxMatchingSize :=
  maxMatchingSize_joinByEdge_of_even_cycle C H u v hn heven hC

/-- **Lemma 2.3** of Lu–Wu: for pendant `x` with neighbor `y`,
`m(G) = m(G - y) + 1 = m(G - x - y) + 1`. -/
theorem lemma_2_3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (hx : G.IsPendant x) (hxy : G.Adj x y) :
    G.maxMatchingSize = (G.induce ({y}ᶜ : Set V)).maxMatchingSize + 1 ∧
      G.maxMatchingSize = (G.induce ({x, y}ᶜ : Set V)).maxMatchingSize + 1 := by
  classical
  have h2 := maxMatchingSize_eq_induce_compl_add_one_of_isPendant hx hxy
  let x' : ({y}ᶜ : Set V) := ⟨x, hxy.ne⟩
  have hdeg0 : (G.induce ({y}ᶜ : Set V)).degree x' = 0 := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun z hz ↦ z.2 (hx.existsUnique_adj.unique
      ((G.induce ({y}ᶜ : Set V)).mem_neighborFinset x' z |>.mp hz) hxy)
  let hiso : (G.induce ({y}ᶜ : Set V)).induce ({x'}ᶜ : Set ({y}ᶜ : Set V)) ≃g
      G.induce ({x, y}ᶜ : Set V) :=
    ⟨⟨fun ⟨⟨z, hzy⟩, hzx'⟩ ↦ ⟨z, fun | .inl h => hzx' (Subtype.ext h) | .inr h => hzy h⟩,
      fun ⟨z, hz⟩ ↦ ⟨⟨z, fun h ↦ hz (.inr h)⟩, fun h ↦ hz (.inl (congrArg Subtype.val h))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hdrop := maxMatchingSize_eq_induce_compl_singleton_of_degree_eq_zero hdeg0
  rw [maxMatchingSize_congr hiso] at hdrop; exact ⟨h2.trans (by rw [hdrop]), h2⟩

end MatchingAndCyclomaticBasics

/-! ### 2. Vertex Deletion, Cyclomatic Number, Counterexample, Repair, and Theta-Branch Rescue -/

section VertexDeletionCyclomatic

/-- Any cycle walk has length at least `3`. -/
theorem three_le_length_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : 3 ≤ c.length :=
  (SimpleCycle.length_ofWalk c hc) ▸ (SimpleCycle.ofWalk c hc).three_le_length

/-- Distinct indices in `[0, c.length - 1]` along a cycle walk visit distinct vertices. -/
theorem eq_of_isCycle_getVert_eq {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {i j : ℕ} (hi : i ≤ c.length - 1) (hj : j ≤ c.length - 1)
    (h : c.getVert i = c.getVert j) : i = j := hc.getVert_injOn' hi hj h

private lemma reachable_induce_getVert {V : Type*} {G : SimpleGraph V} {u v : V} (s : Set V)
    (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (hs : ∀ t, i ≤ t → t ≤ j → p.getVert t ∈ s) :
    (G.induce s).Reachable ⟨p.getVert i, hs i le_rfl hij⟩ ⟨p.getVert j, hs j hij le_rfl⟩ := by
  induction hd : j - i generalizing i with
  | zero => obtain rfl : i = j := (by omega); exact .refl _
  | succ _ ih =>
    have hadj : (G.induce s).Adj ⟨p.getVert i, hs i le_rfl hij⟩
      ⟨p.getVert (i + 1), hs (i + 1) (Nat.le_succ i) (by omega)⟩ := p.adj_getVert_succ (by omega)
    exact hadj.reachable.trans (ih (by omega) (fun t h1 h2 ↦ hs t (by omega) h2) (by omega))

private lemma mem_edges_getVert_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i : ℕ} (hi : i < p.length) :
    s(p.getVert i, p.getVert (i + 1)) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons _ _ _ _ _ ih =>
    cases i with | zero => simp | succ j => exact .tail _ (ih (Nat.lt_of_succ_lt_succ hi))

private lemma exists_lt_length_getVert_edge_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ i < p.length, s(p.getVert i, p.getVert (i + 1)) = e := by
  induction p with
  | nil => simp at he
  | @cons _ _ _ _ _ ih =>
    rcases List.mem_cons.mp he with rfl | hq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := ih hq; exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩

private lemma exists_getVert_eq_of_mem_support {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) : ∃ i ≤ p.length, p.getVert i = w := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hw; exact ⟨0, le_rfl, hw.symm⟩
  | @cons _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hq
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := ih hq; exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩

/-- Exact vertex-deletion cyclomatic identity: `c(G - x) + deg_G(x) = c(G) + k`. -/
theorem cyclomaticNumber_induce_compl_singleton_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).cyclomaticNumber + G.degree x =
      G.cyclomaticNumber +
        Nat.card {c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent //
          ∀ v ∈ c, G.Reachable v.1 x} := by
  classical
  let H := G.induce ({x}ᶜ : Set V)
  let proj : H.ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.map (Embedding.induce ({x}ᶜ : Set V)).toHom
  have hmk : ∀ (c : H.ConnectedComponent) u, H.connectedComponentMk u = c →
      proj c = G.connectedComponentMk u.1 := fun _ _ hu ↦ by
    dsimp only [proj]; rw [← hu, ConnectedComponent.map_mk]; rfl
  have hproj_iff : ∀ c : H.ConnectedComponent,
      proj c = G.connectedComponentMk x ↔ ∀ v ∈ c, G.Reachable v.1 x := fun c ↦ by
    obtain ⟨u, hu⟩ := c.exists_rep; change H.connectedComponentMk u = c at hu
    refine ⟨fun hp v hv ↦ ConnectedComponent.exact (by
      dsimp only [proj] at hp
      rwa [← (ConnectedComponent.mem_supp_iff c v).mp hv, ConnectedComponent.map_mk] at hp),
      fun hr ↦ (hmk c u hu).trans
        (ConnectedComponent.sound (hr u ((ConnectedComponent.mem_supp_iff c u).mpr hu)))⟩
  have hne_equiv : {c : H.ConnectedComponent // proj c ≠ G.connectedComponentMk x} ≃
      {d : G.ConnectedComponent // d ≠ G.connectedComponentMk x} :=
    Equiv.ofBijective (fun c ↦ ⟨proj c.1, c.2⟩) ⟨fun c₁ c₂ heq ↦ by
      obtain ⟨u₁, hu₁⟩ := c₁.1.exists_rep; obtain ⟨u₂, hu₂⟩ := c₂.1.exists_rep
      change H.connectedComponentMk u₁ = c₁.1 at hu₁
      change H.connectedComponentMk u₂ = c₂.1 at hu₂
      have hp1 := hmk c₁.1 u₁ hu₁
      obtain ⟨p⟩ := ConnectedComponent.exact
        (hp1.symm.trans ((congrArg Subtype.val heq).trans (hmk c₂.1 u₂ hu₂)))
      rw [Subtype.ext_iff, ← hu₁, ← hu₂]
      exact ConnectedComponent.sound ⟨p.induce ({x}ᶜ : Set V) fun z hz hzx ↦
        c₁.2 (hp1.trans (ConnectedComponent.sound ⟨hzx ▸ p.takeUntil z hz⟩))⟩, fun ⟨d, hd⟩ ↦ by
      obtain ⟨u, hu⟩ := d.exists_rep; change G.connectedComponentMk u = d at hu
      exact ⟨⟨H.connectedComponentMk ⟨u, fun h ↦ hd (h ▸ hu.symm)⟩, fun h ↦ hd (hu.symm.trans
          (by dsimp only [proj] at h; rwa [ConnectedComponent.map_mk] at h))⟩,
        Subtype.ext (by dsimp only [proj]; rw [ConnectedComponent.map_mk]; exact hu)⟩⟩
  have hcard_H : Nat.card H.ConnectedComponent =
      Nat.card {c : H.ConnectedComponent // ∀ v ∈ c, G.Reachable v.1 x} +
        Nat.card {d : G.ConnectedComponent // d ≠ G.connectedComponentMk x} := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun c : H.ConnectedComponent ↦
        proj c = G.connectedComponentMk x)), Nat.card_sum,
      Nat.card_congr (Equiv.subtypeEquivRight hproj_iff), Nat.card_congr hne_equiv]
  have hcard_G : Nat.card G.ConnectedComponent =
      1 + Nat.card {d : G.ConnectedComponent // d ≠ G.connectedComponentMk x} := by
    have _ : Unique {d : G.ConnectedComponent // d = G.connectedComponentMk x} :=
      ⟨⟨⟨G.connectedComponentMk x, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    rw [← Nat.card_congr (Equiv.sumCompl (fun d : G.ConnectedComponent ↦
      d = G.connectedComponentMk x)), Nat.card_sum, Nat.card_unique]
  have hedge : (G.induce ({x}ᶜ : Set V)).edgeFinset.card + G.degree x = G.edgeFinset.card := by
    rw [G.card_edgeFinset_induce_compl_singleton x, G.card_edgeFinset_deleteIncidenceSet x,
      ← G.card_incidenceFinset_eq_degree, Nat.sub_add_cancel]
    exact Finset.card_le_card fun _ he ↦ G.mem_edgeFinset.mpr (G.mem_incidenceFinset.mp he).1
  have hvert : Fintype.card ({x}ᶜ : Set V) + 1 = Fintype.card V := by
    rw [show Fintype.card ({x}ᶜ : Set V) = Fintype.card {y : V // ¬ y = x} from Fintype.card_congr
        (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl), Fintype.card_subtype_compl,
      show Fintype.card {y : V // y = x} = 1 from Fintype.card_eq_one_iff.mpr
        ⟨⟨x, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩]
    have := Fintype.card_pos_iff.mpr ⟨x⟩; omega
  have hH := H.cyclomaticNumber_add_card_verts; have hG := G.cyclomaticNumber_add_card_verts
  dsimp only [H] at hcard_H hH; omega

private lemma reachable_induce_of_reachable_compl_walk {V : Type*}
    {G : SimpleGraph V} {x u : V} (hu : u ≠ x) (hreach : G.Reachable x u) :
    ∃ y : V, ∃ hy : G.Adj x y, (G.induce ({x}ᶜ : Set V)).Reachable ⟨y, hy.ne.symm⟩ ⟨u, hu⟩ := by
  classical
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  cases p with
  | nil => exact absurd rfl hu
  | @cons _ y _ hy q => exact ⟨y, hy, ⟨q.induce ({x}ᶜ : Set V) fun z hz hzx ↦
      (List.nodup_cons.mp (Walk.support_cons _ _ ▸ hp.support_nodup)).1 (hzx ▸ hz)⟩⟩

/-- Rotate a simple cycle `C` to start at any vertex `w ∈ C.vertSet`. -/
theorem exists_cycle_walk_start_eq {V : Type*} {G : SimpleGraph V}
    (C : SimpleCycle G) {w : V} (hw : w ∈ C.vertSet) :
    ∃ c : G.Walk w w, ∃ hc : c.IsCycle, SimpleCycle.ofWalk c hc = C := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hw' := (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp hw
  exact ⟨c.rotate w hw', hc.rotate hw', SimpleCycle.ofWalk_rotate c hc hw'⟩

private lemma cyclomaticNumber_induce_compl_add_le_of_deleted_neighbors {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (D : Finset V)
    (hD_sub : D ⊆ G.neighborFinset x)
    (hD_rep : ∀ d ∈ D, ∃ w ∈ G.neighborFinset x, w ∉ D ∧
      ∀ (hd : d ∈ ({x}ᶜ : Set V)) (hw : w ∈ ({x}ᶜ : Set V)),
        (G.induce ({x}ᶜ : Set V)).Reachable ⟨d, hd⟩ ⟨w, hw⟩) :
    (G.induce ({x}ᶜ : Set V)).cyclomaticNumber + D.card ≤ G.cyclomaticNumber := by
  let H := G.induce ({x}ᶜ : Set V)
  let T := {c : H.ConnectedComponent // ∀ v ∈ c, G.Reachable v.1 x}
  let f : (G.neighborFinset x \ D : Finset V) → T := fun y ↦
    ⟨H.connectedComponentMk ⟨y.1, ((G.mem_neighborFinset x y.1).mp
      (Finset.mem_sdiff.mp y.2).1).ne.symm⟩, fun _ hv ↦
      ((ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv)).map
        (Embedding.induce ({x}ᶜ : Set V)).toHom).trans
        ((G.mem_neighborFinset x y.1).mp (Finset.mem_sdiff.mp y.2).1).symm.reachable⟩
  have hf_surj : Function.Surjective f := fun ⟨c, hc⟩ ↦ by
    obtain ⟨u, hu⟩ := c.exists_rep; change H.connectedComponentMk u = c at hu
    obtain ⟨y, hy, hry⟩ := reachable_induce_of_reachable_compl_walk u.2
      (hc u ((ConnectedComponent.mem_supp_iff c u).mpr hu)).symm
    have hc_y : H.connectedComponentMk ⟨y, hy.ne.symm⟩ = c :=
      (ConnectedComponent.sound hry).trans hu
    by_cases hyD : y ∈ D
    · obtain ⟨w, hw_nbr, hwD, hrw⟩ := hD_rep y hyD
      exact ⟨⟨w, Finset.mem_sdiff.mpr ⟨hw_nbr, hwD⟩⟩, Subtype.ext ((ConnectedComponent.sound
        (hrw hy.ne.symm ((G.mem_neighborFinset x w).mp hw_nbr).ne.symm).symm).trans hc_y)⟩
    · exact ⟨⟨y, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hy, hyD⟩⟩, Subtype.ext hc_y⟩
  have hle_card : Nat.card T ≤ (G.neighborFinset x \ D).card := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
      Nat.card_le_card_of_surjective f hf_surj
  have hsdiff := Finset.card_sdiff_add_card_eq_card hD_sub
  rw [G.card_neighborFinset_eq_degree] at hsdiff
  have hdel := cyclomaticNumber_induce_compl_singleton_add_degree G x; dsimp only [T, H] at hle_card
  omega

private lemma exists_cycle_neighbors_reachable_induce {V : Type*}
    {G : SimpleGraph V} (C : SimpleCycle G) {x : V} (hx : x ∈ C.vertSet) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ G.Adj x y₁ ∧ G.Adj x y₂ ∧
      s(x, y₁) ∈ C.edges ∧ s(x, y₂) ∈ C.edges ∧
      ∀ (h₁ : y₁ ∈ ({x}ᶜ : Set V)) (h₂ : y₂ ∈ ({x}ᶜ : Set V)),
        (G.induce ({x}ᶜ : Set V)).Reachable ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ := by
  classical
  obtain ⟨c, hc, rfl⟩ := exists_cycle_walk_start_eq C hx
  have hlen : 3 ≤ c.length := three_le_length_of_isCycle hc
  have hlast : c.getVert (c.length - 1 + 1) = x := by
    rw [show c.length - 1 + 1 = c.length by omega, c.getVert_length]
  refine ⟨c.getVert 1, c.getVert (c.length - 1),
    fun h ↦ by have := eq_of_isCycle_getVert_eq hc (by omega) le_rfl h; omega,
    by simpa [c.getVert_zero] using c.adj_getVert_succ (by omega : 0 < c.length),
    by simpa [hlast] using (c.adj_getVert_succ (by omega : c.length - 1 < c.length)).symm,
    (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
      (by simpa [c.getVert_zero] using mem_edges_getVert_succ c (i := 0) (by omega)),
    (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr (Sym2.eq_swap ▸
      (by simpa [hlast] using mem_edges_getVert_succ c (i := c.length - 1) (by omega))),
    fun _ _ ↦ reachable_induce_getVert ({x}ᶜ : Set V) c (i := 1) (j := c.length - 1)
      (by omega) (by omega) fun _ ht1 ht2 htw ↦ by
        have := eq_of_isCycle_getVert_eq hc (by omega) (by omega) (c.getVert_zero.trans htw.symm)
        omega⟩

/-- **Lemma 2.6(a)**: if `x ∉ O(G)`, then `c(G - x) = c(G)`. -/
theorem lemma_2_6_a {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (hx : x ∉ cycleVertSet G) :
    (G.induce ({x}ᶜ : Set V)).cyclomaticNumber = G.cyclomaticNumber := by
  let H := G.induce ({x}ᶜ : Set V); let embH : H →g G := (Embedding.induce ({x}ᶜ : Set V)).toHom
  let T := {c : H.ConnectedComponent // ∀ v ∈ c, G.Reachable v.1 x}
  let f : G.neighborFinset x → T := fun y ↦ ⟨H.connectedComponentMk ⟨y.1,
    Set.mem_compl_singleton_iff.mpr ((G.mem_neighborFinset x y.1).mp y.2).ne.symm⟩, fun _ hv ↦
    ((ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv)).map embH).trans
      ((G.mem_neighborFinset x y.1).mp y.2).symm.reachable⟩
  have hnot_supp : ∀ {a b : ({x}ᶜ : Set V)} (w : H.Walk a b), x ∉ (w.map embH).support :=
    fun w h ↦ let ⟨u, _, hu⟩ := List.mem_map.mp (Walk.support_map embH w ▸ h)
      u.2 (by simpa [embH] using hu)
  have hnot_edge : ∀ {y : V} {a b : ({x}ᶜ : Set V)} (w : H.Walk a b),
      s(x, y) ∉ (w.map embH).edges := fun {y _ _} w h ↦ by
    obtain ⟨e, _, he⟩ := List.mem_map.mp (Walk.edges_map embH w ▸ h)
    induction e using Sym2.ind with | _ u v =>
    rw [Sym2.map_mk] at he; change s(u.1, v.1) = s(x, y) at he
    rcases Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_left x y) with h' | h' <;>
      [exact u.2 h'.symm; exact v.2 h'.symm]
  have hf_bij : Function.Bijective f := ⟨fun y₁ y₂ heq ↦ by
    by_contra hne; have hne' : y₁.1 ≠ y₂.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨p, hp⟩ := (ConnectedComponent.exact (congrArg Subtype.val heq)).exists_isPath
    dsimp only [H] at p hp; have hy₁ := (G.mem_neighborFinset x y₁.1).mp y₁.2
    have hy₂ : G.Adj (embH ⟨y₂.1, ((G.mem_neighborFinset x y₂.1).mp y₂.2).ne.symm⟩) x :=
      ((G.mem_neighborFinset x y₂.1).mp y₂.2).symm
    have hnot : s(x, y₁.1) ∉ ((p.map embH).concat hy₂).edges := by
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (h | h); · exact hnot_edge p h
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hy₁.ne.symm h2; exact hne' h2]
    exact hx (mem_cycleVertSet_iff_exists_walk.mpr ⟨x, _, (Walk.cons_isCycle_iff _ hy₁).mpr
      ⟨(hp.map Subtype.val_injective).concat (hnot_supp p) hy₂, hnot⟩, Walk.start_mem_support _⟩),
    fun ⟨c, hc⟩ ↦ by
      obtain ⟨u, hu⟩ := c.exists_rep; change H.connectedComponentMk u = c at hu
      obtain ⟨y, hy, hry⟩ := reachable_induce_of_reachable_compl_walk u.2
        (hc u ((ConnectedComponent.mem_supp_iff c u).mpr hu)).symm
      exact ⟨⟨y, (G.mem_neighborFinset x y).mpr hy⟩,
        Subtype.ext ((ConnectedComponent.sound hry).trans hu)⟩⟩
  have hcard : Nat.card T = G.degree x := by rw [← Nat.card_congr (Equiv.ofBijective f hf_bij),
    Nat.card_eq_fintype_card, Fintype.card_coe, G.card_neighborFinset_eq_degree]
  have hdel := cyclomaticNumber_induce_compl_singleton_add_degree G x; dsimp only [T, H] at hcard
  omega

/-- **Lemma 2.6(b)**: if `x ∈ O(G)`, then `c(G - x) + 1 ≤ c(G)`. -/
theorem lemma_2_6_b {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (hx : x ∈ cycleVertSet G) :
    (G.induce ({x}ᶜ : Set V)).cyclomaticNumber + 1 ≤ G.cyclomaticNumber := by
  obtain ⟨C, hC⟩ := mem_cycleVertSet_iff.mp hx
  obtain ⟨y₁, y₂, h12, ha1, ha2, _, _, hr⟩ := exists_cycle_neighbors_reachable_induce C hC
  simpa using cyclomaticNumber_induce_compl_add_le_of_deleted_neighbors G {y₁}
    (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset x y₁).mpr ha1)) fun _ hd ↦ by
      obtain rfl := Finset.mem_singleton.mp hd; exact ⟨y₂, (G.mem_neighborFinset x y₂).mpr ha2,
        fun h ↦ h12.symm (Finset.mem_singleton.mp h), fun _ _ ↦ hr _ _⟩

/-- Literal counterexample to Lemma 2.6(c) (`\label{le:2.6}`, `main.tex:128`): in `K₄ - e`,
vertex `0` lies on two distinct cycles, yet `c(G) = 2` and `c(G - 0) = 1`. -/
theorem lemma_2_6_c_counterexample :
    let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}
    Nonempty (Fin 4) ∧ G.Connected ∧
      (∃ C₁ C₂ : SimpleCycle G, C₁ ≠ C₂ ∧ (0 : Fin 4) ∈ C₁.vertSet ∧
        (0 : Fin 4) ∈ C₂.vertSet) ∧
      G.cyclomaticNumber = 2 ∧
      (G.induce ({0}ᶜ : Set (Fin 4))).cyclomaticNumber = 1 ∧
      ¬ ((G.induce ({0}ᶜ : Set (Fin 4))).cyclomaticNumber + 2 ≤ G.cyclomaticNumber) := by
  classical
  let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}
  have hConn : G.Connected := Connected.mk fun u v ↦
    have hr : ∀ w : Fin 4, G.Reachable 0 w := fun w ↦ by
      fin_cases w <;> first | exact .refl 0 | exact (by decide : G.Adj 0 1).reachable |
        exact (by decide : G.Adj 0 2).reachable |
        exact (by decide : G.Adj 0 1).reachable.trans (by decide : G.Adj 1 3).reachable
    (hr u).symm.trans (hr v)
  let c₁ : G.Walk 0 0 := .cons (by decide : G.Adj 0 1)
    (.cons (by decide : G.Adj 1 2) (.cons (by decide : G.Adj 2 0) .nil))
  let c₂ : G.Walk 0 0 := .cons (by decide : G.Adj 0 1) (.cons (by decide : G.Adj 1 3)
    (.cons (by decide : G.Adj 3 2) (.cons (by decide : G.Adj 2 0) .nil)))
  have hc₁ : c₁.IsCycle :=
    (Walk.cons_isCycle_iff _ _).mpr ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩
  have hc₂ : c₂.IsCycle :=
    (Walk.cons_isCycle_iff _ _).mpr ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩
  have hne : SimpleCycle.ofWalk c₁ hc₁ ≠ SimpleCycle.ofWalk c₂ hc₂ := fun h ↦ by
    have hm : s(1, 2) ∈ (SimpleCycle.ofWalk c₁ hc₁).edges := by simp [c₁]
    rw [h] at hm; simp [c₂] at hm
  have hcG : G.cyclomaticNumber = 2 := by
    have h1 := hConn.cyclomaticNumber_eq
    rwa [show G.edgeFinset.card = 5 by decide, Fintype.card_fin] at h1
  let hiso : G.induce ({0}ᶜ : Set (Fin 4)) ≃g completeGraph (Fin 3) :=
    ⟨⟨fun ⟨x, hx⟩ ↦ x.pred hx, fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩,
      fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.succ_pred x hx), fun i ↦ Fin.pred_succ i⟩, by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have h03 : s(a, b) ≠ s((0 : Fin 4), 3) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp at ha hb
      simpa [G, deleteEdges_adj, h03] using (not_congr ⟨fun h ↦ by
        rw [← Fin.succ_pred a ha, ← Fin.succ_pred b hb, h], fun h ↦ by subst h; rfl⟩)⟩
  have hcH : (G.induce ({0}ᶜ : Set (Fin 4))).cyclomaticNumber = 1 :=
    hiso.cyclomaticNumber_eq.trans cyclomaticNumber_completeGraph_fin_three
  refine ⟨⟨0⟩, hConn, ⟨SimpleCycle.ofWalk c₁ hc₁, SimpleCycle.ofWalk c₂ hc₂, hne,
    (SimpleCycle.mem_vertSet_ofWalk_iff _ hc₁).mpr (Walk.start_mem_support _),
    (SimpleCycle.mem_vertSet_ofWalk_iff _ hc₂).mpr (Walk.start_mem_support _)⟩,
    hcG, hcH, by dsimp only [G] at hcG hcH; omega⟩

/-- Structural repair for Lemma 2.6(c): `c(G - x) + 2 ≤ c(G)` when `x` has 3 neighbors in one
component of `G - x`, or 2 vertex-disjoint neighbor pairs each connected in `G - x`. -/
theorem lemma_2_6_c_repaired_structural {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V}
    (h : (∃ y₁ y₂ y₃ : V, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
        G.Adj x y₁ ∧ G.Adj x y₂ ∧ G.Adj x y₃ ∧
        ∀ (h₁ : y₁ ∈ ({x}ᶜ : Set V)) (h₂ : y₂ ∈ ({x}ᶜ : Set V)) (h₃ : y₃ ∈ ({x}ᶜ : Set V)),
          (G.induce ({x}ᶜ : Set V)).Reachable ⟨y₁, h₁⟩ ⟨y₃, h₃⟩ ∧
          (G.induce ({x}ᶜ : Set V)).Reachable ⟨y₂, h₂⟩ ⟨y₃, h₃⟩) ∨
      (∃ y₁ y₂ z₁ z₂ : V, y₁ ≠ y₂ ∧ z₁ ≠ z₂ ∧
        y₁ ≠ z₁ ∧ y₁ ≠ z₂ ∧ y₂ ≠ z₁ ∧ y₂ ≠ z₂ ∧
        G.Adj x y₁ ∧ G.Adj x y₂ ∧ G.Adj x z₁ ∧ G.Adj x z₂ ∧
        ∀ (hy₁ : y₁ ∈ ({x}ᶜ : Set V)) (hy₂ : y₂ ∈ ({x}ᶜ : Set V))
          (hz₁ : z₁ ∈ ({x}ᶜ : Set V)) (hz₂ : z₂ ∈ ({x}ᶜ : Set V)),
          (G.induce ({x}ᶜ : Set V)).Reachable ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ∧
          (G.induce ({x}ᶜ : Set V)).Reachable ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩)) :
    (G.induce ({x}ᶜ : Set V)).cyclomaticNumber + 2 ≤ G.cyclomaticNumber := by
  have hpair : ∀ {a b : V}, G.Adj x a → G.Adj x b → {a, b} ⊆ G.neighborFinset x := fun ha hb ↦
    Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset x _).mpr ha,
      Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset x _).mpr hb)⟩
  rcases h with ⟨y₁, y₂, y₃, h12, h13, h23, ha1, ha2, ha3, hr⟩ |
      ⟨y₁, y₂, z₁, z₂, h12, hz12, hyz11, hyz12, hyz21, hyz22, hay1, hay2, haz1, haz2, hr⟩
  · have := Finset.card_pair h12; have := cyclomaticNumber_induce_compl_add_le_of_deleted_neighbors
      G {y₁, y₂} (hpair ha1 ha2) fun d hd ↦ ⟨y₃, (G.mem_neighborFinset x _).mpr ha3,
        by simp [h13.symm, h23.symm], fun hdx _ ↦ by
          rcases Finset.mem_insert.mp hd with rfl | h
          · exact (hr hdx ha2.ne.symm ha3.ne.symm).1
          · obtain rfl := Finset.mem_singleton.mp h; exact (hr ha1.ne.symm hdx ha3.ne.symm).2⟩
    omega
  · have := Finset.card_pair hyz11
    have := cyclomaticNumber_induce_compl_add_le_of_deleted_neighbors G {y₁, z₁}
      (hpair hay1 haz1) fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | h
        · exact ⟨y₂, (G.mem_neighborFinset x _).mpr hay2, by simp [h12.symm, hyz21],
            fun hdx hy2 ↦ (hr hdx hy2 haz1.ne.symm haz2.ne.symm).1⟩
        · obtain rfl := Finset.mem_singleton.mp h
          exact ⟨z₂, (G.mem_neighborFinset x _).mpr haz2, by simp [hyz12.symm, hz12.symm],
            fun hdx hz2 ↦ (hr hay1.ne.symm hay2.ne.symm hdx hz2).2⟩
    omega

/-- Sharp repair for Lemma 2.6(c): two cycles meeting at `x` sharing no edge at `x` yield
`c(G - x) + 2 ≤ c(G)`. -/
theorem lemma_2_6_c_repaired {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} {C₁ C₂ : SimpleCycle G}
    (hx₁ : x ∈ C₁.vertSet) (hx₂ : x ∈ C₂.vertSet)
    (hdisj_x : ∀ e, x ∈ e → e ∈ C₁.edges → e ∉ C₂.edges) :
    (G.induce ({x}ᶜ : Set V)).cyclomaticNumber + 2 ≤ G.cyclomaticNumber := by
  obtain ⟨y₁, y₂, h12, hay1, hay2, hey1, hey2, hry⟩ :=
    exists_cycle_neighbors_reachable_induce C₁ hx₁
  obtain ⟨z₁, z₂, hz12, haz1, haz2, hez1, hez2, hrz⟩ :=
    exists_cycle_neighbors_reachable_induce C₂ hx₂
  have hneq : ∀ {y z : V}, s(x, y) ∈ C₁.edges → s(x, z) ∈ C₂.edges → y ≠ z :=
    fun hy hz h ↦ hdisj_x s(x, _) (Sym2.mem_mk_left _ _) hy (h ▸ hz)
  exact lemma_2_6_c_repaired_structural G (Or.inr ⟨y₁, y₂, z₁, z₂, h12, hz12, hneq hey1 hez1,
    hneq hey1 hez2, hneq hey2 hez1, hneq hey2 hez2, hay1, hay2, haz1, haz2,
    fun _ _ _ _ ↦ ⟨hry _ _, hrz _ _⟩⟩)

private lemma cycle_incident_edge_eq_or_eq {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {w : V} {e₁ e₂ e : Sym2 V} (hne : e₁ ≠ e₂)
    (he₁ : e₁ ∈ C.edges) (hw₁ : w ∈ e₁) (he₂ : e₂ ∈ C.edges) (hw₂ : w ∈ e₂)
    (he : e ∈ C.edges) (hw : w ∈ e) : e = e₁ ∨ e = e₂ := by
  classical
  have hfilt := Finset.eq_of_subset_of_card_le (s := ({e₁, e₂} : Finset (Sym2 V)))
    (t := C.edges.filter (w ∈ ·)) (fun _ hx ↦ (Finset.mem_insert.mp hx).elim
      (fun h ↦ Finset.mem_filter.mpr ⟨h ▸ he₁, h ▸ hw₁⟩) fun h ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_singleton.mp h ▸ he₂, Finset.mem_singleton.mp h ▸ hw₂⟩)
    (by rw [Finset.card_pair hne, C.card_edges_incident_of_mem ⟨e₁, he₁, hw₁⟩])
  simpa using (hfilt ▸ Finset.mem_filter.mpr ⟨he, hw⟩ : e ∈ ({e₁, e₂} : Finset (Sym2 V)))

private lemma exists_edge_sdiff_of_ne_of_not_disjoint {V : Type*}
    {G : SimpleGraph V} {C₁ C₂ : SimpleCycle G} (hne : C₁ ≠ C₂)
    {v₀ : V} (hv₀1 : v₀ ∈ C₁.vertSet) (hv₀2 : v₀ ∈ C₂.vertSet) :
    ∃ e₀ ∈ C₂.edges, e₀ ∉ C₁.edges := by
  classical
  by_contra hsub; push Not at hsub
  have hfilt : ∀ v ∈ C₂.vertSet, C₂.edges.filter (v ∈ ·) = C₁.edges.filter (v ∈ ·) := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := C₂.mem_vertSet_iff.mp hv
    exact Finset.eq_of_subset_of_card_le (fun _ hx ↦ Finset.mem_filter.mpr
      ⟨hsub _ (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) (by
        rw [C₁.card_edges_incident_of_mem ⟨e, hsub e he, hve⟩,
          C₂.card_edges_incident_of_mem ⟨e, he, hve⟩])
  obtain ⟨c₁, hc₁, rfl⟩ := exists_cycle_walk_start_eq C₁ hv₀1
  have hstay : ∀ i ≤ c₁.length, c₁.getVert i ∈ C₂.vertSet := fun i hi ↦ by
    induction i with
    | zero => simpa [c₁.getVert_zero] using hv₀2
    | succ j ih =>
      have hf := hfilt _ (ih (by omega)) ▸ (Finset.mem_filter.mpr
        ⟨(SimpleCycle.mem_edges_ofWalk_iff c₁ hc₁ _).mpr (mem_edges_getVert_succ c₁ (by omega)),
          Sym2.mem_mk_left _ _⟩ : s(c₁.getVert j, c₁.getVert (j + 1)) ∈
          (SimpleCycle.ofWalk c₁ hc₁).edges.filter (c₁.getVert j ∈ ·))
      exact C₂.mem_vertSet_iff.mpr ⟨_, (Finset.mem_filter.mp hf).1, Sym2.mem_mk_right _ _⟩
  refine hne (SimpleCycle.ext (Finset.Subset.antisymm (fun e he ↦ ?_) hsub))
  obtain ⟨i, hi, rfl⟩ := exists_lt_length_getVert_edge_eq c₁
    ((SimpleCycle.mem_edges_ofWalk_iff c₁ hc₁ _).mp he)
  exact (Finset.mem_filter.mp (hfilt _ (hstay i hi.le) ▸ (Finset.mem_filter.mpr
    ⟨he, Sym2.mem_mk_left _ _⟩ : s(c₁.getVert i, c₁.getVert (i + 1)) ∈
      (SimpleCycle.ofWalk c₁ hc₁).edges.filter (c₁.getVert i ∈ ·)))).1

/-- **Theta-Branch Rescue**: if `C₁ ≠ C₂` share a vertex, some `w ∈ C₁.vertSet` satisfies
`c(G - w) + 2 ≤ c(G)`. -/
theorem exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : SimpleCycle G} (hne : C₁ ≠ C₂) (hnd : ¬ Disjoint C₁.vertSet C₂.vertSet) :
    ∃ w ∈ C₁.vertSet, (G.induce ({w}ᶜ : Set V)).cyclomaticNumber + 2 ≤ G.cyclomaticNumber := by
  classical
  obtain ⟨v₀, hv₀1, hv₀2⟩ := Set.not_disjoint_iff.mp hnd
  obtain ⟨e₀, he₀2, he₀1⟩ := exists_edge_sdiff_of_ne_of_not_disjoint hne hv₀1 hv₀2
  obtain ⟨c₂, hc₂, rfl⟩ := exists_cycle_walk_start_eq C₂ hv₀2
  obtain ⟨k, hk, hek⟩ := exists_lt_length_getVert_edge_eq c₂
    ((SimpleCycle.mem_edges_ofWalk_iff c₂ hc₂ _).mp he₀2)
  let S₁ := (Finset.range (k + 1)).filter fun i ↦ c₂.getVert i ∈ C₁.vertSet
  let S₂ := (Finset.Icc (k + 1) c₂.length).filter fun i ↦ c₂.getVert i ∈ C₁.vertSet
  have hS₁ : S₁.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), by simpa [c₂.getVert_zero] using hv₀1⟩⟩
  have hS₂ : S₂.Nonempty := ⟨c₂.length, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa [c₂.getVert_length] using hv₀1⟩⟩
  let i₁ := S₁.max' hS₁; let i₂ := S₂.min' hS₂
  obtain ⟨hi₁_mem, hw₁_C1⟩ := Finset.mem_filter.mp (S₁.max'_mem hS₁)
  obtain ⟨hi₂_mem, hw₂_C1⟩ := Finset.mem_filter.mp (S₂.min'_mem hS₂)
  have hi₁_le : i₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁_mem)
  have ⟨hi₂_ge, hi₂_le⟩ := Finset.mem_Icc.mp hi₂_mem
  have hmid_out : ∀ t, i₁ < t → t < i₂ → c₂.getVert t ∉ C₁.vertSet := fun t ht1 ht2 hmem ↦ by
    by_cases htk : t ≤ k
    · have := S₁.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩); omega
    · have := S₂.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmem⟩)
      omega
  have he_i1_not : s(c₂.getVert i₁, c₂.getVert (i₁ + 1)) ∉ C₁.edges := if hik : i₁ = k then
    by rwa [hik, hek] else fun hm ↦ hmid_out (i₁ + 1) (by omega) (by omega)
      (C₁.mem_vertSet_iff.mpr ⟨_, hm, Sym2.mem_mk_right _ _⟩)
  have he_i2_not : s(c₂.getVert (i₂ - 1), c₂.getVert i₂) ∉ C₁.edges := if hik : i₂ = k + 1 then
    by rwa [show i₂ - 1 = k by omega, hik, hek] else fun hm ↦ hmid_out (i₂ - 1) (by omega)
      (by omega) (C₁.mem_vertSet_iff.mpr ⟨_, hm, Sym2.mem_mk_left _ _⟩)
  by_cases heqw : c₂.getVert i₁ = c₂.getVert i₂
  · have hi2_eq : i₂ = c₂.length := by_contra fun _ ↦ by
      have := eq_of_isCycle_getVert_eq hc₂ (by omega) (by omega) heqw; omega
    have hi1_eq : i₁ = 0 := eq_of_isCycle_getVert_eq hc₂ (by omega) (Nat.zero_le _)
      (heqw.trans (by rw [hi2_eq, c₂.getVert_length, c₂.getVert_zero]))
    refine ⟨v₀, hv₀1, lemma_2_6_c_repaired G hv₀1 hv₀2 fun e hve he1 he2 ↦ ?_⟩
    have hlen2 : 3 ≤ c₂.length := three_le_length_of_isCycle hc₂
    let e₁ := s(c₂.getVert 0, c₂.getVert 1)
    let e₂ := s(c₂.getVert (c₂.length - 1), c₂.getVert c₂.length)
    have he12_ne : e₁ ≠ e₂ := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨_, h1⟩ <;>
        [have := eq_of_isCycle_getVert_eq hc₂ (Nat.zero_le _) le_rfl h0;
         have := eq_of_isCycle_getVert_eq hc₂ (by omega) le_rfl h1] <;> omega
    have he2_edges : e₂ ∈ (SimpleCycle.ofWalk c₂ hc₂).edges :=
      (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr (by
        simpa [e₂, show c₂.length - 1 + 1 = c₂.length by omega] using
          mem_edges_getVert_succ c₂ (i := c₂.length - 1) (by omega))
    rcases cycle_incident_edge_eq_or_eq he12_ne ((SimpleCycle.mem_edges_ofWalk_iff c₂ hc₂ _).mpr
        (mem_edges_getVert_succ c₂ (by omega))) (by simp [e₁, c₂.getVert_zero]) he2_edges
        (by simp [e₂, c₂.getVert_length]) he2 hve with rfl | rfl
    · rw [hi1_eq] at he_i1_not; exact he_i1_not (by simpa [e₁] using he1)
    · rw [hi2_eq] at he_i2_not; exact he_i2_not (by simpa [e₂] using he1)
  · set w₁ := c₂.getVert i₁; set w₂ := c₂.getVert i₂; set b := c₂.getVert (i₁ + 1)
    obtain ⟨a₁, a₂, ha12, hadj1, hadj2, he_a1, he_a2, hr_a⟩ :=
      exists_cycle_neighbors_reachable_induce C₁ hw₁_C1
    have hbw2 : ∀ (hb : b ∈ ({w₁}ᶜ : Set V)) (hw2 : w₂ ∈ ({w₁}ᶜ : Set V)),
        (G.induce ({w₁}ᶜ : Set V)).Reachable ⟨b, hb⟩ ⟨w₂, hw2⟩ := fun _ _ ↦
      reachable_induce_getVert ({w₁}ᶜ : Set V) c₂ (i := i₁ + 1) (j := i₂) (by omega) hi₂_le
        fun t _ _ htw ↦ if hti2 : t = i₂ then heqw (htw.symm.trans (hti2 ▸ rfl))
          else hmid_out t (by omega) (by omega) (htw ▸ hw₁_C1)
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_cycle_walk_start_eq C₁ hw₁_C1
    obtain ⟨j, hj_le, hj_eq⟩ := exists_getVert_eq_of_mem_support c₁
      ((SimpleCycle.mem_vertSet_ofWalk_iff c₁ hc₁).mp (hc₁_eq.symm ▸ hw₂_C1))
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h0 ↦ heqw (by simpa [h0] using hj_eq)
    have hj_lt : j ≤ c₁.length - 1 :=
      Nat.le_sub_one_of_lt (lt_of_le_of_ne hj_le fun hl ↦ heqw (by simpa [hl] using hj_eq))
    let a₀ := c₁.getVert 1
    have ha₀_edge : s(w₁, a₀) ∈ C₁.edges := by
      rw [← hc₁_eq, SimpleCycle.mem_edges_ofWalk_iff]
      simpa [a₀, c₁.getVert_zero] using mem_edges_getVert_succ c₁ (i := 0) (by omega)
    have ha₀_eq : a₀ = a₁ ∨ a₀ = a₂ := by
      have hne_pair : s(w₁, a₁) ≠ s(w₁, a₂) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact ha12 h; exact hadj1.ne h.symm]
      rcases cycle_incident_edge_eq_or_eq hne_pair he_a1 (Sym2.mem_mk_left _ _) he_a2
          (Sym2.mem_mk_left _ _) ha₀_edge (Sym2.mem_mk_left _ _) with h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> first
          | exact Or.inl h2 | exact Or.inr h2 | exact absurd h1 hadj1.ne | exact absurd h1 hadj2.ne
    have ha₀_w2 : ∀ (ha : a₀ ∈ ({w₁}ᶜ : Set V)) (hw2 : w₂ ∈ ({w₁}ᶜ : Set V)),
        (G.induce ({w₁}ᶜ : Set V)).Reachable ⟨a₀, ha⟩ ⟨w₂, hw2⟩ := fun _ _ ↦ by
      simpa [a₀, hj_eq] using reachable_induce_getVert ({w₁}ᶜ : Set V) c₁ (i := 1) (j := j)
        hj_pos (by omega) fun t ht1 ht2 htw ↦ by
          have := eq_of_isCycle_getVert_eq hc₁ (Nat.zero_le _) (by omega)
            (c₁.getVert_zero.trans htw.symm); omega
    refine ⟨w₁, hw₁_C1, lemma_2_6_c_repaired_structural G (Or.inl ⟨a₁, a₂, b, ha12,
      fun h ↦ he_i1_not (h ▸ he_a1), fun h ↦ he_i1_not (h ▸ he_a2), hadj1, hadj2,
      c₂.adj_getVert_succ (by omega), fun h1 h2 hb ↦ ?_⟩)⟩
    have ha₀_c : a₀ ∈ ({w₁}ᶜ : Set V) :=
      fun h ↦ G.ne_of_adj (G.mem_edgeSet.mp (C₁.edges_subset_edgeSet (h ▸ ha₀_edge))) rfl
    have hb_a0 := (hbw2 hb (Ne.symm heqw)).trans (ha₀_w2 ha₀_c (Ne.symm heqw)).symm
    rcases ha₀_eq with rfl | rfl
    · exact ⟨hb_a0.symm, (hr_a h1 h2).symm.trans hb_a0.symm⟩
    · exact ⟨(hr_a h1 h2).trans hb_a0.symm, hb_a0.symm⟩

end VertexDeletionCyclomatic

end Papers.arxiv_2108_01443

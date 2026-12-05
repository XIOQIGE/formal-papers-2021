module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Mattiolo, Giuseppe Mazzuoccolo,
   Vahan Mkrtchyan, "On sublinear approximations for the Petersen coloring conjecture",
   arXiv:2104.09241 (v1), https://arxiv.org/abs/2104.09241. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09241.Basic
public import Papers.arxiv_2104_09241.CyclicConstructions
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Forest
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Cyclic $4$-Edge-Connectivity and the Two-Edge Cyclic Join of Cubic Multigraphs

This module formalizes cyclically $k$-edge-connected multigraphs, the cut-size structure of
cyclically $4$-edge-connected loopless cubic multigraphs, the cyclic join of $t$ copies of
$G - e_1 - e_2$ along two independent edges $e_1 = ab$ and $e_2 = cd$, and the preservation of
cyclic $4$-edge-connectivity under this construction, from Section 2 of Mattiolo, Mazzuoccolo, and
Mkrtchyan, *On sublinear approximations for the Petersen coloring conjecture*
(`arXiv:2104.09241v1`), under standard Lean axioms on the canonical multigraph carrier
`Graph α β`:

1. **Cycle containment and cyclic $k$-edge-connectivity**:
   `ContainsCycle G` ($\neg\mathrm{IsForest}(G)$), characterizations via cycle walks and
   non-bridge edges, the forest edge-bound criterion
   `containsCycle_of_ncard_vertexSet_le_ncard_edgeSet`, and `IsCyclicallyEdgeConnected G k`
   (connectedness together with $|E(U, V(G) \setminus U)| \ge k$ for every cycle-separating vertex
   cut $U \subseteq V(G)$), along with its edge-deletion characterization.
2. **Degree-cut identity and structure of cyclically $4$-edge-connected cubic multigraphs**:
   the degree-cut identity $k |U| = 2 |E(G[U])| + |\partial_G(U)|$ for any finite loopless
   $k$-regular multigraph
   (`two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_isRegularOfDegree`), its cubic
   specialization $3 |U| = 2 |E(G[U])| + |\partial_G(U)|$, the cut-size classification for
   cyclically $4$-edge-connected loopless cubic multigraphs
   (`ncard_edgeCut_eq_three_of_ncard_eq_one`, `four_le_ncard_edgeCut_of_two_le_of_two_le`),
   $3$-edge-connectivity (`isEdgeConnected_three_of_cyclicallyFourEdgeConnected`), simplicity for
   $|V(G)| \ge 4$ (`simple_of_cyclicallyFourEdgeConnected`), and existence of a path of length $3$
   whose end-edges are independent (`exists_path_length_three_of_cyclicallyFourEdgeConnected`).
3. **Cyclic join of $t$ copies of $G - e_1 - e_2$ and preservation of cyclic
   $4$-edge-connectivity**:
   the cyclic two-edge join multigraph `cyclicTwoEdgeJoin t G e₁ e₂ a b c d`, its looplessness,
   vertex count $|V(H)| = t |V(G)|$, cubic regularity, and the proof that when $G$ is a finite
   loopless cyclically $4$-edge-connected cubic multigraph, $e_1, e_2$ are two independent edges,
   and $t \ge 2$, the cyclic join $H$ is cyclically $4$-edge-connected
   (`isCyclicallyEdgeConnected_four_cyclicTwoEdgeJoin`).

## Main declarations

* `Papers.arxiv_2104_09241.ContainsCycle`,
  `Papers.arxiv_2104_09241.containsCycle_iff_exists_isCycle`,
  `Papers.arxiv_2104_09241.containsCycle_iff_exists_not_isBridge`,
  `Papers.arxiv_2104_09241.containsCycle_of_ncard_vertexSet_le_ncard_edgeSet`: cycle containment
  in multigraphs.
* `Papers.arxiv_2104_09241.IsCyclicallyEdgeConnected`,
  `Papers.arxiv_2104_09241.isCyclicallyEdgeConnected_iff_ncard`,
  `Papers.arxiv_2104_09241.IsCyclicallyEdgeConnected.not_containsCycle_induce_deleteEdges`:
  cyclic $k$-edge-connectivity and its edge-deletion characterization.
* `Papers.arxiv_2104_09241.two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_isRegularOfDegree`,
  `Papers.arxiv_2104_09241.two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_cubic`,
  `Papers.arxiv_2104_09241.four_le_ncard_edgeCut_of_two_le_of_two_le`,
  `Papers.arxiv_2104_09241.isEdgeConnected_three_of_cyclicallyFourEdgeConnected`,
  `Papers.arxiv_2104_09241.simple_of_cyclicallyFourEdgeConnected`,
  `Papers.arxiv_2104_09241.exists_path_length_three_of_cyclicallyFourEdgeConnected`:
  degree-cut identity and structural properties of cyclically $4$-edge-connected cubic multigraphs.
* `Papers.arxiv_2104_09241.cyclicTwoEdgeJoin`,
  `Papers.arxiv_2104_09241.loopless_cyclicTwoEdgeJoin`,
  `Papers.arxiv_2104_09241.ncard_vertexSet_cyclicTwoEdgeJoin`,
  `Papers.arxiv_2104_09241.isRegularOfDegree_three_cyclicTwoEdgeJoin`,
  `Papers.arxiv_2104_09241.isCyclicallyEdgeConnected_four_cyclicTwoEdgeJoin`:
  the cyclic join of $t$ copies of $G - e_1 - e_2$ and preservation of cyclic
  $4$-edge-connectivity.

## Source correspondence

Corresponds to Section 2 of `arXivversion.tex`:

* Section 1, line 262 and Table 1 (``) — `ContainsCycle`,
  `IsCyclicallyEdgeConnected`.
* Section 2, lines 355--470 and Figure 1 (``) —
  `cyclicTwoEdgeJoin`, `loopless_cyclicTwoEdgeJoin`, `ncard_vertexSet_cyclicTwoEdgeJoin`,
  `isRegularOfDegree_three_cyclicTwoEdgeJoin`.
* Proposition 2 (``, lines 473--475) —
  `isCyclicallyEdgeConnected_four_cyclicTwoEdgeJoin`.
* Section 2, lines 479--491 (existence of a path of length three in a cyclically
  $4$-edge-connected cubic graph) — `simple_of_cyclicallyFourEdgeConnected`,
  `exists_path_length_three_of_cyclicallyFourEdgeConnected`.

## Formalization Notes

None.
-/

public section

open scoped Graph symmDiff

namespace Papers.arxiv_2104_09241

universe u v

variable {α : Type u} {β : Type v}

/-! ### Part 1: Cycle containment and cyclic $k$-edge-connectivity -/

/-- A multigraph `G` **contains a cycle** if it is not a forest ($\neg\mathrm{IsForest}(G)$). -/
def ContainsCycle (G : Graph α β) : Prop := ¬ G.IsForest

/-- Definitional expansion of `ContainsCycle`. -/
theorem containsCycle_def (G : Graph α β) : ContainsCycle G = ¬ G.IsForest := by rfl

/-- Characterization of `ContainsCycle G`. -/
@[simp, grind =]
theorem containsCycle_iff {G : Graph α β} : ContainsCycle G ↔ ¬ G.IsForest := Iff.rfl

/-- A multigraph `G` contains a cycle if and only if there exists a closed walk in `G` that is a
cycle. -/
theorem containsCycle_iff_exists_isCycle {G : Graph α β} :
    ContainsCycle G ↔ ∃ u : α, ∃ p : G.Walk u u, p.IsCycle := by
  rw [containsCycle_iff, Graph.isForest_def]
  push Not
  rfl

/-- A multigraph `G` contains a cycle if and only if some actual edge of `G` is not a bridge. -/
theorem containsCycle_iff_exists_not_isBridge {G : Graph α β} :
    ContainsCycle G ↔ ∃ e ∈ E(G), ¬ G.IsBridge e := by
  rw [containsCycle_iff, Graph.isForest_iff_forall_isBridge]
  push Not
  rfl

/-- Cycle containment is monotone along subgraph inclusions. -/
theorem ContainsCycle.mono {G H : Graph α β} (hGH : G ≤ H) (hG : ContainsCycle G) :
    ContainsCycle H :=
  fun hH ↦ hG (hH.anti hGH)

/-- A multigraph containing a cycle has at least one actual edge. -/
theorem ContainsCycle.nonempty_edgeSet {G : Graph α β} (hG : ContainsCycle G) :
    E(G).Nonempty := by
  obtain ⟨e, he, _⟩ := containsCycle_iff_exists_not_isBridge.mp hG
  exact ⟨e, he⟩

/-- A multigraph containing a cycle has at least one actual vertex. -/
theorem ContainsCycle.nonempty_vertexSet {G : Graph α β} (hG : ContainsCycle G) :
    V(G).Nonempty := by
  obtain ⟨e, he⟩ := hG.nonempty_edgeSet
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ⟨x, hxy.left_mem⟩

/-- In a loopless multigraph `G`, if the induced subgraph `G.induce U` contains a cycle, then `U`
contains at least two distinct vertices. -/
theorem ContainsCycle.exists_ne_mem_of_induce {G : Graph α β} [G.Loopless] {U : Set α}
    (h : ContainsCycle (G.induce U)) : ∃ x ∈ U, ∃ y ∈ U, x ≠ y := by
  obtain ⟨e, he⟩ := h.nonempty_edgeSet
  obtain ⟨x, y, hxy⟩ := (G.induce U).exists_isLink_of_mem_edgeSet he
  rw [Graph.induce_isLink] at hxy
  exact ⟨x, hxy.2.1, y, hxy.2.2, hxy.1.ne⟩

/-- In a loopless multigraph `G`, if `U` is finite and `G.induce U` contains a cycle, then
`2 ≤ U.ncard`. -/
theorem ContainsCycle.two_le_ncard_of_induce {G : Graph α β} [G.Loopless] {U : Set α}
    (hfin : U.Finite) (h : ContainsCycle (G.induce U)) : 2 ≤ U.ncard := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_ne_mem_of_induce
  have hsub : ({x, y} : Set α) ⊆ U := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · exact (Set.mem_singleton_iff.mp hz) ▸ hy
  have hpair : ({x, y} : Set α).ncard = 2 := Set.ncard_pair hxy
  exact hpair ▸ Set.ncard_le_ncard hsub hfin

/-- Every finite forest with at least one actual vertex has strictly fewer actual edges than actual
vertices. -/
theorem ncard_edgeSet_lt_ncard_vertexSet_of_isForest {H : Graph α β} [Finite V(H)]
    (hF : H.IsForest) (hV : V(H).Nonempty) : E(H).ncard < V(H).ncard := by
  have hsub : E(H) ⊆ H.bridgeSet := fun e he ↦ H.mem_bridgeSet.mpr (hF.isBridge he)
  have hcount := H.componentCount_deleteEdges_of_subset_bridgeSet hsub
  have : Finite V(H.deleteEdges E(H)) := by rwa [Graph.vertexSet_deleteEdges]
  have hle := (H.deleteEdges E(H)).componentCount_le_ncard_vertexSet
  rw [Graph.vertexSet_deleteEdges] at hle
  have hpos : H.componentCount ≠ 0 := by
    rw [Ne, Graph.componentCount_eq_zero_iff]
    exact hV.ne_empty
  omega

/-- Any finite nonempty multigraph `H` satisfying `V(H).ncard ≤ E(H).ncard` contains a cycle. -/
theorem containsCycle_of_ncard_vertexSet_le_ncard_edgeSet {H : Graph α β} [Finite V(H)]
    (hV : V(H).Nonempty) (hVE : V(H).ncard ≤ E(H).ncard) : ContainsCycle H := by
  intro hF
  have hlt := ncard_edgeSet_lt_ncard_vertexSet_of_isForest hF hV
  omega

/-- A multigraph `G` is **cyclically $k$-edge-connected** if `G` is connected and every vertex cut
`U ⊆ V(G)` for which both `G.induce U` and `G.induce (V(G) \ U)` contain cycles has edge cut of
extended cardinality at least `k`. -/
def IsCyclicallyEdgeConnected (G : Graph α β) (k : ℕ) : Prop :=
  G.Connected ∧
    ∀ U ⊆ V(G), ContainsCycle (G.induce U) → ContainsCycle (G.induce (V(G) \ U)) →
      (k : ℕ∞) ≤ (G.edgeCut U).encard

/-- Definitional expansion of `IsCyclicallyEdgeConnected`. -/
theorem isCyclicallyEdgeConnected_def (G : Graph α β) (k : ℕ) :
    IsCyclicallyEdgeConnected G k =
      (G.Connected ∧
        ∀ U ⊆ V(G), ContainsCycle (G.induce U) → ContainsCycle (G.induce (V(G) \ U)) →
          (k : ℕ∞) ≤ (G.edgeCut U).encard) := by rfl

/-- Characterization of `IsCyclicallyEdgeConnected G k`. -/
@[simp, grind =]
theorem isCyclicallyEdgeConnected_iff {G : Graph α β} {k : ℕ} :
    IsCyclicallyEdgeConnected G k ↔
      G.Connected ∧
        ∀ U ⊆ V(G), ContainsCycle (G.induce U) → ContainsCycle (G.induce (V(G) \ U)) →
          (k : ℕ∞) ≤ (G.edgeCut U).encard := Iff.rfl

/-- A cyclically $k$-edge-connected multigraph is connected. -/
theorem IsCyclicallyEdgeConnected.connected {G : Graph α β} {k : ℕ}
    (h : IsCyclicallyEdgeConnected G k) : G.Connected := h.1

/-- The cycle-separating cut bound of a cyclically $k$-edge-connected multigraph. -/
theorem IsCyclicallyEdgeConnected.le_encard_edgeCut {G : Graph α β} {k : ℕ}
    (h : IsCyclicallyEdgeConnected G k) {U : Set α} (hU : U ⊆ V(G))
    (h₁ : ContainsCycle (G.induce U)) (h₂ : ContainsCycle (G.induce (V(G) \ U))) :
    (k : ℕ∞) ≤ (G.edgeCut U).encard :=
  h.2 U hU h₁ h₂

/-- Cyclic edge-connectivity at a smaller threshold follows from cyclic edge-connectivity at a
larger threshold. -/
theorem IsCyclicallyEdgeConnected.anti {G : Graph α β} {k l : ℕ} (hkl : k ≤ l)
    (h : IsCyclicallyEdgeConnected G l) : IsCyclicallyEdgeConnected G k :=
  ⟨h.1, fun U hU h₁ h₂ ↦ (Nat.cast_le.mpr hkl).trans (h.2 U hU h₁ h₂)⟩

/-- When `G` has finitely many actual edges, cyclic $k$-edge-connectivity is characterized by
`k ≤ (G.edgeCut U).ncard` for every cycle-separating cut `U ⊆ V(G)`. -/
theorem isCyclicallyEdgeConnected_iff_ncard {G : Graph α β} [Finite E(G)] {k : ℕ} :
    IsCyclicallyEdgeConnected G k ↔
      G.Connected ∧
        ∀ U ⊆ V(G), ContainsCycle (G.induce U) → ContainsCycle (G.induce (V(G) \ U)) →
          k ≤ (G.edgeCut U).ncard := by
  rw [isCyclicallyEdgeConnected_iff]
  refine and_congr_right' (forall₂_congr fun U _ ↦ forall₂_congr fun _ _ ↦ ?_)
  have hfin : (G.edgeCut U).Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  rw [← hfin.cast_ncard_eq, Nat.cast_le]

/-- In a cyclically $k$-edge-connected multigraph with finitely many edges, every cycle-separating
cut `U ⊆ V(G)` satisfies `k ≤ (G.edgeCut U).ncard`. -/
theorem IsCyclicallyEdgeConnected.le_ncard_edgeCut {G : Graph α β} [Finite E(G)] {k : ℕ}
    (h : IsCyclicallyEdgeConnected G k) {U : Set α} (hU : U ⊆ V(G))
    (h₁ : ContainsCycle (G.induce U)) (h₂ : ContainsCycle (G.induce (V(G) \ U))) :
    k ≤ (G.edgeCut U).ncard :=
  (isCyclicallyEdgeConnected_iff_ncard.mp h).2 U hU h₁ h₂

/-- Edge-deletion characterization of cyclic $k$-edge-connectivity: deleting a set `F` of fewer
than `k` edges cannot separate `G` along a cut `G.edgeCut U ⊆ F` into two sides that both contain
cycles. -/
theorem IsCyclicallyEdgeConnected.not_containsCycle_induce_deleteEdges {G : Graph α β} {k : ℕ}
    (h : IsCyclicallyEdgeConnected G k) {F : Set β} (hF : F.encard < k) {U : Set α}
    (hU : U ⊆ V(G)) (hcut : G.edgeCut U ⊆ F) :
    ¬ (ContainsCycle ((G.deleteEdges F).induce U) ∧
        ContainsCycle ((G.deleteEdges F).induce (V(G) \ U))) := by
  rintro ⟨h₁, h₂⟩
  have hle₁ : (G.deleteEdges F).induce U ≤ G.induce U :=
    ⟨by simp, fun _ _ _ hxy ↦ ⟨hxy.1.1, hxy.2.1, hxy.2.2⟩⟩
  have hle₂ : (G.deleteEdges F).induce (V(G) \ U) ≤ G.induce (V(G) \ U) :=
    ⟨by simp, fun _ _ _ hxy ↦ ⟨hxy.1.1, hxy.2.1, hxy.2.2⟩⟩
  have hge := h.le_encard_edgeCut hU (h₁.mono hle₁) (h₂.mono hle₂)
  exact (hge.trans (Set.encard_le_encard hcut)).not_gt hF

/-! ### Part 2: Degree-cut identity and structure of cyclically $4$-edge-connected cubic graphs -/

/-- If `X ⊆ Y` and `X ≠ Y`, then `Y \ X` is nonempty. -/
private theorem nonempty_sdiff_of_subset_of_ne {γ : Type*} {X Y : Set γ}
    (hXY : X ⊆ Y) (hne : X ≠ Y) : (Y \ X).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  refine hne (Set.Subset.antisymm hXY fun y hy ↦ by_contra fun hyX ↦ ?_)
  exact Set.eq_empty_iff_forall_notMem.mp h y ⟨hy, hyX⟩

/-- An induced subgraph of a loopless multigraph is loopless. -/
private local instance instLooplessInduce (G : Graph α β) [G.Loopless] (U : Set α) :
    (G.induce U).Loopless where
  not_isLoopAt e x h := G.not_isLoopAt e x h.1

/-- In a loopless multigraph, the edge cut of a singleton `{a}` is the incidence set of `a`. -/
theorem edgeCut_singleton_of_loopless (G : Graph α β) [G.Loopless] (a : α) :
    G.edgeCut {a} = G.incidenceSet a := by
  ext e
  simp only [Graph.mem_edgeCut_iff, Set.mem_singleton_iff, Graph.mem_incidenceSet, Graph.Inc]
  refine ⟨fun ⟨u, v, h, hu, _⟩ ↦ ⟨v, hu ▸ h⟩, fun ⟨v, h⟩ ↦ ⟨a, v, h, rfl, h.ne.symm⟩⟩

/-- In a loopless multigraph, when `a ∉ U`, the edges added to `G.induce U` upon inserting `a` are
precisely the edges belonging to both `G.edgeCut U` and `G.edgeCut {a}`. -/
private theorem edgeSet_induce_insert_sdiff_of_loopless (G : Graph α β) [G.Loopless]
    {U : Set α} {a : α} (ha : a ∉ U) :
    E(G.induce (insert a U)) \ E(G.induce U) = G.edgeCut U ∩ G.edgeCut {a} := by
  ext e
  simp only [Set.mem_sdiff, Graph.edgeSet_induce, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_inter_iff, Graph.mem_edgeCut_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, y, hxy, hx, hy⟩, hnot⟩
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy.ne rfl).elim
    · exact ⟨⟨y, x, hxy.symm, hy, ha⟩, ⟨x, y, hxy, rfl, hxy.ne.symm⟩⟩
    · exact ⟨⟨x, y, hxy, hx, ha⟩, ⟨y, x, hxy.symm, rfl, hxy.ne⟩⟩
    · exact (hnot ⟨x, y, hxy, hx, hy⟩).elim
  · rintro ⟨⟨u, v, huv, huU, hvU⟩, ⟨x, y, hxy, rfl, hyne⟩⟩
    rcases hxy.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ha huU).elim
    · refine ⟨⟨x, y, hxy, Or.inl rfl, Or.inr huU⟩, ?_⟩
      rintro ⟨x', y', h', hx'U, hy'U⟩
      rcases hxy.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha hx'U
      · exact ha hy'U

/-- Cardinality identity for the symmetric difference of two finite sets:
`|(X ∆ Y)| + 2 |X ∩ Y| = |X| + |Y|`. -/
private theorem ncard_symmDiff_add_two_mul_ncard_inter {X Y : Set β}
    (hX : X.Finite) (hY : Y.Finite) :
    (X ∆ Y).ncard + 2 * (X ∩ Y).ncard = X.ncard + Y.ncard := by
  have hsd : X ∆ Y = (X \ Y) ∪ (Y \ X) := rfl
  have hdisj : Disjoint (X \ Y) (Y \ X) := disjoint_sdiff_sdiff
  have h1 := Set.ncard_union_eq hdisj (hX.sdiff) (hY.sdiff)
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard X Y hX
  have h3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard Y X hY
  rw [Set.inter_comm Y X] at h3
  rw [hsd, h1]
  omega

/-- Inserting a vertex `a ∉ U` increases `2 * E(G.induce U).ncard + (G.edgeCut U).ncard` by
`G.incidenceCount a` in any finite-edge loopless multigraph. -/
theorem two_mul_ncard_edgeSet_induce_insert_add_ncard_edgeCut (G : Graph α β)
    [G.Loopless] [Finite E(G)] {U : Set α} {a : α} (ha : a ∉ U) :
    2 * E(G.induce (insert a U)).ncard + (G.edgeCut (insert a U)).ncard =
      2 * E(G.induce U).ncard + (G.edgeCut U).ncard + G.incidenceCount a := by
  have hfinE : ∀ S : Set α, E(G.induce S).Finite :=
    fun S ↦ (Set.toFinite E(G)).subset fun _ ⟨_, _, h, _, _⟩ ↦ h.edge_mem
  have hfinCut : ∀ S : Set α, (G.edgeCut S).Finite :=
    fun S ↦ (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  have hsub : E(G.induce U) ⊆ E(G.induce (insert a U)) :=
    fun _ ⟨x, y, h, hx, hy⟩ ↦ ⟨x, y, h, Set.mem_insert_of_mem a hx, Set.mem_insert_of_mem a hy⟩
  have hind := Set.ncard_sdiff_add_ncard_of_subset hsub (hfinE (insert a U))
  rw [edgeSet_induce_insert_sdiff_of_loopless G ha, edgeCut_singleton_of_loopless] at hind
  have hins : insert a U = U ∆ {a} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_symmDiff, Set.mem_singleton_iff]
    by_cases hxa : x = a
    · subst x; simp [ha]
    · simp [hxa]
  have hcut : G.edgeCut (insert a U) = G.edgeCut U ∆ G.edgeCut {a} := by
    rw [hins, Graph.edgeCut_symmDiff]
  have hsd := ncard_symmDiff_add_two_mul_ncard_inter (hfinCut U) (hfinCut {a})
  rw [← hcut, edgeCut_singleton_of_loopless, ← Graph.incidenceCount_def] at hsd
  omega

/-- **Degree-cut identity for finite loopless regular multigraphs**: in a finite loopless
`k`-regular multigraph `G`, every vertex subset `U ⊆ V(G)` satisfies
`2 * E(G.induce U).ncard + (G.edgeCut U).ncard = k * U.ncard`. -/
theorem two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_isRegularOfDegree {G : Graph α β}
    [G.Loopless] [Finite V(G)] {k : ℕ} (hG : G.IsRegularOfDegree k) {U : Set α} (hU : U ⊆ V(G)) :
    2 * E(G.induce U).ncard + (G.edgeCut U).ncard = k * U.ncard := by
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  have hUfin : U.Finite := (Set.toFinite V(G)).subset hU
  induction U, hUfin using Set.Finite.induction_on with
  | empty =>
    have hE : E(G.induce ∅) = ∅ := by ext e; simp [Graph.edgeSet_induce]
    have hC : G.edgeCut ∅ = ∅ := by ext e; simp [Graph.mem_edgeCut_iff]
    simp [hE, hC]
  | @insert a S haS hSfin ih =>
    have haG : a ∈ V(G) := hU (Set.mem_insert a S)
    have hSG : S ⊆ V(G) := (Set.subset_insert a S).trans hU
    rw [two_mul_ncard_edgeSet_induce_insert_add_ncard_edgeCut G haS, ih hSG,
      hG.incidenceCount_eq haG, Set.ncard_insert_of_notMem haS hSfin, Nat.mul_add, mul_one]

/-- **Degree-cut identity for finite loopless cubic multigraphs**: for every `U ⊆ V(G)`,
`2 * E(G.induce U).ncard + (G.edgeCut U).ncard = 3 * U.ncard`. -/
theorem two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_cubic {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3) {U : Set α} (hU : U ⊆ V(G)) :
    2 * E(G.induce U).ncard + (G.edgeCut U).ncard = 3 * U.ncard :=
  two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_isRegularOfDegree hG hU

/-- In a loopless multigraph, any vertex set `U` with `U.ncard ≤ 1` induces an edgeless subgraph. -/
theorem edgeSet_induce_eq_empty_of_ncard_le_one {G : Graph α β} [G.Loopless] {U : Set α}
    (hfin : U.Finite) (hU : U.ncard ≤ 1) : E(G.induce U) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro e ⟨x, y, hxy, hx, hy⟩
  have hsub : ({x, y} : Set α) ⊆ U := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · exact (Set.mem_singleton_iff.mp hz) ▸ hy
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair hxy.ne] at hle
  omega

/-- In a finite loopless cubic multigraph `G`, if `U ⊆ V(G)` has `U.ncard = 1`, then
`(G.edgeCut U).ncard = 3`. -/
theorem ncard_edgeCut_eq_three_of_ncard_eq_one {G : Graph α β} [G.Loopless] [Finite V(G)]
    (hG : G.IsRegularOfDegree 3) {U : Set α} (hU : U ⊆ V(G)) (hcard : U.ncard = 1) :
    (G.edgeCut U).ncard = 3 := by
  have hfin : U.Finite := (Set.toFinite V(G)).subset hU
  have hE : E(G.induce U) = ∅ := edgeSet_induce_eq_empty_of_ncard_le_one hfin (by omega)
  have hdeg := two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_cubic hG hU
  rw [hE, Set.ncard_empty, hcard] at hdeg
  omega

/-- In a finite loopless cubic multigraph `G`, if `U ⊆ V(G)` has `(V(G) \ U).ncard = 1`, then
`(G.edgeCut U).ncard = 3`. -/
theorem ncard_edgeCut_eq_three_of_ncard_diff_eq_one {G : Graph α β} [G.Loopless] [Finite V(G)]
    (hG : G.IsRegularOfDegree 3) {U : Set α} (hcard : (V(G) \ U).ncard = 1) :
    (G.edgeCut U).ncard = 3 := by
  rw [← G.edgeCut_vertexSet_diff]
  exact ncard_edgeCut_eq_three_of_ncard_eq_one hG Set.sdiff_subset hcard

/-- In a finite loopless cubic multigraph `G`, if `U ⊆ V(G)` satisfies `2 ≤ U.ncard` and
`(G.edgeCut U).ncard ≤ 3`, then `G.induce U` contains a cycle. -/
theorem containsCycle_induce_of_two_le_ncard_of_ncard_edgeCut_le_three {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3) {U : Set α} (hU : U ⊆ V(G))
    (hcard : 2 ≤ U.ncard) (hcut : (G.edgeCut U).ncard ≤ 3) :
    ContainsCycle (G.induce U) := by
  have hdeg := two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_cubic hG hU
  have hfin : Finite V(G.induce U) := by
    rw [Graph.vertexSet_induce]
    exact ((Set.toFinite V(G)).subset hU).to_subtype
  have hne : V(G.induce U).Nonempty := by
    rw [Graph.vertexSet_induce]
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  refine containsCycle_of_ncard_vertexSet_le_ncard_edgeSet hne ?_
  rw [Graph.vertexSet_induce]
  omega

/-- In a finite loopless cyclically $4$-edge-connected cubic multigraph `G`, every vertex subset
`U ⊆ V(G)` with `2 ≤ U.ncard` and `2 ≤ (V(G) \ U).ncard` has `(G.edgeCut U).ncard ≥ 4`. -/
theorem four_le_ncard_edgeCut_of_two_le_of_two_le {G : Graph α β} [G.Loopless] [Finite V(G)]
    (hG : G.IsRegularOfDegree 3) (hcyc : IsCyclicallyEdgeConnected G 4) {U : Set α}
    (hU : U ⊆ V(G)) (hU₂ : 2 ≤ U.ncard) (hU'₂ : 2 ≤ (V(G) \ U).ncard) :
    4 ≤ (G.edgeCut U).ncard := by
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  by_contra! hlt
  have hle3 : (G.edgeCut U).ncard ≤ 3 := by omega
  have hle3' : (G.edgeCut (V(G) \ U)).ncard ≤ 3 := by rwa [G.edgeCut_vertexSet_diff]
  have h₁ := containsCycle_induce_of_two_le_ncard_of_ncard_edgeCut_le_three hG hU hU₂ hle3
  have h₂ := containsCycle_induce_of_two_le_ncard_of_ncard_edgeCut_le_three hG
    Set.sdiff_subset hU'₂ hle3'
  have hge4 := hcyc.le_ncard_edgeCut hU h₁ h₂
  omega

/-- In a finite loopless cyclically $4$-edge-connected cubic multigraph `G`, every nonempty proper
vertex subset `U ⊂ V(G)` has `(G.edgeCut U).ncard ≥ 3`. -/
theorem three_le_ncard_edgeCut_of_cyclicallyFourEdgeConnected {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    (hcyc : IsCyclicallyEdgeConnected G 4) {U : Set α} (hU : U ⊆ V(G))
    (hne : U.Nonempty) (hproper : U ≠ V(G)) :
    3 ≤ (G.edgeCut U).ncard := by
  have hUfin : U.Finite := (Set.toFinite V(G)).subset hU
  have hU'fin : (V(G) \ U).Finite := (Set.toFinite V(G)).subset Set.sdiff_subset
  have hU'ne : (V(G) \ U).Nonempty := nonempty_sdiff_of_subset_of_ne hU hproper
  have h1 : 1 ≤ U.ncard := (Set.ncard_pos hUfin).mpr hne
  have h1' : 1 ≤ (V(G) \ U).ncard := (Set.ncard_pos hU'fin).mpr hU'ne
  by_cases hU1 : U.ncard = 1
  · rw [ncard_edgeCut_eq_three_of_ncard_eq_one hG hU hU1]
  · by_cases hU'1 : (V(G) \ U).ncard = 1
    · rw [ncard_edgeCut_eq_three_of_ncard_diff_eq_one hG hU'1]
    · have h4 := four_le_ncard_edgeCut_of_two_le_of_two_le hG hcyc hU (by omega) (by omega)
      omega

/-- Every finite loopless cyclically $4$-edge-connected cubic multigraph is $3$-edge-connected. -/
theorem isEdgeConnected_three_of_cyclicallyFourEdgeConnected {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    (hcyc : IsCyclicallyEdgeConnected G 4) : G.IsEdgeConnected 3 := by
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  rw [Graph.isEdgeConnected_def]
  intro x hx y hy
  rw [Graph.isEdgeReachable_def]
  intro F hF
  by_contra hnot
  let U : Set α := {z | (G.deleteEdges F).Reachable x z}
  have hxU : x ∈ U := Graph.Reachable.refl (by simpa using hx)
  have hU : U ⊆ V(G) := fun z hz ↦ by simpa using hz.right_mem
  have hproper : U ≠ V(G) := fun heq ↦ hnot (by change y ∈ U; rwa [heq])
  have hge3 := three_le_ncard_edgeCut_of_cyclicallyFourEdgeConnected hG hcyc hU ⟨x, hxU⟩ hproper
  have hsub : G.edgeCut U ⊆ F := G.edgeCut_setOf_reachable_deleteEdges_subset F x
  have hfinCut : (G.edgeCut U).Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  have hlt : ((G.edgeCut U).ncard : ℕ∞) < (3 : ℕ) := by
    rw [hfinCut.cast_ncard_eq]
    exact (Set.encard_le_encard hsub).trans_lt hF
  exact (Nat.cast_lt.mp hlt).not_ge hge3

/-- Deleting at most two edges from a finite loopless cyclically $4$-edge-connected cubic
multigraph leaves a connected multigraph. -/
theorem connected_deleteEdges_pair_of_cyclicallyFourEdgeConnected {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    (hcyc : IsCyclicallyEdgeConnected G 4) (e₁ e₂ : β) :
    (G.deleteEdges {e₁, e₂}).Connected := by
  have h3 := isEdgeConnected_three_of_cyclicallyFourEdgeConnected hG hcyc
  rw [Graph.isEdgeConnected_iff_forall_connected hcyc.connected.nonempty] at h3
  apply h3
  have hle : ({e₁, e₂} : Set β).encard ≤ (1 : ℕ∞) + 1 :=
    (Set.encard_insert_le _ _).trans (by simp)
  exact hle.trans_lt (by decide)

/-- Every finite loopless cyclically $4$-edge-connected cubic multigraph on at least $4$ vertices
is simple (has no parallel edges). -/
theorem simple_of_cyclicallyFourEdgeConnected {G : Graph α β} [G.Loopless] [Finite V(G)]
    (hG : G.IsRegularOfDegree 3) (hcyc : IsCyclicallyEdgeConnected G 4)
    (hV : 4 ≤ V(G).ncard) : G.Simple where
  eq_of_isLink e₁ e₂ x y h₁ h₂ := by
    by_contra hne
    let U : Set α := {x, y}
    have hU : U ⊆ V(G) := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact h₁.left_mem
      · exact (Set.mem_singleton_iff.mp hz) ▸ h₁.right_mem
    have hUcard : U.ncard = 2 := Set.ncard_pair h₁.ne
    have hproper : U ≠ V(G) := fun heq ↦ by rw [heq] at hUcard; omega
    have hge3 := three_le_ncard_edgeCut_of_cyclicallyFourEdgeConnected hG hcyc hU
      ⟨x, Set.mem_insert x {y}⟩ hproper
    have hsubE : ({e₁, e₂} : Set β) ⊆ E(G.induce U) := by
      intro e he
      simp only [Graph.edgeSet_induce, Set.mem_ofPred_eq]
      rcases Set.mem_insert_iff.mp he with rfl | he
      · exact ⟨x, y, h₁, Set.mem_insert x {y}, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
      · obtain rfl := Set.mem_singleton_iff.mp he
        exact ⟨x, y, h₂, Set.mem_insert x {y}, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
    have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
    have hfinEU : E(G.induce U).Finite :=
      (Set.toFinite E(G)).subset (G.induce_le hU).edgeSet_mono
    have hE2 : 2 ≤ E(G.induce U).ncard := by
      have hle := Set.ncard_le_ncard hsubE hfinEU
      rwa [Set.ncard_pair hne] at hle
    have hdeg := two_mul_ncard_edgeSet_induce_add_ncard_edgeCut_of_cubic hG hU
    omega

/-- In a simple cubic multigraph `G` with at least one actual vertex, there exist four pairwise
distinct vertices `a, b, c, d ∈ V(G)` and three edges `e₁, e₀, e₂` forming a path of length $3$
(`G.IsLink e₁ a b`, `G.IsLink e₀ b c`, `G.IsLink e₂ c d`); in particular `e₁` and `e₂` are
independent edges both adjacent to `e₀`. -/
theorem exists_path_length_three_of_simple_cubic {G : Graph α β} [G.Simple]
    (hG : G.IsRegularOfDegree 3) (hV : V(G).Nonempty) :
    ∃ a b c d : α, ∃ e₁ e₀ e₂ : β,
      G.IsLink e₁ a b ∧ G.IsLink e₀ b c ∧ G.IsLink e₂ c d ∧
        Disjoint ({a, b} : Set α) {c, d} := by
  obtain ⟨b, hb⟩ := hV
  have hfin_b := finite_incidenceSet_of_isRegularOfDegree hG hb
  have hcard_b : (G.incidenceSet b).ncard = 3 := by
    rw [← G.incidenceCount_def, hG.incidenceCount_eq hb]
  obtain ⟨e₀, he₀b⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hcard_b]; decide)
  obtain ⟨c, he₀⟩ := he₀b
  have hc : c ∈ V(G) := he₀.right_mem
  have hcard_b' : (G.incidenceSet b \ {e₀}).ncard = 2 := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr he₀.inc_left) hfin_b
    rw [Set.ncard_singleton, hcard_b] at h; omega
  obtain ⟨e₁, he₁⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hcard_b']; decide)
  obtain ⟨⟨a, he₁_link⟩, he₁_ne⟩ := Set.mem_sdiff_singleton.mp he₁
  have hac : a ≠ c := fun h ↦ he₁_ne ((h ▸ he₁_link).eq he₀)
  have hfin_c := finite_incidenceSet_of_isRegularOfDegree hG hc
  have hcard_c : (G.incidenceSet c).ncard = 3 := by
    rw [← G.incidenceCount_def, hG.incidenceCount_eq hc]
  have hcard_c' : (G.incidenceSet c \ {e₀}).ncard = 2 := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr he₀.inc_right) hfin_c
    rw [Set.ncard_singleton, hcard_c] at h; omega
  obtain ⟨g₁, g₂, hg₁₂, hg_eq⟩ := Set.ncard_eq_two.mp hcard_c'
  have hg₁ : g₁ ∈ G.incidenceSet c \ {e₀} := hg_eq ▸ Set.mem_insert g₁ {g₂}
  have hg₂ : g₂ ∈ G.incidenceSet c \ {e₀} :=
    hg_eq ▸ Set.mem_insert_of_mem g₁ (Set.mem_singleton g₂)
  obtain ⟨⟨w₁, hw₁⟩, hg₁_ne⟩ := Set.mem_sdiff_singleton.mp hg₁
  obtain ⟨⟨w₂, hw₂⟩, hg₂_ne⟩ := Set.mem_sdiff_singleton.mp hg₂
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hg₁₂ (hw₁.eq (h ▸ hw₂))
  have hw₁b : w₁ ≠ b := fun h ↦ hg₁_ne ((h ▸ hw₁).eq he₀.symm)
  have hw₂b : w₂ ≠ b := fun h ↦ hg₂_ne ((h ▸ hw₂).eq he₀.symm)
  have hdisj_of : ∀ {w : α}, w ≠ a → w ≠ b → Disjoint ({a, b} : Set α) {c, w} := by
    intro w hwa hwb
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz₁, hz₂⟩
    rcases Set.mem_insert_iff.mp hz₁ with rfl | hz₁ <;>
      rcases Set.mem_insert_iff.mp hz₂ with rfl | hz₂
    · exact hac rfl
    · exact hwa (Set.mem_singleton_iff.mp hz₂).symm
    · exact he₀.ne (Set.mem_singleton_iff.mp hz₁).symm
    · exact hwb ((Set.mem_singleton_iff.mp hz₂).symm.trans (Set.mem_singleton_iff.mp hz₁))
  by_cases hw₁a : w₁ = a
  · exact ⟨a, b, c, w₂, e₁, e₀, g₂, he₁_link.symm, he₀, hw₂,
      hdisj_of (fun h ↦ hw₁₂ (hw₁a.trans h.symm)) hw₂b⟩
  · exact ⟨a, b, c, w₁, e₁, e₀, g₁, he₁_link.symm, he₀, hw₁, hdisj_of hw₁a hw₁b⟩

/-- Every finite loopless cyclically $4$-edge-connected cubic multigraph on at least $4$ vertices
contains a path of length $3$ whose end-edges `e₁` and `e₂` are independent. -/
theorem exists_path_length_three_of_cyclicallyFourEdgeConnected {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    (hcyc : IsCyclicallyEdgeConnected G 4) (hV : 4 ≤ V(G).ncard) :
    ∃ a b c d : α, ∃ e₁ e₀ e₂ : β,
      G.IsLink e₁ a b ∧ G.IsLink e₀ b c ∧ G.IsLink e₂ c d ∧
        Disjoint ({a, b} : Set α) {c, d} := by
  have : G.Simple := simple_of_cyclicallyFourEdgeConnected hG hcyc hV
  exact exists_path_length_three_of_simple_cubic hG hcyc.connected.nonempty

/-! ### Part 3: Cyclic join of $t$ copies of $G - e_1 - e_2$ and preservation of cyclic
$4$-edge-connectivity -/

/-- If a predicate `P : Fin t → Prop` holds at some `i₁` and fails at some `i₂`, then there exists
an index `r : Fin t` such that `P r` and `¬ P (cyclicNext t r)`. -/
theorem exists_and_not_cyclicNext {t : ℕ} [NeZero t] {P : Fin t → Prop}
    {i₁ i₂ : Fin t} (h₁ : P i₁) (h₂ : ¬ P i₂) :
    ∃ r : Fin t, P r ∧ ¬ P (cyclicNext t r) := by
  by_contra! hstep
  have hshift : ∀ k : ℕ, P (cyclicShift t i₁ k) := fun k ↦ by
    induction k with
    | zero => rwa [cyclicShift_zero]
    | succ k ih => rw [cyclicShift_succ]; exact hstep _ ih
  obtain ⟨k, _, hk⟩ := exists_cyclicShift_lt t i₁ i₂
  exact h₂ (hk ▸ hshift k)

/-- The multigraph obtained by taking `t` disjoint copies of $G - e_1 - e_2$ and joining them
cyclically by adding edges between $(i, d)$ and $(\mathrm{cyclicNext}(t, i), a)$
(`Sum.inr (i, false)`) and between $(i, c)$ and $(\mathrm{cyclicNext}(t, i), b)$
(`Sum.inr (i, true)`). -/
def cyclicTwoEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) (e₁ e₂ : β) (a b c d : α) :
    Graph (Fin t × α) ((Fin t × β) ⊕ (Fin t × Bool)) where
  vertexSet := Set.univ ×ˢ V(G)
  IsLink e u v := match e with
    | .inl (i, f) =>
        u.1 = i ∧ v.1 = i ∧ f ≠ e₁ ∧ f ≠ e₂ ∧ G.IsLink f u.2 v.2
    | .inr (i, false) =>
        a ∈ V(G) ∧ d ∈ V(G) ∧
          ((u = (i, d) ∧ v = (cyclicNext t i, a)) ∨ (u = (cyclicNext t i, a) ∧ v = (i, d)))
    | .inr (i, true) =>
        b ∈ V(G) ∧ c ∈ V(G) ∧
          ((u = (i, c) ∧ v = (cyclicNext t i, b)) ∨ (u = (cyclicNext t i, b) ∧ v = (i, c)))
  isLink_symm e _ := ⟨fun u v h ↦ by
    rcases e with ⟨i, f⟩ | ⟨i, _ | _⟩
    · exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.symm⟩
    · exact ⟨h.1, h.2.1, h.2.2.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩
    · exact ⟨h.1, h.2.1, h.2.2.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink e u v u' v' h h' := by
    rcases e with ⟨i, f⟩ | ⟨i, _ | _⟩
    · rcases h.2.2.2.2.left_eq_or_eq h'.2.2.2.2 with h2 | h2
      · exact Or.inl (Prod.ext (h.1.trans h'.1.symm) h2)
      · exact Or.inr (Prod.ext (h.1.trans h'.2.1.symm) h2)
    · rcases h.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h'.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases h.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h'.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink e u v h := by
    rcases e with ⟨i, f⟩ | ⟨i, _ | _⟩
    · exact ⟨trivial, h.2.2.2.2.left_mem⟩
    · rcases h.2.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨trivial, h.2.1⟩
      · exact ⟨trivial, h.1⟩
    · rcases h.2.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨trivial, h.2.1⟩
      · exact ⟨trivial, h.1⟩

/-- The vertex set of `cyclicTwoEdgeJoin` is `Set.univ ×ˢ V(G)`. -/
theorem vertexSet_cyclicTwoEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) (e₁ e₂ : β) (a b c d : α) :
    V(cyclicTwoEdgeJoin t G e₁ e₂ a b c d) = Set.univ ×ˢ V(G) := by rfl

/-- Membership in the vertex set of `cyclicTwoEdgeJoin`. -/
@[simp, grind =]
theorem mem_vertexSet_cyclicTwoEdgeJoin {t : ℕ} [NeZero t] {G : Graph α β} {e₁ e₂ : β}
    {a b c d : α} {p : Fin t × α} :
    p ∈ V(cyclicTwoEdgeJoin t G e₁ e₂ a b c d) ↔ p.2 ∈ V(G) := by
  simp [vertexSet_cyclicTwoEdgeJoin]

/-- Characterization of `IsLink` for internal copy edges `.inl (i, f)` in `cyclicTwoEdgeJoin`. -/
@[simp, grind =]
theorem cyclicTwoEdgeJoin_isLink_inl {t : ℕ} [NeZero t] {G : Graph α β} {e₁ e₂ : β}
    {a b c d : α} {i : Fin t} {f : β} {u v : Fin t × α} :
    (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).IsLink (.inl (i, f)) u v ↔
      u.1 = i ∧ v.1 = i ∧ f ≠ e₁ ∧ f ≠ e₂ ∧ G.IsLink f u.2 v.2 := Iff.rfl

/-- Characterization of `IsLink` for connecting edges `.inr (i, false)` in `cyclicTwoEdgeJoin`. -/
@[simp, grind =]
theorem cyclicTwoEdgeJoin_isLink_inr_false {t : ℕ} [NeZero t] {G : Graph α β} {e₁ e₂ : β}
    {a b c d : α} {i : Fin t} {u v : Fin t × α} :
    (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).IsLink (.inr (i, false)) u v ↔
      a ∈ V(G) ∧ d ∈ V(G) ∧
        ((u = (i, d) ∧ v = (cyclicNext t i, a)) ∨ (u = (cyclicNext t i, a) ∧ v = (i, d))) := Iff.rfl

/-- Characterization of `IsLink` for connecting edges `.inr (i, true)` in `cyclicTwoEdgeJoin`. -/
@[simp, grind =]
theorem cyclicTwoEdgeJoin_isLink_inr_true {t : ℕ} [NeZero t] {G : Graph α β} {e₁ e₂ : β}
    {a b c d : α} {i : Fin t} {u v : Fin t × α} :
    (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).IsLink (.inr (i, true)) u v ↔
      b ∈ V(G) ∧ c ∈ V(G) ∧
        ((u = (i, c) ∧ v = (cyclicNext t i, b)) ∨ (u = (cyclicNext t i, b) ∧ v = (i, c))) := Iff.rfl

/-- When `G` has finitely many actual vertices, `cyclicTwoEdgeJoin` has finitely many actual
vertices. -/
instance instFiniteVertexSetCyclicTwoEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) [Finite V(G)]
    (e₁ e₂ : β) (a b c d : α) :
    Finite V(cyclicTwoEdgeJoin t G e₁ e₂ a b c d) := by
  rw [vertexSet_cyclicTwoEdgeJoin]
  exact (Set.finite_univ.prod (Set.toFinite V(G))).to_subtype

/-- The number of actual vertices of `cyclicTwoEdgeJoin t G e₁ e₂ a b c d` is
`t * V(G).ncard`. -/
theorem ncard_vertexSet_cyclicTwoEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β)
    (e₁ e₂ : β) (a b c d : α) :
    V(cyclicTwoEdgeJoin t G e₁ e₂ a b c d).ncard = t * V(G).ncard := by
  rw [vertexSet_cyclicTwoEdgeJoin, Set.ncard_def, Set.encard_prod, ENat.toNat_mul,
    ← Set.ncard_def, ← Set.ncard_def, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- When `G` is loopless and `{a, b}` is disjoint from `{c, d}`, `cyclicTwoEdgeJoin` is loopless. -/
theorem loopless_cyclicTwoEdgeJoin (t : ℕ) [NeZero t] (G : Graph α β) [G.Loopless]
    (e₁ e₂ : β) {a b c d : α} (hdisj : Disjoint ({a, b} : Set α) {c, d}) :
    (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).Loopless where
  not_isLoopAt e u h := by
    have had : a ≠ d := by
      rintro rfl
      exact Set.disjoint_left.mp hdisj (Set.mem_insert a {b})
        (Set.mem_insert_of_mem c (Set.mem_singleton a))
    have hbc : b ≠ c := by
      rintro rfl
      exact Set.disjoint_left.mp hdisj (Set.mem_insert_of_mem a (Set.mem_singleton b))
        (Set.mem_insert b {d})
    rcases e with ⟨i, f⟩ | ⟨i, _ | _⟩
    · exact G.not_isLoopAt f u.2 h.2.2.2.2
    · rcases h.2.2 with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · exact had (Prod.mk.inj heq).2.symm
      · exact had (Prod.mk.inj heq).2
    · rcases h.2.2 with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · exact hbc (Prod.mk.inj heq).2.symm
      · exact hbc (Prod.mk.inj heq).2

/-- Two independent links `G.IsLink e₁ a b` and `G.IsLink e₂ c d` with `{a, b} ∩ {c, d} = ∅` have
distinct edge identities `e₁ ≠ e₂` and pairwise distinct endpoints. -/
private theorem independent_edges_ne_and_endpoints_ne {G : Graph α β} [G.Loopless]
    {e₁ e₂ : β} {a b c d : α} (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ c d)
    (hdisj : Disjoint ({a, b} : Set α) {c, d}) :
    e₁ ≠ e₂ ∧ a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have ha : a ∈ ({a, b} : Set α) := Set.mem_insert a {b}
  have hb : b ∈ ({a, b} : Set α) := Set.mem_insert_of_mem a (Set.mem_singleton b)
  have hc : c ∈ ({c, d} : Set α) := Set.mem_insert c {d}
  have hd : d ∈ ({c, d} : Set α) := Set.mem_insert_of_mem c (Set.mem_singleton d)
  have hac : a ≠ c := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hc)
  have had : a ≠ d := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hd)
  have hbc : b ≠ c := fun h ↦ Set.disjoint_left.mp hdisj hb (h ▸ hc)
  have hbd : b ≠ d := fun h ↦ Set.disjoint_left.mp hdisj hb (h ▸ hd)
  have he : e₁ ≠ e₂ := by
    intro h
    rcases h₁.left_eq_or_eq (h ▸ h₂) with rfl | rfl
    · exact hac rfl
    · exact had rfl
  exact ⟨he, h₁.ne, h₂.ne, hac, had, hbc, hbd⟩

/-- Explicit decomposition of the incidence set of `(i, x)` in `cyclicTwoEdgeJoin`. -/
private theorem incidenceSet_cyclicTwoEdgeJoin_eq {t : ℕ} [NeZero t] {G : Graph α β}
    {e₁ e₂ : β} {a b c d : α} (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ c d)
    (i : Fin t) (x : α) :
    (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).incidenceSet (i, x) =
      (fun f ↦ Sum.inl (i, f)) '' (G.incidenceSet x \ {e₁, e₂}) ∪
        {e | (x = a ∧ e = .inr (cyclicPrev t i, false)) ∨
          (x = b ∧ e = .inr (cyclicPrev t i, true)) ∨
          (x = c ∧ e = .inr (i, true)) ∨
          (x = d ∧ e = .inr (i, false))} := by
  have ha := h₁.left_mem
  have hb := h₁.right_mem
  have hc := h₂.left_mem
  have hd := h₂.right_mem
  ext e
  rcases e with ⟨j, f⟩ | ⟨j, _ | _⟩
  · simp only [Graph.mem_incidenceSet, Graph.Inc, cyclicTwoEdgeJoin_isLink_inl, Set.mem_union,
      Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
      Sum.inl.injEq, Prod.mk.injEq, Set.mem_ofPred_eq, reduceCtorEq, and_false, or_self, or_false]
    constructor
    · rintro ⟨⟨j', y⟩, rfl, rfl, hf₁, hf₂, hlink⟩
      exact ⟨f, ⟨⟨y, hlink⟩, hf₁, hf₂⟩, rfl, rfl⟩
    · rintro ⟨f', ⟨⟨y, hlink⟩, hf₁, hf₂⟩, rfl, rfl⟩
      exact ⟨(i, y), rfl, rfl, hf₁, hf₂, hlink⟩
  · constructor
    · intro ⟨v, _, _, hlink⟩
      apply Set.mem_union_right
      simp only [Set.mem_ofPred_eq]
      rcases hlink with ⟨h1, _⟩ | ⟨h1, _⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · obtain ⟨hj, rfl⟩ := Prod.mk.inj h1
        exact Or.inl ⟨rfl, by rw [(cyclicNext_eq_iff t).mp hj.symm]⟩
    · rintro (⟨f, _, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩) <;> cases h
      · exact ⟨(cyclicPrev t i, d), ha, hd, Or.inr ⟨by simp, rfl⟩⟩
      · exact ⟨(cyclicNext t i, a), ha, hd, Or.inl ⟨rfl, rfl⟩⟩
  · constructor
    · intro ⟨v, _, _, hlink⟩
      apply Set.mem_union_right
      simp only [Set.mem_ofPred_eq]
      rcases hlink with ⟨h1, _⟩ | ⟨h1, _⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · obtain ⟨hj, rfl⟩ := Prod.mk.inj h1
        exact Or.inr (Or.inl ⟨rfl, by rw [(cyclicNext_eq_iff t).mp hj.symm]⟩)
    · rintro (⟨f, _, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩) <;> cases h
      · exact ⟨(cyclicPrev t i, c), hb, hc, Or.inr ⟨by simp, rfl⟩⟩
      · exact ⟨(cyclicNext t i, b), hb, hc, Or.inl ⟨rfl, rfl⟩⟩

/-- When one of `e₁, e₂` lies in `G.incidenceSet x`, the other does not, and
`(G.incidenceSet x).ncard = 3`, removing `{e₁, e₂}` leaves extended cardinality $2$. -/
private theorem encard_incidenceSet_sdiff_pair_eq_two {G : Graph α β} {x : α} {e₁ e₂ : β}
    (hfin : (G.incidenceSet x).Finite) (hcard : (G.incidenceSet x).ncard = 3)
    (h : (e₁ ∈ G.incidenceSet x ∧ e₂ ∉ G.incidenceSet x) ∨
      (e₂ ∈ G.incidenceSet x ∧ e₁ ∉ G.incidenceSet x)) :
    (G.incidenceSet x \ {e₁, e₂}).encard = 2 := by
  rw [← (hfin.sdiff).cast_ncard_eq]
  rcases h with ⟨he₁, he₂⟩ | ⟨he₂, he₁⟩
  · have hdiff : G.incidenceSet x \ {e₁, e₂} = G.incidenceSet x \ {e₁} := by
      ext f; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, ?_⟩⟩
      rintro rfl; exact he₂ h.1
    have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he₁) hfin
    rw [Set.ncard_singleton, hcard] at hsum
    have h2 : (G.incidenceSet x \ {e₁}).ncard = 2 := by omega
    rw [hdiff, h2]; rfl
  · have hdiff : G.incidenceSet x \ {e₁, e₂} = G.incidenceSet x \ {e₂} := by
      ext f; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
      rintro rfl; exact he₁ h.1
    have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he₂) hfin
    rw [Set.ncard_singleton, hcard] at hsum
    have h2 : (G.incidenceSet x \ {e₂}).ncard = 2 := by omega
    rw [hdiff, h2]; rfl

/-- When `G` is a loopless cubic multigraph and `e₁ = ab`, `e₂ = cd` are two independent edges,
`cyclicTwoEdgeJoin t G e₁ e₂ a b c d` is a cubic multigraph (`IsRegularOfDegree 3`). -/
theorem isRegularOfDegree_three_cyclicTwoEdgeJoin (t : ℕ) [NeZero t] {G : Graph α β} [G.Loopless]
    (hG : G.IsRegularOfDegree 3) {e₁ e₂ : β} {a b c d : α}
    (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ c d)
    (hdisj : Disjoint ({a, b} : Set α) {c, d}) :
    (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).IsRegularOfDegree 3 := by
  obtain ⟨_, hab, hcd, hac, had, hbc, hbd⟩ :=
    independent_edges_ne_and_endpoints_ne h₁ h₂ hdisj
  rw [Graph.isRegularOfDegree_def]
  rintro ⟨i, x⟩ hx
  simp only [mem_vertexSet_cyclicTwoEdgeJoin] at hx
  have hfin_x := finite_incidenceSet_of_isRegularOfDegree hG hx
  have hcard_x : (G.incidenceSet x).ncard = 3 := by
    rw [← G.incidenceCount_def, hG.incidenceCount_eq hx]
  have he₁_inc : e₁ ∈ G.incidenceSet x ↔ x = a ∨ x = b := by
    rw [Graph.mem_incidenceSet]
    refine ⟨fun h ↦ h.eq_or_eq_of_isLink h₁, ?_⟩
    rintro (rfl | rfl) <;> [exact h₁.inc_left; exact h₁.inc_right]
  have he₂_inc : e₂ ∈ G.incidenceSet x ↔ x = c ∨ x = d := by
    rw [Graph.mem_incidenceSet]
    refine ⟨fun h ↦ h.eq_or_eq_of_isLink h₂, ?_⟩
    rintro (rfl | rfl) <;> [exact h₂.inc_left; exact h₂.inc_right]
  rw [incidenceSet_cyclicTwoEdgeJoin_eq h₁ h₂ i x]
  have hinj : Function.Injective (fun f : β ↦ (Sum.inl (i, f) : (Fin t × β) ⊕ (Fin t × Bool))) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  have hdisj_union :
      Disjoint ((fun f ↦ Sum.inl (i, f)) '' (G.incidenceSet x \ {e₁, e₂}))
        {e | (x = a ∧ e = .inr (cyclicPrev t i, false)) ∨
          (x = b ∧ e = .inr (cyclicPrev t i, true)) ∨
          (x = c ∧ e = .inr (i, true)) ∨ (x = d ∧ e = .inr (i, false))} := by
    rw [Set.disjoint_left]
    rintro _ ⟨f, _, rfl⟩ (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  rw [Set.encard_union_eq hdisj_union, hinj.injOn.encard_image]
  by_cases hxa : x = a
  · subst x
    have h2 := encard_incidenceSet_sdiff_pair_eq_two hfin_x hcard_x
      (Or.inl ⟨h₁.inc_left, fun h ↦ (he₂_inc.mp h).elim hac had⟩)
    have hr : {e : (Fin t × β) ⊕ (Fin t × Bool) |
        (a = a ∧ e = .inr (cyclicPrev t i, false)) ∨ (a = b ∧ e = .inr (cyclicPrev t i, true)) ∨
          (a = c ∧ e = .inr (i, true)) ∨ (a = d ∧ e = .inr (i, false))} =
        {.inr (cyclicPrev t i, false)} := by ext e; simp [hab, hac, had]
    rw [h2, hr, Set.encard_singleton]; rfl
  · by_cases hxb : x = b
    · subst x
      have h2 := encard_incidenceSet_sdiff_pair_eq_two hfin_x hcard_x
        (Or.inl ⟨h₁.inc_right, fun h ↦ (he₂_inc.mp h).elim hbc hbd⟩)
      have hr : {e : (Fin t × β) ⊕ (Fin t × Bool) |
          (b = a ∧ e = .inr (cyclicPrev t i, false)) ∨ (b = b ∧ e = .inr (cyclicPrev t i, true)) ∨
            (b = c ∧ e = .inr (i, true)) ∨ (b = d ∧ e = .inr (i, false))} =
          {.inr (cyclicPrev t i, true)} := by ext e; simp [hxa, hbc, hbd]
      rw [h2, hr, Set.encard_singleton]; rfl
    · by_cases hxc : x = c
      · subst x
        have h2 := encard_incidenceSet_sdiff_pair_eq_two hfin_x hcard_x
          (Or.inr ⟨h₂.inc_left, fun h ↦ (he₁_inc.mp h).elim hxa hxb⟩)
        have hr : {e : (Fin t × β) ⊕ (Fin t × Bool) |
            (c = a ∧ e = .inr (cyclicPrev t i, false)) ∨ (c = b ∧ e = .inr (cyclicPrev t i, true)) ∨
              (c = c ∧ e = .inr (i, true)) ∨ (c = d ∧ e = .inr (i, false))} =
            {.inr (i, true)} := by ext e; simp [hxa, hxb, hcd]
        rw [h2, hr, Set.encard_singleton]; rfl
      · by_cases hxd : x = d
        · subst x
          have h2 := encard_incidenceSet_sdiff_pair_eq_two hfin_x hcard_x
            (Or.inr ⟨h₂.inc_right, fun h ↦ (he₁_inc.mp h).elim hxa hxb⟩)
          have hr : {e : (Fin t × β) ⊕ (Fin t × Bool) |
              (d = a ∧ e = .inr (cyclicPrev t i, false)) ∨
                (d = b ∧ e = .inr (cyclicPrev t i, true)) ∨
                (d = c ∧ e = .inr (i, true)) ∨ (d = d ∧ e = .inr (i, false))} =
              {.inr (i, false)} := by ext e; simp [hxa, hxb, hxc]
          rw [h2, hr, Set.encard_singleton]; rfl
        · have hdiff : G.incidenceSet x \ {e₁, e₂} = G.incidenceSet x := by
            ext f
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
              and_iff_left_iff_imp]
            intro hf
            refine ⟨by rintro rfl; exact (he₁_inc.mp hf).elim hxa hxb,
              by rintro rfl; exact (he₂_inc.mp hf).elim hxc hxd⟩
          have hr : {e : (Fin t × β) ⊕ (Fin t × Bool) |
              (x = a ∧ e = .inr (cyclicPrev t i, false)) ∨
                (x = b ∧ e = .inr (cyclicPrev t i, true)) ∨
                (x = c ∧ e = .inr (i, true)) ∨ (x = d ∧ e = .inr (i, false))} = ∅ := by
            ext e; simp [hxa, hxb, hxc, hxd]
          rw [hdiff, hr, ← hfin_x.cast_ncard_eq, hcard_x, Set.encard_empty, add_zero]

/-! ### Part 4: Proof of Proposition 2 (`isCyclicallyEdgeConnected_four_cyclicTwoEdgeJoin`) -/

/-- A walk in `G.deleteEdges {e₁, e₂}` lifts to reachability in the `i`-th copy inside
`cyclicTwoEdgeJoin t G e₁ e₂ a b c d`. -/
private theorem reachable_cyclicTwoEdgeJoin_of_walk_deleteEdges {t : ℕ} [NeZero t]
    {G : Graph α β} {e₁ e₂ : β} (a b c d : α) (i : Fin t) {x y : α}
    (hx : x ∈ V(G)) (p : (G.deleteEdges {e₁, e₂}).Walk x y) :
    (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).Reachable (i, x) (i, y) := by
  induction p with
  | @nil u => exact Graph.Reachable.refl (by simp [hx])
  | @cons u w z f hf q ih =>
    rw [Graph.deleteEdges_isLink, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hf
    have hlink : (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).IsLink (.inl (i, f)) (i, u) (i, w) :=
      ⟨rfl, rfl, hf.2.1, hf.2.2, hf.1⟩
    exact hlink.reachable.trans (ih hf.1.right_mem)

/-- When `G` is a finite loopless cyclically $4$-edge-connected cubic multigraph and `e₁, e₂` are
two independent edges, `cyclicTwoEdgeJoin t G e₁ e₂ a b c d` is connected. -/
theorem connected_cyclicTwoEdgeJoin (t : ℕ) [NeZero t] {G : Graph α β} [G.Loopless] [Finite V(G)]
    (hG : G.IsRegularOfDegree 3) (hcyc : IsCyclicallyEdgeConnected G 4)
    {e₁ e₂ : β} {a b c d : α} (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ c d) :
    (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).Connected := by
  have hdel := connected_deleteEdges_pair_of_cyclicallyFourEdgeConnected hG hcyc e₁ e₂
  have ha : a ∈ V(G) := h₁.left_mem
  have hd : d ∈ V(G) := h₂.right_mem
  have hcopy : ∀ (i : Fin t) {x y : α}, x ∈ V(G) → y ∈ V(G) →
      (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).Reachable (i, x) (i, y) := by
    intro i x y hx hy
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hdel.reachable (by simpa using hx) (by simpa using hy))
    exact reachable_cyclicTwoEdgeJoin_of_walk_deleteEdges a b c d i hx p
  have hstep : ∀ i : Fin t,
      (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).Reachable (i, a) (cyclicNext t i, a) := by
    intro i
    have hlink : (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).IsLink
        (.inr (i, false)) (i, d) (cyclicNext t i, a) := ⟨ha, hd, Or.inl ⟨rfl, rfl⟩⟩
    exact (hcopy i ha hd).trans hlink.reachable
  let i0 : Fin t := ⟨0, NeZero.pos t⟩
  have hreach_i0 : ∀ k : ℕ,
      (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).Reachable (i0, a) (cyclicShift t i0 k, a) := by
    intro k
    induction k with
    | zero =>
      rw [cyclicShift_zero]
      exact Graph.Reachable.refl (by simp [ha])
    | succ k ih =>
      rw [cyclicShift_succ]
      exact ih.trans (hstep (cyclicShift t i0 k))
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨(i0, a), by simp [ha]⟩, ?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ hx hy
  simp only [mem_vertexSet_cyclicTwoEdgeJoin] at hx hy
  obtain ⟨ki, _, hki⟩ := exists_cyclicShift_lt t i0 i
  obtain ⟨kj, _, hkj⟩ := exists_cyclicShift_lt t i0 j
  exact ((hcopy i hx ha).trans (hki ▸ hreach_i0 ki).symm).trans
    ((hkj ▸ hreach_i0 kj).trans (hcopy j ha hy))

/-- The `i`-th vertex slice `{x : α | (i, x) ∈ U}` of a vertex set `U ⊆ Fin t × α`. -/
private def copySlice {t : ℕ} (U : Set (Fin t × α)) (i : Fin t) : Set α :=
  {x : α | (i, x) ∈ U}

@[simp]
private theorem mem_copySlice {t : ℕ} {U : Set (Fin t × α)} {i : Fin t} {x : α} :
    x ∈ copySlice U i ↔ (i, x) ∈ U := Iff.rfl

private theorem copySlice_subset_vertexSet {t : ℕ} [NeZero t] {G : Graph α β} {e₁ e₂ : β}
    {a b c d : α} {U : Set (Fin t × α)}
    (hU : U ⊆ V(cyclicTwoEdgeJoin t G e₁ e₂ a b c d)) (i : Fin t) :
    copySlice U i ⊆ V(G) :=
  fun _ hx ↦ mem_vertexSet_cyclicTwoEdgeJoin.mp (hU hx)

private theorem copySlice_diff {t : ℕ} [NeZero t] {G : Graph α β} {e₁ e₂ : β}
    {a b c d : α} (U : Set (Fin t × α)) (i : Fin t) :
    copySlice (V(cyclicTwoEdgeJoin t G e₁ e₂ a b c d) \ U) i = V(G) \ copySlice U i := by
  ext x; simp [copySlice]

/-- An internal copy edge `.inl (i, f)` lies in the edge cut of `U` in `cyclicTwoEdgeJoin` if and
only if `f ∈ G.edgeCut (copySlice U i) \ {e₁, e₂}`. -/
private theorem inl_mem_edgeCut_cyclicTwoEdgeJoin_iff {t : ℕ} [NeZero t] {G : Graph α β}
    {e₁ e₂ : β} {a b c d : α} {U : Set (Fin t × α)} {i : Fin t} {f : β} :
    Sum.inl (i, f) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U ↔
      f ∈ G.edgeCut (copySlice U i) \ {e₁, e₂} := by
  simp only [Graph.mem_edgeCut_iff, cyclicTwoEdgeJoin_isLink_inl, Set.mem_sdiff,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or, mem_copySlice]
  exact ⟨fun ⟨⟨_, x⟩, ⟨_, y⟩, ⟨rfl, rfl, hf₁, hf₂, hxy⟩, hxU, hyU⟩ ↦
      ⟨⟨x, y, hxy, hxU, hyU⟩, hf₁, hf₂⟩,
    fun ⟨⟨x, y, hxy, hxU, hyU⟩, hf₁, hf₂⟩ ↦
      ⟨(i, x), (i, y), ⟨rfl, rfl, hf₁, hf₂, hxy⟩, hxU, hyU⟩⟩

/-- A connecting edge `.inr (i, false)` lies in the edge cut of `U` if and only if `(i, d)` and
`(cyclicNext t i, a)` lie on opposite sides of `U`. -/
private theorem inr_false_mem_edgeCut_cyclicTwoEdgeJoin_iff {t : ℕ} [NeZero t] {G : Graph α β}
    {e₁ e₂ : β} {a b c d : α} (ha : a ∈ V(G)) (hd : d ∈ V(G))
    {U : Set (Fin t × α)} {i : Fin t} :
    Sum.inr (i, false) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U ↔
      (d ∈ copySlice U i ∧ a ∉ copySlice U (cyclicNext t i)) ∨
        (a ∈ copySlice U (cyclicNext t i) ∧ d ∉ copySlice U i) := by
  have hlink : (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).IsLink
      (.inr (i, false)) (i, d) (cyclicNext t i, a) := ⟨ha, hd, Or.inl ⟨rfl, rfl⟩⟩
  exact hlink.mem_edgeCut_iff

/-- A connecting edge `.inr (i, true)` lies in the edge cut of `U` if and only if `(i, c)` and
`(cyclicNext t i, b)` lie on opposite sides of `U`. -/
private theorem inr_true_mem_edgeCut_cyclicTwoEdgeJoin_iff {t : ℕ} [NeZero t] {G : Graph α β}
    {e₁ e₂ : β} {a b c d : α} (hb : b ∈ V(G)) (hc : c ∈ V(G))
    {U : Set (Fin t × α)} {i : Fin t} :
    Sum.inr (i, true) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U ↔
      (c ∈ copySlice U i ∧ b ∉ copySlice U (cyclicNext t i)) ∨
        (b ∈ copySlice U (cyclicNext t i) ∧ c ∉ copySlice U i) := by
  have hlink : (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).IsLink
      (.inr (i, true)) (i, c) (cyclicNext t i, b) := ⟨hb, hc, Or.inl ⟨rfl, rfl⟩⟩
  exact hlink.mem_edgeCut_iff

/-- In a finite loopless cyclically $4$-edge-connected cubic multigraph `G` with two independent
edges `e₁` and `e₂`, every nonempty proper vertex subset `S ⊂ V(G)` satisfies
`2 ≤ (G.edgeCut S \ {e₁, e₂}).ncard`. -/
theorem two_le_ncard_edgeCut_sdiff_pair_of_nonempty_of_ne {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    (hcyc : IsCyclicallyEdgeConnected G 4) {e₁ e₂ : β} {a b c d : α}
    (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ c d)
    (hdisj : Disjoint ({a, b} : Set α) {c, d}) {S : Set α}
    (hS : S ⊆ V(G)) (hne : S.Nonempty) (hproper : S ≠ V(G)) :
    2 ≤ (G.edgeCut S \ {e₁, e₂}).ncard := by
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  have hfinCut : (G.edgeCut S).Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  have hSfin : S.Finite := (Set.toFinite V(G)).subset hS
  have hS'fin : (V(G) \ S).Finite := (Set.toFinite V(G)).subset Set.sdiff_subset
  have hS'ne : (V(G) \ S).Nonempty := nonempty_sdiff_of_subset_of_ne hS hproper
  have h1 : 1 ≤ S.ncard := (Set.ncard_pos hSfin).mpr hne
  have h1' : 1 ≤ (V(G) \ S).ncard := (Set.ncard_pos hS'fin).mpr hS'ne
  have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.edgeCut S) {e₁, e₂} hfinCut
  have hnot_both_singleton : ∀ x : α, ¬ (e₁ ∈ G.edgeCut {x} ∧ e₂ ∈ G.edgeCut {x}) := by
    rintro x ⟨he₁x, he₂x⟩
    rw [h₁.mem_edgeCut_iff, Set.mem_singleton_iff, Set.mem_singleton_iff] at he₁x
    rw [h₂.mem_edgeCut_iff, Set.mem_singleton_iff, Set.mem_singleton_iff] at he₂x
    have hx₁ : x ∈ ({a, b} : Set α) := by rcases he₁x with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hx₂ : x ∈ ({c, d} : Set α) := by rcases he₂x with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  have hinter_singleton : ∀ x : α, (G.edgeCut {x} ∩ {e₁, e₂}).ncard ≤ 1 := by
    intro x
    by_cases he₁ : e₁ ∈ G.edgeCut {x}
    · have he₂ : e₂ ∉ G.edgeCut {x} := fun h ↦ hnot_both_singleton x ⟨he₁, h⟩
      have hsub : G.edgeCut {x} ∩ {e₁, e₂} ⊆ {e₁} := by
        rintro e ⟨he, he12⟩
        rcases Set.mem_insert_iff.mp he12 with rfl | he2
        · exact Set.mem_singleton e
        · obtain rfl := Set.mem_singleton_iff.mp he2
          exact (he₂ he).elim
      exact (Set.ncard_le_ncard hsub).trans (by simp)
    · have hsub : G.edgeCut {x} ∩ {e₁, e₂} ⊆ {e₂} := by
        rintro e ⟨he, he12⟩
        rcases Set.mem_insert_iff.mp he12 with rfl | he2
        · exact (he₁ he).elim
        · exact he2
      exact (Set.ncard_le_ncard hsub).trans (by simp)
  by_cases hS1 : S.ncard = 1
  · have hcut3 := ncard_edgeCut_eq_three_of_ncard_eq_one hG hS hS1
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp hS1
    have hinter := hinter_singleton x
    omega
  · by_cases hS'1 : (V(G) \ S).ncard = 1
    · have hcut3 := ncard_edgeCut_eq_three_of_ncard_diff_eq_one hG hS'1
      obtain ⟨x, hx_eq⟩ := Set.ncard_eq_one.mp hS'1
      have hinter : (G.edgeCut S ∩ {e₁, e₂}).ncard ≤ 1 := by
        rw [← G.edgeCut_vertexSet_diff, hx_eq]; exact hinter_singleton x
      omega
    · have hcut4 := four_le_ncard_edgeCut_of_two_le_of_two_le hG hcyc hS (by omega) (by omega)
      have hinter : (G.edgeCut S ∩ {e₁, e₂}).ncard ≤ 2 := by
        have hle := Set.ncard_le_ncard
          (Set.inter_subset_right : G.edgeCut S ∩ {e₁, e₂} ⊆ {e₁, e₂}) (Set.toFinite {e₁, e₂})
        exact hle.trans ((Set.ncard_insert_le e₁ {e₂}).trans (by simp))
      omega

/-- Two distinct slices `i ≠ j` that each contribute at least $2$ internal cut edges yield
`4 ≤ (H.edgeCut U).ncard`. -/
private theorem four_le_ncard_edgeCut_of_two_nontrivial_slices {t : ℕ} [NeZero t]
    {G : Graph α β} [Finite E(G)] {e₁ e₂ : β} {a b c d : α}
    (hfinH : Finite E(cyclicTwoEdgeJoin t G e₁ e₂ a b c d))
    {U : Set (Fin t × α)} {i j : Fin t} (hij : i ≠ j)
    (hi : 2 ≤ (G.edgeCut (copySlice U i) \ {e₁, e₂}).ncard)
    (hj : 2 ≤ (G.edgeCut (copySlice U j) \ {e₁, e₂}).ncard) :
    4 ≤ ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U).ncard := by
  let fi : β → (Fin t × β) ⊕ (Fin t × Bool) := fun e ↦ .inl (i, e)
  let fj : β → (Fin t × β) ⊕ (Fin t × Bool) := fun e ↦ .inl (j, e)
  have hfi_inj : Function.Injective fi := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  have hfj_inj : Function.Injective fj := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  let Ai := fi '' (G.edgeCut (copySlice U i) \ {e₁, e₂})
  let Aj := fj '' (G.edgeCut (copySlice U j) \ {e₁, e₂})
  have hsub : Ai ∪ Aj ⊆ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> exact inl_mem_edgeCut_cyclicTwoEdgeJoin_iff.mpr he
  have hdisj : Disjoint Ai Aj := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact hij (Prod.mk.inj (Sum.inl.inj h)).1.symm
  have hfinAi : Ai.Finite := ((Set.toFinite E(G)).subset
    (Set.sdiff_subset.trans G.edgeCut_subset_edgeSet)).image fi
  have hfinAj : Aj.Finite := ((Set.toFinite E(G)).subset
    (Set.sdiff_subset.trans G.edgeCut_subset_edgeSet)).image fj
  have hfinCut : ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U).Finite :=
    (Set.toFinite _).subset (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut_subset_edgeSet
  have hle := Set.ncard_le_ncard hsub hfinCut
  rw [Set.ncard_union_eq hdisj hfinAi hfinAj,
    Set.ncard_image_of_injective _ hfi_inj,
    Set.ncard_image_of_injective _ hfj_inj] at hle
  omega

/-- A slice `i₀` contributing at least $2$ internal cut edges together with an index `r`
contributing both connecting edges `.inr (r, false)` and `.inr (r, true)` yields
`4 ≤ (H.edgeCut U).ncard`. -/
private theorem four_le_ncard_edgeCut_of_nontrivial_and_pair_inr {t : ℕ} [NeZero t]
    {G : Graph α β} [Finite E(G)] {e₁ e₂ : β} {a b c d : α}
    (hfinH : Finite E(cyclicTwoEdgeJoin t G e₁ e₂ a b c d))
    {U : Set (Fin t × α)} {i₀ r : Fin t}
    (hi₀ : 2 ≤ (G.edgeCut (copySlice U i₀) \ {e₁, e₂}).ncard)
    (hr_false : Sum.inr (r, false) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U)
    (hr_true : Sum.inr (r, true) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U) :
    4 ≤ ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U).ncard := by
  let fi : β → (Fin t × β) ⊕ (Fin t × Bool) := fun e ↦ .inl (i₀, e)
  have hfi_inj : Function.Injective fi := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  let Ai := fi '' (G.edgeCut (copySlice U i₀) \ {e₁, e₂})
  let Br : Set ((Fin t × β) ⊕ (Fin t × Bool)) := {.inr (r, false), .inr (r, true)}
  have hsub : Ai ∪ Br ⊆ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U := by
    rintro e (⟨f, hf, rfl⟩ | he)
    · exact inl_mem_edgeCut_cyclicTwoEdgeJoin_iff.mpr hf
    · rcases Set.mem_insert_iff.mp he with rfl | he
      · exact hr_false
      · exact (Set.mem_singleton_iff.mp he) ▸ hr_true
  have hdisj : Disjoint Ai Br := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ (h | h) <;> cases h
  have hfinAi : Ai.Finite := ((Set.toFinite E(G)).subset
    (Set.sdiff_subset.trans G.edgeCut_subset_edgeSet)).image fi
  have hfinCut : ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U).Finite :=
    (Set.toFinite _).subset (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut_subset_edgeSet
  have hBr : Br.ncard = 2 :=
    Set.ncard_pair fun h ↦ Bool.false_ne_true (Prod.mk.inj (Sum.inr.inj h)).2
  have hle := Set.ncard_le_ncard hsub hfinCut
  rw [Set.ncard_union_eq hdisj hfinAi (Set.toFinite Br),
    Set.ncard_image_of_injective _ hfi_inj, hBr] at hle
  omega

/-- Two distinct indices `r₁ ≠ r₂` that each contribute both connecting edges `.inr (r, false)` and
`.inr (r, true)` to `H.edgeCut U` yield `4 ≤ (H.edgeCut U).ncard`. -/
private theorem four_le_ncard_edgeCut_of_two_pair_inr {t : ℕ} [NeZero t]
    {G : Graph α β} {e₁ e₂ : β} {a b c d : α}
    (hfinH : Finite E(cyclicTwoEdgeJoin t G e₁ e₂ a b c d))
    {U : Set (Fin t × α)} {r₁ r₂ : Fin t} (hr : r₁ ≠ r₂)
    (hr₁_false : Sum.inr (r₁, false) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U)
    (hr₁_true : Sum.inr (r₁, true) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U)
    (hr₂_false : Sum.inr (r₂, false) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U)
    (hr₂_true : Sum.inr (r₂, true) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U) :
    4 ≤ ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U).ncard := by
  let B₁ : Set ((Fin t × β) ⊕ (Fin t × Bool)) := {.inr (r₁, false), .inr (r₁, true)}
  let B₂ : Set ((Fin t × β) ⊕ (Fin t × Bool)) := {.inr (r₂, false), .inr (r₂, true)}
  have hsub : B₁ ∪ B₂ ⊆ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U := by
    rintro e (he | he)
    · rcases Set.mem_insert_iff.mp he with rfl | he
      · exact hr₁_false
      · exact (Set.mem_singleton_iff.mp he) ▸ hr₁_true
    · rcases Set.mem_insert_iff.mp he with rfl | he
      · exact hr₂_false
      · exact (Set.mem_singleton_iff.mp he) ▸ hr₂_true
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    rintro e (rfl | rfl) (h | h) <;> exact hr (Prod.mk.inj (Sum.inr.inj h)).1
  have hfinCut : ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U).Finite :=
    (Set.toFinite _).subset (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut_subset_edgeSet
  have hB₁ : B₁.ncard = 2 :=
    Set.ncard_pair fun h ↦ Bool.false_ne_true (Prod.mk.inj (Sum.inr.inj h)).2
  have hB₂ : B₂.ncard = 2 :=
    Set.ncard_pair fun h ↦ Bool.false_ne_true (Prod.mk.inj (Sum.inr.inj h)).2
  have hle := Set.ncard_le_ncard hsub hfinCut
  rw [Set.ncard_union_eq hdisj (Set.toFinite B₁) (Set.toFinite B₂), hB₁, hB₂] at hle
  omega

/-- Lower bound `4 ≤ (H.edgeCut U).ncard` when `U` is supported in a single copy `i₀`
(`∀ j ≠ i₀, copySlice U j = ∅`), `ContainsCycle (H.induce U)`, and `copySlice U i₀ ≠ V(G)`. -/
private theorem four_le_ncard_edgeCut_of_single_slice {t : ℕ} [NeZero t] (ht : 2 ≤ t)
    {G : Graph α β} [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    (hcyc : IsCyclicallyEdgeConnected G 4) {e₁ e₂ : β} {a b c d : α}
    (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ c d)
    (hdisj : Disjoint ({a, b} : Set α) {c, d})
    (hfinH : Finite E(cyclicTwoEdgeJoin t G e₁ e₂ a b c d))
    {U : Set (Fin t × α)} (hU : U ⊆ V(cyclicTwoEdgeJoin t G e₁ e₂ a b c d))
    (hU_cyc : ContainsCycle ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).induce U))
    {i₀ : Fin t} (hproper : copySlice U i₀ ≠ V(G))
    (hempty : ∀ j ≠ i₀, copySlice U j = ∅) :
    4 ≤ ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U).ncard := by
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  have : (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).Loopless :=
    loopless_cyclicTwoEdgeJoin t G e₁ e₂ hdisj
  let S := copySlice U i₀
  have hS : S ⊆ V(G) := copySlice_subset_vertexSet hU i₀
  have hU_eq : U = Prod.mk i₀ '' S := by
    ext ⟨j, x⟩
    simp only [Set.mem_image, Prod.mk.injEq, exists_eq_right_right]
    by_cases hj : j = i₀
    · subst j; simp [S]
    · refine ⟨fun hx ↦ ?_, fun ⟨_, h⟩ ↦ (hj h.symm).elim⟩
      have hxS : x ∈ copySlice U j := hx
      rw [hempty j hj] at hxS; exact hxS.elim
  have hUfin : U.Finite := (Set.toFinite V(cyclicTwoEdgeJoin t G e₁ e₂ a b c d)).subset hU
  have hU2 : 2 ≤ U.ncard := hU_cyc.two_le_ncard_of_induce hUfin
  have hS2 : 2 ≤ S.ncard := by
    rwa [hU_eq, Set.ncard_image_of_injective _ (Prod.mk_right_injective i₀)] at hU2
  have hSne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hi₀_int : 2 ≤ (G.edgeCut S \ {e₁, e₂}).ncard :=
    two_le_ncard_edgeCut_sdiff_pair_of_nonempty_of_ne hG hcyc h₁ h₂ hdisj hS hSne hproper
  have hprev_empty : copySlice U (cyclicPrev t i₀) = ∅ :=
    hempty (cyclicPrev t i₀) (cyclicPrev_ne_self ht i₀)
  have hnext_empty : copySlice U (cyclicNext t i₀) = ∅ :=
    hempty (cyclicNext t i₀) (cyclicNext_ne_self ht i₀)
  have ha_cut : a ∈ S →
      Sum.inr (cyclicPrev t i₀, false) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U :=
    fun haS ↦ (inr_false_mem_edgeCut_cyclicTwoEdgeJoin_iff h₁.left_mem h₂.right_mem).mpr
      (Or.inr ⟨by simpa [S] using haS, by simp [hprev_empty]⟩)
  have hb_cut : b ∈ S →
      Sum.inr (cyclicPrev t i₀, true) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U :=
    fun hbS ↦ (inr_true_mem_edgeCut_cyclicTwoEdgeJoin_iff h₁.right_mem h₂.left_mem).mpr
      (Or.inr ⟨by simpa [S] using hbS, by simp [hprev_empty]⟩)
  have hc_cut : c ∈ S →
      Sum.inr (i₀, true) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U := fun hcS ↦
    (inr_true_mem_edgeCut_cyclicTwoEdgeJoin_iff h₁.right_mem h₂.left_mem).mpr
      (Or.inl ⟨hcS, by simp [hnext_empty]⟩)
  have hd_cut : d ∈ S →
      Sum.inr (i₀, false) ∈ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U := fun hdS ↦
    (inr_false_mem_edgeCut_cyclicTwoEdgeJoin_iff h₁.left_mem h₂.right_mem).mpr
      (Or.inl ⟨hdS, by simp [hnext_empty]⟩)
  have hS'fin : (V(G) \ S).Finite := (Set.toFinite V(G)).subset Set.sdiff_subset
  have hS'ne : (V(G) \ S).Nonempty := nonempty_sdiff_of_subset_of_ne hS hproper
  have hS'1_le : 1 ≤ (V(G) \ S).ncard := (Set.ncard_pos hS'fin).mpr hS'ne
  by_cases hS'1 : (V(G) \ S).ncard = 1
  · obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hS'1
    have hmem_S_of_ne : ∀ x ∈ V(G), x ≠ z → x ∈ S := fun x hxV hxz ↦
      by_contra fun hxS ↦ hxz (Set.mem_singleton_iff.mp (hz_eq ▸ ⟨hxV, hxS⟩))
    by_cases hz_ab : z ∈ ({a, b} : Set α)
    · have hz_cd : z ∉ ({c, d} : Set α) := Set.disjoint_left.mp hdisj hz_ab
      have hcS : c ∈ S := hmem_S_of_ne c h₂.left_mem (fun h ↦ hz_cd (h ▸ Set.mem_insert c {d}))
      have hdS : d ∈ S := hmem_S_of_ne d h₂.right_mem
        (fun h ↦ hz_cd (h ▸ Set.mem_insert_of_mem c (Set.mem_singleton d)))
      exact four_le_ncard_edgeCut_of_nontrivial_and_pair_inr hfinH hi₀_int
        (hd_cut hdS) (hc_cut hcS)
    · have haS : a ∈ S := hmem_S_of_ne a h₁.left_mem (fun h ↦ hz_ab (h ▸ Set.mem_insert a {b}))
      have hbS : b ∈ S := hmem_S_of_ne b h₁.right_mem
        (fun h ↦ hz_ab (h ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)))
      exact four_le_ncard_edgeCut_of_nontrivial_and_pair_inr hfinH hi₀_int
        (ha_cut haS) (hb_cut hbS)
  · have hcut4 := four_le_ncard_edgeCut_of_two_le_of_two_le hG hcyc hS hS2 (by omega)
    classical
    let b₁ : Bool := if a ∈ S then false else true
    let b₂ : Bool := if c ∈ S then true else false
    let φ : β → (Fin t × β) ⊕ (Fin t × Bool) :=
      fun e ↦ if e = e₁ then .inr (cyclicPrev t i₀, b₁)
        else if e = e₂ then .inr (i₀, b₂)
        else .inl (i₀, e)
    have hprev_ne : cyclicPrev t i₀ ≠ i₀ := cyclicPrev_ne_self ht i₀
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      by_cases hx1 : x = e₁ <;> by_cases hy1 : y = e₁ <;>
        by_cases hx2 : x = e₂ <;> by_cases hy2 : y = e₂ <;>
        simp_all [φ, hprev_ne.symm]
    have hφ_sub : φ '' G.edgeCut S ⊆ (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U := by
      rintro _ ⟨e, he, rfl⟩
      by_cases he1 : e = e₁
      · subst e
        simp only [φ, ↓reduceIte, b₁]
        rcases h₁.mem_edgeCut_iff.mp he with ⟨haS, _⟩ | ⟨hbS, haS⟩
        · simp only [haS, ↓reduceIte]; exact ha_cut haS
        · simp only [haS, ↓reduceIte]; exact hb_cut hbS
      · by_cases he2 : e = e₂
        · subst e
          simp only [φ, he1, ↓reduceIte, b₂]
          rcases h₂.mem_edgeCut_iff.mp he with ⟨hcS, _⟩ | ⟨hdS, hcS⟩
          · simp only [hcS, ↓reduceIte]; exact hc_cut hcS
          · simp only [hcS, ↓reduceIte]; exact hd_cut hdS
        · simp only [φ, he1, he2, ↓reduceIte]
          exact inl_mem_edgeCut_cyclicTwoEdgeJoin_iff.mpr
            ⟨he, fun h ↦ (Set.mem_insert_iff.mp h).elim he1
              (fun h' ↦ he2 (Set.mem_singleton_iff.mp h'))⟩
    have hfinCut : ((cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut U).Finite :=
      (Set.toFinite _).subset (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).edgeCut_subset_edgeSet
    have hle := Set.ncard_le_ncard hφ_sub hfinCut
    rw [Set.ncard_image_of_injective _ hφ_inj] at hle
    omega

/-- **Preservation of cyclic $4$-edge-connectivity under the two-edge cyclic join**: if `G` is a
finite loopless cyclically $4$-edge-connected cubic multigraph, `e₁ = ab` and `e₂ = cd` are two
independent edges of `G`, and `2 ≤ t`, then `cyclicTwoEdgeJoin t G e₁ e₂ a b c d` is cyclically
$4$-edge-connected. -/
theorem isCyclicallyEdgeConnected_four_cyclicTwoEdgeJoin {t : ℕ} [NeZero t] (ht : 2 ≤ t)
    {G : Graph α β} [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    (hcyc : IsCyclicallyEdgeConnected G 4) {e₁ e₂ : β} {a b c d : α}
    (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ c d)
    (hdisj : Disjoint ({a, b} : Set α) {c, d}) :
    IsCyclicallyEdgeConnected (cyclicTwoEdgeJoin t G e₁ e₂ a b c d) 4 := by
  let H := cyclicTwoEdgeJoin t G e₁ e₂ a b c d
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  have hH_reg : H.IsRegularOfDegree 3 :=
    isRegularOfDegree_three_cyclicTwoEdgeJoin t hG h₁ h₂ hdisj
  have hfinH : Finite E(H) := finite_edgeSet_of_isRegularOfDegree hH_reg
  rw [isCyclicallyEdgeConnected_iff_ncard]
  refine ⟨connected_cyclicTwoEdgeJoin t hG hcyc h₁ h₂, ?_⟩
  intro U hU hU_cyc hU'_cyc
  let IsNontrivial : Fin t → Prop := fun i ↦ (copySlice U i).Nonempty ∧ copySlice U i ≠ V(G)
  have htriv : ∀ i : Fin t, ¬ IsNontrivial i → copySlice U i = ∅ ∨ copySlice U i = V(G) := by
    intro i hi
    by_cases hne : (copySlice U i).Nonempty
    · exact Or.inr (by_contra fun hneV ↦ hi ⟨hne, hneV⟩)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  have hint_ge2 : ∀ i : Fin t, IsNontrivial i →
      2 ≤ (G.edgeCut (copySlice U i) \ {e₁, e₂}).ncard :=
    fun i ⟨hne, hproper⟩ ↦ two_le_ncard_edgeCut_sdiff_pair_of_nonempty_of_ne
      hG hcyc h₁ h₂ hdisj (copySlice_subset_vertexSet hU i) hne hproper
  have hinr_V_empty : ∀ r : Fin t, copySlice U r = V(G) → copySlice U (cyclicNext t r) = ∅ →
      Sum.inr (r, false) ∈ H.edgeCut U ∧ Sum.inr (r, true) ∈ H.edgeCut U := by
    intro r hrV hrE
    refine ⟨?_, ?_⟩
    · rw [inr_false_mem_edgeCut_cyclicTwoEdgeJoin_iff h₁.left_mem h₂.right_mem, hrV, hrE]
      exact Or.inl ⟨h₂.right_mem, Set.notMem_empty a⟩
    · rw [inr_true_mem_edgeCut_cyclicTwoEdgeJoin_iff h₁.right_mem h₂.left_mem, hrV, hrE]
      exact Or.inl ⟨h₂.left_mem, Set.notMem_empty b⟩
  have hinr_empty_V : ∀ r : Fin t, copySlice U r = ∅ → copySlice U (cyclicNext t r) = V(G) →
      Sum.inr (r, false) ∈ H.edgeCut U ∧ Sum.inr (r, true) ∈ H.edgeCut U := by
    intro r hrE hrV
    refine ⟨?_, ?_⟩
    · rw [inr_false_mem_edgeCut_cyclicTwoEdgeJoin_iff h₁.left_mem h₂.right_mem, hrE, hrV]
      exact Or.inr ⟨h₁.left_mem, Set.notMem_empty d⟩
    · rw [inr_true_mem_edgeCut_cyclicTwoEdgeJoin_iff h₁.right_mem h₂.left_mem, hrE, hrV]
      exact Or.inr ⟨h₁.right_mem, Set.notMem_empty c⟩
  by_cases h2 : ∃ i j : Fin t, i ≠ j ∧ IsNontrivial i ∧ IsNontrivial j
  · obtain ⟨i, j, hij, hi, hj⟩ := h2
    exact four_le_ncard_edgeCut_of_two_nontrivial_slices hfinH hij (hint_ge2 i hi) (hint_ge2 j hj)
  · by_cases h1 : ∃ i₀ : Fin t, IsNontrivial i₀
    · obtain ⟨i₀, hi₀⟩ := h1
      have huniq : ∀ j ≠ i₀, copySlice U j = ∅ ∨ copySlice U j = V(G) :=
        fun j hj ↦ htriv j (fun hj_nt ↦ h2 ⟨i₀, j, hj.symm, hi₀, hj_nt⟩)
      by_cases hmixed : (∃ j₁ : Fin t, copySlice U j₁ = V(G)) ∧ (∃ j₂ : Fin t, copySlice U j₂ = ∅)
      · obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hmixed
        have hVne : V(G) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨a, h₁.left_mem⟩
        obtain ⟨r₁, hr₁, hr₁_next⟩ :=
          exists_and_not_cyclicNext (P := fun j ↦ copySlice U j = V(G)) hj₁ (hj₂ ▸ hVne.symm)
        obtain ⟨r₂, hr₂, hr₂_next⟩ :=
          exists_and_not_cyclicNext (P := fun j ↦ copySlice U j = ∅) hj₂ (hj₁ ▸ hVne)
        by_cases hnext₁ : cyclicNext t r₁ = i₀
        · have hnext₂ : cyclicNext t r₂ ≠ i₀ := fun hnext₂ ↦
            hVne (by rw [← hr₁, cyclicNext_injective t (hnext₁.trans hnext₂.symm), hr₂])
          obtain ⟨hfalse, htrue⟩ :=
            hinr_empty_V r₂ hr₂ ((huniq (cyclicNext t r₂) hnext₂).resolve_left hr₂_next)
          exact four_le_ncard_edgeCut_of_nontrivial_and_pair_inr hfinH (hint_ge2 i₀ hi₀)
            hfalse htrue
        · obtain ⟨hfalse, htrue⟩ :=
            hinr_V_empty r₁ hr₁ ((huniq (cyclicNext t r₁) hnext₁).resolve_right hr₁_next)
          exact four_le_ncard_edgeCut_of_nontrivial_and_pair_inr hfinH (hint_ge2 i₀ hi₀)
            hfalse htrue
      · by_cases hall_V : ∃ j₁ : Fin t, copySlice U j₁ = V(G)
        · have hall : ∀ j ≠ i₀, copySlice U j = V(G) := fun j hj ↦
            (huniq j hj).resolve_left fun h_emp ↦ hmixed ⟨hall_V, ⟨j, h_emp⟩⟩
          have hi₀'_proper : copySlice (V(H) \ U) i₀ ≠ V(G) := by
            rw [copySlice_diff]
            obtain ⟨x, hx⟩ := hi₀.1
            intro heq
            have hxV : x ∈ V(G) := copySlice_subset_vertexSet hU i₀ hx
            have hxDiff : x ∈ V(G) \ copySlice U i₀ := by rw [heq]; exact hxV
            exact hxDiff.2 hx
          have hempty' : ∀ j ≠ i₀, copySlice (V(H) \ U) j = ∅ := by
            intro j hj; rw [copySlice_diff, hall j hj, Set.sdiff_self]
          rw [← H.edgeCut_vertexSet_diff]
          exact four_le_ncard_edgeCut_of_single_slice ht hG hcyc h₁ h₂ hdisj hfinH
            Set.sdiff_subset hU'_cyc hi₀'_proper hempty'
        · have hempty : ∀ j ≠ i₀, copySlice U j = ∅ := fun j hj ↦
            (huniq j hj).resolve_right fun h_V ↦ hall_V ⟨j, h_V⟩
          exact four_le_ncard_edgeCut_of_single_slice ht hG hcyc h₁ h₂ hdisj hfinH
            hU hU_cyc hi₀.2 hempty
    · have hall : ∀ i : Fin t, copySlice U i = ∅ ∨ copySlice U i = V(G) :=
        fun i ↦ htriv i (fun hi ↦ h1 ⟨i, hi⟩)
      obtain ⟨⟨i₁, x₁⟩, hx₁⟩ := hU_cyc.nonempty_vertexSet
      rw [Graph.vertexSet_induce] at hx₁
      have hj₁ : copySlice U i₁ = V(G) :=
        (hall i₁).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x₁, hx₁⟩)
      obtain ⟨⟨i₂, x₂⟩, hx₂⟩ := hU'_cyc.nonempty_vertexSet
      rw [Graph.vertexSet_induce] at hx₂
      have hx₂V : x₂ ∈ V(G) := mem_vertexSet_cyclicTwoEdgeJoin.mp hx₂.1
      have hj₂ : copySlice U i₂ = ∅ :=
        (hall i₂).resolve_right (fun heq ↦ hx₂.2 (by change x₂ ∈ copySlice U i₂; rwa [heq]))
      have hVne : V(G) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨a, h₁.left_mem⟩
      obtain ⟨r₁, hr₁, hr₁_next⟩ :=
        exists_and_not_cyclicNext (P := fun j ↦ copySlice U j = V(G)) hj₁ (hj₂ ▸ hVne.symm)
      obtain ⟨r₂, hr₂, hr₂_next⟩ :=
        exists_and_not_cyclicNext (P := fun j ↦ copySlice U j = ∅) hj₂ (hj₁ ▸ hVne)
      obtain ⟨hr₁_false, hr₁_true⟩ :=
        hinr_V_empty r₁ hr₁ ((hall (cyclicNext t r₁)).resolve_right hr₁_next)
      obtain ⟨hr₂_false, hr₂_true⟩ :=
        hinr_empty_V r₂ hr₂ ((hall (cyclicNext t r₂)).resolve_left hr₂_next)
      exact four_le_ncard_edgeCut_of_two_pair_inr hfinH
        (fun heq ↦ hVne (by rw [← hr₁, heq, hr₂]))
        hr₁_false hr₁_true hr₂_false hr₂_true

end Papers.arxiv_2104_09241

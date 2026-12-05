module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yan Cao, Guantao Chen, and Songling Shan,
"An improvement to the vertex-splitting conjecture", arXiv:2103.05171 (v1),
https://arxiv.org/abs/2103.05171. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.EdgeColoring.DeletedPetersen
public import PaperLib.Combinatorics.EdgeColoring.Kierstead
public import Papers.arxiv_2103_05171.Defs

/-!
# Four-Vertex Kierstead Paths and Full-Deficiency Pair Properties

Four-vertex Kierstead path elementarity and missing-color intersection bounds, the non-elementary
four-vertex Kierstead path counterexample in the deleted-vertex Petersen graph $P^*$, and degree,
distance, and parity properties of Class 2 graphs possessing a critical full-deficiency pair for
Yan Cao, Guantao Chen, and Songling Shan, *An improvement to the vertex-splitting conjecture*
(`arXiv:2103.05171v1`).

## Main declarations

- **Four-vertex Kierstead paths**:
  `Papers.arxiv_2103_05171.kierstead_quad_isElementary`,
  `Papers.arxiv_2103_05171.kierstead_quad_ncard_missingColorSet_inter_le_one`,
  `Papers.arxiv_2103_05171.kierstead_quad_lemma`.
- **Non-elementary four-vertex Kierstead path in $P^*$**:
  `Papers.arxiv_2103_05171.isKiersteadPath_deletedPetersenSpokeColoring`,
  `Papers.arxiv_2103_05171.isKiersteadPath_deletedPetersenSpokeMaxColoring`,
  `Papers.arxiv_2103_05171.deletedPetersen_nonElementary_kierstead_witness`.
- **Full-deficiency pairs in Class 2 graphs**:
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_eq_maxDegree_of_mem_neighborSet_union`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_ge_of_edistToSet_eq_two`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_eq_maxDegree_of_edistToSet_eq_two`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_ge_of_min_dist_eq_two`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_eq_maxDegree_of_min_dist_eq_two`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_ge_of_card_sub_le_degree`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_eq_maxDegree_of_card_sub_le_degree`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_ge_of_card_sub_card_le_degree`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.degree_eq_maxDegree_of_card_sub_card_le_degree`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.exists_degree_lt_maxDegree_of_odd`,
  `Papers.arxiv_2103_05171.classTwo_fullDeficiencyPair_properties`.
- **Uncolored-edge shifting across full-deficiency pairs**:
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.isIndexCriticalEdge_of_adj_ne`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.shift_of_degree_eq_maxDegree`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.exists_other_neighbor_of_degree_eq_maxDegree`.

## Source correspondence

Corresponds to `SplitVertex_030821.tex` (`arXiv:2103.05171v1`):
- Section 2.1 (``): four-vertex Kierstead path elementarity under
  `min (G.degree v₁) (G.degree v₂) < G.maxDegree` and missing-color intersection bound
  (`kierstead_quad_isElementary`, `kierstead_quad_ncard_missingColorSet_inter_le_one`,
  `kierstead_quad_lemma`).
- Section 3 (``): non-elementary four-vertex Kierstead path in a proper `3`-coloring of
  $P^* - e$ (`isKiersteadPath_deletedPetersenSpokeColoring`,
  `isKiersteadPath_deletedPetersenSpokeMaxColoring`,
  `deletedPetersen_nonElementary_kierstead_witness`).
- Section 3 (``): neighborhood degree saturation, distance-`2`
  and co-neighborhood degree bounds, and odd-order sub-maximum-degree pairing for critical
  full-deficiency pairs (`IsFullDeficiencyPair.degree_eq_maxDegree_of_mem_neighborSet_union`,
  `IsFullDeficiencyPair.degree_ge_of_edistToSet_eq_two`,
  `IsFullDeficiencyPair.degree_eq_maxDegree_of_edistToSet_eq_two`,
  `IsFullDeficiencyPair.degree_ge_of_card_sub_le_degree`,
  `IsFullDeficiencyPair.degree_eq_maxDegree_of_card_sub_le_degree`,
  `IsFullDeficiencyPair.exists_degree_lt_maxDegree_of_odd`,
  `classTwo_fullDeficiencyPair_properties`), together with full-deficiency criticality transfer to
  the second neighbor of a degree-`2` endpoint (`IsFullDeficiencyPair.shift_of_degree_eq_maxDegree`,
  `IsFullDeficiencyPair.exists_other_neighbor_of_degree_eq_maxDegree`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_05171

/-! ### Four-vertex Kierstead paths -/

section KiersteadQuad

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Four-vertex Kierstead path elementarity.** In a finite Class 2 simple graph `G`, if `φ` is a
proper `G.maxDegree`-edge-coloring of `G.deleteEdges {e}` and `[v₀, v₁, v₂, v₃]` is a `4`-vertex
Kierstead path with `min (G.degree v₁) (G.degree v₂) < G.maxDegree`, then `{v₀, v₁, v₂, v₃}` is
`φ`-elementary. -/
theorem kierstead_quad_isElementary (hc2 : G.IsClassTwo) {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {v₀ v₁ v₂ v₃ : V}
    (hK : φ.IsKiersteadPath G e [v₀, v₁, v₂, v₃])
    (hmin : min (G.degree v₁) (G.degree v₂) < G.maxDegree) :
    φ.IsElementary ({v₀, v₁, v₂, v₃} : Set V) :=
  hK.isElementary_of_min_degree_lt hc2 hφ hmin

/-- **Four-vertex Kierstead path missing-color intersection bound.** In a finite Class 2 simple
graph `G`, for every proper `G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {e}` and every
`4`-vertex Kierstead path `[v₀, v₁, v₂, v₃]`, at most one color missing at `v₃` belongs to
`φ.missingColorSet v₀ ∪ φ.missingColorSet v₁`. -/
theorem kierstead_quad_ncard_missingColorSet_inter_le_one (hc2 : G.IsClassTwo) {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {v₀ v₁ v₂ v₃ : V}
    (hK : φ.IsKiersteadPath G e [v₀, v₁, v₂, v₃]) :
    (φ.missingColorSet v₃ ∩ (φ.missingColorSet v₀ ∪ φ.missingColorSet v₁)).ncard ≤ 1 :=
  hK.ncard_missingColorSet_inter_le_one hc2 hφ

/-- **Four-vertex Kierstead path lemma.** Combined elementarity under
`min (G.degree v₁) (G.degree v₂) < G.maxDegree` and missing-color intersection bound `≤ 1` for a
`4`-vertex Kierstead path `[v₀, v₁, v₂, v₃]` in a finite Class 2 simple graph `G`. -/
theorem kierstead_quad_lemma (hc2 : G.IsClassTwo) {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {v₀ v₁ v₂ v₃ : V}
    (hK : φ.IsKiersteadPath G e [v₀, v₁, v₂, v₃]) :
    (min (G.degree v₁) (G.degree v₂) < G.maxDegree →
      φ.IsElementary ({v₀, v₁, v₂, v₃} : Set V)) ∧
    (φ.missingColorSet v₃ ∩ (φ.missingColorSet v₀ ∪ φ.missingColorSet v₁)).ncard ≤ 1 :=
  ⟨kierstead_quad_isElementary hc2 hφ hK,
    kierstead_quad_ncard_missingColorSet_inter_le_one hc2 hφ hK⟩

end KiersteadQuad

/-! ### Non-elementary four-vertex Kierstead path in the deleted-vertex Petersen graph $P^*$ -/

section DeletedPetersenWitness

/-- The `4`-vertex sequence `[deletedPetersenA2, deletedPetersenX0, deletedPetersenX1,
deletedPetersenA3]` is a Kierstead path in `deletedPetersenGraph` with respect to
`deletedPetersenSpokeEdge` and the `Fin 3`-coloring `deletedPetersenSpokeColoring`. -/
theorem isKiersteadPath_deletedPetersenSpokeColoring :
    SimpleGraph.deletedPetersenSpokeColoring.IsKiersteadPath
      SimpleGraph.deletedPetersenGraph SimpleGraph.deletedPetersenSpokeEdge
      [SimpleGraph.deletedPetersenA2, SimpleGraph.deletedPetersenX0,
       SimpleGraph.deletedPetersenX1, SimpleGraph.deletedPetersenA3] := by
  obtain ⟨h₁₃, hm₁₃⟩ :=
    SimpleGraph.exists_get_x1_a3_mem_missingColorSet_deletedPetersenSpokeColoring
  exact SimpleGraph.EdgeLabeling.isKiersteadPath_quad_iff.mpr
    ⟨SimpleGraph.deletedPetersenSpokeEdge_def,
     SimpleGraph.nodup_deletedPetersenKiersteadList,
     SimpleGraph.deletedPetersenGraph_adj_a2_x0,
     SimpleGraph.deletedPetersenGraph_adj_x0_x1,
     SimpleGraph.deletedPetersenGraph_adj_x1_a3,
     SimpleGraph.exists_get_x0_x1_mem_missingColorSet_deletedPetersenSpokeColoring,
     ⟨h₁₃, Or.inl hm₁₃⟩⟩

/-- The `4`-vertex sequence `[deletedPetersenA2, deletedPetersenX0, deletedPetersenX1,
deletedPetersenA3]` is a Kierstead path in `deletedPetersenGraph` with respect to
`deletedPetersenSpokeEdge` and the `Fin deletedPetersenGraph.maxDegree`-coloring
`deletedPetersenSpokeMaxColoring`. -/
theorem isKiersteadPath_deletedPetersenSpokeMaxColoring :
    SimpleGraph.deletedPetersenSpokeMaxColoring.IsKiersteadPath
      SimpleGraph.deletedPetersenGraph SimpleGraph.deletedPetersenSpokeEdge
      [SimpleGraph.deletedPetersenA2, SimpleGraph.deletedPetersenX0,
       SimpleGraph.deletedPetersenX1, SimpleGraph.deletedPetersenA3] := by
  obtain ⟨h₁₃, hm₁₃⟩ :=
    SimpleGraph.exists_get_x1_a3_mem_missingColorSet_deletedPetersenSpokeMaxColoring
  exact SimpleGraph.EdgeLabeling.isKiersteadPath_quad_iff.mpr
    ⟨SimpleGraph.deletedPetersenSpokeEdge_def,
     SimpleGraph.nodup_deletedPetersenKiersteadList,
     SimpleGraph.deletedPetersenGraph_adj_a2_x0,
     SimpleGraph.deletedPetersenGraph_adj_x0_x1,
     SimpleGraph.deletedPetersenGraph_adj_x1_a3,
     SimpleGraph.exists_get_x0_x1_mem_missingColorSet_deletedPetersenSpokeMaxColoring,
     ⟨h₁₃, Or.inl hm₁₃⟩⟩

/-- Complete counterexample witness in the `Δ`-critical graph `deletedPetersenGraph` ($P^*$, with
`Δ(P^*) = 3`): `deletedPetersenSpokeMaxColoring` properly `Δ`-colors `P^* - e` for the critical edge
`e = deletedPetersenSpokeEdge`, `[deletedPetersenA2, deletedPetersenX0, deletedPetersenX1,
deletedPetersenA3]` is a `4`-vertex Kierstead path whose two interior vertices have degree `Δ`, and
its vertex set is not elementary while achieving missing-color intersection size `1`. -/
theorem deletedPetersen_nonElementary_kierstead_witness :
    SimpleGraph.deletedPetersenGraph.IsDeltaCritical ∧
    SimpleGraph.deletedPetersenGraph.maxDegree = 3 ∧
    SimpleGraph.deletedPetersenGraph.IsIndexCriticalEdge SimpleGraph.deletedPetersenSpokeEdge ∧
    (SimpleGraph.deletedPetersenGraph.deleteEdges
      {SimpleGraph.deletedPetersenSpokeEdge}).IsProperEdgeColoring
        SimpleGraph.deletedPetersenSpokeMaxColoring ∧
    SimpleGraph.deletedPetersenSpokeMaxColoring.IsKiersteadPath
      SimpleGraph.deletedPetersenGraph SimpleGraph.deletedPetersenSpokeEdge
      [SimpleGraph.deletedPetersenA2, SimpleGraph.deletedPetersenX0,
       SimpleGraph.deletedPetersenX1, SimpleGraph.deletedPetersenA3] ∧
    min (SimpleGraph.deletedPetersenGraph.degree SimpleGraph.deletedPetersenX0)
      (SimpleGraph.deletedPetersenGraph.degree SimpleGraph.deletedPetersenX1) =
        SimpleGraph.deletedPetersenGraph.maxDegree ∧
    ¬ SimpleGraph.deletedPetersenSpokeMaxColoring.IsElementary
      ({SimpleGraph.deletedPetersenA2, SimpleGraph.deletedPetersenX0,
        SimpleGraph.deletedPetersenX1, SimpleGraph.deletedPetersenA3} :
        Set SimpleGraph.DeletedPetersenVert) ∧
    (SimpleGraph.deletedPetersenSpokeMaxColoring.missingColorSet SimpleGraph.deletedPetersenA3 ∩
      (SimpleGraph.deletedPetersenSpokeMaxColoring.missingColorSet SimpleGraph.deletedPetersenA2 ∪
        SimpleGraph.deletedPetersenSpokeMaxColoring.missingColorSet
          SimpleGraph.deletedPetersenX0)).ncard = 1 :=
  ⟨SimpleGraph.isDeltaCritical_deletedPetersenGraph,
   SimpleGraph.maxDegree_deletedPetersenGraph,
   SimpleGraph.isIndexCriticalEdge_deletedPetersenSpokeEdge,
   SimpleGraph.isProperEdgeColoring_deletedPetersenSpokeMaxColoring,
   isKiersteadPath_deletedPetersenSpokeMaxColoring,
   by rw [SimpleGraph.degree_deletedPetersenGraph_x0, SimpleGraph.degree_deletedPetersenGraph_x1,
        SimpleGraph.maxDegree_deletedPetersenGraph]; simp,
   SimpleGraph.not_isElementary_deletedPetersenSpokeMaxColoring,
   SimpleGraph.ncard_inter_missingColorSet_deletedPetersenSpokeMaxColoring⟩

end DeletedPetersenWitness

/-! ### Full-deficiency pairs in Class 2 graphs -/

private lemma edistToSet_pair_eq_two_of_min_dist {V : Type*} {G : SimpleGraph V} {a b x : V}
    (hconn : G.Connected) (hdist : min (G.dist x a) (G.dist x b) = 2) :
    G.edistToSet x {a, b} = 2 := by
  have hmono : Monotone (fun n : ℕ ↦ (n : ℕ∞)) := fun _ _ h ↦ Nat.cast_le.mpr h
  rw [hconn.edistToSet_pair_eq_natCast_min_dist, ← hmono.map_min, hdist]
  rfl

section FullDeficiencyProperties

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma exists_isProperEdgeColoring_of_isIndexCriticalEdge {a b : V}
    (hc2 : G.IsClassTwo) (hcrit : G.IsIndexCriticalEdge s(a, b)) :
    ∃ φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree),
      (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ :=
  SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    (hc2.isIndexCriticalEdge_iff_colorable.mp hcrit).2

private lemma degree_eq_maxDegree_of_missingColorSet_eq_empty {a b x : V}
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hxa : x ≠ a) (hxb : x ≠ b) (hemp : φ.missingColorSet x = ∅) :
    G.degree x = G.maxDegree := by
  have hnc := hφ.ncard_missingColorSet_deleteEdges_of_ne hxa hxb
  rw [hemp, Set.ncard_empty] at hnc
  have hle := G.degree_le_maxDegree x
  omega

private lemma degree_eq_maxDegree_of_adj_left {a b x : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) (hax : G.Adj a x) (hxb : x ≠ b) :
    G.degree x = G.maxDegree := by
  obtain ⟨φ, hφ⟩ := exists_isProperEdgeColoring_of_isIndexCriticalEdge hc2 hcrit
  have hxa : x ≠ a := G.ne_of_adj hax.symm
  have hax_del : (G.deleteEdges {s(a, b)}).Adj a x := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hax, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hxb'⟩ | ⟨hab', _⟩
    exacts [hxb hxb', hfull.ne hab']
  have hmem : φ.get a x hax_del ∈ φ.missingColorSet b := by
    rw [← hfull.incidentColorSet_left_eq hc2 hφ]
    exact φ.mem_incidentColorSet_of_adj hax_del
  have hF : φ.IsMultifan G s(a, b) a [b, x] :=
    SimpleGraph.EdgeLabeling.isMultifan_pair_iff.mpr
      ⟨rfl, hxb.symm, hfull.adj, hax, hax_del, hmem⟩
  have helem := multifan_isElementary hc2 hφ hF
  have hd_xa : Disjoint (φ.missingColorSet x) (φ.missingColorSet a) :=
    helem (by simp) (by simp) hxa
  have hd_xb : Disjoint (φ.missingColorSet x) (φ.missingColorSet b) :=
    helem (by simp) (by simp) hxb
  have hd_univ : Disjoint (φ.missingColorSet x) Set.univ := by
    rw [← hfull.missingColorSet_union_eq_univ hc2 hφ]
    exact Set.disjoint_union_right.mpr ⟨hd_xa, hd_xb⟩
  exact degree_eq_maxDegree_of_missingColorSet_eq_empty hφ hxa hxb
    (Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ Set.disjoint_left.mp hd_univ hc trivial)

/-- For a critical full-deficiency pair `(a, b)` in a finite Class 2 simple graph `G`, every vertex
in `(G.neighborSet a ∪ G.neighborSet b) \ {a, b}` has maximum degree `G.maxDegree`. -/
theorem IsFullDeficiencyPair.degree_eq_maxDegree_of_mem_neighborSet_union {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) :
    ∀ x ∈ (G.neighborSet a ∪ G.neighborSet b) \ {a, b}, G.degree x = G.maxDegree := by
  intro x ⟨hx_union, hx_not⟩
  have hxa : x ≠ a := fun h ↦ hx_not (by simp [h])
  have hxb : x ≠ b := fun h ↦ hx_not (by simp [h])
  rcases hx_union with hax | hbx
  · exact degree_eq_maxDegree_of_adj_left hfull hc2 hcrit hax hxb
  · exact degree_eq_maxDegree_of_adj_left hfull.symm hc2 (Sym2.eq_swap ▸ hcrit) hbx hxa

private lemma isKiersteadPath_quad_of_two_step_right {a b u x : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hxa : x ≠ a) (hxb : x ≠ b) (hnadj_xa : ¬ G.Adj x a)
    (hbu : G.Adj b u) (hux : G.Adj u x) :
    φ.IsKiersteadPath G s(a, b) [a, b, u, x] := by
  have hau : a ≠ u := fun h ↦ hnadj_xa (h ▸ hux.symm)
  have hbu_ne : b ≠ u := G.ne_of_adj hbu
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have hnodup : [a, b, u, x].Nodup := by
    simp [hfull.ne, hau, hxa.symm, hbu_ne, hxb.symm, hux_ne]
  have hbu_del : (G.deleteEdges {s(a, b)}).Adj b u :=
    SimpleGraph.adj_deleteEdges_singleton_of_ne hbu hau
  have hux_del : (G.deleteEdges {s(a, b)}).Adj u x := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hux, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨hua, _⟩ | ⟨hub, _⟩
    exacts [hau hua.symm, hbu_ne hub.symm]
  have hm_bu : φ.get b u hbu_del ∈ φ.missingColorSet a := by
    rw [← hfull.incidentColorSet_right_eq hc2 hφ]
    exact φ.mem_incidentColorSet_of_adj hbu_del
  have hm_ux : φ.get u x hux_del ∈ φ.missingColorSet a ∪ φ.missingColorSet b := by
    rw [hfull.missingColorSet_union_eq_univ hc2 hφ]
    exact Set.mem_univ _
  exact SimpleGraph.EdgeLabeling.isKiersteadPath_quad_iff.mpr
    ⟨rfl, hnodup, hfull.adj, hbu, hux, ⟨hbu_del, hm_bu⟩, ⟨hux_del, hm_ux⟩⟩

private lemma degree_ge_of_two_step_right {a b u x : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b))
    (hxa : x ≠ a) (hxb : x ≠ b) (hnadj_xa : ¬ G.Adj x a)
    (hbu : G.Adj b u) (hux : G.Adj u x) :
    G.maxDegree - 1 ≤ G.degree x := by
  obtain ⟨φ, hφ⟩ := exists_isProperEdgeColoring_of_isIndexCriticalEdge hc2 hcrit
  have hK := isKiersteadPath_quad_of_two_step_right hfull hc2 hφ hxa hxb hnadj_xa hbu hux
  have hle := kierstead_quad_ncard_missingColorSet_inter_le_one hc2 hφ hK
  rw [hfull.missingColorSet_union_eq_univ hc2 hφ, Set.inter_univ,
    hφ.ncard_missingColorSet_deleteEdges_of_ne hxa hxb] at hle
  omega

private lemma degree_eq_maxDegree_of_two_step_right {a b u x : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b))
    (hxa : x ≠ a) (hxb : x ≠ b) (hnadj_xa : ¬ G.Adj x a)
    (hbu : G.Adj b u) (hux : G.Adj u x) (hb : G.degree b < G.maxDegree) :
    G.degree x = G.maxDegree := by
  obtain ⟨φ, hφ⟩ := exists_isProperEdgeColoring_of_isIndexCriticalEdge hc2 hcrit
  have hK := isKiersteadPath_quad_of_two_step_right hfull hc2 hφ hxa hxb hnadj_xa hbu hux
  have helem := kierstead_quad_isElementary hc2 hφ hK (min_lt_of_left_lt hb)
  have hd_xa : Disjoint (φ.missingColorSet x) (φ.missingColorSet a) :=
    helem (by simp) (by simp) hxa
  have hd_xb : Disjoint (φ.missingColorSet x) (φ.missingColorSet b) :=
    helem (by simp) (by simp) hxb
  have hd_univ : Disjoint (φ.missingColorSet x) Set.univ := by
    rw [← hfull.missingColorSet_union_eq_univ hc2 hφ]
    exact Set.disjoint_union_right.mpr ⟨hd_xa, hd_xb⟩
  exact degree_eq_maxDegree_of_missingColorSet_eq_empty hφ hxa hxb
    (Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ Set.disjoint_left.mp hd_univ hc trivial)

/-- For a critical full-deficiency pair `(a, b)` in a finite Class 2 simple graph `G`, every vertex
`x ∈ Set.univ \ {a, b}` at extended distance `2` from `{a, b}` satisfies
`G.maxDegree - 1 ≤ G.degree x`. -/
theorem IsFullDeficiencyPair.degree_ge_of_edistToSet_eq_two {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V)) (hedist : G.edistToSet x {a, b} = 2) :
    G.maxDegree - 1 ≤ G.degree x := by
  have hxa : x ≠ a := fun h ↦ hx.2 (by simp [h])
  have hxb : x ≠ b := fun h ↦ hx.2 (by simp [h])
  obtain ⟨_, _, hnadj_xa, hnadj_xb, hstep⟩ := SimpleGraph.edistToSet_pair_eq_two_iff.mp hedist
  rcases hstep with ⟨u, hbu, hux⟩ | ⟨u, hau, hux⟩
  · exact degree_ge_of_two_step_right hfull hc2 hcrit hxa hxb hnadj_xa hbu hux
  · exact degree_ge_of_two_step_right hfull.symm hc2 (Sym2.eq_swap ▸ hcrit)
      hxb hxa hnadj_xb hau hux

/-- For a critical full-deficiency pair `(a, b)` in a finite Class 2 simple graph `G` with
`G.degree a < G.maxDegree` and `G.degree b < G.maxDegree`, every vertex `x ∈ Set.univ \ {a, b}` at
extended distance `2` from `{a, b}` has degree `G.maxDegree`. -/
theorem IsFullDeficiencyPair.degree_eq_maxDegree_of_edistToSet_eq_two {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V)) (hedist : G.edistToSet x {a, b} = 2)
    (ha : G.degree a < G.maxDegree) (hb : G.degree b < G.maxDegree) :
    G.degree x = G.maxDegree := by
  have hxa : x ≠ a := fun h ↦ hx.2 (by simp [h])
  have hxb : x ≠ b := fun h ↦ hx.2 (by simp [h])
  obtain ⟨_, _, hnadj_xa, hnadj_xb, hstep⟩ := SimpleGraph.edistToSet_pair_eq_two_iff.mp hedist
  rcases hstep with ⟨u, hbu, hux⟩ | ⟨u, hau, hux⟩
  · exact degree_eq_maxDegree_of_two_step_right hfull hc2 hcrit hxa hxb hnadj_xa hbu hux hb
  · exact degree_eq_maxDegree_of_two_step_right hfull.symm hc2 (Sym2.eq_swap ▸ hcrit)
      hxb hxa hnadj_xb hau hux ha

/-- Connected-graph specialization of `IsFullDeficiencyPair.degree_ge_of_edistToSet_eq_two` phrased
in terms of `min (G.dist x a) (G.dist x b) = 2`. -/
theorem IsFullDeficiencyPair.degree_ge_of_min_dist_eq_two {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) (hconn : G.Connected) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V)) (hdist : min (G.dist x a) (G.dist x b) = 2) :
    G.maxDegree - 1 ≤ G.degree x :=
  hfull.degree_ge_of_edistToSet_eq_two hc2 hcrit hx
    (edistToSet_pair_eq_two_of_min_dist hconn hdist)

/-- Connected-graph specialization of
`IsFullDeficiencyPair.degree_eq_maxDegree_of_edistToSet_eq_two` phrased in terms of
`min (G.dist x a) (G.dist x b) = 2`. -/
theorem IsFullDeficiencyPair.degree_eq_maxDegree_of_min_dist_eq_two {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) (hconn : G.Connected) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V)) (hdist : min (G.dist x a) (G.dist x b) = 2)
    (ha : G.degree a < G.maxDegree) (hb : G.degree b < G.maxDegree) :
    G.degree x = G.maxDegree :=
  hfull.degree_eq_maxDegree_of_edistToSet_eq_two hc2 hcrit hx
    (edistToSet_pair_eq_two_of_min_dist hconn hdist) ha hb

private lemma edistToSet_eq_two_of_notMem_neighborSet_union_of_card_sub_le {a b x : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxN : x ∉ G.neighborSet a ∪ G.neighborSet b)
    (hdeg : Fintype.card V - (G.neighborSet b ∪ G.neighborSet a).ncard ≤ G.degree x) :
    G.edistToSet x {a, b} = 2 := by
  have hnadj_xa : ¬ G.Adj x a := fun h ↦ hxN (Or.inl h.symm)
  have hnadj_xb : ¬ G.Adj x b := fun h ↦ hxN (Or.inr h.symm)
  set U : Set V := G.neighborSet b ∪ G.neighborSet a
  have hnot_disj : ¬ Disjoint U (G.neighborSet x) := by
    intro hdisj
    have hxU : x ∉ U := fun h ↦ hxN (h.elim Or.inr Or.inl)
    have hxW : x ∉ G.neighborSet x := fun h ↦ G.loopless.irrefl x h
    have hxUW : x ∉ U ∪ G.neighborSet x := fun h ↦ h.elim hxU hxW
    have hcard_ins : (insert x (U ∪ G.neighborSet x)).ncard =
        1 + U.ncard + G.degree x := by
      have hdeg_eq : (G.neighborSet x).ncard = G.degree x := by
        rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
        rfl
      rw [Set.ncard_insert_of_notMem hxUW (Set.toFinite _),
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hdeg_eq]
      omega
    have hle_univ : (insert x (U ∪ G.neighborSet x)).ncard ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ (insert x (U ∪ G.neighborSet x))) Set.finite_univ
    omega
  obtain ⟨u, huU, hux⟩ := Set.not_disjoint_iff.mp hnot_disj
  refine SimpleGraph.edistToSet_pair_eq_two_iff.mpr ⟨hxa, hxb, hnadj_xa, hnadj_xb, ?_⟩
  rcases huU with hbu | hau
  · exact Or.inl ⟨u, hbu, hux.symm⟩
  · exact Or.inr ⟨u, hau, hux.symm⟩

/-- For a critical full-deficiency pair `(a, b)` in a finite Class 2 simple graph `G`, every vertex
`x ∈ Set.univ \ {a, b}` with `Fintype.card V - (G.neighborSet b ∪ G.neighborSet a).ncard ≤
G.degree x` satisfies `G.maxDegree - 1 ≤ G.degree x`. -/
theorem IsFullDeficiencyPair.degree_ge_of_card_sub_le_degree {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V))
    (hdeg : Fintype.card V - (G.neighborSet b ∪ G.neighborSet a).ncard ≤ G.degree x) :
    G.maxDegree - 1 ≤ G.degree x := by
  by_cases hxN : x ∈ G.neighborSet a ∪ G.neighborSet b
  · have hmax := hfull.degree_eq_maxDegree_of_mem_neighborSet_union hc2 hcrit x ⟨hxN, hx.2⟩
    omega
  · have hxa : x ≠ a := fun h ↦ hx.2 (by simp [h])
    have hxb : x ≠ b := fun h ↦ hx.2 (by simp [h])
    exact hfull.degree_ge_of_edistToSet_eq_two hc2 hcrit hx
      (edistToSet_eq_two_of_notMem_neighborSet_union_of_card_sub_le hxa hxb hxN hdeg)

/-- For a critical full-deficiency pair `(a, b)` in a finite Class 2 simple graph `G` with
`G.degree a < G.maxDegree` and `G.degree b < G.maxDegree`, every vertex `x ∈ Set.univ \ {a, b}`
with `Fintype.card V - (G.neighborSet b ∪ G.neighborSet a).ncard ≤ G.degree x` has degree
`G.maxDegree`. -/
theorem IsFullDeficiencyPair.degree_eq_maxDegree_of_card_sub_le_degree {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V))
    (hdeg : Fintype.card V - (G.neighborSet b ∪ G.neighborSet a).ncard ≤ G.degree x)
    (ha : G.degree a < G.maxDegree) (hb : G.degree b < G.maxDegree) :
    G.degree x = G.maxDegree := by
  by_cases hxN : x ∈ G.neighborSet a ∪ G.neighborSet b
  · exact hfull.degree_eq_maxDegree_of_mem_neighborSet_union hc2 hcrit x ⟨hxN, hx.2⟩
  · have hxa : x ≠ a := fun h ↦ hx.2 (by simp [h])
    have hxb : x ≠ b := fun h ↦ hx.2 (by simp [h])
    exact hfull.degree_eq_maxDegree_of_edistToSet_eq_two hc2 hcrit hx
      (edistToSet_eq_two_of_notMem_neighborSet_union_of_card_sub_le hxa hxb hxN hdeg) ha hb

/-- `Finset.card` form of `IsFullDeficiencyPair.degree_ge_of_card_sub_le_degree`. -/
theorem IsFullDeficiencyPair.degree_ge_of_card_sub_card_le_degree [DecidableEq V] {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V))
    (hdeg : Fintype.card V - (G.neighborFinset b ∪ G.neighborFinset a).card ≤ G.degree x) :
    G.maxDegree - 1 ≤ G.degree x := by
  have hcard : (G.neighborFinset b ∪ G.neighborFinset a).card =
      (G.neighborSet b ∪ G.neighborSet a).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_union, SimpleGraph.coe_neighborFinset,
      SimpleGraph.coe_neighborFinset]
  exact hfull.degree_ge_of_card_sub_le_degree hc2 hcrit hx (hcard ▸ hdeg)

/-- `Finset.card` form of `IsFullDeficiencyPair.degree_eq_maxDegree_of_card_sub_le_degree`. -/
theorem IsFullDeficiencyPair.degree_eq_maxDegree_of_card_sub_card_le_degree [DecidableEq V]
    {a b : V} (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V))
    (hdeg : Fintype.card V - (G.neighborFinset b ∪ G.neighborFinset a).card ≤ G.degree x)
    (ha : G.degree a < G.maxDegree) (hb : G.degree b < G.maxDegree) :
    G.degree x = G.maxDegree := by
  have hcard : (G.neighborFinset b ∪ G.neighborFinset a).card =
      (G.neighborSet b ∪ G.neighborSet a).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_union, SimpleGraph.coe_neighborFinset,
      SimpleGraph.coe_neighborFinset]
  exact hfull.degree_eq_maxDegree_of_card_sub_le_degree hc2 hcrit hx (hcard ▸ hdeg) ha hb

/-- For a critical full-deficiency pair `(a, b)` in an odd-order Class 2 simple graph `G`, if
`x ∈ Set.univ \ {a, b}` satisfies `G.degree x < G.maxDegree`, then there exists another vertex
`y ∈ Set.univ \ {a, b, x}` with `G.degree y < G.maxDegree`. -/
theorem IsFullDeficiencyPair.exists_degree_lt_maxDegree_of_odd {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) (hodd : Odd (Fintype.card V)) {x : V}
    (hx : x ∈ (Set.univ \ {a, b} : Set V)) (hx_deg : G.degree x < G.maxDegree) :
    ∃ y ∈ (Set.univ \ {a, b, x} : Set V), G.degree y < G.maxDegree := by
  obtain ⟨φ, hφ⟩ := exists_isProperEdgeColoring_of_isIndexCriticalEdge hc2 hcrit
  have hxa : x ≠ a := fun h ↦ hx.2 (by simp [h])
  have hxb : x ≠ b := fun h ↦ hx.2 (by simp [h])
  have hx_ncard := hφ.ncard_missingColorSet_deleteEdges_of_ne hxa hxb
  obtain ⟨α, hαx⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hx_ncard]; omega)
  let S : Set V := {v : V | α ∈ φ.missingColorSet v}
  have hmod : S.ncard % 2 = Fintype.card V % 2 := parity_lemma hφ α
  obtain ⟨k, hk⟩ := hodd
  have hS_odd : S.ncard % 2 = 1 := by omega
  have hdisj := hc2.disjoint_missingColorSet_of_deleteEdges hφ
  have huniv := hfull.missingColorSet_union_eq_univ hc2 hφ
  have hS_inter_ncard : (S ∩ {a, b, x}).ncard = 2 := by
    rcases (huniv ▸ Set.mem_univ α : α ∈ φ.missingColorSet a ∪ φ.missingColorSet b) with hαa | hαb
    · have hα_not_b : α ∉ φ.missingColorSet b := Set.disjoint_left.mp hdisj hαa
      have heq : S ∩ {a, b, x} = {a, x} := by
        ext v
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨hvS, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
        · rcases hv with rfl | rfl | rfl
          exacts [Or.inl rfl, False.elim (hα_not_b hvS), Or.inr rfl]
        · rcases hv with rfl | rfl
          exacts [⟨hαa, Or.inl rfl⟩, ⟨hαx, Or.inr (Or.inr rfl)⟩]
      rw [heq, Set.ncard_pair hxa.symm]
    · have hα_not_a : α ∉ φ.missingColorSet a := Set.disjoint_right.mp hdisj hαb
      have heq : S ∩ {a, b, x} = {b, x} := by
        ext v
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨hvS, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
        · rcases hv with rfl | rfl | rfl
          exacts [False.elim (hα_not_a hvS), Or.inl rfl, Or.inr rfl]
        · rcases hv with rfl | rfl
          exacts [⟨hαb, Or.inr (Or.inl rfl)⟩, ⟨hαx, Or.inr (Or.inr rfl)⟩]
      rw [heq, Set.ncard_pair hxb.symm]
  have hdiff_nonempty : (S \ {a, b, x}).Nonempty := by
    by_contra hemp
    have hsub : S ⊆ {a, b, x} := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hemp)
    have hS_eq : S = S ∩ {a, b, x} := (Set.inter_eq_self_of_subset_left hsub).symm
    rw [hS_eq, hS_inter_ncard] at hS_odd
    omega
  obtain ⟨y, hyS, hy_not⟩ := hdiff_nonempty
  have hya : y ≠ a := fun h ↦ hy_not (by simp [h])
  have hyb : y ≠ b := fun h ↦ hy_not (by simp [h])
  have hy_pos : 0 < (φ.missingColorSet y).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨α, hyS⟩
  rw [hφ.ncard_missingColorSet_deleteEdges_of_ne hya hyb] at hy_pos
  exact ⟨y, ⟨trivial, hy_not⟩, by omega⟩

/-- **Structural properties of Class 2 graphs with a critical full-deficiency pair.** For any
finite Class 2 simple graph `G` and full-deficiency pair `(a, b)` such that `s(a, b)` is
index-critical:
1. Every vertex in `(G.neighborSet a ∪ G.neighborSet b) \ {a, b}` has degree `G.maxDegree`.
2. Every vertex `x ∈ Set.univ \ {a, b}` with `G.edistToSet x {a, b} = 2` has
   `G.maxDegree - 1 ≤ G.degree x`, and `G.degree x = G.maxDegree` when both `a` and `b` have
   degree strictly below `G.maxDegree`.
3. Every vertex `x ∈ Set.univ \ {a, b}` with
   `Fintype.card V - (G.neighborSet b ∪ G.neighborSet a).ncard ≤ G.degree x` has
   `G.maxDegree - 1 ≤ G.degree x`, and `G.degree x = G.maxDegree` when both `a` and `b` have
   degree strictly below `G.maxDegree`.
4. When `Fintype.card V` is odd, every vertex `x ∈ Set.univ \ {a, b}` of degree `< G.maxDegree` is
   accompanied by a distinct vertex `y ∈ Set.univ \ {a, b, x}` of degree `< G.maxDegree`. -/
theorem classTwo_fullDeficiencyPair_properties (hc2 : G.IsClassTwo) {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hcrit : G.IsIndexCriticalEdge s(a, b)) :
    (∀ x ∈ (G.neighborSet a ∪ G.neighborSet b) \ {a, b}, G.degree x = G.maxDegree) ∧
    (∀ x ∈ (Set.univ \ {a, b} : Set V), G.edistToSet x {a, b} = 2 →
      G.maxDegree - 1 ≤ G.degree x ∧
        (G.degree a < G.maxDegree → G.degree b < G.maxDegree → G.degree x = G.maxDegree)) ∧
    (∀ x ∈ (Set.univ \ {a, b} : Set V),
      Fintype.card V - (G.neighborSet b ∪ G.neighborSet a).ncard ≤ G.degree x →
      G.maxDegree - 1 ≤ G.degree x ∧
        (G.degree a < G.maxDegree → G.degree b < G.maxDegree → G.degree x = G.maxDegree)) ∧
    (Odd (Fintype.card V) →
      ∀ x ∈ (Set.univ \ {a, b} : Set V), G.degree x < G.maxDegree →
        ∃ y ∈ (Set.univ \ {a, b, x} : Set V), G.degree y < G.maxDegree) :=
  ⟨hfull.degree_eq_maxDegree_of_mem_neighborSet_union hc2 hcrit,
   fun _ hx hedist ↦
     ⟨hfull.degree_ge_of_edistToSet_eq_two hc2 hcrit hx hedist,
      hfull.degree_eq_maxDegree_of_edistToSet_eq_two hc2 hcrit hx hedist⟩,
   fun _ hx hdeg ↦
     ⟨hfull.degree_ge_of_card_sub_le_degree hc2 hcrit hx hdeg,
      hfull.degree_eq_maxDegree_of_card_sub_le_degree hc2 hcrit hx hdeg⟩,
   fun hodd _ hx hx_deg ↦
     hfull.exists_degree_lt_maxDegree_of_odd hc2 hcrit hodd hx hx_deg⟩

/-! ### Shifting criticality and full deficiency to another neighbor -/

/-- For a critical full-deficiency pair `(a, b)` in a finite Class 2 simple graph `G`, every
neighbor `c ≠ b` of `a` forms an index-critical edge `s(a, c)` of `G`. -/
theorem IsFullDeficiencyPair.isIndexCriticalEdge_of_adj_ne {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) {c : V} (hac : G.Adj a c) (hcb : c ≠ b) :
    G.IsIndexCriticalEdge s(a, c) := by
  have hfull' : IsFullDeficiencyPair G b a := hfull.symm
  have hcrit' : G.IsIndexCriticalEdge s(b, a) := Sym2.eq_swap ▸ hcrit
  obtain ⟨ψ, hψ⟩ := exists_isProperEdgeColoring_of_isIndexCriticalEdge hc2 hcrit'
  have hac_del : (G.deleteEdges {s(b, a)}).Adj a c :=
    SimpleGraph.adj_deleteEdges_singleton_of_ne hac hcb.symm
  have hmem : ψ.get a c hac_del ∈ ψ.missingColorSet b := by
    rw [← hfull'.incidentColorSet_right_eq hc2 hψ]
    exact ψ.mem_incidentColorSet_of_adj hac_del
  exact hc2.isIndexCriticalEdge_of_isProperEdgeColoring (G.mem_edgeSet.mpr hac)
    (hψ.shiftUncoloredEdge (hbc := hac) (hac := hcb.symm) hmem)

/-- If `(a, b)` is a critical full-deficiency pair in a finite Class 2 simple graph `G` with
`G.degree b = G.maxDegree`, then any other neighbor `c ≠ b` of `a` also forms a critical
full-deficiency pair `(a, c)` of `G`. -/
theorem IsFullDeficiencyPair.shift_of_degree_eq_maxDegree {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) (hb : G.degree b = G.maxDegree)
    {c : V} (hac : G.Adj a c) (hcb : c ≠ b) :
    IsFullDeficiencyPair G a c ∧ G.IsIndexCriticalEdge s(a, c) := by
  have hca : c ≠ a := G.ne_of_adj hac.symm
  have hc_deg : G.degree c = G.maxDegree :=
    hfull.degree_eq_maxDegree_of_mem_neighborSet_union hc2 hcrit c
      ⟨Or.inl hac, fun h ↦ (Set.mem_insert_iff.mp h).elim hca
        (fun h' ↦ hcb (Set.mem_singleton_iff.mp h'))⟩
  have hsum := hfull.degree_add_degree
  refine ⟨isFullDeficiencyPair_iff.mpr ⟨hac, by omega⟩,
    hfull.isIndexCriticalEdge_of_adj_ne hc2 hcrit hac hcb⟩

/-- If `(a, b)` is a critical full-deficiency pair in a finite Class 2 simple graph `G` with
`G.degree b = G.maxDegree`, then `G.degree a = 2` and `a` has a unique second neighbor `c ≠ b`
satisfying `G.neighborSet a = {b, c}`, `IsFullDeficiencyPair G a c`, and
`G.IsIndexCriticalEdge s(a, c)`. -/
theorem IsFullDeficiencyPair.exists_other_neighbor_of_degree_eq_maxDegree {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b)) (hb : G.degree b = G.maxDegree) :
    G.degree a = 2 ∧
      ∃ c, G.Adj a c ∧ c ≠ b ∧ G.neighborSet a = {b, c} ∧
        IsFullDeficiencyPair G a c ∧ G.IsIndexCriticalEdge s(a, c) := by
  have hsum := hfull.degree_add_degree
  have hda : G.degree a = 2 := by omega
  have hncard_a : (G.neighborSet a).ncard = 2 := by
    rw [← hda, ← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; rfl
  have hncard_sdiff : (G.neighborSet a \ {b}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hfull.adj, hncard_a]
  obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp hncard_sdiff
  have hc_mem : c ∈ G.neighborSet a \ {b} := hc_eq ▸ Set.mem_singleton c
  have hac : G.Adj a c := hc_mem.1
  have hcb : c ≠ b := Set.notMem_singleton_iff.mp hc_mem.2
  have hns : G.neighborSet a = {b, c} := by
    ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun haz ↦ ?_, fun hz ↦ hz.elim (fun h ↦ h ▸ hfull.adj) (fun h ↦ h ▸ hac)⟩
    by_cases hzb : z = b
    · exact Or.inl hzb
    · exact Or.inr (Set.mem_singleton_iff.mp (hc_eq ▸ ⟨haz, Set.notMem_singleton_iff.mpr hzb⟩))
  obtain ⟨hfull_ac, hcrit_ac⟩ := hfull.shift_of_degree_eq_maxDegree hc2 hcrit hb hac hcb
  exact ⟨hda, c, hac, hcb, hns, hfull_ac, hcrit_ac⟩

end FullDeficiencyProperties

end Papers.arxiv_2103_05171

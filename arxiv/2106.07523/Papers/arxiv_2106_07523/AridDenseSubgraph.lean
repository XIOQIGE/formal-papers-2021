module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.AridProjection

/-!
# Maximal Arid Projection and Dense Pair Subgraphs

Formalizes Proposition 4.4 (`aridProjection_isArid_and_isMaximal`, Shpitser et al., 2018) and
Definition 6.1 (`denseSubgraphSet`, `denseSubgraph`, `IsADMG.denseSubgraph`,
`DenselyConnected.denseSubgraph`, ``) of `arXiv:2106.07523v1`.
-/

public section

namespace Papers.arxiv_2106_07523

open ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set

/-! ### 5. Maximal arid projection (Proposition 4.4) and dense subgraphs (Definition 6.1)

Definitions 4.1 (`ProbabilityTheory.MixedGraph.IsArid`, ``), 4.2
(`ProbabilityTheory.MixedGraph.DenselyConnected` and `ProbabilityTheory.MixedGraph.IsMaximal`,
``), and 4.3 (`ProbabilityTheory.MixedGraph.aridProjection`, ``)
are imported canonically from `PaperLib.Statistics.Causal.AridProjection`. -/

/-- **Proposition 4.4** (Shpitser et al., 2018): for any ADMG `G`, its maximal arid projection
`G.aridProjection` (`\mathcal{G}^\dagger`, Definition 4.3) is an ADMG that is both arid and
maximal.

Source correspondence: Proposition 4.4 (lines 620–622) and Definition 4.3 (``,
lines 577–590) of `arXiv:2106.07523v1`. -/
theorem aridProjection_isArid_and_isMaximal {V : Type*} {G : MixedGraph V} (hG : G.IsADMG) :
    G.aridProjection.IsADMG ∧ G.aridProjection.IsArid ∧ G.aridProjection.IsMaximal :=
  hG.aridProjection_isADMG_isArid_isMaximal

/-- Unconditional aridity and maximality of `G.aridProjection` for any mixed graph `G`. -/
theorem isArid_and_isMaximal_aridProjection {V : Type*} (G : MixedGraph V) :
    G.aridProjection.IsArid ∧ G.aridProjection.IsMaximal :=
  ⟨G.isArid_aridProjection, G.isMaximal_aridProjection⟩

/-- In an ADMG `G`, `w ∈ pa_G(⟨v⟩_G)` and `v ∈ pa_G(⟨w⟩_G)` are mutually exclusive because each
implies a directed path (`TransGen G.dir.Adj`) to the other. -/
theorem not_mem_parentSet_vertexClosure_both {V : Type*} {G : MixedGraph V} (hG : G.IsADMG)
    (v w : V) :
    ¬ (w ∈ G.parentSet (G.vertexClosure v) ∧ v ∈ G.parentSet (G.vertexClosure w)) := by
  rintro ⟨hwv, hvw⟩
  exact hG.isAcyclic_dir w
    ((G.transGen_of_mem_parentSet_vertexClosure hwv).trans
      (G.transGen_of_mem_parentSet_vertexClosure hvw))

/-- **Definition 6.1** (``, vertex set of `\mathcal{G}^{vw}`): given `G` and two
vertices `v, w`, selects:
- `G.vertexClosure v ∪ {w}` if `w ∈ G.parentSet (G.vertexClosure v)`,
- `G.vertexClosure w ∪ {v}` if `w ∉ G.parentSet (G.vertexClosure v)` and
  `v ∈ G.parentSet (G.vertexClosure w)`, and
- `G.closure {v, w}` otherwise (in particular when `G.closure {v, w}` is bidirected-connected).

In an ADMG `G`, the first two conditions are disjoint by `not_mem_parentSet_vertexClosure_both`.

Source correspondence: Definition 6.1 (``, lines 1136–1158) of
`arXiv:2106.07523v1`. -/
noncomputable def denseSubgraphSet {V : Type*} (G : MixedGraph V) (v w : V) : Set V := by
  classical
  exact if w ∈ G.parentSet (G.vertexClosure v) then G.vertexClosure v ∪ {w}
    else if v ∈ G.parentSet (G.vertexClosure w) then G.vertexClosure w ∪ {v}
    else G.closure {v, w}

/-- Definitional equation for `denseSubgraphSet`. -/
lemma denseSubgraphSet_def {V : Type*} (G : MixedGraph V) (v w : V) :
    denseSubgraphSet G v w =
      @ite _ (w ∈ G.parentSet (G.vertexClosure v)) (Classical.propDecidable _)
        (G.vertexClosure v ∪ {w})
        (@ite _ (v ∈ G.parentSet (G.vertexClosure w)) (Classical.propDecidable _)
          (G.vertexClosure w ∪ {v}) (G.closure {v, w})) := by rfl

/-- First branch of `denseSubgraphSet`: `w ∈ G.parentSet (G.vertexClosure v)`. -/
theorem denseSubgraphSet_of_mem_parentSet_left {V : Type*} {G : MixedGraph V} {v w : V}
    (hwv : w ∈ G.parentSet (G.vertexClosure v)) :
    denseSubgraphSet G v w = G.vertexClosure v ∪ {w} := by
  rw [denseSubgraphSet_def]; simp [hwv]

/-- Second branch of `denseSubgraphSet`: `w ∉ G.parentSet (G.vertexClosure v)` and
`v ∈ G.parentSet (G.vertexClosure w)`. -/
theorem denseSubgraphSet_of_mem_parentSet_right_of_notMem {V : Type*} {G : MixedGraph V}
    {v w : V} (hnwv : w ∉ G.parentSet (G.vertexClosure v))
    (hvw : v ∈ G.parentSet (G.vertexClosure w)) :
    denseSubgraphSet G v w = G.vertexClosure w ∪ {v} := by
  rw [denseSubgraphSet_def]; simp [hnwv, hvw]

/-- In an ADMG `G`, `v ∈ G.parentSet (G.vertexClosure w)` automatically excludes
`w ∈ G.parentSet (G.vertexClosure v)`, so `denseSubgraphSet G v w = G.vertexClosure w ∪ {v}`. -/
theorem denseSubgraphSet_of_mem_parentSet_right {V : Type*} {G : MixedGraph V} (hG : G.IsADMG)
    {v w : V} (hvw : v ∈ G.parentSet (G.vertexClosure w)) :
    denseSubgraphSet G v w = G.vertexClosure w ∪ {v} :=
  denseSubgraphSet_of_mem_parentSet_right_of_notMem
    (fun hwv ↦ not_mem_parentSet_vertexClosure_both hG v w ⟨hwv, hvw⟩) hvw

/-- Third branch of `denseSubgraphSet`: neither `w ∈ G.parentSet (G.vertexClosure v)` nor
`v ∈ G.parentSet (G.vertexClosure w)`. -/
theorem denseSubgraphSet_of_notMem_parentSet {V : Type*} {G : MixedGraph V} {v w : V}
    (hnwv : w ∉ G.parentSet (G.vertexClosure v)) (hnvw : v ∉ G.parentSet (G.vertexClosure w)) :
    denseSubgraphSet G v w = G.closure {v, w} := by
  rw [denseSubgraphSet_def]; simp [hnwv, hnvw]

/-- The vertex `v` always belongs to `denseSubgraphSet G v w`. -/
@[simp]
theorem mem_denseSubgraphSet_left {V : Type*} (G : MixedGraph V) (v w : V) :
    v ∈ denseSubgraphSet G v w := by
  by_cases hwv : w ∈ G.parentSet (G.vertexClosure v)
  · rw [denseSubgraphSet_of_mem_parentSet_left hwv]
    exact .inl (G.self_mem_vertexClosure v)
  · by_cases hvw : v ∈ G.parentSet (G.vertexClosure w)
    · rw [denseSubgraphSet_of_mem_parentSet_right_of_notMem hwv hvw]
      exact .inr rfl
    · rw [denseSubgraphSet_of_notMem_parentSet hwv hvw]
      exact G.subset_closure {v, w} (Set.mem_insert v {w})

/-- The vertex `w` always belongs to `denseSubgraphSet G v w`. -/
@[simp]
theorem mem_denseSubgraphSet_right {V : Type*} (G : MixedGraph V) (v w : V) :
    w ∈ denseSubgraphSet G v w := by
  by_cases hwv : w ∈ G.parentSet (G.vertexClosure v)
  · rw [denseSubgraphSet_of_mem_parentSet_left hwv]
    exact .inr rfl
  · by_cases hvw : v ∈ G.parentSet (G.vertexClosure w)
    · rw [denseSubgraphSet_of_mem_parentSet_right_of_notMem hwv hvw]
      exact .inl (G.self_mem_vertexClosure w)
    · rw [denseSubgraphSet_of_notMem_parentSet hwv hvw]
      exact G.subset_closure {v, w} (Set.mem_insert_of_mem v (Set.mem_singleton w))

/-- Both `v` and `w` belong to `denseSubgraphSet G v w`. -/
theorem pair_subset_denseSubgraphSet {V : Type*} (G : MixedGraph V) (v w : V) :
    ({v, w} : Set V) ⊆ denseSubgraphSet G v w := by
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hu'
  · exact mem_denseSubgraphSet_left G u w
  · exact (Set.mem_singleton_iff.mp hu') ▸ mem_denseSubgraphSet_right G v w

/-- Three-way case split of `denseSubgraphSet G v w` when `G.DenselyConnected v w`. -/
theorem denseSubgraphSet_cases {V : Type*} {G : MixedGraph V} {v w : V}
    (hdc : G.DenselyConnected v w) :
    (w ∈ G.parentSet (G.vertexClosure v) ∧
        denseSubgraphSet G v w = G.vertexClosure v ∪ {w}) ∨
      (w ∉ G.parentSet (G.vertexClosure v) ∧ v ∈ G.parentSet (G.vertexClosure w) ∧
        denseSubgraphSet G v w = G.vertexClosure w ∪ {v}) ∨
      (w ∉ G.parentSet (G.vertexClosure v) ∧ v ∉ G.parentSet (G.vertexClosure w) ∧
        G.IsBidirectedConnected (G.closure {v, w}) ∧
        denseSubgraphSet G v w = G.closure {v, w}) := by
  rcases G.denselyConnected_iff.mp hdc with ⟨-, hcases⟩
  by_cases hwv : w ∈ G.parentSet (G.vertexClosure v)
  · exact .inl ⟨hwv, denseSubgraphSet_of_mem_parentSet_left hwv⟩
  · by_cases hvw : v ∈ G.parentSet (G.vertexClosure w)
    · exact .inr (.inl ⟨hwv, hvw, denseSubgraphSet_of_mem_parentSet_right_of_notMem hwv hvw⟩)
    · rcases hcases with h1 | h2 | hconn
      · exact (hvw h1).elim
      · exact (hwv h2).elim
      · exact .inr (.inr ⟨hwv, hvw, hconn, denseSubgraphSet_of_notMem_parentSet hwv hvw⟩)

/-- **Definition 6.1** (``, induced subgraph `\mathcal{G}^{vw}`): the mixed graph
induced by `G` on `denseSubgraphSet G v w`.

Source correspondence: Definition 6.1 (``, lines 1136–1147) of
`arXiv:2106.07523v1`. -/
noncomputable def denseSubgraph {V : Type*} (G : MixedGraph V) (v w : V) :
    MixedGraph (denseSubgraphSet G v w) :=
  G.induce (denseSubgraphSet G v w)

/-- Definitional equation for `denseSubgraph`. -/
lemma denseSubgraph_def {V : Type*} (G : MixedGraph V) (v w : V) :
    denseSubgraph G v w = G.induce (denseSubgraphSet G v w) := by rfl

/-- If `G` is an ADMG, then `denseSubgraph G v w` is an ADMG. -/
theorem isADMG_denseSubgraph {V : Type*} {G : MixedGraph V} (hG : G.IsADMG) (v w : V) :
    (denseSubgraph G v w).IsADMG := by
  rw [denseSubgraph_def]
  exact hG.induce (denseSubgraphSet G v w)

/-- Alias for `isADMG_denseSubgraph`. -/
theorem IsADMG.denseSubgraph {V : Type*} {G : MixedGraph V} (hG : G.IsADMG) (v w : V) :
    (Papers.arxiv_2106_07523.denseSubgraph G v w).IsADMG :=
  isADMG_denseSubgraph hG v w

/-- If `v` and `w` are densely connected in `G`, then they remain densely connected inside the
induced subgraph `denseSubgraph G v w`. -/
theorem denselyConnected_denseSubgraph {V : Type*} {G : MixedGraph V} {v w : V}
    (hdc : G.DenselyConnected v w) :
    (denseSubgraph G v w).DenselyConnected
      ⟨v, mem_denseSubgraphSet_left G v w⟩ ⟨w, mem_denseSubgraphSet_right G v w⟩ := by
  rw [denseSubgraph_def, (G.induce _).denselyConnected_iff]
  refine ⟨fun h ↦ hdc.ne (congrArg Subtype.val h), ?_⟩
  let S := denseSubgraphSet G v w
  let v' : S := ⟨v, mem_denseSubgraphSet_left G v w⟩
  let w' : S := ⟨w, mem_denseSubgraphSet_right G v w⟩
  rcases denseSubgraphSet_cases hdc with ⟨hwv, hS⟩ | ⟨_, hvw, hS⟩ | ⟨_, _, hconn, hS⟩
  · right; left
    have hvS : G.closure {v} ⊆ S := by
      rw [← G.vertexClosure_def, show S = denseSubgraphSet G v w from rfl, hS]
      exact Set.subset_union_left
    have hpre_v : (Subtype.val ⁻¹' ({v} : Set V) : Set S) = {v'} := by
      ext u; simp [v', Subtype.ext_iff]
    have hvc : (G.induce S).vertexClosure v' = Subtype.val ⁻¹' (G.vertexClosure v) := by
      rw [(G.induce S).vertexClosure_def, ← hpre_v, G.closure_induce_eq_preimage hvS,
        G.vertexClosure_def]
    rcases G.mem_parentSet_iff.mp hwv with ⟨u, hu_vc, hwu⟩
    have huS : u ∈ S := hvS (G.vertexClosure_def v ▸ hu_vc)
    rw [(G.induce S).mem_parentSet_iff]
    refine ⟨⟨u, huS⟩, hvc ▸ hu_vc, ?_⟩
    rw [G.dir_induce]; exact Digraph.induce_adj.mpr hwu
  · left
    have hwS : G.closure {w} ⊆ S := by
      rw [← G.vertexClosure_def, show S = denseSubgraphSet G v w from rfl, hS]
      exact Set.subset_union_left
    have hpre_w : (Subtype.val ⁻¹' ({w} : Set V) : Set S) = {w'} := by
      ext u; simp [w', Subtype.ext_iff]
    have hwc : (G.induce S).vertexClosure w' = Subtype.val ⁻¹' (G.vertexClosure w) := by
      rw [(G.induce S).vertexClosure_def, ← hpre_w, G.closure_induce_eq_preimage hwS,
        G.vertexClosure_def]
    rcases G.mem_parentSet_iff.mp hvw with ⟨u, hu_wc, hvu⟩
    have huS : u ∈ S := hwS (G.vertexClosure_def w ▸ hu_wc)
    rw [(G.induce S).mem_parentSet_iff]
    refine ⟨⟨u, huS⟩, hwc ▸ hu_wc, ?_⟩
    rw [G.dir_induce]; exact Digraph.induce_adj.mpr hvu
  · right; right
    have hS_sub : G.closure {v, w} ⊆ S := by
      rw [show S = denseSubgraphSet G v w from rfl, hS]
    have hpre_vw : (Subtype.val ⁻¹' ({v, w} : Set V) : Set S) = {v', w'} := by
      ext u; simp [v', w', Subtype.ext_iff]
    have hcl_univ : (G.induce S).closure {v', w'} = Set.univ := by
      rw [← hpre_vw, G.closure_induce_eq_preimage hS_sub]
      ext u; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact hS ▸ u.2
    rw [hcl_univ, (G.induce S).isBidirectedConnected_iff]
    rcases G.isBidirectedConnected_iff.mp hconn with ⟨_, hreach⟩
    refine ⟨⟨v', trivial⟩, fun a _ b _ ↦ ?_⟩
    have ha_cl : a.1 ∈ G.closure {v, w} := hS ▸ a.2
    have hb_cl : b.1 ∈ G.closure {v, w} := hS ▸ b.2
    rcases hreach ha_cl hb_cl with ⟨p⟩
    have walk_lift : ∀ {x y : G.closure {v, w}},
        (G.bidir.induce (G.closure {v, w})).Walk x y →
        ((G.induce S).bidir.induce Set.univ).Reachable
          ⟨⟨x.1, hS_sub x.2⟩, trivial⟩ ⟨⟨y.1, hS_sub y.2⟩, trivial⟩ := by
      intro x y q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y _ hab _ ih =>
        have hadj : ((G.induce S).bidir.induce Set.univ).Adj
            ⟨⟨x.1, hS_sub x.2⟩, trivial⟩ ⟨⟨y.1, hS_sub y.2⟩, trivial⟩ := by
          rw [SimpleGraph.induce_adj, G.bidir_induce, SimpleGraph.induce_adj]
          exact SimpleGraph.induce_adj.mp hab
        exact (SimpleGraph.Adj.reachable hadj).trans ih
    exact walk_lift p

/-- Alias for `denselyConnected_denseSubgraph`. -/
theorem DenselyConnected.denseSubgraph {V : Type*} {G : MixedGraph V} {v w : V}
    (hdc : G.DenselyConnected v w) :
    (Papers.arxiv_2106_07523.denseSubgraph G v w).DenselyConnected
      ⟨v, mem_denseSubgraphSet_left G v w⟩ ⟨w, mem_denseSubgraphSet_right G v w⟩ :=
  denselyConnected_denseSubgraph hdc


end Papers.arxiv_2106_07523

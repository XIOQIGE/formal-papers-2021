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

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Converging Forests, Spanning-Tree Closure Subgraphs, and Appendix D.1

Formalizes converging forests (`IsConvergingForest`), edge-count identities, closure preservation,
Appendix D.1 shortest-path/topological spanning forests (`appendixSpanningForest`), and
Proposition 5.2 (`exists_isMinimalClosureTreeSubgraph`, `prop:trees`) in Robin J. Evans,
*Dependency in DAG models with Hidden Variables* (`arXiv:2106.07523v1`).
-/

public section

namespace Papers.arxiv_2106_07523

open Function ProbabilityTheory Relation Set SimpleGraph

/-! ### Converging Forests and Spanning-Tree Closure Subgraphs -/

/-- A directed graph `D` on `U` is a *converging forest* onto `B : Set U` if `D` is acyclic, every
vertex in `B` has no outgoing arcs, every vertex outside `B` has a unique outgoing arc, and every
vertex in `U` has a directed walk to some element of `B`. -/
def IsConvergingForest {U : Type*} (D : Digraph U) (B : Set U) : Prop :=
  D.IsAcyclic ∧ (∀ b ∈ B, D.outNeighborSet b = ∅) ∧
    (∀ u ∉ B, ∃! w : U, D.Adj u w) ∧ ∀ u : U, ∃ b ∈ B, ReflTransGen D.Adj u b
theorem isConvergingForest_def {U : Type*} (D : Digraph U) (B : Set U) :
    IsConvergingForest D B = (D.IsAcyclic ∧ (∀ b ∈ B, D.outNeighborSet b = ∅) ∧
      (∀ u ∉ B, ∃! w : U, D.Adj u w) ∧ ∀ u : U, ∃ b ∈ B, ReflTransGen D.Adj u b) := by rfl
@[simp, grind =] theorem isConvergingForest_iff {U : Type*} {D : Digraph U} {B : Set U} :
    IsConvergingForest D B ↔ D.IsAcyclic ∧ (∀ b ∈ B, D.outNeighborSet b = ∅) ∧
      (∀ u ∉ B, ∃! w : U, D.Adj u w) ∧ ∀ u : U, ∃ b ∈ B, ReflTransGen D.Adj u b := by rfl

/-- On a finite vertex type, acyclicity together with out-degree `0` on `B` and out-degree `1`
outside `B` implies that every vertex reaches `B`. -/
theorem isConvergingForest_iff_of_finite {U : Type*} [Finite U] {D : Digraph U} {B : Set U} :
    IsConvergingForest D B ↔
      D.IsAcyclic ∧ (∀ b ∈ B, D.outNeighborSet b = ∅) ∧ ∀ u ∉ B, ∃! w : U, D.Adj u w := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hacyc, hB, h1⟩ ↦ ⟨hacyc, hB, h1, fun u ↦ ?_⟩⟩
  have hne : Nonempty (D.descendantSet {u}) := ⟨⟨u, D.subset_descendantSet {u} rfl⟩⟩
  obtain ⟨s, hs⟩ := (hacyc.induce (D.descendantSet {u})).exists_isSink
  obtain ⟨v, hv, hvs⟩ := D.mem_descendantSet_iff.mp s.2
  have hus : ReflTransGen D.Adj u s.1 := (Set.mem_singleton_iff.mp hv) ▸ hvs
  by_cases hsB : s.1 ∈ B
  · exact ⟨s.1, hsB, hus⟩
  · obtain ⟨w, hsw, -⟩ := h1 s.1 hsB
    exact (hs.not_adj ⟨w, D.mem_descendantSet_iff.mpr ⟨u, rfl, hus.tail hsw⟩⟩
      (Digraph.induce_adj.mpr hsw)).elim

/-- In a converging forest onto `B`, each vertex reaches a unique sink in `B`. -/
theorem eq_of_reflTransGen_of_isConvergingForest {U : Type*} {D : Digraph U} {B : Set U}
    (hD : IsConvergingForest D B) {u b₁ b₂ : U} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h₁ : ReflTransGen D.Adj u b₁) (h₂ : ReflTransGen D.Adj u b₂) : b₁ = b₂ := by
  induction h₁ using ReflTransGen.head_induction_on with
  | refl =>
    exact ((Digraph.isSink_iff_outNeighborSet_eq_empty.mpr (hD.2.1 b₁ hb₁)).eq_of_reflTransGen
      h₂).symm
  | @head x y hxy _ ih =>
    have hxB : x ∉ B := fun hx ↦ by
      have : y ∈ D.outNeighborSet x := hxy; rw [hD.2.1 x hx] at this; exact this
    rcases ReflTransGen.cases_head h₂ with rfl | ⟨y', hxy', hy'⟩
    · exact (hxB hb₂).elim
    · obtain ⟨_, -, huniq⟩ := hD.2.2.1 x hxB
      exact ih (((huniq y hxy).trans (huniq y' hxy').symm) ▸ hy')

/-- In a converging forest onto `B`, the directed sinks `{u | D.outNeighborSet u = ∅}` equal `B`. -/
theorem sinks_eq_of_isConvergingForest {U : Type*} {D : Digraph U} {B : Set U}
    (hD : IsConvergingForest D B) : {u : U | D.outNeighborSet u = ∅} = B := by
  ext u; refine ⟨fun hu ↦ by_contra fun huB ↦ ?_, fun hu ↦ hD.2.1 u hu⟩
  obtain ⟨w, huw, -⟩ := hD.2.2.1 u huB
  have hw : w ∈ D.outNeighborSet u := huw; rw [hu] at hw; exact hw

/-- For any mixed graph `H` whose directed part is a converging forest onto `B`, the childless
vertices `Set.univ \ H.parentSet Set.univ` equal `B`. -/
theorem compl_parentSet_univ_eq_of_isConvergingForest {U : Type*} {H : MixedGraph U} {B : Set U}
    (hD : IsConvergingForest H.dir B) : Set.univ \ H.parentSet Set.univ = B := by
  rw [H.compl_parentSet_univ_eq_sinks]; simp_rw [H.children_def]
  exact sinks_eq_of_isConvergingForest hD

/-- A converging forest on a finite vertex type `U` onto `B` has `|U| - |B|` directed arcs. -/
theorem arcCount_of_isConvergingForest {U : Type*} [Fintype U] {D : Digraph U} {B : Set U}
    [DecidablePred (· ∈ B)] (hD : IsConvergingForest D B) :
    D.arcCount = Fintype.card U - (Finset.univ.filter (· ∈ B)).card := by
  rw [← D.sum_outDegree_eq_arcCount]
  have hout : ∀ u : U, D.outDegree u = if u ∉ B then 1 else 0 := fun u ↦ by
    rw [D.outDegree_eq_ncard]
    by_cases hu : u ∈ B
    · simp [hu, hD.2.1 u hu]
    · obtain ⟨w, hw, huniq⟩ := hD.2.2.1 u hu
      have hset : D.outNeighborSet u = {w} := Set.ext fun z ↦
        ⟨fun hz ↦ huniq z hz, fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hw⟩
      simp [hu, hset]
  simp_rw [hout, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hpart := Finset.sum_filter_not_add_sum_filter (s := (Finset.univ : Finset U))
    (p := (· ∈ B)) (f := fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hpart; omega

/-- Every spanning tree on a finite vertex type `U` has `|U| - 1` edges. -/
theorem card_edgeFinset_of_isTree {U : Type*} [Fintype U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) : T.edgeFinset.card = Fintype.card U - 1 := by
  have := hT.card_edgeFinset; omega

/-- Whenever `H.dir` is a converging forest onto `B` and `H.bidir` is a spanning tree,
`H.closure B = Set.univ`. -/
theorem closure_eq_univ_of_isConvergingForest_of_isTree {U : Type*} {H : MixedGraph U}
    {B : Set U} (hF : IsConvergingForest H.dir B) (hT : H.bidir.IsTree) :
    H.closure B = Set.univ := by
  refine Set.eq_univ_of_univ_subset (H.subset_closure_of_isDistAncClosed ?_)
  rw [H.isDistAncClosed_iff]; refine ⟨Set.subset_univ B, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · obtain ⟨b, hb, -⟩ := hF.2.2.2 x
    refine ⟨b, hb, trivial, ?_⟩; rw [H.bidir_induce]
    obtain ⟨p⟩ := hT.connected.preconnected x b; clear hb
    induction p with
    | nil => exact .refl _
    | @cons u v _ hadj _ ih =>
      exact (SimpleGraph.Adj.reachable (G := H.bidir.induce Set.univ)
        (u := ⟨u, trivial⟩) (v := ⟨v, trivial⟩) hadj).trans (ih trivial)
  · obtain ⟨b, hb, hdir⟩ := hF.2.2.2 x
    refine ⟨b, hb, trivial, ?_⟩; rw [H.dir_induce]; clear hb
    induction hdir with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mpr hadj)

/-- `H` on `G.closure B` is a *minimal-closure tree subgraph* of `G` for `B` if `H ≤ G.induce C`,
`H.dir` is a converging forest onto `B`, and `H.bidir` is a spanning tree. -/
def IsMinimalClosureTreeSubgraph {V : Type*} (G : MixedGraph V) (B : Set V)
    (H : MixedGraph (G.closure B)) : Prop :=
  H ≤ G.induce (G.closure B) ∧ IsConvergingForest H.dir (Subtype.val ⁻¹' B) ∧ H.bidir.IsTree
theorem isMinimalClosureTreeSubgraph_def {V : Type*} (G : MixedGraph V) (B : Set V)
    (H : MixedGraph (G.closure B)) : IsMinimalClosureTreeSubgraph G B H =
      (H ≤ G.induce (G.closure B) ∧
        IsConvergingForest H.dir (Subtype.val ⁻¹' B) ∧ H.bidir.IsTree) := by rfl
@[simp, grind =] theorem isMinimalClosureTreeSubgraph_iff {V : Type*} {G : MixedGraph V}
    {B : Set V} {H : MixedGraph (G.closure B)} : IsMinimalClosureTreeSubgraph G B H ↔
      H ≤ G.induce (G.closure B) ∧
        IsConvergingForest H.dir (Subtype.val ⁻¹' B) ∧ H.bidir.IsTree := by rfl

/-- Push a mixed graph `H` on `S : Set V` forward into `V` with no edges outside `S`. -/
def embedSubgraph {V : Type*} {S : Set V} (H : MixedGraph S) : MixedGraph V where
  dir := ⟨fun u v ↦ ∃ (hu : u ∈ S) (hv : v ∈ S), H.dir.Adj ⟨u, hu⟩ ⟨v, hv⟩⟩
  bidir :=
    { Adj := fun u v ↦ ∃ (hu : u ∈ S) (hv : v ∈ S), H.bidir.Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩ }
theorem embedSubgraph_def {V : Type*} {S : Set V} (H : MixedGraph S) : embedSubgraph H =
    ⟨⟨fun u v ↦ ∃ (hu : u ∈ S) (hv : v ∈ S), H.dir.Adj ⟨u, hu⟩ ⟨v, hv⟩⟩,
      { Adj := fun u v ↦ ∃ (hu : u ∈ S) (hv : v ∈ S), H.bidir.Adj ⟨u, hu⟩ ⟨v, hv⟩
        symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩ }⟩ := by rfl
@[simp, grind =] theorem embedSubgraph_dir_adj {V : Type*} {S : Set V} (H : MixedGraph S)
    (u v : V) : (embedSubgraph H).dir.Adj u v ↔
      ∃ (hu : u ∈ S) (hv : v ∈ S), H.dir.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by rfl
@[simp, grind =] theorem embedSubgraph_bidir_adj {V : Type*} {S : Set V} (H : MixedGraph S)
    (u v : V) : (embedSubgraph H).bidir.Adj u v ↔
      ∃ (hu : u ∈ S) (hv : v ∈ S), H.bidir.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by rfl
@[simp] theorem induce_embedSubgraph {V : Type*} {S : Set V} (H : MixedGraph S) :
    (embedSubgraph H).induce S = H := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  · simp only [MixedGraph.dir_induce, Digraph.induce_adj, embedSubgraph_dir_adj]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu, hv, h⟩⟩
  · rw [MixedGraph.bidir_induce]
    change (embedSubgraph H).bidir.Adj u v ↔ H.bidir.Adj ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu, hv, h⟩⟩

theorem embedSubgraph_le_iff {V : Type*} {S : Set V} {H : MixedGraph S} {G : MixedGraph V} :
    embedSubgraph H ≤ G ↔ H ≤ G.induce S := by
  refine ⟨fun h ↦ induce_embedSubgraph H ▸ MixedGraph.induce_mono_graph h S, fun h ↦ ?_⟩
  rw [MixedGraph.le_iff] at h ⊢
  refine ⟨fun u v ⟨hu, hv, hd⟩ ↦ ?_, fun u v ⟨hu, hv, hb⟩ ↦ ?_⟩
  · have h1 := h.1 hd; rwa [MixedGraph.dir_induce, Digraph.induce_adj] at h1
  · have h2 := h.2 hb; rwa [MixedGraph.bidir_induce] at h2

theorem closure_embedSubgraph_eq {V : Type*} {S B : Set V} {H : MixedGraph S} (hBS : B ⊆ S)
    (huniv : H.closure (Subtype.val ⁻¹' B) = Set.univ) : (embedSubgraph H).closure B = S := by
  refine Subset.antisymm (fun x hx ↦ ?_) ((embedSubgraph H).subset_closure_of_isDistAncClosed ?_)
  · obtain ⟨b, hbB, _, hreach⟩ := ((embedSubgraph H).isDistAncClosed_iff.mp
      ((embedSubgraph H).isDistAncClosed_closure B)).2.1 hx
    rw [MixedGraph.bidir_induce] at hreach
    rcases eq_or_ne x b with rfl | hne
    · exact hBS hbB
    · obtain ⟨p⟩ := hreach
      cases p with
      | nil => exact (hne rfl).elim
      | cons hadj _ => exact ((embedSubgraph_bidir_adj H _ _).mp hadj).1
  · have hH : H.IsDistAncClosed (Subtype.val ⁻¹' B) Set.univ := huniv ▸ H.isDistAncClosed_closure _
    rw [H.isDistAncClosed_iff] at hH
    rw [(embedSubgraph H).isDistAncClosed_iff, induce_embedSubgraph]
    refine ⟨hBS, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨b, hbB, _, hr⟩ := hH.2.1 (Set.mem_univ ⟨x, hx⟩)
      rw [H.bidir_induce] at hr; obtain ⟨p⟩ := hr
      have liftB : ∀ {y z : (Set.univ : Set S)}, (H.bidir.induce Set.univ).Walk y z →
          H.bidir.Reachable y.1 z.1 := fun q ↦ by
        induction q with
        | nil => exact .refl _
        | @cons u v _ hadj _ ih =>
          exact (SimpleGraph.Adj.reachable (G := H.bidir) (u := u.1) (v := v.1) hadj).trans ih
      exact ⟨b.1, hbB, b.2, liftB p⟩
    · obtain ⟨b, hbB, _, hd⟩ := hH.2.2 (Set.mem_univ ⟨x, hx⟩)
      rw [H.dir_induce] at hd
      have liftD : ∀ {y z : (Set.univ : Set S)}, ReflTransGen (H.dir.induce Set.univ).Adj y z →
          ReflTransGen H.dir.Adj y.1 z.1 := fun q ↦ by
        induction q with
        | refl => exact .refl
        | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)
      exact ⟨b.1, hbB, b.2, liftD hd⟩

/-! ### Appendix D.1 Shortest-Path & Topological Spanning-Forest Construction -/

/-- Existence of a directed walk in `D` of exact length `n` from `u` to `B`. -/
def HasDirWalkOfLen {U : Type*} (D : Digraph U) (B : Set U) : ℕ → U → Prop
  | 0, u => u ∈ B
  | n + 1, u => ∃ w : U, D.Adj u w ∧ HasDirWalkOfLen D B n w
@[simp] theorem hasDirWalkOfLen_zero {U : Type*} (D : Digraph U) (B : Set U) (u : U) :
    HasDirWalkOfLen D B 0 u ↔ u ∈ B := by rfl
@[simp] theorem hasDirWalkOfLen_succ {U : Type*} (D : Digraph U) (B : Set U) (n : ℕ) (u : U) :
    HasDirWalkOfLen D B (n + 1) u ↔ ∃ w : U, D.Adj u w ∧ HasDirWalkOfLen D B n w := by rfl

private lemma exists_hasDirWalkOfLen_iff {U : Type*} {D : Digraph U} {B : Set U} {u : U} :
    (∃ n : ℕ, HasDirWalkOfLen D B n u) ↔ ∃ b ∈ B, ReflTransGen D.Adj u b := by
  constructor
  · rintro ⟨n, hn⟩; induction n generalizing u with
    | zero => exact ⟨u, hn, .refl⟩
    | succ n ih =>
      obtain ⟨w, huw, hw⟩ := hn; obtain ⟨b, hb, hwb⟩ := ih hw; exact ⟨b, hb, .head huw hwb⟩
  · rintro ⟨b, hb, hub⟩; induction hub using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hb⟩
    | head hxy _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, hxy, hn⟩

/-- Shortest directed-walk length from `u` to `B` in `D` (or `0` when unreachable). -/
noncomputable def distToSet {U : Type*} (D : Digraph U) (B : Set U) (u : U) : ℕ :=
  @dite _ (∃ n : ℕ, HasDirWalkOfLen D B n u) (Classical.dec _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.dec _) h) (fun _ ↦ 0)
theorem distToSet_def {U : Type*} (D : Digraph U) (B : Set U) (u : U) :
    distToSet D B u = @dite _ (∃ n : ℕ, HasDirWalkOfLen D B n u) (Classical.dec _)
      (fun h ↦ @Nat.find _ (fun _ ↦ Classical.dec _) h) (fun _ ↦ 0) := by rfl

private lemma distToSet_spec {U : Type*} {D : Digraph U} {B : Set U} {u : U}
    (hreach : ∃ b ∈ B, ReflTransGen D.Adj u b) : HasDirWalkOfLen D B (distToSet D B u) u := by
  classical
  have hex := exists_hasDirWalkOfLen_iff.mpr hreach
  rw [distToSet_def]; simp only [hex, ↓reduceDIte]
  exact @Nat.find_spec _ (fun _ ↦ Classical.dec _) hex

private lemma distToSet_le_of_hasDirWalkOfLen {U : Type*} {D : Digraph U} {B : Set U}
    {u : U} {n : ℕ} (hn : HasDirWalkOfLen D B n u) : distToSet D B u ≤ n := by
  classical
  have hex : ∃ m : ℕ, HasDirWalkOfLen D B m u := ⟨n, hn⟩
  rw [distToSet_def]; simp only [hex, ↓reduceDIte]
  exact @Nat.find_min' _ (fun _ ↦ Classical.dec _) hex n hn

@[simp] theorem distToSet_eq_zero_of_mem {U : Type*} {D : Digraph U} {B : Set U} {u : U}
    (hu : u ∈ B) : distToSet D B u = 0 :=
  Nat.eq_zero_of_le_zero (distToSet_le_of_hasDirWalkOfLen (n := 0) hu)

private lemma exists_adj_distToSet_pred {U : Type*} {D : Digraph U} {B : Set U}
    (hreach : ∀ x : U, ∃ b ∈ B, ReflTransGen D.Adj x b) {u : U} (hu : u ∉ B) :
    ∃ w : U, D.Adj u w ∧ distToSet D B u = distToSet D B w + 1 := by
  have hspec := distToSet_spec (hreach u)
  rcases hd : distToSet D B u with _ | m
  · rw [hd] at hspec; exact (hu hspec).elim
  · rw [hd] at hspec; obtain ⟨w, huw, hw⟩ := hspec
    have hle := distToSet_le_of_hasDirWalkOfLen hw
    have hge : m + 1 ≤ distToSet D B w + 1 :=
      hd ▸ distToSet_le_of_hasDirWalkOfLen ⟨w, huw, distToSet_spec (hreach w)⟩
    exact ⟨w, huw, by omega⟩

/-- Every finite acyclic digraph with sink set `B` admits a topological ordering placing `B`
last. -/
theorem exists_topologicalOrder_sinks_last {U : Type*} [Fintype U] {D : Digraph U}
    (hD : D.IsAcyclic) {B : Set U} (hB : ∀ b ∈ B, D.outNeighborSet b = ∅) :
    ∃ σ : U ≃ Fin (Fintype.card U),
      (∀ ⦃u v : U⦄, D.Adj u v → σ u < σ v) ∧ ∀ ⦃u b : U⦄, u ∉ B → b ∈ B → σ u < σ b := by
  let D' : Digraph U := ⟨fun u v ↦ D.Adj u v ∨ (u ∉ B ∧ v ∈ B)⟩
  have hsinkB : ∀ b ∈ B, D'.IsSink b := fun b hb ↦ Digraph.isSink_iff.mpr fun w hbw ↦ by
    rcases hbw with hbw | ⟨hbnot, -⟩
    · have : w ∈ D.outNeighborSet b := hbw; rw [hB b hb] at this; exact this
    · exact hbnot hb
  have hacyc : D'.IsAcyclic := fun x hxx ↦ by
    rcases TransGen.head'_iff.mp hxx with ⟨y, hxy, hyx⟩
    have hxB : x ∉ B := fun hx ↦ (hsinkB x hx).not_adj y hxy
    have liftD : ∀ {a z : U}, ReflTransGen D'.Adj a z → z ∉ B → ReflTransGen D.Adj a z :=
      fun haz hzB ↦ by
        induction haz with
        | refl => exact .refl
        | @tail m _ _ hmc ih =>
          have hmB : m ∉ B := fun hm ↦ hzB (((hsinkB m hm).eq_of_reflTransGen (.single hmc)) ▸ hm)
          exact hmc.elim (fun h ↦ (ih hmB).tail h) fun ⟨_, hcB⟩ ↦ (hzB hcB).elim
    exact hxy.elim (fun h ↦ hD x (TransGen.head'_iff.mpr ⟨y, h, liftD hyx hxB⟩))
      fun ⟨_, hyB⟩ ↦ hxB (((hsinkB y hyB).eq_of_reflTransGen hyx) ▸ hyB)
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  exact ⟨σ, fun _ _ huv ↦ hσ (.inl huv), fun _ _ hu hb ↦ hσ (.inr ⟨hu, hb⟩)⟩

/-- Appendix D.1 spanning forest: each non-`B` vertex joins to the child minimizing `distToSet`
to `B`, breaking ties by largest topological index `σ`. -/
noncomputable def appendixSpanningForest {U : Type*} [Fintype U] (D : Digraph U) (B : Set U)
    (σ : U ≃ Fin (Fintype.card U)) : Digraph U where
  Adj u w :=
    let D₀ := D.deleteOutEdges B
    let cand :=
      (Set.toFinite {y : U | D₀.Adj u y ∧ distToSet D₀ B u = distToSet D₀ B y + 1}).toFinset
    u ∉ B ∧ ∃ hne : cand.Nonempty, σ w = (cand.image σ).max' (hne.image σ)

private lemma reach_deleteOutEdges_of_reach {U : Type*} {D : Digraph U} {B : Set U}
    (hreach : ∀ x : U, ∃ b ∈ B, ReflTransGen D.Adj x b) (u : U) :
    ∃ b ∈ B, ReflTransGen (D.deleteOutEdges B).Adj u b := by
  have hlen : ∀ n x, distToSet D B x = n → ∃ b ∈ B, ReflTransGen (D.deleteOutEdges B).Adj x b := by
    intro n; induction n with
    | zero =>
      intro x hx; exact ⟨x, (hx ▸ distToSet_spec (hreach x) : HasDirWalkOfLen D B 0 x), .refl⟩
    | succ n ih =>
      intro x hx
      have hxB : x ∉ B := fun hB ↦ by simp [distToSet_eq_zero_of_mem hB] at hx
      obtain ⟨w, hxw, _⟩ := exists_adj_distToSet_pred hreach hxB
      obtain ⟨b, hb, hwb⟩ := ih w (by omega)
      exact ⟨b, hb, .head ((Digraph.deleteOutEdges_adj D B x w).mpr ⟨hxB, hxw⟩) hwb⟩
  exact hlen _ u rfl

private lemma isConvergingForest_of_step_pred {U : Type*} (D₀ F : Digraph U) (B : Set U)
    (hreach₀ : ∀ x : U, ∃ b ∈ B, ReflTransGen D₀.Adj x b)
    (hB : ∀ b ∈ B, F.outNeighborSet b = ∅) (h1 : ∀ u ∉ B, ∃! w : U, F.Adj u w)
    (hstep : ∀ ⦃u w : U⦄, F.Adj u w → D₀.Adj u w ∧ distToSet D₀ B u = distToSet D₀ B w + 1) :
    F ≤ D₀ ∧ IsConvergingForest F B ∧ ∀ n x, distToSet D₀ B x = n → HasDirWalkOfLen F B n x := by
  have hacyc : F.IsAcyclic := fun x hxx ↦ by
    have hdec : ∀ {a b : U}, TransGen F.Adj a b → distToSet D₀ B b < distToSet D₀ B a := by
      intro a b hab; induction hab with
      | single h => have := (hstep h).2; omega
      | tail _ h ih => have := (hstep h).2; omega
    exact Nat.lt_irrefl _ (hdec hxx)
  have hwalk : ∀ n x, distToSet D₀ B x = n → HasDirWalkOfLen F B n x := by
    intro n; induction n with
    | zero =>
      intro x hx; exact (hasDirWalkOfLen_zero D₀ B x).mp (hx ▸ distToSet_spec (hreach₀ x))
    | succ n ih =>
      intro x hx
      have hxB : x ∉ B := fun hB' ↦ by simp [distToSet_eq_zero_of_mem hB'] at hx
      obtain ⟨w, hxw, -⟩ := h1 x hxB; have := (hstep hxw).2; exact ⟨w, hxw, ih w (by omega)⟩
  exact ⟨fun _ _ h ↦ (hstep h).1,
    ⟨hacyc, hB, h1, fun u ↦ exists_hasDirWalkOfLen_iff.mp ⟨_, hwalk _ u rfl⟩⟩, hwalk⟩

/-- Correctness and shortest-path optimality of `appendixSpanningForest`. -/
theorem appendixSpanningForest_spec {U : Type*} [Fintype U] {D : Digraph U} {B : Set U}
    (σ : U ≃ Fin (Fintype.card U)) (hreach : ∀ x : U, ∃ b ∈ B, ReflTransGen D.Adj x b) :
    let F := appendixSpanningForest D B σ
    F ≤ D ∧ IsConvergingForest F B ∧
      ∀ u : U, distToSet F B u = distToSet (D.deleteOutEdges B) B u := by
  intro F; let D₀ := D.deleteOutEdges B
  have hreach₀ := reach_deleteOutEdges_of_reach hreach
  let candOf : U → Finset U := fun u ↦
    (Set.toFinite {y : U | D₀.Adj u y ∧ distToSet D₀ B u = distToSet D₀ B y + 1}).toFinset
  have hcand : ∀ {u : U}, u ∉ B → (candOf u).Nonempty := fun {u} hu ↦ by
    obtain ⟨w, huw, hdw⟩ := exists_adj_distToSet_pred hreach₀ hu
    exact ⟨w, (Set.Finite.mem_toFinset _).mpr ⟨huw, hdw⟩⟩
  have hadj_iff : ∀ {u w : U}, F.Adj u w ↔
      ∃ hu : u ∉ B, σ w = ((candOf u).image σ).max' ((hcand hu).image σ) :=
    ⟨fun ⟨hu, _, hmax⟩ ↦ ⟨hu, hmax⟩, fun ⟨hu, hmax⟩ ↦ ⟨hu, hcand hu, hmax⟩⟩
  have hmem_cand : ∀ ⦃u w : U⦄, F.Adj u w →
      D₀.Adj u w ∧ distToSet D₀ B u = distToSet D₀ B w + 1 := fun u w hF ↦ by
    obtain ⟨hu, hmax⟩ := hadj_iff.mp hF
    obtain ⟨y, hy, hσy⟩ := Finset.mem_image.mp
      (hmax ▸ Finset.max'_mem ((candOf u).image σ) ((hcand hu).image σ))
    exact (σ.injective hσy) ▸ (Set.Finite.mem_toFinset _).mp hy
  obtain ⟨hFleD₀, hF, hwalk⟩ := isConvergingForest_of_step_pred D₀ F B hreach₀
    (fun b hb ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hbw ↦
      (hadj_iff.mp (F.mem_outNeighborSet_iff.mp hbw)).1 hb)
    (fun u hu ↦ by
      let m := ((candOf u).image σ).max' ((hcand hu).image σ)
      exact ⟨σ.symm m, hadj_iff.mpr ⟨hu, Equiv.apply_symm_apply σ m⟩, fun w hw ↦
        σ.injective ((hadj_iff.mp hw).2.trans (Equiv.apply_symm_apply σ m).symm)⟩) hmem_cand
  refine ⟨le_trans hFleD₀ (D.deleteOutEdges_le B), hF, fun u ↦ le_antisymm
    (distToSet_le_of_hasDirWalkOfLen (hwalk _ u rfl)) ?_⟩
  have hmono : ∀ n x, HasDirWalkOfLen F B n x → HasDirWalkOfLen D₀ B n x := by
    intro n; induction n with
    | zero => intro _ h; exact h
    | succ n ih => rintro x ⟨w, hxw, hw⟩; exact ⟨w, hFleD₀ hxw, ih w hw⟩
  exact distToSet_le_of_hasDirWalkOfLen (hmono _ u (distToSet_spec (hF.2.2.2 u)))

/-- Existence of a minimal-closure tree subgraph `H ≤ G.induce (G.closure B)` whenever
`G.IsBidirectedConnected (G.closure B)` (Proposition 5.2, `prop:trees`). -/
theorem exists_isMinimalClosureTreeSubgraph {V : Type*} {G : MixedGraph V} {B : Set V}
    (hconn : G.IsBidirectedConnected (G.closure B)) :
    ∃ H : MixedGraph (G.closure B), IsMinimalClosureTreeSubgraph G B H := by
  let C := G.closure B; let B' : Set C := Subtype.val ⁻¹' B
  let D₀ : Digraph C := ((G.induce C).dir).deleteOutEdges B'
  obtain ⟨T, hT_le, hT_tree⟩ := (G.isBidirectedConnected_iff_connected.mp hconn).exists_isTree_le
  have hreach_raw : ∀ x : C, ∃ b ∈ B', ReflTransGen (G.induce C).dir.Adj x b := fun ⟨x, hx⟩ ↦ by
    obtain ⟨b, hbB, hbC, hxb⟩ := (G.isDistAncClosed_iff.mp (G.isDistAncClosed_closure B)).2.2 hx
    exact ⟨⟨b, hbC⟩, hbB, hxb⟩
  have hreach := reach_deleteOutEdges_of_reach hreach_raw
  have hex_child : ∀ u : C, u ∉ B' →
      ∃ w : C, D₀.Adj u w ∧ distToSet D₀ B' u = distToSet D₀ B' w + 1 :=
    fun u hu ↦ exists_adj_distToSet_pred hreach hu
  let F : Digraph C := ⟨fun u w ↦ ∃ hu : u ∉ B', w = Classical.choose (hex_child u hu)⟩
  obtain ⟨hFleD₀, hF, -⟩ := isConvergingForest_of_step_pred D₀ F B' hreach
    (fun b hb ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hbw ↦
      (F.mem_outNeighborSet_iff.mp hbw).1 hb)
    (fun u hu ↦ ⟨Classical.choose (hex_child u hu), ⟨hu, rfl⟩, fun w (hw : F.Adj u w) ↦ hw.2⟩)
    (fun _ _ (h : F.Adj _ _) ↦ h.2 ▸ Classical.choose_spec (hex_child _ h.1))
  refine ⟨⟨F, T⟩, ?_, hF, hT_tree⟩; rw [MixedGraph.le_iff, G.bidir_induce]
  exact ⟨le_trans hFleD₀ ((G.induce C).dir.deleteOutEdges_le B'), hT_le⟩

/-- Closure preservation for minimal-closure tree subgraphs (`H.closure B' = Set.univ`). -/
theorem closure_eq_univ_of_isMinimalClosureTreeSubgraph {V : Type*} {G : MixedGraph V}
    {B : Set V} {H : MixedGraph (G.closure B)} (hH : IsMinimalClosureTreeSubgraph G B H) :
    H.closure (Subtype.val ⁻¹' B) = Set.univ :=
  closure_eq_univ_of_isConvergingForest_of_isTree hH.2.1 hH.2.2

/-- Ambient closure preservation (`embedSubgraph H ≤ G` and `(embedSubgraph H).closure B = C`). -/
theorem embedSubgraph_closure_eq_closure {V : Type*} {G : MixedGraph V} {B : Set V}
    {H : MixedGraph (G.closure B)} (hH : IsMinimalClosureTreeSubgraph G B H) :
    embedSubgraph H ≤ G ∧ (embedSubgraph H).closure B = G.closure B :=
  ⟨embedSubgraph_le_iff.mpr hH.1,
    closure_embedSubgraph_eq (G.subset_closure B)
      (closure_eq_univ_of_isMinimalClosureTreeSubgraph hH)⟩

/-- Childless vertices of any minimal-closure tree subgraph `H` equal `Subtype.val ⁻¹' B`. -/
theorem compl_parentSet_univ_of_isMinimalClosureTreeSubgraph {V : Type*} {G : MixedGraph V}
    {B : Set V} {H : MixedGraph (G.closure B)} (hH : IsMinimalClosureTreeSubgraph G B H) :
    Set.univ \ H.parentSet Set.univ = Subtype.val ⁻¹' B :=
  compl_parentSet_univ_eq_of_isConvergingForest hH.2.1


end Papers.arxiv_2106_07523

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Walsh, "A New Matroid Lift
   Construction and an Application to Group-Labeled Graphs", arXiv:2104.08257,
   https://arxiv.org/abs/2104.08257, DOI: https://doi.org/10.37236/10372. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Quotient
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

import all PaperLib.Combinatorics.Graph.CycleMatroid
import all TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import all TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Theta Subgraphs, Biased Graphs, and Zaslavsky's Lift Matroid

This module formalizes the theta-graph, biased-graph, and lift-matroid definitions and structural
results from Section 2 of Zach Walsh, *A New Matroid Lift Construction and an Application to
Group-Labeled Graphs* (`arXiv:2104.08257`).

## Main declarations

* `Papers.arxiv_2104_08257.walkEdgeSet`: the edge set traversed by a multigraph walk.
* `Papers.arxiv_2104_08257.IsThetaGraph`,
  `Papers.arxiv_2104_08257.IsThetaGraph.three_circuits`,
  `Papers.arxiv_2104_08257.IsThetaGraph.ncard_eq_rk_add_two`: theta subgraphs of a multigraph,
  their three distinct circuits, and the rank identity `|T| = r_{M(G)}(T) + 2`.
* `Papers.arxiv_2104_08257.HasThetaProperty`, `Papers.arxiv_2104_08257.BiasedGraph`: the theta
  property for balanced cycles and biased graphs `(G, ℬ)`.
* `Papers.arxiv_2104_08257.BiasedGraph.IsLiftIndep`,
  `Papers.arxiv_2104_08257.BiasedGraph.liftMatroid`,
  `Papers.arxiv_2104_08257.BiasedGraph.liftMatroid_isElementaryLift`: Zaslavsky's biased-graph
  lift matroid `L(G, ℬ)` on `E(G)` as an elementary lift of `G.cycleMatroid`.
-/

public section

open Set Graph Matroid
open scoped Graph Matroid Set.Notation

namespace Papers.arxiv_2104_08257

section BiasedGraphs

variable {V E : Type*} {G : Graph V E}

/-- The set of edges traversed by a multigraph walk `P`. -/
@[expose] def walkEdgeSet {x y : V} (P : G.Walk x y) : Set E := {e | e ∈ P.edges}

/-- Unfolding characterization of `walkEdgeSet`. -/
theorem walkEdgeSet_def {x y : V} (P : G.Walk x y) : walkEdgeSet P = {e | e ∈ P.edges} := rfl

/-- Membership characterization of `walkEdgeSet`. -/
@[simp, grind =]
theorem mem_walkEdgeSet_iff {x y : V} {P : G.Walk x y} {e : E} :
    e ∈ walkEdgeSet P ↔ e ∈ P.edges := Iff.rfl

/-- Finiteness of `walkEdgeSet P`. -/
lemma walkEdgeSet_finite {x y : V} (P : G.Walk x y) : (walkEdgeSet P).Finite := by
  classical
  have h : walkEdgeSet P = (P.edges.toFinset : Set E) := by ext e; simp
  rw [h]; exact P.edges.toFinset.finite_toSet

/-- Edge set of the empty walk is empty. -/
@[simp]
lemma walkEdgeSet_nil (x : V) : walkEdgeSet (Walk.nil : G.Walk x x) = ∅ := by
  ext e; simp [Walk.edges_nil]

/-- Edge set of `Walk.cons`. -/
@[simp]
lemma walkEdgeSet_cons {x y z : V} (e : E) (h : G.IsLink e x y) (P : G.Walk y z) :
    walkEdgeSet (Walk.cons e h P) = insert e (walkEdgeSet P) := by ext f; simp [Walk.edges_cons]

/-- Edge set of `Walk.reverse`. -/
@[simp]
lemma walkEdgeSet_reverse {x y : V} (P : G.Walk x y) :
    walkEdgeSet P.reverse = walkEdgeSet P := by ext e; simp [Walk.edges_reverse]

/-- Edge set of `Walk.append`. -/
@[simp]
lemma walkEdgeSet_append {x y z : V} (P : G.Walk x y) (Q : G.Walk y z) :
    walkEdgeSet (P.append Q) = walkEdgeSet P ∪ walkEdgeSet Q := by ext e; simp [Walk.edges_append]

/-- An edge set `T ⊆ E(G)` forms a *theta subgraph* of `G` if there exist distinct vertices
`x ≠ y` in `V(G)` and three pairwise internally vertex-disjoint and edge-disjoint `G`-paths
`P₁, P₂, P₃` from `x` to `y` whose edge sets partition `T`. -/
@[expose] def IsThetaGraph (G : Graph V E) (T : Set E) : Prop :=
  T ⊆ E(G) ∧ ∃ (x y : V), x ∈ V(G) ∧ y ∈ V(G) ∧ x ≠ y ∧
    ∃ (P₁ P₂ P₃ : G.Walk x y),
      P₁.IsPath ∧ P₂.IsPath ∧ P₃.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ P₂.InternallyDisjoint P₃ ∧ P₁.InternallyDisjoint P₃ ∧
      Disjoint (walkEdgeSet P₁) (walkEdgeSet P₂) ∧
      Disjoint (walkEdgeSet P₂) (walkEdgeSet P₃) ∧
      Disjoint (walkEdgeSet P₁) (walkEdgeSet P₃) ∧
      T = walkEdgeSet P₁ ∪ walkEdgeSet P₂ ∪ walkEdgeSet P₃

/-- Unfolding equivalence for `IsThetaGraph`. -/
theorem isThetaGraph_def (G : Graph V E) (T : Set E) :
    IsThetaGraph G T ↔
      T ⊆ E(G) ∧ ∃ (x y : V), x ∈ V(G) ∧ y ∈ V(G) ∧ x ≠ y ∧
        ∃ (P₁ P₂ P₃ : G.Walk x y),
          P₁.IsPath ∧ P₂.IsPath ∧ P₃.IsPath ∧
          P₁.InternallyDisjoint P₂ ∧ P₂.InternallyDisjoint P₃ ∧ P₁.InternallyDisjoint P₃ ∧
          Disjoint (walkEdgeSet P₁) (walkEdgeSet P₂) ∧
          Disjoint (walkEdgeSet P₂) (walkEdgeSet P₃) ∧
          Disjoint (walkEdgeSet P₁) (walkEdgeSet P₃) ∧
          T = walkEdgeSet P₁ ∪ walkEdgeSet P₂ ∪ walkEdgeSet P₃ := Iff.rfl

/-- Every theta subgraph is contained in `E(G)`. -/
lemma IsThetaGraph.subset_edgeSet {T : Set E} (hT : IsThetaGraph G T) : T ⊆ E(G) := hT.1

/-- Every theta subgraph has a finite edge set. -/
lemma IsThetaGraph.finite {T : Set E} (hT : IsThetaGraph G T) : T.Finite := by
  obtain ⟨-, _, _, _, _, _, P₁, P₂, P₃, -, -, -, -, -, -, -, -, -, hEq⟩ := hT
  rw [hEq]
  exact ((walkEdgeSet_finite P₁).union (walkEdgeSet_finite P₂)).union (walkEdgeSet_finite P₃)

/-- Concatenating a path `P : G.Walk x y` with the reverse of an internally vertex-disjoint and
edge-disjoint path `Q : G.Walk x y` (`x ≠ y`) produces a closed cycle. -/
lemma path_pair_isCycle {x y : V} (hxy : x ≠ y) {P Q : G.Walk x y}
    (hP : P.IsPath) (hQ : Q.IsPath) (hint : P.InternallyDisjoint Q)
    (hed : Disjoint (walkEdgeSet P) (walkEdgeSet Q)) :
    (P.append Q.reverse).IsCycle := by
  have hlen : 0 < P.length := Nat.pos_of_ne_zero fun hz ↦ hxy (Walk.eq_of_length_eq_zero hz)
  have hQrev : Q.reverse.IsPath := (Walk.isPath_reverse Q).mpr hQ
  have hv : P.support.tail.Disjoint Q.reverse.support.tail := fun v hvP hvQ ↦ by
    have hvQ' : v ∈ Q.support := by
      have := List.mem_of_mem_tail hvQ; rwa [Walk.support_reverse, List.mem_reverse] at this
    rcases (Walk.internallyDisjoint_def.mp hint) v (List.mem_of_mem_tail hvP) hvQ' with rfl | rfl
    · rw [Walk.isPath_def, ← Walk.cons_tail_support P, List.nodup_cons] at hP; exact hP.1 hvP
    · rw [Walk.isPath_def, ← Walk.cons_tail_support Q.reverse, List.nodup_cons] at hQrev
      exact hQrev.1 hvQ
  have he : P.edges.Disjoint Q.reverse.edges := fun e heP heQ ↦
    disjoint_left.mp hed heP (by rwa [Walk.edges_reverse, List.mem_reverse] at heQ)
  exact hP.isCycle_append hQrev hv he (Or.inl hlen)

/-- The union of edge sets of two internally vertex-disjoint and edge-disjoint `x`-`y` paths
(`x ≠ y`) is a circuit of `G.cycleMatroid`. -/
lemma path_pair_isCircuit {x y : V} (hx : x ∈ V(G)) (hxy : x ≠ y)
    {P Q : G.Walk x y} (hP : P.IsPath) (hQ : Q.IsPath)
    (hint : P.InternallyDisjoint Q) (hed : Disjoint (walkEdgeSet P) (walkEdgeSet Q)) :
    G.cycleMatroid.IsCircuit (walkEdgeSet P ∪ walkEdgeSet Q) := by
  rw [cycleMatroid_isCircuit_iff]
  refine ⟨x, hx, P.append Q.reverse, path_pair_isCycle hxy hP hQ hint hed, ?_⟩
  rw [← walkEdgeSet_def, walkEdgeSet_append, walkEdgeSet_reverse]

/-- Any walk between distinct endpoints traverses at least one edge. -/
lemma walkEdgeSet_nonempty_of_ne {x y : V} (hxy : x ≠ y) (P : G.Walk x y) :
    (walkEdgeSet P).Nonempty := by
  cases P with
  | nil => exact (hxy rfl).elim
  | cons e _ _ => exact ⟨e, by simp⟩

/-- A theta subgraph `T` contains three distinct circuits `C₁₂, C₂₃, C₁₃` of `G.cycleMatroid`
corresponding to the pairwise unions of its three internally disjoint paths. -/
theorem IsThetaGraph.three_circuits {T : Set E} (hT : IsThetaGraph G T) :
    ∃ C₁₂ C₂₃ C₁₃ : Set E,
      G.cycleMatroid.IsCircuit C₁₂ ∧ G.cycleMatroid.IsCircuit C₂₃ ∧
      G.cycleMatroid.IsCircuit C₁₃ ∧
      C₁₂ ⊆ T ∧ C₂₃ ⊆ T ∧ C₁₃ ⊆ T ∧
      C₁₂ ≠ C₂₃ ∧ C₂₃ ≠ C₁₃ ∧ C₁₂ ≠ C₁₃ := by
  obtain ⟨-, x, y, hx, _, hxy, P₁, P₂, P₃, hP₁, hP₂, hP₃,
    hint₁₂, hint₂₃, hint₁₃, hed₁₂, hed₂₃, hed₁₃, hTeq⟩ := hT
  refine ⟨walkEdgeSet P₁ ∪ walkEdgeSet P₂, walkEdgeSet P₂ ∪ walkEdgeSet P₃,
    walkEdgeSet P₁ ∪ walkEdgeSet P₃,
    path_pair_isCircuit hx hxy hP₁ hP₂ hint₁₂ hed₁₂,
    path_pair_isCircuit hx hxy hP₂ hP₃ hint₂₃ hed₂₃,
    path_pair_isCircuit hx hxy hP₁ hP₃ hint₁₃ hed₁₃,
    hTeq ▸ union_subset (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_left),
    hTeq ▸ union_subset (subset_union_right.trans subset_union_left) subset_union_right,
    hTeq ▸ union_subset (subset_union_left.trans subset_union_left) subset_union_right, ?_, ?_, ?_⟩
  · obtain ⟨e₁, he₁⟩ := walkEdgeSet_nonempty_of_ne hxy P₁
    exact fun hEq ↦ (hEq ▸ Or.inl he₁ : e₁ ∈ walkEdgeSet P₂ ∪ walkEdgeSet P₃).elim
      (disjoint_left.mp hed₁₂ he₁) (disjoint_left.mp hed₁₃ he₁)
  · obtain ⟨e₂, he₂⟩ := walkEdgeSet_nonempty_of_ne hxy P₂
    exact fun hEq ↦ (hEq ▸ Or.inl he₂ : e₂ ∈ walkEdgeSet P₁ ∪ walkEdgeSet P₃).elim
      (disjoint_right.mp hed₁₂ he₂) (disjoint_left.mp hed₂₃ he₂)
  · obtain ⟨e₂, he₂⟩ := walkEdgeSet_nonempty_of_ne hxy P₂
    exact fun hEq ↦ (hEq ▸ Or.inr he₂ : e₂ ∈ walkEdgeSet P₁ ∪ walkEdgeSet P₃).elim
      (disjoint_right.mp hed₁₂ he₂) (disjoint_left.mp hed₂₃ he₂)

private lemma isForest_restrict_walkEdgeSet_of_isPath {x y : V} {P : G.Walk x y}
    (hP : P.IsPath) (hx : x ∈ V(G)) : (G.restrict (walkEdgeSet P)).IsForest := by
  classical
  let K : Graph V E := G.walkGraph P
  have hKV : V(K) = (P.support.toFinset : Set V) := by ext a; simp [K]
  have hKE : E(K) = (P.edges.toFinset : Set E) := by ext f; simp [K]
  have hVfin : Finite V(K) := by rw [hKV]; infer_instance
  have hEfin : Finite E(K) := by rw [hKE]; infer_instance
  have hKT : K.IsTree := (@isTree_iff_connected_and_ncard_vertexSet_eq V E K hVfin hEfin).mpr
    ⟨P.connected_walkGraph, by
      rw [hKV, hKE, ncard_coe_finset, ncard_coe_finset,
        List.toFinset_card_of_nodup hP.support_nodup,
        List.toFinset_card_of_nodup ((Walk.isTrail_def P).mp hP.isTrail),
        Walk.length_support, Walk.length_edges]⟩
  have hle : K ≤ G.restrict (walkEdgeSet P) :=
    ⟨fun a ha ↦ P.support_subset_vertexSet hx a (by simpa [K] using ha), fun f a b hab ↦
      ⟨((P.walkGraph_isLink f a b).mp hab).2, ((P.walkGraph_isLink f a b).mp hab).1⟩⟩
  refine isForest_def.mpr fun z c hc ↦ ?_
  have hcK : ∀ f ∈ c.edges, f ∈ E(K) := fun f hf ↦
    (P.mem_edgeSet_walkGraph f).mpr (c.edges_subset_edgeSet hf).2
  exact isForest_def.mp hKT.isForest (c.transfer hle hcK) ((Walk.isCycle_transfer hle c hcK).mpr hc)

private lemma isForest_restrict_union_path {I : Set E} (hI : (G.restrict I).IsForest)
    {a y : V} (Q : G.Walk a y) (hQ : Q.IsPath)
    (hnoinc : ∀ v ∈ Q.support, v ≠ y → ∀ f ∈ I, ¬ G.Inc f v) :
    (G.restrict (I ∪ walkEdgeSet Q)).IsForest := by
  induction Q with
  | nil => rw [walkEdgeSet_nil, union_empty]; exact hI
  | @cons a b y f hf Q' ih =>
    have hQ' := (Walk.isPath_cons f hf Q').mp hQ
    have hF' := ih hQ'.1 fun v hv hvy g hg ↦ hnoinc v (by simp [Walk.support_cons, hv]) hvy g hg
    have hay : a ≠ y := fun hEq ↦ hQ'.2 (hEq ▸ Q'.end_mem_support)
    rw [walkEdgeSet_cons, union_insert]
    refine isForest_def.mpr fun z c hc ↦ ?_
    by_cases hfc : f ∈ c.edges
    · obtain ⟨u, v, hf', q₁, q₂, hceq⟩ := Walk.mem_edges_iff_exists_append.mp hfc
      have hnd : (q₁.edges ++ f :: q₂.edges).Nodup := by
        simpa only [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons, hceq] using hc.isTrail
      have hf_not_s : f ∉ (q₂.append q₁).edges := by
        simp only [Walk.edges_append, List.mem_append]
        exact not_or.mpr ⟨(List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1,
          fun h ↦ List.disjoint_of_nodup_append hnd h List.mem_cons_self⟩
      have hne_uv : u ≠ v := by
        rcases hf'.2.eq_and_eq_or_eq_and_eq hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact fun hEq ↦ hQ'.2 (by cases hEq; exact Q'.start_mem_support)
      have hnoinc_a : ∀ {w : V} {g : E},
          (G.restrict (insert f (I ∪ walkEdgeSet Q'))).IsLink g a w → g ≠ f → False := by
        rintro w g ⟨rfl | hgI | hgQ', hgG⟩ hgf
        · exact hgf rfl
        · exact hnoinc a (by simp [Walk.support_cons]) hay g hgI hgG.inc_left
        · exact hQ'.2 (Q'.mem_support_of_isLink_of_mem_edges hgG hgQ')
      rcases hf'.2.eq_and_eq_or_eq_and_eq hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hsr : (q₂.append q₁).reverse with
        | nil => exact (hne_uv rfl).elim
        | @cons _ w _ g hg _ =>
          exact hnoinc_a hg fun hEq ↦ hf_not_s (by
            have : g ∈ (q₂.append q₁).reverse.edges := by simp [hsr, Walk.edges_cons]
            rw [Walk.edges_reverse, List.mem_reverse] at this; exact hEq ▸ this)
      · cases hs : q₂.append q₁ with
        | nil => exact (hne_uv rfl).elim
        | @cons _ w _ g hg _ =>
          exact hnoinc_a hg fun hEq ↦ hf_not_s (by simp [hs, Walk.edges_cons, hEq])
    · have hc' : ∀ g ∈ c.edges, g ∈ E(G.restrict (I ∪ walkEdgeSet Q')) := fun g hg ↦
        ⟨(c.edges_subset_edgeSet hg).1,
          ((c.edges_subset_edgeSet hg).2).resolve_left fun h ↦ hfc (h ▸ hg)⟩
      have hle := G.restrict_mono_right (subset_insert f (I ∪ walkEdgeSet Q'))
      exact isForest_def.mp hF' (c.transfer hle hc') ((Walk.isCycle_transfer hle c hc').mpr hc)

/-- For any theta subgraph `T` of `G`, `T.ncard = G.cycleMatroid.rk T + 2`. -/
theorem IsThetaGraph.ncard_eq_rk_add_two {T : Set E} (hT : IsThetaGraph G T) (_hTfin : T.Finite) :
    T.ncard = G.cycleMatroid.rk T + 2 := by
  have hTfin' := hT.finite
  obtain ⟨hTE, x, y, hx, _, hxy, P₁, P₂, P₃, hP₁, hP₂, hP₃,
    hint₁₂, hint₂₃, hint₁₃, hed₁₂, hed₂₃, hed₁₃, hTeq⟩ := hT
  cases P₂ with
  | nil => exact (hxy rfl).elim
  | @cons _ z₂ _ e₂ h₂ P₂' =>
    cases P₃ with
    | nil => exact (hxy rfl).elim
    | @cons _ z₃ _ e₃ h₃ P₃' =>
      have he₂_P₂ : e₂ ∈ walkEdgeSet (Walk.cons e₂ h₂ P₂') := by simp
      have he₃_P₃ : e₃ ∈ walkEdgeSet (Walk.cons e₃ h₃ P₃') := by simp
      have he₂₃ : e₂ ≠ e₃ := fun hEq ↦ disjoint_left.mp hed₂₃ he₂_P₂ (hEq ▸ he₃_P₃)
      let B : Set E := walkEdgeSet P₁ ∪ walkEdgeSet P₂' ∪ walkEdgeSet P₃'
      have hP₂' := (Walk.isPath_cons e₂ h₂ P₂').mp hP₂
      have hP₃' := (Walk.isPath_cons e₃ h₃ P₃').mp hP₃
      have he₂B : e₂ ∉ B := by
        rintro ((h | h) | h)
        · exact disjoint_right.mp hed₁₂ he₂_P₂ h
        · exact ((Walk.isTrail_cons e₂ h₂ P₂').mp hP₂.isTrail).2 h
        · exact disjoint_left.mp hed₂₃ he₂_P₂ (by simp [h])
      have he₃B : e₃ ∉ B := by
        rintro ((h | h) | h)
        · exact disjoint_right.mp hed₁₃ he₃_P₃ h
        · exact disjoint_right.mp hed₂₃ he₃_P₃ (by simp [h])
        · exact ((Walk.isTrail_cons e₃ h₃ P₃').mp hP₃.isTrail).2 h
      have hTeq_ins : T = insert e₂ (insert e₃ B) := by
        rw [hTeq, walkEdgeSet_cons, walkEdgeSet_cons]; ext f; simp [B]; tauto
      have hBsub : B ⊆ T := fun f hf ↦ hTeq_ins ▸ Or.inr (Or.inr hf)
      have hTcard : T.ncard = B.ncard + 2 := by
        have hBfin := hTfin'.subset hBsub
        rw [hTeq_ins, ncard_insert_of_notMem (by simp [he₂₃, he₂B]) (hBfin.insert e₃),
          ncard_insert_of_notMem he₃B hBfin]
      have hF₁₂ : (G.restrict (walkEdgeSet P₁ ∪ walkEdgeSet P₂')).IsForest := by
        refine isForest_restrict_union_path (isForest_restrict_walkEdgeSet_of_isPath hP₁ hx)
          P₂' hP₂'.1 fun v hv hvy f hf ⟨_, hfw⟩ ↦ ?_
        rcases (Walk.internallyDisjoint_def.mp hint₁₂) v
          (P₁.mem_support_of_isLink_of_mem_edges hfw hf)
          (by simp [Walk.support_cons, hv]) with rfl | rfl
        · exact hP₂'.2 hv
        · exact hvy rfl
      have hBIndep : G.cycleMatroid.Indep B := by
        rw [cycleMatroid_indep_iff]
        refine ⟨hBsub.trans hTE, isForest_restrict_union_path hF₁₂ P₃' hP₃'.1 ?_⟩
        rintro v hv hvy f (hf₁ | hf₂) ⟨_, hfw⟩
        · rcases (Walk.internallyDisjoint_def.mp hint₁₃) v
            (P₁.mem_support_of_isLink_of_mem_edges hfw hf₁)
            (by simp [Walk.support_cons, hv]) with rfl | rfl
          · exact hP₃'.2 hv
          · exact hvy rfl
        · rcases (Walk.internallyDisjoint_def.mp hint₂₃) v
            (by simp [Walk.support_cons, P₂'.mem_support_of_isLink_of_mem_edges hfw hf₂])
            (by simp [Walk.support_cons, hv]) with rfl | rfl
          · exact hP₃'.2 hv
          · exact hvy rfl
      have hTclosure : T ⊆ G.cycleMatroid.closure B := by
        have he₂cl : e₂ ∈ G.cycleMatroid.closure B := by
          refine G.cycleMatroid.closure_subset_closure ?_
            ((path_pair_isCircuit hx hxy hP₁ hP₂ hint₁₂ hed₁₂).mem_closure_sdiff_singleton_of_mem
              (Or.inr he₂_P₂))
          rintro f ⟨hf₁ | hf₂, hfe₂⟩
          · exact Or.inl (Or.inl hf₁)
          · simp only [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons] at hf₂
            exact Or.inl (Or.inr (hf₂.resolve_left hfe₂))
        have he₃cl : e₃ ∈ G.cycleMatroid.closure B := by
          refine G.cycleMatroid.closure_subset_closure ?_
            ((path_pair_isCircuit hx hxy hP₁ hP₃ hint₁₃ hed₁₃).mem_closure_sdiff_singleton_of_mem
              (Or.inr he₃_P₃))
          rintro f ⟨hf₁ | hf₃, hfe₃⟩
          · exact Or.inl (Or.inl hf₁)
          · simp only [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons] at hf₃
            exact Or.inr (hf₃.resolve_left hfe₃)
        intro f hfT; rw [hTeq_ins, mem_insert_iff, mem_insert_iff] at hfT
        rcases hfT with rfl | rfl | hfB
        · exact he₂cl
        · exact he₃cl
        · exact G.cycleMatroid.mem_closure_of_mem' hfB (G.cycleMatroid_ground ▸ hTE (hBsub hfB))
      rw [hTcard, (hBIndep.isBasis_of_subset_of_subset_closure hBsub hTclosure).rk_eq_ncard]

/-- A collection `ℬ` of edge sets satisfies the *theta property* if every member of `ℬ` is a
circuit of `G.cycleMatroid` and no theta subgraph of `G` contains two balanced circuits and one
unbalanced circuit. -/
@[expose] def HasThetaProperty (G : Graph V E) (ℬ : Set (Set E)) : Prop :=
  (∀ C ∈ ℬ, G.cycleMatroid.IsCircuit C) ∧
    ∀ T, IsThetaGraph G T → ∀ C₁ C₂ C₃,
      G.cycleMatroid.IsCircuit C₁ → G.cycleMatroid.IsCircuit C₂ →
      G.cycleMatroid.IsCircuit C₃ →
      C₁ ⊆ T → C₂ ⊆ T → C₃ ⊆ T →
      C₁ ≠ C₂ → C₂ ≠ C₃ → C₁ ≠ C₃ →
      C₁ ∈ ℬ → C₂ ∈ ℬ → C₃ ∈ ℬ

/-- Unfolding equivalence for `HasThetaProperty`. -/
theorem hasThetaProperty_def (G : Graph V E) (ℬ : Set (Set E)) :
    HasThetaProperty G ℬ ↔
      (∀ C ∈ ℬ, G.cycleMatroid.IsCircuit C) ∧
        ∀ T, IsThetaGraph G T → ∀ C₁ C₂ C₃,
          G.cycleMatroid.IsCircuit C₁ → G.cycleMatroid.IsCircuit C₂ →
          G.cycleMatroid.IsCircuit C₃ →
          C₁ ⊆ T → C₂ ⊆ T → C₃ ⊆ T →
          C₁ ≠ C₂ → C₂ ≠ C₃ → C₁ ≠ C₃ →
          C₁ ∈ ℬ → C₂ ∈ ℬ → C₃ ∈ ℬ := Iff.rfl

/-- Every balanced cycle in a collection with the theta property is a circuit of
`G.cycleMatroid`. -/
lemma HasThetaProperty.isCircuit {ℬ : Set (Set E)} (hℬ : HasThetaProperty G ℬ)
    {C : Set E} (hC : C ∈ ℬ) : G.cycleMatroid.IsCircuit C := hℬ.1 C hC

/-- A *biased graph* `(G, ℬ)` consists of a multigraph `G` together with a collection `balanced`
of cycles of `G` satisfying the theta property. -/
@[ext]
structure BiasedGraph (G : Graph V E) where
  /-- The set of balanced cycles of `G`. -/
  balanced : Set (Set E)
  /-- Proof that `balanced` satisfies the theta property. -/
  theta : HasThetaProperty G balanced

/-- Nullity `≤ 1` on `J ⊆ M.E` is equivalent to uniqueness of circuits contained in `J`. -/
lemma nullity_le_one_iff_forall_isCircuit_eq {α : Type*} {M : Matroid α}
    {J : Set α} (hJE : J ⊆ M.E) (hJfin : J.Finite) :
    M.nullity J ≤ 1 ↔
      ∀ C₁ C₂, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ⊆ J → C₂ ⊆ J → C₁ = C₂ := by
  have hJE_eq : J ∩ M.E = J := inter_eq_self_of_subset_left hJE
  constructor
  · intro hnull C₁ C₂ hC₁ hC₂ hC₁J hC₂J; by_contra hne
    obtain ⟨B, hB⟩ := M.exists_isBasis J
    have hcard := M.rk_add_nullity (X := J) (by rwa [hJE_eq])
    rw [hB.rk_eq_ncard, hJE_eq] at hcard
    have hsdiff_card : (J \ B).ncard ≤ 1 := by
      have := ncard_sdiff_add_ncard_of_subset hB.subset hJfin; omega
    obtain ⟨e₁, he₁C₁, he₁B⟩ := not_subset.mp fun h ↦ hC₁.not_indep (hB.indep.subset h)
    obtain ⟨e₂, he₂C₂, he₂B⟩ := not_subset.mp fun h ↦ hC₂.not_indep (hB.indep.subset h)
    have he₁₂ : e₁ = e₂ := by
      by_contra hne_e
      have h2le : 2 ≤ (J \ B).ncard := by
        rw [← ncard_pair hne_e]
        exact ncard_le_ncard (pair_subset ⟨hC₁J he₁C₁, he₁B⟩ ⟨hC₂J he₂C₂, he₂B⟩) hJfin.sdiff
      omega
    subst he₁₂
    have hJB_eq : J \ B = {e₁} :=
      (eq_of_subset_of_ncard_le (fun _ hf ↦ (mem_singleton_iff.mp hf) ▸ ⟨hC₁J he₁C₁, he₁B⟩)
        (by rw [ncard_singleton]; exact hsdiff_card) hJfin.sdiff).symm
    obtain ⟨C₃, hC₃sub, hC₃⟩ := hC₁.elimination hC₂ hne e₁
    refine hC₃.not_indep (hB.indep.subset fun f hf ↦ ?_); by_contra hfB
    have : f ∈ J \ B := ⟨(union_subset hC₁J hC₂J) (hC₃sub hf).1, hfB⟩
    rw [hJB_eq, mem_singleton_iff] at this; exact (hC₃sub hf).2 this
  · intro huniq; by_cases hInd : M.Indep J
    · have h0 := (nullity_eq_zero_iff_indep hJE hJfin).mpr hInd; omega
    · obtain ⟨C₀, hC₀J, hC₀⟩ := Matroid.Dep.exists_isCircuit_subset ⟨hInd, hJE⟩
      obtain ⟨e₀, he₀C₀⟩ := hC₀.nonempty
      have hInd' : M.Indep (J \ {e₀}) := by
        by_contra hnotI
        obtain ⟨C', hC'sub, hC'⟩ :=
          Matroid.Dep.exists_isCircuit_subset ⟨hnotI, sdiff_subset.trans hJE⟩
        exact (hC'sub (huniq C' C₀ hC' hC₀ (hC'sub.trans sdiff_subset) hC₀J ▸ he₀C₀)).2 rfl
      have hcl_eq : M.closure (J \ {e₀}) = M.closure J := by
        have hins := insert_sdiff_self_of_mem (hC₀J he₀C₀); conv_rhs => rw [← hins]
        rw [closure_insert_eq_of_mem_closure
          (M.closure_subset_closure (sdiff_subset_sdiff_left hC₀J)
            (hC₀.mem_closure_sdiff_singleton_of_mem he₀C₀))]
      have hrk : M.rk J = (J \ {e₀}).ncard := by
        rw [← rk_closure_eq, ← hcl_eq, rk_closure_eq, hInd'.rk_eq_ncard]
      have hcard := ncard_sdiff_singleton_add_one (hC₀J he₀C₀) hJfin
      rw [nullity_def, hJE_eq, hrk]; omega

/-- Independence predicate for Zaslavsky's lift matroid of a biased graph `(G, ℬ)`: `I ⊆ E(G)`,
every subgraph of `G.restrict I` has at most one cycle (nullity `≤ 1`), and `I` contains no
balanced cycle. -/
@[expose] def BiasedGraph.IsLiftIndep (B : BiasedGraph G) (I : Set E) : Prop :=
  I ⊆ E(G) ∧
    (∀ C₁ C₂, G.cycleMatroid.IsCircuit C₁ → G.cycleMatroid.IsCircuit C₂ →
      C₁ ⊆ I → C₂ ⊆ I → C₁ = C₂) ∧
    (∀ C, G.cycleMatroid.IsCircuit C → C ⊆ I → C ∉ B.balanced)

/-- Unfolding equivalence for `BiasedGraph.IsLiftIndep`. -/
theorem BiasedGraph.isLiftIndep_iff (B : BiasedGraph G) (I : Set E) :
    B.IsLiftIndep I ↔
      I ⊆ E(G) ∧
        (∀ C₁ C₂, G.cycleMatroid.IsCircuit C₁ → G.cycleMatroid.IsCircuit C₂ →
          C₁ ⊆ I → C₂ ⊆ I → C₁ = C₂) ∧
        (∀ C, G.cycleMatroid.IsCircuit C → C ⊆ I → C ∉ B.balanced) := Iff.rfl

/-- On finite edge subsets `I`, `B.IsLiftIndep I` holds if and only if `I ⊆ E(G)`,
`(G.restrict I).cycleMatroid` has nullity `≤ 1` on `I`, and `I` contains no balanced cycle. -/
theorem BiasedGraph.isLiftIndep_iff_of_finite (B : BiasedGraph G) {I : Set E} (hIfin : I.Finite) :
    B.IsLiftIndep I ↔
      I ⊆ E(G) ∧ (G.restrict I).cycleMatroid.nullity I ≤ 1 ∧
        (∀ C, G.cycleMatroid.IsCircuit C → C ⊆ I → C ∉ B.balanced) := by
  rw [isLiftIndep_iff]
  refine and_congr_right fun hIE ↦ and_congr_left fun _ ↦ ?_
  have hnull_eq : (G.restrict I).cycleMatroid.nullity I = G.cycleMatroid.nullity I := by
    rw [cycleMatroid_restrict hIE, nullity_def, nullity_def, restrict_ground_eq,
      inter_self, cycleMatroid_ground, inter_eq_self_of_subset_left hIE,
      restrict_rk_eq G.cycleMatroid Subset.rfl]
  rw [hnull_eq]
  exact (nullity_le_one_iff_forall_isCircuit_eq (G.cycleMatroid_ground ▸ hIE) hIfin).symm

private lemma splitFirstNotMem (S : Set E) :
    ∀ {a b : V} (p : G.Walk a b), (∃ e ∈ p.edges, e ∉ S) →
      ∃ (w z : V) (q : G.Walk a w) (e : E) (he : G.IsLink e w z) (r : G.Walk z b),
        p = q.append (Walk.cons e he r) ∧ (∀ f ∈ q.edges, f ∈ S) ∧ e ∉ S
  | _, _, .nil, ⟨_, he, _⟩ => by simp [Walk.edges_nil] at he
  | _, _, .cons e h p, hex => by
    by_cases heS : e ∈ S
    · obtain ⟨w, z, q, e', he', r, rfl, hqS, he'S⟩ := splitFirstNotMem S p (by
        obtain ⟨f, hf, hfS⟩ := hex; rw [Walk.edges_cons, List.mem_cons] at hf
        exact ⟨f, hf.resolve_left fun hfe ↦ hfS (hfe ▸ heS), hfS⟩)
      refine ⟨w, z, Walk.cons e h q, e', he', r, (Walk.cons_append ..).symm, ?_, he'S⟩
      intro f hf; rw [Walk.edges_cons, List.mem_cons] at hf
      exact hf.elim (fun hfe ↦ hfe ▸ heS) (hqS f)
    · exact ⟨_, _, .nil, e, h, p, (Walk.nil_append _).symm, by simp [Walk.edges_nil], heS⟩

private lemma split_isCycle_at_vertices {u₀ : V} (p : G.Walk u₀ u₀) (hp : p.IsCycle)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) (hxy : x ≠ y) :
    ∃ (P Q : G.Walk x y), P.IsPath ∧ Q.IsPath ∧ P.InternallyDisjoint Q ∧
      Disjoint (walkEdgeSet P) (walkEdgeSet Q) ∧
      walkEdgeSet P ∪ walkEdgeSet Q = walkEdgeSet p := by
  classical
  obtain ⟨q₁, q₂, hpq⟩ := Walk.mem_support_iff_exists_append.mp hx
  let p' : G.Walk x x := q₂.append q₁
  have hp' : p'.IsCycle := by
    have hpe : p.edges = q₁.edges ++ q₂.edges := by rw [hpq, Walk.edges_append]
    have hps : p.support.dropLast = q₁.support.dropLast ++ q₂.support.dropLast := by
      rw [hpq, Walk.support_append_eq_support_dropLast_append,
        List.dropLast_append_of_ne_nil q₂.support_ne_nil]
    have hne : p' ≠ .nil := fun hnil ↦ hp.ne_nil (by
      have hl : p'.length = 0 := by rw [hnil, Walk.length_nil]
      rw [Walk.length_append] at hl
      exact (Walk.length_eq_zero_iff.mp (by rw [hpq, Walk.length_append]; omega)).eq_nil)
    have hd : p.support.dropLast.Nodup :=
      p.tail_support_perm_dropLast_support.nodup_iff.mp hp.support_tail_nodup
    rw [hps] at hd
    have hperm : p'.support.tail.Perm (q₂.support.dropLast ++ q₁.support.dropLast) :=
      p'.tail_support_perm_dropLast_support.trans (by
        rw [Walk.support_append_eq_support_dropLast_append,
          List.dropLast_append_of_ne_nil q₁.support_ne_nil])
    rw [Walk.isCycle_def, Walk.edges_append]
    exact ⟨hne, (List.perm_append_comm.nodup_iff).mp (hpe ▸ (Walk.isTrail_def p).mp hp.isTrail),
      hperm.nodup_iff.mpr ((List.perm_append_comm.nodup_iff).mp hd)⟩
  have hy' : y ∈ p'.support := by
    have : y ∈ q₁.support ++ q₂.support.tail := by rwa [hpq, Walk.support_append] at hy
    rw [Walk.support_append]; rcases List.mem_append.mp this with hy₁ | hy₂
    · cases q₁ with
      | nil => rw [Walk.support_nil, List.mem_singleton] at hy₁; exact (hxy hy₁.symm).elim
      | cons _ _ _ =>
        rw [Walk.support_cons, List.mem_cons] at hy₁
        rcases hy₁ with rfl | hy₁'
        · exact List.mem_append_left _ q₂.end_mem_support
        · exact List.mem_append_right _ (by simpa [Walk.support_cons] using hy₁')
    · exact List.mem_append_left _ (List.mem_of_mem_tail hy₂)
  cases hp'eq : p' with
  | nil => exact (hp'.ne_nil hp'eq).elim
  | @cons _ z _ e₀ he₀ p'' =>
    rw [hp'eq] at hp' hy'
    obtain ⟨hp''_path, he₀_not_p''⟩ := (Walk.cons_isCycle_iff e₀ he₀ p'').mp hp'
    rw [Walk.support_cons, List.mem_cons] at hy'
    have hy'' : y ∈ p''.support := hy'.resolve_left hxy.symm
    let P : G.Walk x y := Walk.cons e₀ he₀ (p''.takeUntil y hy'')
    let R : G.Walk y x := p''.dropUntil y hy''
    have hPR : P.append R = Walk.cons e₀ he₀ p'' := by
      simp [P, R, Walk.cons_append, p''.takeUntil_append_dropUntil hy'']
    have hPR_cyc : (P.append R).IsCycle := hPR.symm ▸ hp'
    have hx_not_take : x ∉ (p''.takeUntil y hy'').support := by
      intro hx_t
      obtain ⟨qa, qb, hteq⟩ := Walk.mem_support_iff_exists_append.mp hx_t
      have hp''eq : p'' = qa.append (qb.append R) := by
        rw [← p''.takeUntil_append_dropUntil hy'', hteq, Walk.append_assoc]
      have hnd := hp''_path.support_nodup
      rw [hp''eq, Walk.support_append] at hnd
      have hx_tail : x ∈ (qb.append R).support.tail := by
        cases hqbR : qb.append R with
        | nil =>
          have hl : (qb.append R).length = 0 := by rw [hqbR, Walk.length_nil]
          rw [Walk.length_append] at hl
          exact (hxy (Walk.eq_of_length_eq_zero (by omega : qb.length = 0))).elim
        | @cons _ _ _ _ _ p_tail =>
          exact p_tail.end_mem_support
      exact List.disjoint_of_nodup_append hnd qa.end_mem_support hx_tail
    refine ⟨P, R.reverse,
      (Walk.isPath_cons e₀ he₀ _).mpr ⟨hp''_path.takeUntil hy'', hx_not_take⟩,
      (Walk.isPath_reverse R).mpr (hp''_path.dropUntil hy''), ?_, ?_, ?_⟩
    · rw [Walk.internallyDisjoint_def]; intro v hvP hvQ
      have hvR : v ∈ R.support := by rwa [Walk.support_reverse, List.mem_reverse] at hvQ
      by_cases hvx : v = x
      · exact Or.inl hvx
      · by_cases hvy : v = y
        · exact Or.inr hvy
        · have hvPt := (List.mem_cons.mp (Walk.cons_tail_support P ▸ hvP)).resolve_left hvx
          have hvRt := (List.mem_cons.mp (Walk.cons_tail_support R ▸ hvR)).resolve_left hvy
          have hdisj := hPR_cyc.support_tail_nodup
          rw [Walk.support_append, List.tail_append_of_ne_nil P.support_ne_nil] at hdisj
          exact ((List.nodup_append.mp hdisj).2.2 v hvPt v hvRt rfl).elim
    · rw [disjoint_left]; intro e heP heQ
      rw [mem_walkEdgeSet_iff, Walk.edges_reverse, List.mem_reverse] at heQ
      have hdisj := (Walk.isTrail_def _).mp hPR_cyc.isTrail; rw [Walk.edges_append] at hdisj
      exact (List.nodup_append.mp hdisj).2.2 e heP e heQ rfl
    · rw [walkEdgeSet_reverse, ← walkEdgeSet_append, hPR, ← hp'eq]
      ext f; simp only [p', mem_walkEdgeSet_iff, hpq, Walk.edges_append, List.mem_append, or_comm]

private lemma mem_support_of_walkEdgeSet_subset {u₀ a b : V} {p : G.Walk u₀ u₀}
    {Q : G.Walk a b} (ha : a ∈ p.support) (hQsub : walkEdgeSet Q ⊆ walkEdgeSet p)
    {x : V} (hxQ : x ∈ Q.support) : x ∈ p.support := by
  induction Q with
  | nil => rw [Walk.support_nil, List.mem_singleton] at hxQ; exact hxQ ▸ ha
  | @cons a m b e he Q' ih =>
    have hep : e ∈ p.edges := hQsub (by simp)
    rw [Walk.support_cons, List.mem_cons] at hxQ
    refine hxQ.elim (fun h ↦ h ▸ ha) (ih (p.mem_support_of_isLink_of_mem_edges he.symm hep)
      fun f hf ↦ hQsub ?_)
    simp only [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons]; exact Or.inr hf

private lemma eq_of_isPath_walkEdgeSet_subset_isForest {I : Set E} (hF : (G.restrict I).IsForest)
    {a b : V} {P Q : G.Walk a b} (hP : P.IsPath) (hQ : Q.IsPath)
    (hPI : walkEdgeSet P ⊆ I) (hQI : walkEdgeSet Q ⊆ I) : P = Q := by
  have hlift : ∀ {u v : V} (R : G.Walk u v), walkEdgeSet R ⊆ I →
      ∃ R' : (G.restrict I).Walk u v, R'.edges = R.edges ∧ R'.support = R.support := by
    intro u v R hRI; induction R with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | @cons a m b f hf R' ih =>
      obtain ⟨R'', heq_e, heq_s⟩ := ih fun g hg ↦ hRI (by
        simp only [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons]; exact Or.inr hg)
      have hf_mem : f ∈ walkEdgeSet (Walk.cons f hf R') := by
        rw [walkEdgeSet_cons]; exact mem_insert f _
      have hfI : f ∈ I := hRI hf_mem
      exact ⟨Walk.cons f (by rw [G.restrict_isLink]; exact ⟨hfI, hf⟩) R'',
        by rw [Walk.edges_cons, Walk.edges_cons, heq_e],
        by rw [Walk.support_cons, Walk.support_cons, heq_s]⟩
  obtain ⟨P', hPe, hPs⟩ := hlift P hPI
  obtain ⟨Q', hQe, hQs⟩ := hlift Q hQI
  have hEq' := hF.eq_of_isPath ((Walk.isPath_def _).mpr (hPs ▸ hP.support_nodup))
    ((Walk.isPath_def _).mpr (hQs ▸ hQ.support_nodup))
  exact Walk.ext_edges (hPe.symm.trans ((congrArg Walk.edges hEq').trans hQe))

private lemma exists_mem_sdiff_not_balanced_of_indep (B : BiasedGraph G)
    {I C : Set E} (hI : G.cycleMatroid.Indep I) (hC : G.cycleMatroid.IsCircuit C)
    (hCcl : C ⊆ G.cycleMatroid.closure I) (hCnotB : C ∉ B.balanced) :
    ∃ e ∈ C \ I, ∀ C', G.cycleMatroid.IsCircuit C' → C' ⊆ insert e I → C' ∉ B.balanced := by
  by_contra! hall
  have hfund : ∀ e ∈ C \ I,
      ∃ C_e, G.cycleMatroid.IsCircuit C_e ∧ C_e ⊆ insert e I ∧ C_e ∈ B.balanced := by
    intro e he
    obtain ⟨C_e, hC_esub, hC_e⟩ := Matroid.Dep.exists_isCircuit_subset
      ⟨(hI.insert_indep_iff_of_notMem he.2).not.mpr fun h ↦ h.2 (hCcl he.1),
        insert_subset (hC.subset_ground he.1) hI.subset_ground⟩
    obtain ⟨C', hC', hC'sub, hC'B⟩ := hall e he
    have hEq : C_e = C' := by
      by_contra hne
      have heC' : e ∈ C' := by
        by_contra he_not; exact hC'.not_indep (hI.subset fun f hf ↦
          (mem_insert_iff.mp (hC'sub hf)).resolve_left fun hfe ↦ he_not (hfe ▸ hf))
      obtain ⟨C₃, hC₃sub, hC₃⟩ := hC_e.elimination hC' hne e
      exact hC₃.not_indep (hI.subset fun f hf ↦ (hC₃sub hf).1.elim
        (fun hf₁ ↦ (mem_insert_iff.mp (hC_esub hf₁)).resolve_left (hC₃sub hf).2)
        (fun hf₂ ↦ (mem_insert_iff.mp (hC'sub hf₂)).resolve_left (hC₃sub hf).2))
    exact ⟨C_e, hC_e, hC_esub, hEq ▸ hC'B⟩
  have hF : (G.restrict I).IsForest := (cycleMatroid_indep_iff.mp hI).2
  have hmain : ∀ (k : ℕ) (K : Set E),
      G.cycleMatroid.IsCircuit K → K ⊆ C ∪ I → (K \ I).ncard = k → K ∈ B.balanced := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro K hK hKCI hk; have hKfin := hK.finite
      have hK_sdiff_sub : K \ I ⊆ C \ I := fun e ⟨heK, heI⟩ ↦ ⟨(hKCI heK).resolve_right heI, heI⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · exact (hK.not_indep
          (hI.subset (sdiff_eq_empty.mp ((ncard_eq_zero hKfin.sdiff).mp hk)))).elim
      rcases eq_or_ne k 1 with rfl | hk1
      · obtain ⟨e, he⟩ := ncard_eq_one.mp hk
        obtain ⟨C_e, hC_e, hC_esub, hC_eB⟩ := hfund e (hK_sdiff_sub (he ▸ mem_singleton e))
        have hKsub : K ⊆ insert e I := fun f hf ↦ by_cases
          (fun hfI : f ∈ I ↦ mem_insert_of_mem e hfI)
          fun hfI ↦ Or.inl (mem_singleton_iff.mp (he ▸ (⟨hf, hfI⟩ : f ∈ K \ I)))
        have hEq : K = C_e := by
          by_contra hne
          have heCe : e ∈ C_e := by
            by_contra he_not; exact hC_e.not_indep (hI.subset fun f hf ↦
              (mem_insert_iff.mp (hC_esub hf)).resolve_left fun hfe ↦ he_not (hfe ▸ hf))
          obtain ⟨C', hC'sub, hC'⟩ := hK.elimination hC_e hne e
          exact hC'.not_indep (hI.subset fun f hf ↦ (hC'sub hf).1.elim
            (fun hfK ↦ (mem_insert_iff.mp (hKsub hfK)).resolve_left (hC'sub hf).2)
            (fun hfCe ↦ (mem_insert_iff.mp (hC_esub hfCe)).resolve_left (hC'sub hf).2))
        exact hEq ▸ hC_eB
      · obtain ⟨u₀, _, p₀, hp₀, hp₀K⟩ := cycleMatroid_isCircuit_iff.mp hK
        obtain ⟨e₁, he₁K, he₁I⟩ := nonempty_of_ncard_ne_zero (hk ▸ hk0)
        obtain ⟨u, v, he₁, q_pre, q_post, hp₀eq⟩ := Walk.mem_edges_iff_exists_append.mp
          (by rw [← mem_walkEdgeSet_iff, walkEdgeSet_def, hp₀K]; exact he₁K)
        have hu_p₀ : u ∈ p₀.support := by
          rw [hp₀eq, Walk.support_append]
          exact List.mem_append_left _ q_pre.end_mem_support
        have hv_p₀ : v ∈ p₀.support := by
          rw [hp₀eq, Walk.support_append, Walk.support_cons, List.tail_cons]
          exact List.mem_append_right _ q_post.start_mem_support
        have he₁_reach : (G.restrict I).Reachable u v := by
          refine hF.reachable_restrict_of_not_isForest_insert he₁ he₁I fun hF1 ↦ ?_
          have hInd1 : G.cycleMatroid.Indep (insert e₁ I) :=
            cycleMatroid_indep_iff.mpr
              ⟨insert_subset he₁.edge_mem (G.cycleMatroid_ground ▸ hI.subset_ground), hF1⟩
          exact ((hI.insert_indep_iff_of_notMem he₁I).mp hInd1).2
            (hCcl (hK_sdiff_sub ⟨he₁K, he₁I⟩).1)
        obtain ⟨W_F, hWF_path⟩ := he₁_reach.exists_isPath
        let W_G : G.Walk u v := W_F.mapLe restrict_le
        have hWG_path : W_G.IsPath := hWF_path.mapLe restrict_le
        have hWG_I : walkEdgeSet W_G ⊆ I := fun f hf ↦ by
          rw [mem_walkEdgeSet_iff, Walk.edges_mapLe_eq_edges] at hf
          exact (W_F.edges_subset_edgeSet hf).2
        have hex_out : ∃ f ∈ W_G.edges, f ∉ K := by
          by_contra! hallK; have hsubK : insert e₁ (walkEdgeSet W_G) ⊆ K := insert_subset he₁K hallK
          have huv : u ≠ v := fun hEq ↦ by
            subst hEq
            have hC₁ : G.cycleMatroid.IsCircuit {e₁} := cycleMatroid_isCircuit_iff.mpr
              ⟨u, he₁.left_mem, he₁.toWalk, he₁.isCycle_toWalk,
                by ext f; simp [IsLink.toWalk_eq_cons, Walk.edges_cons, Walk.edges_nil]⟩
            have hEqK := hK.eq_of_dep_subset hC₁.dep (singleton_subset_iff.mpr he₁K)
            have : (K \ I).ncard ≤ 1 := by
              rw [← hEqK]; exact (ncard_le_ncard sdiff_subset (finite_singleton e₁)).trans
                (by rw [ncard_singleton])
            omega
          have hC₀ : G.cycleMatroid.IsCircuit (insert e₁ (walkEdgeSet W_G)) := by
            have := path_pair_isCircuit he₁.left_mem huv (he₁.isPath_toWalk_iff.mpr huv) hWG_path
              (fun w hw _ ↦ by
                simp only [IsLink.toWalk_eq_cons, Walk.support_cons, Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hw; exact hw)
              (disjoint_left.mpr fun f hf hI' ↦ by
                simp only [mem_walkEdgeSet_iff, IsLink.toWalk_eq_cons, Walk.edges_cons,
                  Walk.edges_nil, List.mem_singleton] at hf
                exact he₁I (hf ▸ hWG_I hI'))
            have heq : walkEdgeSet he₁.toWalk ∪ walkEdgeSet W_G = insert e₁ (walkEdgeSet W_G) := by
              ext f; simp [IsLink.toWalk_eq_cons]
            rwa [heq] at this
          have hEqK := hK.eq_of_dep_subset hC₀.dep hsubK
          have : (K \ I).ncard ≤ 1 := by
            have hsub1 : K \ I ⊆ {e₁} := fun f ⟨hfK, hfI⟩ ↦ mem_singleton_iff.mpr
              ((mem_insert_iff.mp (hEqK ▸ hfK)).resolve_right fun h ↦ hfI (hWG_I h))
            rw [← ncard_singleton e₁]; exact ncard_le_ncard hsub1 (finite_singleton e₁)
          omega
        obtain ⟨u₁, m₀, p_pre, f₀, hf₀, p_post, hWG_eq, hpre_K, hf₀_not_K⟩ :=
          splitFirstNotMem K W_G hex_out
        have hu₁_p₀ : u₁ ∈ p₀.support := p_pre.end_mem_support_of_edges_subset p₀
          (fun f hf ↦ by rw [← mem_walkEdgeSet_iff, walkEdgeSet_def, hp₀K]; exact hpre_K f hf) hu_p₀
        have h_app : (p_pre.append (Walk.cons f₀ hf₀ p_post)).IsPath := hWG_eq ▸ hWG_path
        rw [Walk.isPath_def, Walk.support_append] at h_app
        have hpost_p : p_post.IsPath := (Walk.isPath_def _).mpr (List.nodup_append.mp h_app).2.1
        have hu₁_not_post : u₁ ∉ p_post.support := fun h ↦
          (List.nodup_append.mp h_app).2.2 u₁ p_pre.end_mem_support u₁ h rfl
        obtain ⟨z₁, q_seg, hq_path, hz₁_p₀, hq_inter, hq_supp, hq_edges⟩ :
            ∃ (z₁ : V) (q_seg : G.Walk m₀ z₁),
              q_seg.IsPath ∧ z₁ ∈ p₀.support ∧
              (∀ w ∈ q_seg.support, w ≠ z₁ → w ∉ p₀.support) ∧
              q_seg.support ⊆ p_post.support ∧ q_seg.edges ⊆ p_post.edges := by
          by_cases hm₀ : m₀ ∈ p₀.support
          · exact ⟨m₀, Walk.nil, (Walk.isPath_def _).mpr (List.nodup_singleton m₀), hm₀,
              fun w hw hwne _ ↦ hwne (List.mem_singleton.mp (Walk.support_nil ▸ hw)),
              fun w hw ↦ (List.mem_singleton.mp (Walk.support_nil ▸ hw)) ▸ p_post.start_mem_support,
              fun _ hf ↦ (List.not_mem_nil (Walk.edges_nil ▸ hf)).elim⟩
          · obtain ⟨z₁, q_seg, hq_path, hz₁_p₀, hq_inter, hq_supp, hq_edges⟩ :=
              hpost_p.exists_initialSegment_to_set (S := {x | x ∈ p₀.support}) hv_p₀
            exact ⟨z₁, q_seg, hq_path, hz₁_p₀,
              fun w hw hwz₁ hwp₀ ↦ hq_inter w hw (fun hEq ↦ hm₀ (hEq ▸ hwp₀)) hwz₁ hwp₀,
              hq_supp, hq_edges⟩
        let P' : G.Walk u₁ z₁ := Walk.cons f₀ hf₀ q_seg
        have hP'_path : P'.IsPath := (Walk.isPath_cons f₀ hf₀ q_seg).mpr
          ⟨hq_path, fun hx ↦ hu₁_not_post (hq_supp hx)⟩
        have hu₁z₁ : u₁ ≠ z₁ := fun hEq ↦ hu₁_not_post (hq_supp (hEq ▸ q_seg.end_mem_support))
        have hP'_I : walkEdgeSet P' ⊆ I := fun f hf ↦ hWG_I (by
          rw [mem_walkEdgeSet_iff, hWG_eq, Walk.edges_append, Walk.edges_cons]
          rw [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons] at hf
          exact hf.elim (fun h ↦ List.mem_append_right _ (h ▸ List.mem_cons_self))
            (fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ (hq_edges h))))
        have hP'_disj_K : Disjoint (walkEdgeSet P') K := by
          rw [disjoint_left]; intro f hfP' hfK
          rw [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons] at hfP'
          rcases hfP' with rfl | hfq
          · exact hf₀_not_K hfK
          · obtain ⟨x, y, hxy', q₁, q₂, hqeq⟩ := Walk.mem_edges_iff_exists_append.mp hfq
            have hx_q : x ∈ q_seg.support := by
              rw [hqeq, Walk.support_append, Walk.support_cons]; simp
            have hx_p₀ : x ∈ p₀.support := p₀.mem_support_of_isLink_of_mem_edges hxy'
              (by rw [← mem_walkEdgeSet_iff, walkEdgeSet_def, hp₀K]; exact hfK)
            have hxz₁ : x ≠ z₁ := fun hEq ↦ by
              subst hEq; have hnd := hq_path.support_nodup
              rw [hqeq, Walk.support_append, Walk.support_cons] at hnd
              exact List.disjoint_of_nodup_append hnd q₁.end_mem_support
                (by simp [q₂.end_mem_support])
            exact hq_inter x hx_q hxz₁ hx_p₀
        obtain ⟨Q₂, Q₃, hQ₂_path, hQ₃_path, hint₂₃, hed₂₃, hQ₂₃_eq⟩ :=
          split_isCycle_at_vertices p₀ hp₀ hu₁_p₀ hz₁_p₀ hu₁z₁
        have hQ₂₃_K : walkEdgeSet Q₂ ∪ walkEdgeSet Q₃ = K := by
          change walkEdgeSet Q₂ ∪ walkEdgeSet Q₃ = {e | e ∈ p₀.edges} at hQ₂₃_eq
          rwa [hp₀K] at hQ₂₃_eq
        have hint_P' : ∀ {Q : G.Walk u₁ z₁}, walkEdgeSet Q ⊆ K → P'.InternallyDisjoint Q := by
          intro Q hQK x hxP' hxQ
          by_cases hxu₁ : x = u₁
          · exact Or.inl hxu₁
          · by_cases hxz₁ : x = z₁
            · exact Or.inr hxz₁
            · have hx_q : x ∈ q_seg.support :=
                (List.mem_cons.mp (by simpa [P', Walk.support_cons] using hxP')).resolve_left hxu₁
              have hQ_p₀ : walkEdgeSet Q ⊆ walkEdgeSet p₀ := by
                rw [← hQ₂₃_eq, hQ₂₃_K]; exact hQK
              exact (hq_inter x hx_q hxz₁
                (mem_support_of_walkEdgeSet_subset hu₁_p₀ hQ_p₀ hxQ)).elim
        have hT : IsThetaGraph G (walkEdgeSet P' ∪ walkEdgeSet Q₂ ∪ walkEdgeSet Q₃) :=
          ⟨union_subset (union_subset (hP'_I.trans (G.cycleMatroid_ground ▸ hI.subset_ground))
            ((hQ₂₃_K ▸ subset_union_left : walkEdgeSet Q₂ ⊆ K).trans
              (G.cycleMatroid_ground ▸ hK.subset_ground)))
            ((hQ₂₃_K ▸ subset_union_right : walkEdgeSet Q₃ ⊆ K).trans
              (G.cycleMatroid_ground ▸ hK.subset_ground)),
            u₁, z₁, hf₀.left_mem, P'.end_mem_vertexSet hf₀.left_mem, hu₁z₁,
            P', Q₂, Q₃, hP'_path, hQ₂_path, hQ₃_path,
            hint_P' (hQ₂₃_K ▸ subset_union_left), hint₂₃, hint_P' (hQ₂₃_K ▸ subset_union_right),
            (hQ₂₃_K ▸ hP'_disj_K).mono_right subset_union_left, hed₂₃,
            (hQ₂₃_K ▸ hP'_disj_K).mono_right subset_union_right, rfl⟩
        let K₁ := walkEdgeSet P' ∪ walkEdgeSet Q₂
        let K₂ := walkEdgeSet P' ∪ walkEdgeSet Q₃
        have hK₁ := path_pair_isCircuit hf₀.left_mem hu₁z₁ hP'_path hQ₂_path
          (hint_P' (hQ₂₃_K ▸ subset_union_left))
          ((hQ₂₃_K ▸ hP'_disj_K).mono_right subset_union_left)
        have hK₂ := path_pair_isCircuit hf₀.left_mem hu₁z₁ hP'_path hQ₃_path
          (hint_P' (hQ₂₃_K ▸ subset_union_right))
          ((hQ₂₃_K ▸ hP'_disj_K).mono_right subset_union_right)
        have hnot_sub_I : ∀ {Q : G.Walk u₁ z₁},
            Q.IsPath → walkEdgeSet Q ⊆ K → ¬ (walkEdgeSet Q ⊆ I) := by
          intro Q hQp hQK hQI; obtain ⟨e, he⟩ := walkEdgeSet_nonempty_of_ne hu₁z₁ P'
          exact disjoint_left.mp hP'_disj_K he
            (hQK ((eq_of_isPath_walkEdgeSet_subset_isForest hF hP'_path hQp hP'_I hQI) ▸ he))
        have hK₁_lt : (K₁ \ I).ncard < k := by
          rw [← hk]
          refine ncard_lt_ncard ⟨fun e ⟨he, heI⟩ ↦ ⟨he.elim (fun h ↦ (heI (hP'_I h)).elim)
            (fun h ↦ hQ₂₃_K ▸ Or.inl h), heI⟩, fun hsub ↦ hnot_sub_I hQ₃_path
            (hQ₂₃_K ▸ subset_union_right)
            fun e heQ₃ ↦ by_contra fun heI ↦ (hsub ⟨hQ₂₃_K ▸ Or.inr heQ₃, heI⟩).1.elim
              (fun h ↦ heI (hP'_I h)) (fun h ↦ disjoint_right.mp hed₂₃ heQ₃ h)⟩ hKfin.sdiff
        have hK₂_lt : (K₂ \ I).ncard < k := by
          rw [← hk]
          refine ncard_lt_ncard ⟨fun e ⟨he, heI⟩ ↦ ⟨he.elim (fun h ↦ (heI (hP'_I h)).elim)
            (fun h ↦ hQ₂₃_K ▸ Or.inr h), heI⟩, fun hsub ↦ hnot_sub_I hQ₂_path
            (hQ₂₃_K ▸ subset_union_left)
            fun e heQ₂ ↦ by_contra fun heI ↦ (hsub ⟨hQ₂₃_K ▸ Or.inl heQ₂, heI⟩).1.elim
              (fun h ↦ heI (hP'_I h)) (fun h ↦ disjoint_left.mp hed₂₃ heQ₂ h)⟩ hKfin.sdiff
        obtain ⟨e_p, hep⟩ := walkEdgeSet_nonempty_of_ne hu₁z₁ P'
        obtain ⟨e₂', he₂'⟩ := walkEdgeSet_nonempty_of_ne hu₁z₁ Q₂
        have hK₁K₂ : K₁ ≠ K₂ := fun hEq ↦ (hEq ▸ Or.inr he₂' : e₂' ∈ K₂).elim
          (fun h ↦ disjoint_left.mp hP'_disj_K h (hQ₂₃_K ▸ Or.inl he₂'))
          (fun h ↦ disjoint_left.mp hed₂₃ he₂' h)
        exact B.theta.2 _ hT K₁ K₂ K hK₁ hK₂ hK
          subset_union_left
          (union_subset (subset_union_left.trans subset_union_left) subset_union_right)
          (hQ₂₃_K ▸ union_subset (subset_union_right.trans subset_union_left) subset_union_right)
          hK₁K₂ (fun hEq ↦ disjoint_left.mp hP'_disj_K hep (hEq ▸ Or.inl hep))
          (fun hEq ↦ disjoint_left.mp hP'_disj_K hep (hEq ▸ Or.inl hep))
          (ih _ hK₁_lt K₁ hK₁ (fun e he ↦ he.elim (fun h ↦ Or.inr (hP'_I h))
            (fun h ↦ hKCI (hQ₂₃_K ▸ Or.inl h))) rfl)
          (ih _ hK₂_lt K₂ hK₂ (fun e he ↦ he.elim (fun h ↦ Or.inr (hP'_I h))
            (fun h ↦ hKCI (hQ₂₃_K ▸ Or.inr h))) rfl)
  exact hCnotB (hmain (C \ I).ncard C hC subset_union_left rfl)

lemma liftIndep_aug (B : BiasedGraph G) {I J : Set E}
    (hI : B.IsLiftIndep I) (hIfin : I.Finite) (hJ : B.IsLiftIndep J) (hJfin : J.Finite)
    (hlt : I.ncard < J.ncard) : ∃ e ∈ J, e ∉ I ∧ B.IsLiftIndep (insert e I) := by
  set M := G.cycleMatroid
  have hIE : I ⊆ M.E := G.cycleMatroid_ground ▸ hI.1
  have hJE : J ⊆ M.E := G.cycleMatroid_ground ▸ hJ.1
  by_cases hM_I : M.Indep I
  · by_cases hex : ∃ e ∈ J \ I, M.Indep (insert e I)
    · obtain ⟨e, heJI, hInd⟩ := hex
      exact ⟨e, heJI.1, heJI.2, insert_subset (hJ.1 heJI.1) hI.1,
        fun C₁ _ hC₁ _ hC₁s _ ↦ (hC₁.not_indep (hInd.subset hC₁s)).elim,
        fun C hC hCs _ ↦ hC.not_indep (hInd.subset hCs)⟩
    · push Not at hex
      have hJcl : J ⊆ M.closure I := fun e heJ ↦ by_cases
        (fun heI : e ∈ I ↦ M.mem_closure_of_mem' heI (hIE heI))
        fun heI ↦ by_contra fun hnot ↦
          hex e ⟨heJ, heI⟩ ((hM_I.insert_indep_iff_of_notMem heI).mpr ⟨hJE heJ, hnot⟩)
      have hnotJ : ¬ M.Indep J := fun hMJ ↦ by
        have hle := rk_mono_of_isRkFinite (M.isRkFinite_of_finite hIfin).closure hJcl
        rw [rk_closure_eq, hMJ.rk_eq_ncard, hM_I.rk_eq_ncard] at hle; omega
      obtain ⟨C_J, hC_Jsub, hC_J⟩ := Matroid.Dep.exists_isCircuit_subset ⟨hnotJ, hJE⟩
      obtain ⟨e, heCJ, hnoB⟩ := exists_mem_sdiff_not_balanced_of_indep B hM_I hC_J
        (hC_Jsub.trans hJcl) (hJ.2.2 C_J hC_J hC_Jsub)
      refine ⟨e, hC_Jsub heCJ.1, heCJ.2, insert_subset (hJ.1 (hC_Jsub heCJ.1)) hI.1, ?_, hnoB⟩
      intro C₁ C₂ hC₁ hC₂ hC₁s hC₂s; by_contra hne
      have heC₁ : e ∈ C₁ := by
        by_contra he_not; exact hC₁.not_indep (hM_I.subset fun f hf ↦
          (mem_insert_iff.mp (hC₁s hf)).resolve_left fun hfe ↦ he_not (hfe ▸ hf))
      obtain ⟨C', hC's, hC'⟩ := hC₁.elimination hC₂ hne e
      exact hC'.not_indep (hM_I.subset fun f hf ↦ (hC's hf).1.elim
        (fun hf₁ ↦ (mem_insert_iff.mp (hC₁s hf₁)).resolve_left (hC's hf).2)
        (fun hf₂ ↦ (mem_insert_iff.mp (hC₂s hf₂)).resolve_left (hC's hf).2))
  · obtain ⟨C_I, hC_Isub, hC_I⟩ := Matroid.Dep.exists_isCircuit_subset ⟨hM_I, hIE⟩
    obtain ⟨e₀, he₀CI⟩ := hC_I.nonempty
    have hI' : M.Indep (I \ {e₀}) := by
      by_contra hnot
      obtain ⟨C', hC's, hC'⟩ := Matroid.Dep.exists_isCircuit_subset ⟨hnot, sdiff_subset.trans hIE⟩
      exact (hC's (hI.2.1 C' C_I hC' hC_I (hC's.trans sdiff_subset) hC_Isub ▸ he₀CI)).2 rfl
    have hcl_eq : M.closure (I \ {e₀}) = M.closure I := by
      have hins := insert_sdiff_self_of_mem (hC_Isub he₀CI); conv_rhs => rw [← hins]
      rw [closure_insert_eq_of_mem_closure
        (M.closure_subset_closure (sdiff_subset_sdiff_left hC_Isub)
          (hC_I.mem_closure_sdiff_singleton_of_mem he₀CI))]
    have hrkI : M.rk I + 1 = I.ncard := by
      rw [← rk_closure_eq, ← hcl_eq, rk_closure_eq, hI'.rk_eq_ncard]
      exact ncard_sdiff_singleton_add_one (hC_Isub he₀CI) hIfin
    have hnullJ : M.nullity J ≤ 1 :=
      (nullity_le_one_iff_forall_isCircuit_eq hJE hJfin).mpr hJ.2.1
    have hrkJ : J.ncard ≤ M.rk J + 1 := by
      have h1 := M.rk_add_nullity (X := J) (by rwa [inter_eq_self_of_subset_left hJE])
      rw [inter_eq_self_of_subset_left hJE] at h1
      omega
    have hnot_Jcl : ¬ (J ⊆ M.closure I) := fun hJcl ↦ by
      have hle := rk_mono_of_isRkFinite (M.isRkFinite_of_finite hIfin).closure hJcl
      rw [M.rk_closure_eq I] at hle
      omega
    obtain ⟨e, heJ, hecl⟩ := not_subset.mp hnot_Jcl
    have heI : e ∉ I := fun h ↦ hecl (M.mem_closure_of_mem' h (hIE h))
    have hI'_ins : M.Indep (insert e (I \ {e₀})) :=
      (hI'.insert_indep_iff_of_notMem fun h ↦ heI h.1).mpr ⟨hJE heJ, hcl_eq ▸ hecl⟩
    have huniq : ∀ C, M.IsCircuit C → C ⊆ insert e I → C = C_I := by
      intro C hC hCs; by_contra hne
      have he₀C : e₀ ∈ C := by
        by_contra he₀_not; refine hC.not_indep (hI'_ins.subset fun f hf ↦ ?_)
        rcases mem_insert_iff.mp (hCs hf) with rfl | hfI
        · exact mem_insert f _
        · exact mem_insert_of_mem e ⟨hfI, fun hfe₀ ↦ he₀_not (hfe₀ ▸ hf)⟩
      obtain ⟨C', hC's, hC'⟩ := hC.elimination hC_I hne e₀
      refine hC'.not_indep (hI'_ins.subset fun f hf ↦ ?_)
      rcases (hC's hf).1 with hfC | hfCI
      · rcases mem_insert_iff.mp (hCs hfC) with rfl | hfI
        · exact mem_insert f _
        · exact mem_insert_of_mem e ⟨hfI, (hC's hf).2⟩
      · exact mem_insert_of_mem e ⟨hC_Isub hfCI, (hC's hf).2⟩
    refine ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1,
      fun C₁ C₂ hC₁ hC₂ hC₁s hC₂s ↦ (huniq C₁ hC₁ hC₁s).trans (huniq C₂ hC₂ hC₂s).symm,
      fun C hC hCs ↦ (huniq C hC hCs).symm ▸ hI.2.2 C_I hC_I hC_Isub⟩

lemma liftIndep_compact (B : BiasedGraph G) (I : Set E)
    (hfin : ∀ J, J ⊆ I → J.Finite → B.IsLiftIndep J) : B.IsLiftIndep I :=
  ⟨fun e he ↦ (hfin {e} (singleton_subset_iff.mpr he) (finite_singleton e)).1 rfl,
    fun C₁ C₂ hC₁ hC₂ hC₁I hC₂I ↦
      (hfin (C₁ ∪ C₂) (union_subset hC₁I hC₂I) (hC₁.finite.union hC₂.finite)).2.1
        C₁ C₂ hC₁ hC₂ subset_union_left subset_union_right,
    fun C hC hCI ↦ (hfin C hCI hC.finite).2.2 C hC Subset.rfl⟩

/-- Zaslavsky's biased-graph lift matroid `L(G, ℬ)` on ground set `E(G)`. -/
@[expose] noncomputable def BiasedGraph.liftMatroid (B : BiasedGraph G) : Matroid E :=
  (IndepMatroid.ofFinitaryCardAugment E(G) B.IsLiftIndep
    ⟨empty_subset E(G),
      fun _ _ hC₁ _ hC₁E _ ↦ (hC₁.nonempty.ne_empty (subset_empty_iff.mp hC₁E)).elim,
      fun _ hC hCE _ ↦ hC.nonempty.ne_empty (subset_empty_iff.mp hCE)⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1,
      fun C₁ C₂ hC₁ hC₂ hC₁I hC₂I ↦ hJ.2.1 C₁ C₂ hC₁ hC₂ (hC₁I.trans hIJ) (hC₂I.trans hIJ),
      fun C hC hCI ↦ hJ.2.2 C hC (hCI.trans hIJ)⟩)
    (fun _ _ hI hIfin hJ hJfin hlt ↦ liftIndep_aug B hI hIfin hJ hJfin hlt)
    (fun I hfin ↦ liftIndep_compact B I hfin)
    (fun _ h ↦ h.1)).matroid

/-- The ground set of `B.liftMatroid` is `E(G)`. -/
@[simp, grind =]
theorem BiasedGraph.liftMatroid_ground (B : BiasedGraph G) : B.liftMatroid.E = E(G) := rfl

/-- Independence characterization of `B.liftMatroid`. -/
@[simp, grind =] theorem BiasedGraph.liftMatroid_indep_iff (B : BiasedGraph G) {I : Set E} :
    B.liftMatroid.Indep I ↔ B.IsLiftIndep I := Iff.rfl

/-- Finite-set independence characterization of `B.liftMatroid` via nullity `≤ 1` and balanced
cycles. -/
theorem BiasedGraph.liftMatroid_indep_iff_of_finite (B : BiasedGraph G) {I : Set E}
    (hIfin : I.Finite) :
    B.liftMatroid.Indep I ↔
      I ⊆ E(G) ∧ (G.restrict I).cycleMatroid.nullity I ≤ 1 ∧
        (∀ C, G.cycleMatroid.IsCircuit C → C ⊆ I → C ∉ B.balanced) :=
  B.isLiftIndep_iff_of_finite hIfin

/-- Zaslavsky's lift matroid `L(G, ℬ)` of a biased graph `(G, ℬ)` is an elementary lift of
`G.cycleMatroid`. -/
theorem BiasedGraph.liftMatroid_isElementaryLift (B : BiasedGraph G) :
    B.liftMatroid.IsElementaryLift G.cycleMatroid := by
  rw [isElementaryLift_def, isElementaryProjection_def, isQuotient_iff_forall_isCircuit_sUnion]
  refine ⟨⟨G.cycleMatroid_ground, fun C hC ↦ ?_⟩, ?_⟩
  · have hCE : C ⊆ E(G) := hC.subset_ground
    have hnot : ¬ B.IsLiftIndep C := hC.not_indep
    by_cases huniq : ∀ C₁ C₂, G.cycleMatroid.IsCircuit C₁ → G.cycleMatroid.IsCircuit C₂ →
        C₁ ⊆ C → C₂ ⊆ C → C₁ = C₂
    · have hex : ∃ C₁, G.cycleMatroid.IsCircuit C₁ ∧ C₁ ⊆ C ∧ C₁ ∈ B.balanced := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hCE, huniq, hall⟩
      obtain ⟨C₁, hC₁, hC₁C, hC₁B⟩ := hex
      refine ⟨{C₁}, fun D hD ↦ by rw [mem_singleton_iff.mp hD]; exact hC₁, ?_⟩
      rw [sUnion_singleton]
      exact (hC.eq_of_dep_subset
        ⟨fun hind ↦ hind.2.2 C₁ hC₁ Subset.rfl hC₁B, hC₁.subset_ground⟩ hC₁C).symm
    · push Not at huniq
      obtain ⟨C₁, C₂, hC₁, hC₂, hC₁C, hC₂C, hne⟩ := huniq
      refine ⟨{C₁, C₂}, fun D hD ↦ ?_, ?_⟩
      · rcases mem_insert_iff.mp hD with rfl | hD'
        · exact hC₁
        · rw [mem_singleton_iff.mp hD']; exact hC₂
      · rw [sUnion_pair]
        refine (hC.eq_of_dep_subset ?_ (union_subset hC₁C hC₂C)).symm
        exact ⟨fun hind ↦ hne (hind.2.1 C₁ C₂ hC₁ hC₂ subset_union_left subset_union_right),
          union_subset hC₁.subset_ground hC₂.subset_ground⟩
  · obtain ⟨I, hI⟩ := B.liftMatroid.exists_isBase
    rw [← hI.encard_eq_eRank]
    by_cases hMI : G.cycleMatroid.Indep I
    · exact hMI.encard_le_eRank.trans le_self_add
    · obtain ⟨C₀, hC₀I, hC₀⟩ :=
        Matroid.Dep.exists_isCircuit_subset ⟨hMI, G.cycleMatroid_ground ▸ hI.indep.subset_ground⟩
      obtain ⟨e₀, he₀⟩ := hC₀.nonempty
      have hInd' : G.cycleMatroid.Indep (I \ {e₀}) := by
        by_contra hnot
        obtain ⟨C', hC's, hC'⟩ := Matroid.Dep.exists_isCircuit_subset
          ⟨hnot, sdiff_subset.trans (G.cycleMatroid_ground ▸ hI.indep.subset_ground)⟩
        have hEq := hI.indep.2.1 C' C₀ hC' hC₀ (hC's.trans sdiff_subset) hC₀I
        exact (hC's (hEq ▸ he₀)).2 rfl
      rw [← encard_sdiff_singleton_add_one (hC₀I he₀)]
      exact add_le_add_left hInd'.encard_le_eRank 1

private lemma BiasedGraph.isLinearClass_and_liftMatroid_eq [G.cycleMatroid.Finite]
    (B : BiasedGraph G) :
    ∃ h𝒞 : G.cycleMatroid.IsLinearClass B.balanced, B.liftMatroid = h𝒞.elementaryLift := by
  have : B.liftMatroid.Finite := ⟨G.cycleMatroid.ground_finite⟩
  obtain ⟨𝒞, h𝒞, hEq⟩ :=
    (B.liftMatroid.isElementaryLift_iff_exists_isLinearClass G.cycleMatroid).mp
      B.liftMatroid_isElementaryLift
  have hbal : B.balanced = 𝒞 := by
    ext C
    constructor
    · intro hCB
      have hC : G.cycleMatroid.IsCircuit C := B.theta.1 C hCB
      have hC_lift : B.liftMatroid.IsCircuit C := by
        rw [Matroid.isCircuit_def, minimal_iff]
        refine ⟨⟨fun hind ↦ hind.2.2 C hC Subset.rfl hCB, hC.subset_ground⟩, fun D hD hDC ↦ ?_⟩
        by_contra hne
        have hD_ind : G.cycleMatroid.Indep D := by
          by_contra hnotI
          exact hne (hC.eq_of_dep_subset ⟨hnotI, hDC.trans hC.subset_ground⟩ hDC).symm
        exact hD.1 ⟨hDC.trans hC.subset_ground,
          fun C₁ _ hC₁ _ hC₁D _ ↦ (hC₁.not_indep (hD_ind.subset hC₁D)).elim,
          fun C' hC' hC'D _ ↦ hC'.not_indep (hD_ind.subset hC'D)⟩
      rw [hEq] at hC_lift
      exact (Matroid.elementaryLift_isCircuit_iff_of_isCircuit h𝒞 hC).mp hC_lift
    · intro hC𝒞
      have hC : G.cycleMatroid.IsCircuit C := h𝒞.1 C hC𝒞
      have hC_lift : B.liftMatroid.IsCircuit C := by
        rw [hEq]
        exact (Matroid.elementaryLift_isCircuit_iff_of_isCircuit h𝒞 hC).mpr hC𝒞
      by_contra hnotB
      exact hC_lift.not_indep ⟨hC.subset_ground,
        fun C₁ C₂ hC₁ hC₂ hC₁C hC₂C ↦
          (hC.eq_of_dep_subset hC₁.dep hC₁C).trans (hC.eq_of_dep_subset hC₂.dep hC₂C).symm,
        fun C' hC' hC'C hC'B ↦ hnotB ((hC.eq_of_dep_subset hC'.dep hC'C) ▸ hC'B)⟩
  subst hbal
  exact ⟨h𝒞, hEq⟩

/-- The balanced cycles of a biased graph `(G, ℬ)` form a linear class of `G.cycleMatroid`. -/
theorem BiasedGraph.isLinearClass [G.cycleMatroid.Finite] (B : BiasedGraph G) :
    G.cycleMatroid.IsLinearClass B.balanced :=
  B.isLinearClass_and_liftMatroid_eq.1

private lemma exists_other_edge_inc_of_isCycle {u₀ v a b : V} {p : G.Walk u₀ u₀} (hp : p.IsCycle)
    {g₁ : E} (hg₁p : g₁ ∈ p.edges) (hlink : G.IsLink g₁ a b) (hab : a ≠ b) (hg₁v : G.Inc g₁ v) :
    ∃ g₂ ∈ p.edges, g₂ ≠ g₁ ∧ G.Inc g₂ v := by
  obtain ⟨a', b', hlink', q₁, q₂, hpq⟩ := Walk.mem_edges_iff_exists_append.mp hg₁p
  have ha'b' : a' ≠ b' := by
    rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  have hnd : (q₁.edges ++ g₁ :: q₂.edges).Nodup := by
    simpa only [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons, hpq] using hp.isTrail
  have hg₁_not : g₁ ∉ (q₂.append q₁).edges := by
    rw [Walk.edges_append, List.mem_append]
    exact not_or.mpr ⟨(List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1,
      fun h ↦ List.disjoint_of_nodup_append hnd h List.mem_cons_self⟩
  have hr_mem_p : ∀ g ∈ (q₂.append q₁).edges, g ∈ p.edges := by
    intro g hg
    rw [hpq, Walk.edges_append, Walk.edges_cons]
    rw [Walk.edges_append, List.mem_append] at hg
    rcases hg with hg₂ | hg₁'
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hg₂)
    · exact List.mem_append_left _ hg₁'
  rcases hg₁v.eq_or_eq_of_isLink hlink' with rfl | rfl
  · cases hr : (q₂.append q₁).reverse with
    | nil =>
      have hl : (q₂.append q₁).reverse.length = 0 := by rw [hr, Walk.length_nil]
      rw [Walk.length_reverse] at hl
      exact (ha'b' (Walk.eq_of_length_eq_zero hl).symm).elim
    | @cons _ w _ g₂ hg₂ r' =>
      have hg₂_rev : g₂ ∈ (q₂.append q₁).reverse.edges := by simp [hr, Walk.edges_cons]
      rw [Walk.edges_reverse, List.mem_reverse] at hg₂_rev
      exact ⟨g₂, hr_mem_p g₂ hg₂_rev, fun hEq ↦ hg₁_not (hEq ▸ hg₂_rev), hg₂.inc_left⟩
  · cases hr : q₂.append q₁ with
    | nil => exact (ha'b' rfl).elim
    | @cons _ w _ g₂ hg₂ r' =>
      have hg₂_r : g₂ ∈ (q₂.append q₁).edges := by simp [hr, Walk.edges_cons]
      exact ⟨g₂, hr_mem_p g₂ hg₂_r, fun hEq ↦ hg₁_not (hEq ▸ hg₂_r), hg₂.inc_left⟩

private lemma walkEdgeSet_subset_or_disjoint_of_isCycle_of_deg_two {x y u₀ : V} {P : G.Walk x y}
    (hP : P.IsPath) {p : G.Walk u₀ u₀} (hp : p.IsCycle) {T : Set E}
    (hpT : walkEdgeSet p ⊆ T)
    (hint_inc : ∀ v ∈ P.support, v ≠ x → v ≠ y → ∀ g ∈ T, G.Inc g v → g ∈ walkEdgeSet P) :
    walkEdgeSet P ⊆ walkEdgeSet p ∨ Disjoint (walkEdgeSet P) (walkEdgeSet p) := by
  induction P with
  | nil => exact Or.inl (by simp)
  | @cons x z y f hf P' ih =>
    have hP' := (Walk.isPath_cons f hf P').mp hP
    have hf_not_P' : f ∉ P'.edges := ((Walk.isTrail_cons f hf P').mp hP.isTrail).2
    have hxz : x ≠ z := fun hEq ↦ hP'.2 (hEq ▸ P'.start_mem_support)
    have hxy : x ≠ y := fun hEq ↦ hP'.2 (hEq ▸ P'.end_mem_support)
    have hIH := ih hP'.1 fun v hv hvz hvy g hgT hgv ↦ by
      have hgP := hint_inc v (by simp [Walk.support_cons, hv])
        (fun hEq ↦ hP'.2 (hEq ▸ hv)) hvy g hgT hgv
      rw [walkEdgeSet_cons, mem_insert_iff] at hgP
      refine hgP.resolve_left fun hgf ↦ ?_
      rcases (hgf ▸ hgv).eq_or_eq_of_isLink hf with rfl | rfl
      · exact hP'.2 hv
      · exact hvz rfl
    cases P' with
    | nil =>
      by_cases hfp : f ∈ walkEdgeSet p
      · exact Or.inl (by
          rw [walkEdgeSet_cons, walkEdgeSet_nil]
          exact insert_subset hfp (empty_subset _))
      · exact Or.inr (by
          rw [walkEdgeSet_cons, walkEdgeSet_nil]
          exact disjoint_insert_left.mpr ⟨hfp, empty_disjoint _⟩)
    | @cons z w y f' hf' P'' =>
      have hP'' := (Walk.isPath_cons f' hf' P'').mp hP'.1
      have hzy : z ≠ y := fun hEq ↦ hP''.2 (hEq ▸ P''.end_mem_support)
      have hzw : z ≠ w := fun hEq ↦ hP''.2 (hEq ▸ P''.start_mem_support)
      have hff' : f ≠ f' := fun hEq ↦ hf_not_P' (by simp [Walk.edges_cons, hEq])
      have huniq_z : ∀ g ∈ T, G.Inc g z → g = f ∨ g = f' := by
        intro g hgT hgz
        have hgP := hint_inc z (by simp [Walk.support_cons]) hxz.symm hzy g hgT hgz
        rw [walkEdgeSet_cons, walkEdgeSet_cons, mem_insert_iff, mem_insert_iff] at hgP
        rcases hgP with rfl | rfl | hgP''
        · exact Or.inl rfl
        · exact Or.inr rfl
        · obtain ⟨u, hgu⟩ := hgz
          exact (hP''.2 (P''.mem_support_of_isLink_of_mem_edges hgu hgP'')).elim
      have hf'_iff : f' ∈ walkEdgeSet p ↔ walkEdgeSet (Walk.cons f' hf' P'') ⊆ walkEdgeSet p := by
        refine ⟨fun hf'p ↦ hIH.resolve_right fun hdisj ↦ disjoint_left.mp hdisj ?_ hf'p,
          fun hsub ↦ hsub ?_⟩
        · simp
        · simp
      have hf_iff_f' : f ∈ walkEdgeSet p ↔ f' ∈ walkEdgeSet p := by
        constructor
        · intro hfp
          obtain ⟨g₂, hg₂p, hg₂f, hg₂z⟩ :=
            exists_other_edge_inc_of_isCycle hp hfp hf hxz hf.inc_right
          rcases huniq_z g₂ (hpT hg₂p) hg₂z with rfl | rfl
          · exact (hg₂f rfl).elim
          · exact hg₂p
        · intro hf'p
          obtain ⟨g₂, hg₂p, hg₂f', hg₂z⟩ :=
            exists_other_edge_inc_of_isCycle hp hf'p hf' hzw hf'.inc_left
          rcases huniq_z g₂ (hpT hg₂p) hg₂z with rfl | rfl
          · exact hg₂p
          · exact (hg₂f' rfl).elim
      by_cases hfp : f ∈ walkEdgeSet p
      · left
        rw [walkEdgeSet_cons]
        exact insert_subset hfp (hf'_iff.mp (hf_iff_f'.mp hfp))
      · right
        have hdisj' : Disjoint (walkEdgeSet (Walk.cons f' hf' P'')) (walkEdgeSet p) :=
          hIH.resolve_left fun hsub ↦ hfp (hf_iff_f'.mpr (hf'_iff.mpr hsub))
        rw [walkEdgeSet_cons]
        exact disjoint_insert_left.mpr ⟨hfp, hdisj'⟩

private lemma isThetaGraph_circuit_eq_one_of_three {T : Set E} (hT : IsThetaGraph G T)
    {x y : V} (hx : x ∈ V(G)) (hxy : x ≠ y) {P₁ P₂ P₃ : G.Walk x y}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath) (hP₃ : P₃.IsPath)
    (hint₁₂ : P₁.InternallyDisjoint P₂) (hint₂₃ : P₂.InternallyDisjoint P₃)
    (hint₁₃ : P₁.InternallyDisjoint P₃)
    (hed₁₂ : Disjoint (walkEdgeSet P₁) (walkEdgeSet P₂))
    (hed₂₃ : Disjoint (walkEdgeSet P₂) (walkEdgeSet P₃))
    (hed₁₃ : Disjoint (walkEdgeSet P₁) (walkEdgeSet P₃))
    (hTeq : T = walkEdgeSet P₁ ∪ walkEdgeSet P₂ ∪ walkEdgeSet P₃)
    {C : Set E} (hC : G.cycleMatroid.IsCircuit C) (hCT : C ⊆ T) :
    C = walkEdgeSet P₁ ∪ walkEdgeSet P₂ ∨
      C = walkEdgeSet P₂ ∪ walkEdgeSet P₃ ∨
      C = walkEdgeSet P₁ ∪ walkEdgeSet P₃ := by
  let D₁₂ := walkEdgeSet P₁ ∪ walkEdgeSet P₂
  let D₂₃ := walkEdgeSet P₂ ∪ walkEdgeSet P₃
  let D₁₃ := walkEdgeSet P₁ ∪ walkEdgeSet P₃
  have hD₁₂ : G.cycleMatroid.IsCircuit D₁₂ := path_pair_isCircuit hx hxy hP₁ hP₂ hint₁₂ hed₁₂
  have hD₂₃ : G.cycleMatroid.IsCircuit D₂₃ := path_pair_isCircuit hx hxy hP₂ hP₃ hint₂₃ hed₂₃
  have hD₁₃ : G.cycleMatroid.IsCircuit D₁₃ := path_pair_isCircuit hx hxy hP₁ hP₃ hint₁₃ hed₁₃
  have hD₁₂T : D₁₂ ⊆ T :=
    hTeq ▸ union_subset (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_left)
  have hD₂₃T : D₂₃ ⊆ T :=
    hTeq ▸ union_subset (subset_union_right.trans subset_union_left) subset_union_right
  have hD₁₃T : D₁₃ ⊆ T :=
    hTeq ▸ union_subset (subset_union_left.trans subset_union_left) subset_union_right
  have huniq_sdiff : ∀ {D : Set E} {e : E},
      G.cycleMatroid.IsCircuit D → D ⊆ T → e ∈ T → e ∉ D → C ⊆ T \ {e} → C = D := by
    intro D e hD hDT heT heD hCsdiff
    have hDsdiff : D ⊆ T \ {e} := fun f hfD ↦ ⟨hDT hfD, fun hfe ↦ heD (hfe ▸ hfD)⟩
    have hcl : T ⊆ G.cycleMatroid.closure (T \ {e}) := by
      have hecl : e ∈ G.cycleMatroid.closure (T \ {e}) := by
        by_cases heD₁₂ : e ∈ D₁₂
        · exact G.cycleMatroid.closure_subset_closure (sdiff_subset_sdiff_left hD₁₂T)
            (hD₁₂.mem_closure_sdiff_singleton_of_mem heD₁₂)
        · have heP₃ : e ∈ walkEdgeSet P₃ := by
            rw [hTeq, mem_union, mem_union] at heT
            exact heT.resolve_left fun h ↦ heD₁₂ h
          exact G.cycleMatroid.closure_subset_closure (sdiff_subset_sdiff_left hD₁₃T)
            (hD₁₃.mem_closure_sdiff_singleton_of_mem (Or.inr heP₃))
      intro f hfT
      by_cases hfe : f = e
      · exact hfe ▸ hecl
      · exact G.cycleMatroid.mem_closure_of_mem' ⟨hfT, hfe⟩
          (G.cycleMatroid_ground ▸ hT.subset_edgeSet hfT)
    have hrk : G.cycleMatroid.rk T ≤ G.cycleMatroid.rk (T \ {e}) := by
      have hle :=
        rk_mono_of_isRkFinite (G.cycleMatroid.isRkFinite_of_finite hT.finite.sdiff).closure hcl
      rwa [rk_closure_eq] at hle
    have hcard := ncard_sdiff_singleton_add_one heT hT.finite
    have hTrk := hT.ncard_eq_rk_add_two hT.finite
    have hJE : T \ {e} ⊆ G.cycleMatroid.E :=
      sdiff_subset.trans (G.cycleMatroid_ground ▸ hT.subset_edgeSet)
    have hnull : G.cycleMatroid.nullity (T \ {e}) ≤ 1 := by
      rw [nullity_def, inter_eq_self_of_subset_left hJE]
      omega
    exact (nullity_le_one_iff_forall_isCircuit_eq hJE hT.finite.sdiff).mp hnull C D hC hD
      hCsdiff hDsdiff
  by_cases hdisj₃ : Disjoint C (walkEdgeSet P₃)
  · left
    obtain ⟨e₃, he₃⟩ := walkEdgeSet_nonempty_of_ne hxy P₃
    refine huniq_sdiff hD₁₂ hD₁₂T (hD₂₃T (Or.inr he₃)) ?_ fun f hfC ↦
      ⟨hCT hfC, fun hfe₃ ↦ disjoint_left.mp hdisj₃ hfC (hfe₃ ▸ he₃)⟩
    rintro (he₃₁ | he₃₂)
    · exact disjoint_right.mp hed₁₃ he₃ he₃₁
    · exact disjoint_right.mp hed₂₃ he₃ he₃₂
  · by_cases hdisj₁ : Disjoint C (walkEdgeSet P₁)
    · right; left
      obtain ⟨e₁, he₁⟩ := walkEdgeSet_nonempty_of_ne hxy P₁
      refine huniq_sdiff hD₂₃ hD₂₃T (hD₁₂T (Or.inl he₁)) ?_ fun f hfC ↦
        ⟨hCT hfC, fun hfe₁ ↦ disjoint_left.mp hdisj₁ hfC (hfe₁ ▸ he₁)⟩
      rintro (he₁₂ | he₁₃)
      · exact disjoint_left.mp hed₁₂ he₁ he₁₂
      · exact disjoint_left.mp hed₁₃ he₁ he₁₃
    · by_cases hdisj₂ : Disjoint C (walkEdgeSet P₂)
      · right; right
        obtain ⟨e₂, he₂⟩ := walkEdgeSet_nonempty_of_ne hxy P₂
        refine huniq_sdiff hD₁₃ hD₁₃T (hD₁₂T (Or.inr he₂)) ?_ fun f hfC ↦
          ⟨hCT hfC, fun hfe₂ ↦ disjoint_left.mp hdisj₂ hfC (hfe₂ ▸ he₂)⟩
        rintro (he₂₁ | he₂₃)
        · exact disjoint_right.mp hed₁₂ he₂ he₂₁
        · exact disjoint_left.mp hed₂₃ he₂ he₂₃
      · exfalso
        rw [not_disjoint_iff] at hdisj₁ hdisj₂ hdisj₃
        obtain ⟨u₀, _, p, hp, hpC⟩ := cycleMatroid_isCircuit_iff.mp hC
        have hp_eq : walkEdgeSet p = C := hpC
        have hP₁_sub : walkEdgeSet P₁ ⊆ C := by
          rcases walkEdgeSet_subset_or_disjoint_of_isCycle_of_deg_two hP₁ hp (hp_eq ▸ hCT)
            (fun v hv hvx hvy g hgT hgv ↦ by
              rw [hTeq, mem_union, mem_union] at hgT
              obtain ⟨w, hgw⟩ := hgv
              rcases hgT with (hg₁ | hg₂) | hg₃
              · exact hg₁
              · rcases (Walk.internallyDisjoint_def.mp hint₁₂) v hv
                  (P₂.mem_support_of_isLink_of_mem_edges hgw hg₂) with rfl | rfl
                · exact (hvx rfl).elim
                · exact (hvy rfl).elim
              · rcases (Walk.internallyDisjoint_def.mp hint₁₃) v hv
                  (P₃.mem_support_of_isLink_of_mem_edges hgw hg₃) with rfl | rfl
                · exact (hvx rfl).elim
                · exact (hvy rfl).elim) with hsub | hdisj
          · rwa [hp_eq] at hsub
          · obtain ⟨e, heC, heP₁⟩ := hdisj₁
            exact (disjoint_left.mp hdisj heP₁ (hp_eq ▸ heC)).elim
        have hP₂_sub : walkEdgeSet P₂ ⊆ C := by
          rcases walkEdgeSet_subset_or_disjoint_of_isCycle_of_deg_two hP₂ hp (hp_eq ▸ hCT)
            (fun v hv hvx hvy g hgT hgv ↦ by
              rw [hTeq, mem_union, mem_union] at hgT
              obtain ⟨w, hgw⟩ := hgv
              rcases hgT with (hg₁ | hg₂) | hg₃
              · rcases (Walk.internallyDisjoint_def.mp hint₁₂) v
                  (P₁.mem_support_of_isLink_of_mem_edges hgw hg₁) hv with rfl | rfl
                · exact (hvx rfl).elim
                · exact (hvy rfl).elim
              · exact hg₂
              · rcases (Walk.internallyDisjoint_def.mp hint₂₃) v hv
                  (P₃.mem_support_of_isLink_of_mem_edges hgw hg₃) with rfl | rfl
                · exact (hvx rfl).elim
                · exact (hvy rfl).elim) with hsub | hdisj
          · rwa [hp_eq] at hsub
          · obtain ⟨e, heC, heP₂⟩ := hdisj₂
            exact (disjoint_left.mp hdisj heP₂ (hp_eq ▸ heC)).elim
        have hP₃_sub : walkEdgeSet P₃ ⊆ C := by
          rcases walkEdgeSet_subset_or_disjoint_of_isCycle_of_deg_two hP₃ hp (hp_eq ▸ hCT)
            (fun v hv hvx hvy g hgT hgv ↦ by
              rw [hTeq, mem_union, mem_union] at hgT
              obtain ⟨w, hgw⟩ := hgv
              rcases hgT with (hg₁ | hg₂) | hg₃
              · rcases (Walk.internallyDisjoint_def.mp hint₁₃) v
                  (P₁.mem_support_of_isLink_of_mem_edges hgw hg₁) hv with rfl | rfl
                · exact (hvx rfl).elim
                · exact (hvy rfl).elim
              · rcases (Walk.internallyDisjoint_def.mp hint₂₃) v
                  (P₂.mem_support_of_isLink_of_mem_edges hgw hg₂) hv with rfl | rfl
                · exact (hvx rfl).elim
                · exact (hvy rfl).elim
              · exact hg₃) with hsub | hdisj
          · rwa [hp_eq] at hsub
          · obtain ⟨e, heC, heP₃⟩ := hdisj₃
            exact (disjoint_left.mp hdisj heP₃ (hp_eq ▸ heC)).elim
        have hTC : T ⊆ C := by
          rw [hTeq]
          exact union_subset (union_subset hP₁_sub hP₂_sub) hP₃_sub
        obtain ⟨e₃, he₃⟩ := walkEdgeSet_nonempty_of_ne hxy P₃
        have hEq := hC.eq_of_dep_subset hD₁₂.dep (hD₁₂T.trans hTC)
        have he₃D₁₂ : e₃ ∈ D₁₂ := hEq ▸ hTC (hD₂₃T (Or.inr he₃))
        rcases he₃D₁₂ with he₃₁ | he₃₂
        · exact disjoint_right.mp hed₁₃ he₃ he₃₁
        · exact disjoint_right.mp hed₂₃ he₃ he₃₂

/-- A collection `ℬ` of edge sets satisfies the theta property if and only if it is a linear class
of `G.cycleMatroid`. -/
theorem hasThetaProperty_iff_isLinearClass [G.cycleMatroid.Finite] (ℬ : Set (Set E)) :
    HasThetaProperty G ℬ ↔ G.cycleMatroid.IsLinearClass ℬ := by
  constructor
  · intro hℬ
    exact (BiasedGraph.mk ℬ hℬ).isLinearClass
  · intro hlin
    have hlin_iff := Matroid.isLinearClass_iff_ncard_sub_rk.mp hlin
    refine ⟨fun C hC ↦ hlin.isCircuit hC, fun T hT C₁ C₂ C₃ hC₁ hC₂ hC₃ hC₁T hC₂T hC₃T
      h₁₂ _ _ hC₁B hC₂B ↦ ?_⟩
    have hT' := hT
    obtain ⟨_, x, y, hx, _, hxy, P₁, P₂, P₃, hP₁, hP₂, hP₃,
      hint₁₂, hint₂₃, hint₁₃, hed₁₂, hed₂₃, hed₁₃, hTeq⟩ := hT
    have hmem₁ := isThetaGraph_circuit_eq_one_of_three hT' hx hxy hP₁ hP₂ hP₃
      hint₁₂ hint₂₃ hint₁₃ hed₁₂ hed₂₃ hed₁₃ hTeq hC₁ hC₁T
    have hmem₂ := isThetaGraph_circuit_eq_one_of_three hT' hx hxy hP₁ hP₂ hP₃
      hint₁₂ hint₂₃ hint₁₃ hed₁₂ hed₂₃ hed₁₃ hTeq hC₂ hC₂T
    have hC₁₂_eq_T : C₁ ∪ C₂ = T := by
      rcases hmem₁ with rfl | rfl | rfl <;> rcases hmem₂ with rfl | rfl | rfl
      · exact (h₁₂ rfl).elim
      · rw [hTeq]; ext e; simp; tauto
      · rw [hTeq]; ext e; simp; tauto
      · rw [hTeq]; ext e; simp; tauto
      · exact (h₁₂ rfl).elim
      · rw [hTeq]; ext e; simp; tauto
      · rw [hTeq]; ext e; simp; tauto
      · rw [hTeq]; ext e; simp; tauto
      · exact (h₁₂ rfl).elim
    have hrank : (C₁ ∪ C₂).ncard - G.cycleMatroid.rk (C₁ ∪ C₂) = 2 := by
      rw [hC₁₂_eq_T, hT'.ncard_eq_rk_add_two hT'.finite]
      omega
    exact hlin_iff.2 hC₁B hC₂B hrank hC₃ (hC₁₂_eq_T ▸ hC₃T)

/-- Zaslavsky's lift matroid `L(G, ℬ)` coincides with the elementary lift of `G.cycleMatroid`
determined by the linear class `ℬ`. -/
theorem BiasedGraph.liftMatroid_eq_elementaryLift [G.cycleMatroid.Finite] (B : BiasedGraph G) :
    B.liftMatroid = B.isLinearClass.elementaryLift :=
  B.isLinearClass_and_liftMatroid_eq.2

/-- If every cycle of `G` is balanced, then `B.liftMatroid` equals `G.cycleMatroid`. -/
theorem BiasedGraph.liftMatroid_eq_cycleMatroid_of_all_balanced (B : BiasedGraph G)
    (hall : B.balanced = {C | G.cycleMatroid.IsCircuit C}) :
    B.liftMatroid = G.cycleMatroid := by
  refine Matroid.ext_indep B.liftMatroid_ground fun I hIE ↦ ?_
  constructor
  · intro hI
    by_contra hnot
    obtain ⟨C, hCI, hC⟩ := Matroid.Dep.exists_isCircuit_subset ⟨hnot, G.cycleMatroid_ground ▸ hIE⟩
    exact hI.2.2 C hC hCI (hall ▸ hC)
  · intro hI
    exact ⟨hIE,
      fun C₁ _ hC₁ _ hC₁I _ ↦ (hC₁.not_indep (hI.subset hC₁I)).elim,
      fun C hC hCI _ ↦ hC.not_indep (hI.subset hCI)⟩

end BiasedGraphs

end Papers.arxiv_2104_08257

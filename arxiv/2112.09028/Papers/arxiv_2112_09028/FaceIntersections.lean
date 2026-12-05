module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Benincasa, William J. Torres
   Bobadilla, "Physical Representations for Scattering Amplitudes and the Wavefunction of the
   Universe", arXiv:2112.09028 (v2), https://arxiv.org/abs/2112.09028. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2112_09028.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Higher-Codimension Face Intersections, Steinmann Relations, and Outer Cut Criteria

This module formalizes the combinatorial and polyhedral theory of arbitrary facet intersections of
the cosmological polytope $\mathcal{P}_{\mathcal{G}}$ and its scattering facet
$\mathcal{S}_{\mathcal{G}}$, following Section 3 and Section 4 of Benincasa and Torres Bobadilla
(`arXiv:2112.09028v2`).

## Main declarations

- `interFaceVertices`, `polytopeFace`, `scatteringFaceVertices`, `scatteringFace`,
  `polytopeFace_eq_convexHull`, `scatteringFace_eq_convexHull`: vertex sets and convex-hull
  characterizations of arbitrary intersections of facet hyperplanes.
- `activeSiteSet`, `scatteringPieceGraph`, `unattachedCutEdges`, `mem_unattachedCutEdges_iff`,
  `finrank_span_interFaceVertices`, `finrank_span_scatteringFaceVertices`: combinatorial
  decomposition and master rank identities under standard Lean axioms.
- `finrank_span_scatteringFaceVertices_singleton_eq`, `departingEdges`,
  `ncard_departingEdges_add_cyclomaticNumber`, `ncard_departingEdges_bounds`,
  `finrank_span_interFaceVertices_nested_le`: facets of $\mathcal{S}_{\mathcal{G}}$, loop-cut
  identity, and nested codimension-2 outer criteria.
- `PartiallyOverlapping`, `MutuallyPartiallyOverlapping`,
  `three_le_componentCount_of_three_nonempty_regions`,
  `two_pow_sub_one_le_componentCount_of_mutuallyPartiallyOverlapping`,
  `mem_unattachedCutEdges_triple_of_shared_cutEdge`: Steinmann and higher-codimension criteria.
- `connectedSubgraphCount`, `numeratorDegree`, `numeratorDOF`: canonical-form numerator degree and
  projective parameter count.

## Source correspondence

- `CP_CR.tex:835-977`, `eq:poc`, `eq:N12`, `eq:dr2` (codimension-2 and nested sequential cuts)
- `CP_CR.tex:996-1436`, `eq:sc`, `eq:genintg`, `eq:PWk`, `eq:dimintg`, `eq:zgencond`,
  `eq:condk3a`, `eq:wgen` (codimension-$k$ intersections and numerator degree)
- `CP_CR.tex:1958-1976`, `eq:Sgdc`, `eq:SG0c` (scattering facet intersection criteria)
-/

public section

namespace Papers.arxiv_2112_09028

open Graph

section FaceDefinitionsAndConvexHull

variable {V E ι : Type*}

/-- The vertices of $\mathcal{P}_G$ lying simultaneously on all facet hyperplanes
$\mathcal{W}^{(F_i)} = 0$. -/
def interFaceVertices [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    Set (V ⊕ E → ℝ) :=
  {z ∈ polytopeVertices G | ∀ i, subgraphEnergy G (F i) z = 0}

theorem interFaceVertices_def [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    interFaceVertices G F = {z ∈ polytopeVertices G | ∀ i, subgraphEnergy G (F i) z = 0} := by
  unfold interFaceVertices; rfl

@[simp]
theorem mem_interFaceVertices_iff [Fintype V] [Fintype E] {G : Graph V E} {F : ι → Graph V E}
    {z : V ⊕ E → ℝ} :
    z ∈ interFaceVertices G F ↔ z ∈ polytopeVertices G ∧ ∀ i, subgraphEnergy G (F i) z = 0 := by
  unfold interFaceVertices; rfl

/-- The intersection face $\mathcal{P}_G \cap \bigcap_i \mathcal{W}^{(F_i)}$. -/
def polytopeFace [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    Set (V ⊕ E → ℝ) :=
  cosmologicalPolytope G ∩ {z | ∀ i, subgraphEnergy G (F i) z = 0}

theorem polytopeFace_def [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    polytopeFace G F = cosmologicalPolytope G ∩ {z | ∀ i, subgraphEnergy G (F i) z = 0} := by
  unfold polytopeFace; rfl

@[simp]
theorem mem_polytopeFace_iff [Fintype V] [Fintype E] {G : Graph V E} {F : ι → Graph V E}
    {z : V ⊕ E → ℝ} :
    z ∈ polytopeFace G F ↔ z ∈ cosmologicalPolytope G ∧ ∀ i, subgraphEnergy G (F i) z = 0 := by
  unfold polytopeFace; rfl

/-- The vertices of $\mathcal{S}_G$ lying on all hyperplanes $\mathcal{W}^{(F_i)} = 0$. -/
def scatteringFaceVertices [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    Set (V ⊕ E → ℝ) :=
  {z ∈ scatteringVertices G | ∀ i, subgraphEnergy G (F i) z = 0}

theorem scatteringFaceVertices_def [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    scatteringFaceVertices G F =
      {z ∈ scatteringVertices G | ∀ i, subgraphEnergy G (F i) z = 0} := by
  unfold scatteringFaceVertices; rfl

@[simp]
theorem mem_scatteringFaceVertices_iff [Fintype V] [Fintype E] {G : Graph V E} {F : ι → Graph V E}
    {z : V ⊕ E → ℝ} :
    z ∈ scatteringFaceVertices G F ↔
      z ∈ scatteringVertices G ∧ ∀ i, subgraphEnergy G (F i) z = 0 := by
  unfold scatteringFaceVertices; rfl

/-- The intersection face $\mathcal{S}_G \cap \bigcap_i \mathcal{W}^{(F_i)}$. -/
def scatteringFace [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    Set (V ⊕ E → ℝ) :=
  scatteringFacet G ∩ {z | ∀ i, subgraphEnergy G (F i) z = 0}

theorem scatteringFace_def [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    scatteringFace G F = scatteringFacet G ∩ {z | ∀ i, subgraphEnergy G (F i) z = 0} := by
  unfold scatteringFace; rfl

@[simp]
theorem mem_scatteringFace_iff [Fintype V] [Fintype E] {G : Graph V E} {F : ι → Graph V E}
    {z : V ⊕ E → ℝ} :
    z ∈ scatteringFace G F ↔ z ∈ scatteringFacet G ∧ ∀ i, subgraphEnergy G (F i) z = 0 := by
  unfold scatteringFace; rfl

theorem edgeMidVertex_mem_interFaceVertices_iff [Fintype V] [Fintype E] {G : Graph V E}
    {F : ι → Graph V E} (hFG : ∀ i, F i ≤ G) {e : E} {u v : V} (hlink : G.IsLink e u v) :
    edgeMidVertex e u v ∈ interFaceVertices G F ↔ ∀ i, e ∉ E(F i) := by
  classical
  rw [mem_interFaceVertices_iff]
  refine ⟨fun ⟨_, h0⟩ i ↦ ?_, fun h ↦ ⟨edgeMidVertex_mem_polytopeVertices hlink, fun i ↦ ?_⟩⟩
  · have hi := h0 i; rw [subgraphEnergy_edgeMidVertex (hFG i) hlink] at hi
    split_ifs at hi with he
    · norm_num at hi
    · exact he
  · rw [subgraphEnergy_edgeMidVertex (hFG i) hlink, ite_eq_right (h i)]

theorem edgeEndVertex_mem_interFaceVertices_iff [Fintype V] [Fintype E] {G : Graph V E}
    {F : ι → Graph V E} (hFG : ∀ i, F i ≤ G) {e : E} {u v : V} (hlink : G.IsLink e u v) :
    edgeEndVertex e u v ∈ interFaceVertices G F ↔ ∀ i, u ∈ V(F i) → e ∈ E(F i) := by
  classical
  rw [mem_interFaceVertices_iff]
  refine ⟨fun ⟨_, h0⟩ i hu ↦ ?_, fun h ↦ ⟨edgeEndVertex_mem_polytopeVertices hlink, fun i ↦ ?_⟩⟩
  · have hi := h0 i; rw [subgraphEnergy_edgeEndVertex (hFG i) hlink] at hi
    by_contra he; rw [ite_eq_left ⟨he, hu⟩] at hi; norm_num at hi
  · rw [subgraphEnergy_edgeEndVertex (hFG i) hlink, ite_eq_right (fun ⟨he, hu⟩ ↦ he (h i hu))]

/-- Every intersection face $\mathcal{P}_G \cap \bigcap_i \mathcal{W}^{(F_i)}$ is the convex hull
of the polytope vertices lying on all hyperplanes $\mathcal{W}^{(F_i)} = 0$. -/
theorem polytopeFace_eq_convexHull [Fintype V] [Fintype E] {G : Graph V E} {F : ι → Graph V E}
    (hFG : ∀ i, F i ≤ G) :
    polytopeFace G F = convexHull ℝ (interFaceVertices G F) := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzP, hz0⟩
    rw [cosmologicalPolytope_def, convexHull_eq] at hzP
    rcases hzP with ⟨κ, t, w, p, hw0, hw1, hp, rfl⟩
    have hzero : ∀ j ∈ t, w j ≠ 0 → p j ∈ interFaceVertices G F := fun j hj hwj ↦ by
      refine ⟨hp j hj, fun i ↦ ?_⟩
      have hnn : ∀ m ∈ t, 0 ≤ w m * subgraphEnergy G (F i) (p m) := fun m hm ↦
        mul_nonneg (hw0 m hm) (subgraphEnergy_nonneg_of_mem_polytopeVertices (hFG i) (hp m hm))
      have hsum : ∑ m ∈ t, w m * subgraphEnergy G (F i) (p m) = 0 := by
        have hcm : t.centerMass w p = ∑ m ∈ t, w m • p m := by simp [Finset.centerMass, hw1]
        have hzi := hz0 i; rw [hcm, subgraphEnergy_eq_facetCovector, map_sum] at hzi
        simpa [subgraphEnergy_eq_facetCovector, map_smul, smul_eq_mul] using hzi
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j hj)).resolve_left hwj
    classical
    let t' := t.filter (w · ≠ 0)
    have ht'_sum : ∑ j ∈ t', w j = 1 := by
      rw [← hw1]; refine Finset.sum_subset (Finset.filter_subset _ t) fun j hj hnj ↦ ?_
      simpa [t', hj] using hnj
    have ht'_comb : t'.centerMass w p = t.centerMass w p := by
      simp only [Finset.centerMass, hw1, ht'_sum, inv_one, one_smul]
      refine Finset.sum_subset (Finset.filter_subset _ t) fun j hj hnj ↦ ?_
      have h0 : w j = 0 := by simpa [t', hj] using hnj
      simp [h0]
    rw [convexHull_eq]
    exact ⟨κ, t', w, p, fun j hj ↦ hw0 j (Finset.mem_of_mem_filter j hj), ht'_sum,
      fun j hj ↦ hzero j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.1 hj).2, ht'_comb⟩
  · refine convexHull_min (fun z hz ↦ ?_) ?_
    · rw [mem_interFaceVertices_iff] at hz; rw [mem_polytopeFace_iff, cosmologicalPolytope_def]
      exact ⟨subset_convexHull ℝ _ hz.1, hz.2⟩
    · rw [polytopeFace_def, cosmologicalPolytope_def]
      refine (convex_convexHull ℝ _).inter fun x hx y hy a b _ _ _ i ↦ ?_
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [subgraphEnergy_add, subgraphEnergy_smul, subgraphEnergy_smul, hx i, hy i]; ring

theorem scatteringFaceVertices_eq_interFaceVertices [Fintype V] [Fintype E]
    (G : Graph V E) (F : ι → Graph V E) :
    scatteringFaceVertices G F = interFaceVertices G (Sum.elim (fun _ : Unit ↦ G) F) := by
  ext z; simp only [mem_scatteringFaceVertices_iff, scatteringVertices_eq_facetVertices,
    mem_facetVertices_iff, mem_interFaceVertices_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Unique.forall_iff, and_assoc]

theorem scatteringFace_eq_polytopeFace [Fintype V] [Fintype E]
    (G : Graph V E) (F : ι → Graph V E) :
    scatteringFace G F = polytopeFace G (Sum.elim (fun _ : Unit ↦ G) F) := by
  ext z; simp only [mem_scatteringFace_iff, mem_scatteringFacet_iff, mem_polytopeFace_iff,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, Unique.forall_iff, and_assoc]

theorem scatteringFace_eq_convexHull [Fintype V] [Fintype E] {G : Graph V E} {F : ι → Graph V E}
    (hFG : ∀ i, F i ≤ G) :
    scatteringFace G F = convexHull ℝ (scatteringFaceVertices G F) := by
  rw [scatteringFace_eq_polytopeFace, scatteringFaceVertices_eq_interFaceVertices]
  exact polytopeFace_eq_convexHull (Sum.forall.2 ⟨fun _ ↦ le_rfl, hFG⟩)

theorem interFaceVertices_eq_empty_of_forall_exists_isMarked [Fintype V] [Fintype E]
    {G : Graph V E} {F : ι → Graph V E}
    (hm : ∀ z ∈ polytopeVertices G, ∃ i, IsMarked G (F i) z) :
    interFaceVertices G F = ∅ := by
  ext z; simp only [mem_interFaceVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz h0; obtain ⟨i, hi⟩ := hm z hz; rw [isMarked_iff, h0 i] at hi; exact lt_irrefl 0 hi

theorem polytopeFace_eq_empty_of_forall_exists_isMarked [Fintype V] [Fintype E]
    {G : Graph V E} {F : ι → Graph V E} (hFG : ∀ i, F i ≤ G)
    (hm : ∀ z ∈ polytopeVertices G, ∃ i, IsMarked G (F i) z) :
    polytopeFace G F = ∅ := by
  rw [polytopeFace_eq_convexHull hFG, interFaceVertices_eq_empty_of_forall_exists_isMarked hm,
    convexHull_empty]

theorem polytopeFace_eq_empty_iff [Fintype V] [Fintype E] {G : Graph V E} {F : ι → Graph V E}
    (hFG : ∀ i, F i ≤ G) :
    polytopeFace G F = ∅ ↔ interFaceVertices G F = ∅ := by
  rw [polytopeFace_eq_convexHull hFG, convexHull_eq_empty]

end FaceDefinitionsAndConvexHull

section MasterRankFormula

variable {V E ι : Type*}

/-- The set of sites belonging to at least one subgraph in the family `F`. -/
def activeSiteSet (F : ι → Graph V E) : Set V := {u : V | ∃ i, u ∈ V(F i)}

theorem activeSiteSet_def (F : ι → Graph V E) :
    activeSiteSet F = {u : V | ∃ i, u ∈ V(F i)} := by unfold activeSiteSet; rfl

@[simp]
theorem mem_activeSiteSet_iff {F : ι → Graph V E} {u : V} :
    u ∈ activeSiteSet F ↔ ∃ i, u ∈ V(F i) := by unfold activeSiteSet; rfl

/-- The subgraph whose connected components represent the lower-dimensional scattering facets in
the decomposition of $\mathcal{P}_G \cap \bigcap_i \mathcal{W}^{(F_i)}$. -/
def scatteringPieceGraph (G : Graph V E) (F : ι → Graph V E) : Graph V E :=
  (G.induce (activeSiteSet F)).restrict {e : E | (∃ i, e ∈ E(F i)) ∧
    ∀ u v, G.IsLink e u v → (∀ i, u ∈ V(F i) ↔ e ∈ E(F i)) ∧ (∀ i, v ∈ V(F i) ↔ e ∈ E(F i))}

theorem scatteringPieceGraph_def (G : Graph V E) (F : ι → Graph V E) :
    scatteringPieceGraph G F = (G.induce (activeSiteSet F)).restrict {e : E | (∃ i, e ∈ E(F i)) ∧
      ∀ u v, G.IsLink e u v →
        (∀ i, u ∈ V(F i) ↔ e ∈ E(F i)) ∧ (∀ i, v ∈ V(F i) ↔ e ∈ E(F i))} := by
  unfold scatteringPieceGraph; rfl

@[simp]
theorem scatteringPieceGraph_vertexSet (G : Graph V E) (F : ι → Graph V E) :
    V(scatteringPieceGraph G F) = activeSiteSet F := by unfold scatteringPieceGraph; rfl

theorem scatteringPieceGraph_le {G : Graph V E} {F : ι → Graph V E} (hFG : ∀ i, F i ≤ G) :
    scatteringPieceGraph G F ≤ G := by
  rw [scatteringPieceGraph_def]
  exact Graph.restrict_le.trans (Graph.induce_le fun u ⟨i, hu⟩ ↦ (hFG i).vertexSet_mono hu)

theorem scatteringPieceGraph_isLink_iff {G : Graph V E} {F : ι → Graph V E}
    (hFG : ∀ i, F i ≤ G) {e : E} {u v : V} :
    (scatteringPieceGraph G F).IsLink e u v ↔
      G.IsLink e u v ∧ (∃ i, e ∈ E(F i)) ∧
      (∀ i, u ∈ V(F i) → e ∈ E(F i)) ∧ (∀ i, v ∈ V(F i) → e ∈ E(F i)) := by
  rw [scatteringPieceGraph_def, Graph.restrict_isLink, Graph.induce_isLink]
  refine ⟨fun ⟨⟨he, hall⟩, hl, _, _⟩ ↦ ⟨hl, he, fun i hu ↦ (hall u v hl).1 i |>.1 hu,
    fun i hv ↦ (hall u v hl).2 i |>.1 hv⟩, fun ⟨hl, ⟨i₀, hi₀⟩, hu, hv⟩ ↦ ?_⟩
  have hl₀ := ((hFG i₀).isLink_iff hi₀).2 hl
  refine ⟨⟨⟨i₀, hi₀⟩, fun x y hxy ↦ ?_⟩, hl, ⟨i₀, hl₀.left_mem⟩, ⟨i₀, hl₀.right_mem⟩⟩
  have hm : ∀ i, e ∈ E(F i) → u ∈ V(F i) ∧ v ∈ V(F i) := fun i hi ↦
    ⟨(((hFG i).isLink_iff hi).2 hl).left_mem, (((hFG i).isLink_iff hi).2 hl).right_mem⟩
  rcases hl.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun i ↦ ⟨hu i, (hm i · |>.1)⟩, fun i ↦ ⟨hv i, (hm i · |>.2)⟩⟩
  · exact ⟨fun i ↦ ⟨hv i, (hm i · |>.2)⟩, fun i ↦ ⟨hu i, (hm i · |>.1)⟩⟩

/-- Cut edges of `G` with no triangle vertex lying on the intersection
$\mathcal{P}_G \cap \bigcap_i \mathcal{W}^{(F_i)}$. -/
def unattachedCutEdges [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) : Set E :=
  {e ∈ E(G) | ¬ ∃ u v, G.IsLink e u v ∧ (edgeMidVertex e u v ∈ interFaceVertices G F ∨
    edgeEndVertex e u v ∈ interFaceVertices G F ∨ edgeEndVertex e v u ∈ interFaceVertices G F)}

theorem unattachedCutEdges_def [Fintype V] [Fintype E] (G : Graph V E) (F : ι → Graph V E) :
    unattachedCutEdges G F = {e ∈ E(G) | ¬ ∃ u v, G.IsLink e u v ∧
      (edgeMidVertex e u v ∈ interFaceVertices G F ∨
        edgeEndVertex e u v ∈ interFaceVertices G F ∨
        edgeEndVertex e v u ∈ interFaceVertices G F)} := by unfold unattachedCutEdges; rfl

@[simp]
theorem mem_unattachedCutEdges_def_iff [Fintype V] [Fintype E] {G : Graph V E}
    {F : ι → Graph V E} {e : E} :
    e ∈ unattachedCutEdges G F ↔ e ∈ E(G) ∧ ¬ ∃ u v, G.IsLink e u v ∧
      (edgeMidVertex e u v ∈ interFaceVertices G F ∨
        edgeEndVertex e u v ∈ interFaceVertices G F ∨
        edgeEndVertex e v u ∈ interFaceVertices G F) := by unfold unattachedCutEdges; rfl

/-- Combinatorial characterization of unattached cut edges: an edge `e` linking `u` and `v` has no
vertex on $\mathcal{P}_G \cap \bigcap_i \mathcal{W}^{(F_i)}$ iff `e` belongs to some `F i`, while
each endpoint `u` and `v` belongs to some `F j` not containing `e`. -/
theorem mem_unattachedCutEdges_iff [Fintype V] [Fintype E] {G : Graph V E} {F : ι → Graph V E}
    (hFG : ∀ i, F i ≤ G) {e : E} {u v : V} (hlink : G.IsLink e u v) :
    e ∈ unattachedCutEdges G F ↔
      (∃ i, e ∈ E(F i)) ∧ (∃ i, e ∉ E(F i) ∧ u ∈ V(F i)) ∧ (∃ i, e ∉ E(F i) ∧ v ∈ V(F i)) := by
  have heq : (∃ x y, G.IsLink e x y ∧ (edgeMidVertex e x y ∈ interFaceVertices G F ∨
      edgeEndVertex e x y ∈ interFaceVertices G F ∨ edgeEndVertex e y x ∈ interFaceVertices G F)) ↔
      (edgeMidVertex e u v ∈ interFaceVertices G F ∨ edgeEndVertex e u v ∈ interFaceVertices G F ∨
        edgeEndVertex e v u ∈ interFaceVertices G F) := by
    refine ⟨fun ⟨x, y, hxy, hmem⟩ ↦ ?_, fun hmem ↦ ⟨u, v, hlink, hmem⟩⟩
    rcases hlink.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmem
    · rw [edgeMidVertex_comm e v u] at hmem; tauto
  rw [mem_unattachedCutEdges_def_iff, heq, and_iff_right hlink.edge_mem,
    edgeMidVertex_mem_interFaceVertices_iff hFG hlink,
    edgeEndVertex_mem_interFaceVertices_iff hFG hlink,
    edgeEndVertex_mem_interFaceVertices_iff hFG hlink.symm]
  push Not
  exact ⟨fun ⟨h1, ⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩ ↦ ⟨h1, ⟨i, hi2, hi1⟩, ⟨j, hj2, hj1⟩⟩,
    fun ⟨h1, ⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩ ↦ ⟨h1, ⟨i, hi2, hi1⟩, ⟨j, hj2, hj1⟩⟩⟩

private noncomputable def buildSiteVal (G : Graph V E) (F : ι → Graph V E)
    (α : (scatteringPieceGraph G F).ConnectedComponent → ℝ) (s : V) : ℝ := by
  classical
  exact if hs : s ∈ V(scatteringPieceGraph G F) then
    α ((scatteringPieceGraph G F).connectedComponentOf s hs) else 0

private noncomputable def buildDualVec [Fintype V] [Fintype E] (G : Graph V E)
    (F : ι → Graph V E) (hE : E(G) = Set.univ)
    (α : (scatteringPieceGraph G F).ConnectedComponent → ℝ)
    (β : unattachedCutEdges G F → ℝ) : V ⊕ E → ℝ := by
  classical
  exact fun idx ↦ match idx with
    | Sum.inl s => buildSiteVal G F α s
    | Sum.inr e =>
      if heU : e ∈ unattachedCutEdges G F then β ⟨e, heU⟩ else
        let h := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
        let u₀ := h.choose; let v₀ := h.choose_spec.choose
        if ∀ i, e ∉ E(F i) then buildSiteVal G F α u₀ + buildSiteVal G F α v₀
        else if ∀ i, u₀ ∈ V(F i) → e ∈ E(F i) then buildSiteVal G F α v₀ - buildSiteVal G F α u₀
        else buildSiteVal G F α u₀ - buildSiteVal G F α v₀

private theorem dotLinear_buildDualVec_eq_zero [Fintype V] [Fintype E] {G : Graph V E}
    {F : ι → Graph V E} (hE : E(G) = Set.univ) (hFG : ∀ i, F i ≤ G)
    (α : (scatteringPieceGraph G F).ConnectedComponent → ℝ)
    (β : unattachedCutEdges G F → ℝ) {z : V ⊕ E → ℝ} (hz : z ∈ interFaceVertices G F) :
    dotLinear (buildDualVec G F hE α β) z = 0 := by
  classical
  have hzP := hz.1; rw [mem_polytopeVertices_iff] at hzP
  rcases hzP with ⟨e, u, v, hlink, rfl | rfl⟩
  · have hnoE := (edgeMidVertex_mem_interFaceVertices_iff hFG hlink).1 hz
    have hnotU : e ∉ unattachedCutEdges G F := fun hU ↦ hU.2 ⟨u, v, hlink, Or.inl hz⟩
    let h := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
    have hsum : buildSiteVal G F α h.choose + buildSiteVal G F α h.choose_spec.choose =
        buildSiteVal G F α u + buildSiteVal G F α v := by
      rcases hlink.eq_and_eq_or_eq_and_eq h.choose_spec.choose_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
    simp only [dotLinear_edgeMidVertex, buildDualVec, dite_eq_right hnotU, ite_eq_left hnoE]
    linarith [hsum]
  · have huE := (edgeEndVertex_mem_interFaceVertices_iff hFG hlink).1 hz
    have hnotU : e ∉ unattachedCutEdges G F := fun hU ↦ hU.2 ⟨u, v, hlink, Or.inr (Or.inl hz)⟩
    let h := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
    let u₀ := h.choose; let v₀ := h.choose_spec.choose
    have hspec : G.IsLink e u₀ v₀ := h.choose_spec.choose_spec
    by_cases hnoE : ∀ i, e ∉ E(F i)
    · have hwu : buildSiteVal G F α u = 0 := by
        unfold buildSiteVal; exact dite_eq_right fun ⟨i, hui⟩ ↦ hnoE i (huE i hui)
      have hsum : buildSiteVal G F α u₀ + buildSiteVal G F α v₀ =
          buildSiteVal G F α u + buildSiteVal G F α v := by
        rcases hlink.eq_and_eq_or_eq_and_eq hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact add_comm _ _
      simp only [dotLinear_edgeEndVertex, buildDualVec, dite_eq_right hnotU, ite_eq_left hnoE]
      linarith [hwu, hsum]
    · simp only [dotLinear_edgeEndVertex, buildDualVec, dite_eq_right hnotU, ite_eq_right hnoE]
      by_cases hu₀ : ∀ i, u₀ ∈ V(F i) → e ∈ E(F i)
      · rw [ite_eq_left hu₀]
        rcases hlink.eq_and_eq_or_eq_and_eq hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; ring
        · have hexE : ∃ i, e ∈ E(F i) := by push Not at hnoE; exact hnoE
          have hPl := (scatteringPieceGraph_isLink_iff hFG).2 ⟨hspec, hexE, hu₀, h1 ▸ huE⟩
          have hcomp := ((scatteringPieceGraph G F).connectedComponentOf_eq_connectedComponentOf_iff
            hPl.left_mem hPl.right_mem).2 hPl.reachable
          have hweq : buildSiteVal G F α u₀ = buildSiteVal G F α v₀ := by
            simp only [buildSiteVal, dite_eq_left hPl.left_mem, dite_eq_left hPl.right_mem, hcomp]
          rw [h1, h2, hweq]; ring
      · rw [ite_eq_right hu₀]
        rcases hlink.eq_and_eq_or_eq_and_eq hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h1 ▸ huE) hu₀
        · rw [h1, h2]; ring

/-- Master rank identity: for any finite multigraph `G` with no isolated sites and any family `F`
of subgraphs of `G`, the linear span of the intersection vertices has codimension equal to the
number of lower-dimensional scattering-piece components plus the number of unattached cut edges. -/
theorem finrank_span_interFaceVertices [Fintype V] [Fintype E] {G : Graph V E}
    {F : ι → Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (hFG : ∀ i, F i ≤ G) :
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G F)) +
      (scatteringPieceGraph G F).componentCount + (unattachedCutEdges G F).ncard =
      Fintype.card V + Fintype.card E := by
  classical
  have : Fintype (scatteringPieceGraph G F).ConnectedComponent := Fintype.ofFinite _
  have : Fintype (unattachedCutEdges G F) := Fintype.ofFinite _
  let repV : (scatteringPieceGraph G F).ConnectedComponent → V :=
    fun C ↦ C.property.connected.nonempty.choose
  have hrepV : ∀ C, repV C ∈ V(C.1) := fun C ↦ C.property.connected.nonempty.choose_spec
  let toDualAnn :
      (((scatteringPieceGraph G F).ConnectedComponent → ℝ) × (unattachedCutEdges G F → ℝ)) →ₗ[ℝ]
        (Submodule.span ℝ (interFaceVertices G F)).dualAnnihilator :=
    { toFun := fun p ↦ ⟨dotLinear (buildDualVec G F hE p.1 p.2),
        (Submodule.mem_dualAnnihilator _).2 fun x hx ↦ LinearMap.mem_ker.1
          ((Submodule.span_le.2 fun z hz ↦
            LinearMap.mem_ker.2 (dotLinear_buildDualVec_eq_zero hE hFG p.1 p.2 hz)) hx)⟩
      map_add' := fun p q ↦ by
        apply Subtype.ext; apply LinearMap.ext; intro x
        simp only [Submodule.coe_add, LinearMap.add_apply, dotLinear_apply,
          ← Finset.sum_add_distrib, Prod.fst_add, Prod.snd_add]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have h : buildDualVec G F hE (p.1 + q.1) (p.2 + q.2) idx =
            buildDualVec G F hE p.1 p.2 idx + buildDualVec G F hE q.1 q.2 idx := by
          cases idx <;> (simp only [buildDualVec, buildSiteVal]; split_ifs <;> simp <;> ring)
        rw [h, add_mul]
      map_smul' := fun c p ↦ by
        apply Subtype.ext; apply LinearMap.ext; intro x
        simp only [SetLike.val_smul, LinearMap.smul_apply, RingHom.id_apply, dotLinear_apply,
          smul_eq_mul, Finset.mul_sum, Prod.smul_fst, Prod.smul_snd]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have h : buildDualVec G F hE (c • p.1) (c • p.2) idx =
            c * buildDualVec G F hE p.1 p.2 idx := by
          cases idx <;> (simp only [buildDualVec, buildSiteVal]; split_ifs <;> simp <;> ring)
        rw [h, mul_assoc] }
  let fromDualAnn : (Submodule.span ℝ (interFaceVertices G F)).dualAnnihilator →
      (((scatteringPieceGraph G F).ConnectedComponent → ℝ) × (unattachedCutEdges G F → ℝ)) :=
    fun φ ↦ (fun C ↦ φ.1 (Pi.single (Sum.inl (repV C)) 1), fun e ↦ φ.1 (Pi.single (Sum.inr e.1) 1))
  have hdot_single : ∀ (W : V ⊕ E → ℝ) (idx : V ⊕ E), dotLinear W (Pi.single idx 1) = W idx := by
    intro W idx; rw [dotLinear_apply, Finset.sum_eq_single idx]
    · simp
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ idx) h
  have hleft : Function.LeftInverse fromDualAnn toDualAnn := fun ⟨α, β⟩ ↦ by
    refine Prod.ext (funext fun C ↦ ?_) (funext fun e ↦ ?_)
    · change dotLinear (buildDualVec G F hE α β) (Pi.single (Sum.inl (repV C)) 1) = α C
      have hxP := C.property.le.vertexSet_mono (hrepV C)
      rw [hdot_single]; simp only [buildDualVec, buildSiteVal, dite_eq_left hxP,
        (C.eq_connectedComponentOf (hrepV C)).symm]
    · change dotLinear (buildDualVec G F hE α β) (Pi.single (Sum.inr e.1) 1) = β e
      rw [hdot_single]; simp only [buildDualVec, dite_eq_left e.2]
  have hright : Function.RightInverse fromDualAnn toDualAnn := fun φ ↦ by
    let W : V ⊕ E → ℝ := fun idx ↦ φ.1 (Pi.single idx 1)
    have hφ_eq : ∀ y : V ⊕ E → ℝ, φ.1 y = dotLinear W y := fun y ↦ by
      have hy : y = ∑ idx : V ⊕ E, y idx • Pi.single idx (1 : ℝ) := by
        ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      conv_lhs => rw [hy, map_sum]
      simp only [dotLinear_apply, W, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hvan : ∀ z ∈ interFaceVertices G F, dotLinear W z = 0 := fun z hz ↦ by
      rw [← hφ_eq]; exact (Submodule.mem_dualAnnihilator φ.1).1 φ.2 z (Submodule.subset_span hz)
    have hwalk_eq : ∀ (C : (scatteringPieceGraph G F).ConnectedComponent) {x y : V},
        C.1.Walk x y → W (Sum.inl x) = W (Sum.inl y) := fun C x y p ↦ by
      induction p with
      | nil => rfl
      | cons _ hstep _ ih =>
        obtain ⟨hGl, _, haE, hbE⟩ := (scatteringPieceGraph_isLink_iff hFG).1
          (hstep.mono C.property.le)
        have h1 := hvan _ ((edgeEndVertex_mem_interFaceVertices_iff hFG hGl).2 haE)
        have h2 := hvan _ ((edgeEndVertex_mem_interFaceVertices_iff hFG hGl.symm).2 hbE)
        simp only [dotLinear_edgeEndVertex] at h1 h2; linarith [ih]
    have hsite_eq : ∀ s : V, buildSiteVal G F (fromDualAnn φ).1 s = W (Sum.inl s) := fun s ↦ by
      simp only [buildSiteVal]; by_cases hs : s ∈ V(scatteringPieceGraph G F)
      · rw [dite_eq_left hs]
        let C := (scatteringPieceGraph G F).connectedComponentOf s hs
        exact (C.property.connected.reachable (hrepV C)
          ((scatteringPieceGraph G F).mem_vertexSet_connectedComponentOf_self hs)).elim
          (hwalk_eq C)
      · rw [dite_eq_right hs]; obtain ⟨e, he⟩ := hnoIso s
        have hl : G.IsLink e s he.other := he.isLink_other
        have hsF : ∀ i, s ∉ V(F i) := fun i hsi ↦ hs ⟨i, hsi⟩
        have heF : ∀ i, e ∉ E(F i) := fun i hei ↦ hsF i (((hFG i).isLink_iff hei).2 hl).left_mem
        have h0 := hvan _ ((edgeMidVertex_mem_interFaceVertices_iff hFG hl).2 heF)
        have h1 := hvan _ ((edgeEndVertex_mem_interFaceVertices_iff hFG hl).2
          fun i hsi ↦ absurd hsi (hsF i))
        simp only [dotLinear_edgeMidVertex, dotLinear_edgeEndVertex] at h0 h1; linarith
    have hW_eq : buildDualVec G F hE (fromDualAnn φ).1 (fromDualAnn φ).2 = W := by
      ext (s | e)
      · exact hsite_eq s
      · simp only [buildDualVec]; by_cases heU : e ∈ unattachedCutEdges G F
        · rw [dite_eq_left heU]
        · rw [dite_eq_right heU]
          let h := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
          have hspec : G.IsLink e h.choose h.choose_spec.choose := h.choose_spec.choose_spec
          rw [hsite_eq h.choose, hsite_eq h.choose_spec.choose]
          by_cases hnoE : ∀ i, e ∉ E(F i)
          · rw [ite_eq_left hnoE]
            have h0 := hvan _ ((edgeMidVertex_mem_interFaceVertices_iff hFG hspec).2 hnoE)
            simp only [dotLinear_edgeMidVertex] at h0; linarith
          · rw [ite_eq_right hnoE]
            by_cases hu₀ : ∀ i, h.choose ∈ V(F i) → e ∈ E(F i)
            · rw [ite_eq_left hu₀]
              have h1 := hvan _ ((edgeEndVertex_mem_interFaceVertices_iff hFG hspec).2 hu₀)
              simp only [dotLinear_edgeEndVertex] at h1; linarith
            · rw [ite_eq_right hu₀]
              have hv₀ : ∀ i, h.choose_spec.choose ∈ V(F i) → e ∈ E(F i) := by
                by_contra hnv₀; apply heU; rw [mem_unattachedCutEdges_iff hFG hspec]
                push Not at hnoE hu₀ hnv₀
                rcases hu₀ with ⟨i, hi1, hi2⟩; rcases hnv₀ with ⟨j, hj1, hj2⟩
                exact ⟨hnoE, ⟨i, hi2, hi1⟩, ⟨j, hj2, hj1⟩⟩
              have h2 := hvan _ ((edgeEndVertex_mem_interFaceVertices_iff hFG hspec.symm).2 hv₀)
              simp only [dotLinear_edgeEndVertex] at h2; linarith
    apply Subtype.ext; apply LinearMap.ext; intro y
    change dotLinear (buildDualVec G F hE (fromDualAnn φ).1 (fromDualAnn φ).2) y = φ.1 y
    rw [hW_eq, ← hφ_eq]
  let equiv := LinearEquiv.ofBijective toDualAnn ⟨hleft.injective, hright.surjective⟩
  have hdim_ann :
      Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G F)).dualAnnihilator =
        (scatteringPieceGraph G F).componentCount + (unattachedCutEdges G F).ncard := by
    rw [← equiv.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      (scatteringPieceGraph G F).componentCount_def, Nat.card_eq_fintype_card,
      Set.fintypeCard_eq_ncard]
  have hquot := LinearMap.finrank_range_add_finrank_ker
    (Submodule.mkQ (Submodule.span ℝ (interFaceVertices G F)))
  rw [Submodule.range_mkQ, finrank_top, Submodule.ker_mkQ,
    (Subspace.quotEquivAnnihilator _).finrank_eq, hdim_ann,
    Module.finrank_pi, Fintype.card_sum] at hquot
  omega

/-- General codimension-$k$ outer-intersection criterion on $\mathcal{P}_G$. -/
theorem finrank_span_interFaceVertices_lt_iff [Fintype V] [Fintype E] {G : Graph V E}
    {F : ι → Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (hFG : ∀ i, F i ≤ G) {k : ℕ} (hk : k ≤ Fintype.card V + Fintype.card E) :
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G F)) <
        Fintype.card V + Fintype.card E - k ↔
      k < (scatteringPieceGraph G F).componentCount + (unattachedCutEdges G F).ncard := by
  have h := finrank_span_interFaceVertices hE hnoIso hFG; omega

/-- Master rank identity inside the scattering facet $\mathcal{S}_G$. -/
theorem finrank_span_scatteringFaceVertices [Fintype V] [Fintype E] {G : Graph V E}
    {F : ι → Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (hFG : ∀ i, F i ≤ G) :
    Module.finrank ℝ (Submodule.span ℝ (scatteringFaceVertices G F)) +
      (scatteringPieceGraph G (Sum.elim (fun _ : Unit ↦ G) F)).componentCount +
      (unattachedCutEdges G (Sum.elim (fun _ : Unit ↦ G) F)).ncard =
      Fintype.card V + Fintype.card E := by
  rw [scatteringFaceVertices_eq_interFaceVertices]
  exact finrank_span_interFaceVertices hE hnoIso (Sum.forall.2 ⟨fun _ ↦ le_rfl, hFG⟩)

/-- Codimension-$k$ outer-intersection criterion on the scattering facet $\mathcal{S}_G$. -/
theorem finrank_span_scatteringFaceVertices_lt_iff [Fintype V] [Fintype E] {G : Graph V E}
    {F : ι → Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (hFG : ∀ i, F i ≤ G) {k : ℕ} (hk : k + 1 ≤ Fintype.card V + Fintype.card E) :
    Module.finrank ℝ (Submodule.span ℝ (scatteringFaceVertices G F)) <
        Fintype.card V + Fintype.card E - (k + 1) ↔
      k + 1 < (scatteringPieceGraph G (Sum.elim (fun _ : Unit ↦ G) F)).componentCount +
        (unattachedCutEdges G (Sum.elim (fun _ : Unit ↦ G) F)).ncard := by
  have h := finrank_span_scatteringFaceVertices hE hnoIso hFG; omega

end MasterRankFormula

section ScatteringFacetsAndLoopCut

variable {V E : Type*}

private theorem reachable_iff_of_isClosedSubgraph {P H : Graph V E} (hHP : H ≤c P)
    {x y : V} (hx : x ∈ V(H)) : P.Reachable x y ↔ H.Reachable x y := by
  constructor
  · intro hp; rcases (reachable_def.1 hp).2 with ⟨w⟩; clear hp
    induction w with
    | nil => exact Reachable.refl hx
    | cons _ hs _ ih =>
      exact ((hHP.isLink_congr hx).2 hs).reachable.trans (ih ((hHP.mem_iff_of_isLink hs).1 hx))
  · intro hp; rcases (reachable_def.1 hp).2 with ⟨w⟩; clear hp
    induction w with
    | nil => exact Reachable.refl (hHP.le.vertexSet_mono hx)
    | cons _ hs _ ih => exact (hs.mono hHP.le).reachable.trans (ih hs.right_mem)

private theorem componentCount_eq_add_of_closed_partition [Finite V] {P H K : Graph V E}
    (hHP : H ≤c P) (hKP : K ≤c P) (hunion : V(P) = V(H) ∪ V(K)) (hdisj : Disjoint V(H) V(K)) :
    P.componentCount = H.componentCount + K.componentCount := by
  let f : H.ConnectedComponent ⊕ K.ConnectedComponent → P.ConnectedComponent :=
    Sum.elim (ConnectedComponent.mapOfLE hHP.le) (ConnectedComponent.mapOfLE hKP.le)
  have hmap_inj : ∀ {A : Graph V E} (hAP : A ≤c P),
      Function.Injective (ConnectedComponent.mapOfLE hAP.le) := fun {A} hAP C₁ C₂ heq ↦ by
    obtain ⟨x₁, hx₁⟩ := C₁.property.connected.nonempty
    obtain ⟨x₂, hx₂⟩ := C₂.property.connected.nonempty
    have hx₁A := C₁.property.le.vertexSet_mono hx₁; have hx₂A := C₂.property.le.vertexSet_mono hx₂
    rw [C₁.eq_connectedComponentOf hx₁, C₂.eq_connectedComponentOf hx₂] at heq ⊢
    rwa [ConnectedComponent.mapOfLE_connectedComponentOf hAP.le hx₁A,
      ConnectedComponent.mapOfLE_connectedComponentOf hAP.le hx₂A,
      P.connectedComponentOf_eq_connectedComponentOf_iff,
      reachable_iff_of_isClosedSubgraph hAP hx₁A,
      ← A.connectedComponentOf_eq_connectedComponentOf_iff hx₁A hx₂A] at heq
  have hcross : ∀ (C₁ : H.ConnectedComponent) (C₂ : K.ConnectedComponent),
      ConnectedComponent.mapOfLE hHP.le C₁ ≠ ConnectedComponent.mapOfLE hKP.le C₂ := by
    intro C₁ C₂ heq
    obtain ⟨x₁, hx₁⟩ := C₁.property.connected.nonempty
    obtain ⟨x₂, hx₂⟩ := C₂.property.connected.nonempty
    have hx₁H := C₁.property.le.vertexSet_mono hx₁; have hx₂K := C₂.property.le.vertexSet_mono hx₂
    rw [C₁.eq_connectedComponentOf hx₁, C₂.eq_connectedComponentOf hx₂,
      ConnectedComponent.mapOfLE_connectedComponentOf hHP.le hx₁H,
      ConnectedComponent.mapOfLE_connectedComponentOf hKP.le hx₂K,
      P.connectedComponentOf_eq_connectedComponentOf_iff] at heq
    exact Set.disjoint_left.1 hdisj (hHP.mem_vertexSet_of_reachable hx₁H heq) hx₂K
  have hinj : Function.Injective f := by
    rintro (C₁ | C₁) (C₂ | C₂) heq
    · exact congrArg Sum.inl (hmap_inj hHP heq)
    · exact absurd heq (hcross C₁ C₂)
    · exact absurd heq.symm (hcross C₂ C₁)
    · exact congrArg Sum.inr (hmap_inj hKP heq)
  have hsurj : Function.Surjective f := fun D ↦ by
    obtain ⟨x, hxD⟩ := D.property.connected.nonempty
    have hxP : x ∈ V(P) := D.property.le.vertexSet_mono hxD; rw [hunion] at hxP
    rcases hxP with hxH | hxK
    · exact ⟨Sum.inl (H.connectedComponentOf x hxH), by
        dsimp [f]; rw [ConnectedComponent.mapOfLE_connectedComponentOf hHP.le hxH,
          ← D.eq_connectedComponentOf hxD]⟩
    · exact ⟨Sum.inr (K.connectedComponentOf x hxK), by
        dsimp [f]; rw [ConnectedComponent.mapOfLE_connectedComponentOf hKP.le hxK,
          ← D.eq_connectedComponentOf hxD]⟩
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : Fintype K.ConnectedComponent := Fintype.ofFinite _
  have : Fintype P.ConnectedComponent := Fintype.ofFinite _
  rw [P.componentCount_def, H.componentCount_def, K.componentCount_def,
    ← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum]

private theorem nested_pair_decomposition [Fintype V] [Fintype E] {G H₁ H₂ : Graph V E}
    (hE : E(G) = Set.univ) (h21 : H₂ ≤ H₁) (h1G : H₁ ≤ G) (h2conn : H₂.Connected) :
    (scatteringPieceGraph G ![H₁, H₂]).componentCount =
        1 + (H₁.deleteVerts V(H₂)).componentCount ∧
      (unattachedCutEdges G ![H₁, H₂]).ncard = (E(H₁.induce V(H₂)) \ E(H₂)).ncard := by
  have hFG : ∀ i : Fin 2, (![H₁, H₂] : Fin 2 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h21.trans h1G]
  have hsite : activeSiteSet ![H₁, H₂] = V(H₁) := by
    ext s; simp only [mem_activeSiteSet_iff, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨fun h ↦ h.elim id (h21.vertexSet_mono ·), Or.inl⟩
  have hlink_iff : ∀ {e u v}, G.IsLink e u v →
      ((scatteringPieceGraph G ![H₁, H₂]).IsLink e u v ↔
        e ∈ E(H₁) ∧ (u ∈ V(H₂) → e ∈ E(H₂)) ∧ (v ∈ V(H₂) → e ∈ E(H₂))) := fun hl ↦ by
    rw [scatteringPieceGraph_isLink_iff hFG, and_iff_right hl]
    simp only [Fin.exists_fin_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨he, ⟨_, hu2⟩, ⟨_, hv2⟩⟩ ↦ ⟨he.elim id (h21.edgeSet_mono ·), hu2, hv2⟩,
      fun ⟨he1, hu2, hv2⟩ ↦ ⟨Or.inl he1, ⟨fun _ ↦ he1, hu2⟩, ⟨fun _ ↦ he1, hv2⟩⟩⟩
  let P := scatteringPieceGraph G ![H₁, H₂]
  have hVP : V(P) = V(H₂) ∪ V(H₁.deleteVerts V(H₂)) := by
    rw [scatteringPieceGraph_vertexSet, hsite, Graph.vertexSet_deleteVerts,
      Set.union_sdiff_cancel h21.vertexSet_mono]
  have hdisj : Disjoint V(H₂) V(H₁.deleteVerts V(H₂)) := by
    rw [Graph.vertexSet_deleteVerts]; exact disjoint_sdiff_self_right
  have hH₂P : H₂ ≤c P := by
    refine Graph.IsClosedSubgraph.mk' ⟨hVP ▸ Set.subset_union_left, fun e x y hl ↦ ?_⟩
      fun e x ⟨y, hPl⟩ hx ↦
        ((hlink_iff (scatteringPieceGraph_isLink_iff hFG |>.1 hPl).1).1 hPl).2.1 hx
    exact (hlink_iff ((hl.mono h21).mono h1G)).2 ⟨(hl.mono h21).edge_mem,
      fun _ ↦ hl.edge_mem, fun _ ↦ hl.edge_mem⟩
  have hDelP : H₁.deleteVerts V(H₂) ≤c P := by
    refine Graph.IsClosedSubgraph.mk' ⟨hVP ▸ Set.subset_union_right, fun e x y hl ↦ ?_⟩
      fun e x ⟨y, hPl⟩ hx ↦ ?_
    · rw [Graph.deleteVerts_isLink] at hl
      exact (hlink_iff (hl.1.mono h1G)).2 ⟨hl.1.edge_mem,
        fun hx2 ↦ absurd hx2 hl.2.1, fun hy2 ↦ absurd hy2 hl.2.2⟩
    · rw [Graph.vertexSet_deleteVerts] at hx
      have hGl := (scatteringPieceGraph_isLink_iff hFG).1 hPl |>.1
      obtain ⟨he1, _, hy2⟩ := (hlink_iff hGl).1 hPl
      have hl₁ := (h1G.isLink_iff he1).2 hGl
      rw [Graph.edgeSet_deleteVerts]
      exact ⟨x, y, hl₁, hx.2, fun hy ↦ hx.2 (((h21.isLink_iff (hy2 hy)).2 hl₁).left_mem)⟩
  have hcut : unattachedCutEdges G ![H₁, H₂] = E(H₁.induce V(H₂)) \ E(H₂) := by
    ext e; obtain ⟨u, v, hl⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
    rw [mem_unattachedCutEdges_iff hFG hl, Set.mem_sdiff, Graph.edgeSet_induce]
    simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun ⟨he, hu, hv⟩ ↦ ?_, fun ⟨⟨x, y, hxy1, hx2, hy2⟩, he2⟩ ↦ ?_⟩
    · have he1 : e ∈ E(H₁) := he.elim id (h21.edgeSet_mono ·)
      exact ⟨⟨u, v, (h1G.isLink_iff he1).2 hl, (hu.resolve_left (·.1 he1)).2,
        (hv.resolve_left (·.1 he1)).2⟩, (hu.resolve_left (·.1 he1)).1⟩
    · rcases hl.eq_and_eq_or_eq_and_eq (hxy1.mono h1G) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl hxy1.edge_mem, Or.inr ⟨he2, hx2⟩, Or.inr ⟨he2, hy2⟩⟩
      · exact ⟨Or.inl hxy1.edge_mem, Or.inr ⟨he2, hy2⟩, Or.inr ⟨he2, hx2⟩⟩
  have hcomp := componentCount_eq_add_of_closed_partition hH₂P hDelP hVP hdisj
  rw [Graph.componentCount_eq_one_iff.2 h2conn] at hcomp
  exact ⟨hcomp, congrArg Set.ncard hcut⟩

/-- Exact characterization of subgraphs `H ≤ G` defining codimension-1 facets of the scattering
facet $\mathcal{S}_G$: either `H` is spanning with a single deleted edge, or `H` is a proper
induced subgraph whose vertex-deleted complement `G.deleteVerts V(H)` is connected. -/
theorem finrank_span_scatteringFaceVertices_singleton_eq [Fintype V] [Fintype E]
    {G H : Graph V E} (hconn : G.Connected) (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hne : Nonempty E) (hHG : H ≤ G) (hHconn : H.Connected) :
    Module.finrank ℝ (Submodule.span ℝ (scatteringFaceVertices G (fun _ : Unit ↦ H))) + 2 =
        Fintype.card V + Fintype.card E ↔
      (V(H) = Set.univ ∧ (E(G) \ E(H)).ncard = 1) ∨
        (V(H) ≠ Set.univ ∧ H = G.induce V(H) ∧ (G.deleteVerts V(H)).Connected) := by
  have hGH : scatteringFaceVertices G (fun _ : Unit ↦ H) = interFaceVertices G ![G, H] := by
    ext z; simp [scatteringVertices_eq_facetVertices, Fin.forall_fin_two, and_assoc]
  have hFG : ∀ i : Fin 2, (![G, H] : Fin 2 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [hHG]
  have hrank := finrank_span_interFaceVertices hE
    (exists_inc_of_connected_of_nonempty_edge hconn hV hE hne) hFG
  have ⟨hcomp, hncard⟩ := nested_pair_decomposition hE hHG le_rfl hHconn
  rw [hGH]
  have hsum_iff : Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G ![G, H])) + 2 =
      Fintype.card V + Fintype.card E ↔
      (G.deleteVerts V(H)).componentCount + (E(G.induce V(H)) \ E(H)).ncard = 1 := by omega
  rw [hsum_iff]; by_cases hVH : V(H) = Set.univ
  · have hdel0 : (G.deleteVerts V(H)).componentCount = 0 := by
      rw [Graph.componentCount_eq_zero_iff, Graph.vertexSet_deleteVerts, hV, hVH, Set.sdiff_self]
    have hind : G.induce V(H) = G := by rw [hVH, ← hV, Graph.induce_vertexSet]
    rw [hdel0, hind, zero_add]
    exact ⟨fun h ↦ Or.inl ⟨hVH, h⟩, fun h ↦ h.elim And.right (fun h' ↦ absurd hVH h'.1)⟩
  · have hdel_ne : V(G.deleteVerts V(H)) ≠ ∅ := by
      rw [Graph.vertexSet_deleteVerts, hV, ne_eq, Set.sdiff_eq_empty, Set.univ_subset_iff]
      exact hVH
    have hdel_pos : (G.deleteVerts V(H)).componentCount ≠ 0 :=
      mt Graph.componentCount_eq_zero_iff.1 hdel_ne
    have hind_iff : (E(G.induce V(H)) \ E(H)).ncard = 0 ↔ H = G.induce V(H) := by
      rw [Set.ncard_eq_zero, Set.sdiff_eq_empty]
      have hle : H ≤ G.induce V(H) := ⟨le_rfl, fun _ _ _ h ↦ ⟨h.mono hHG, h.left_mem, h.right_mem⟩⟩
      exact ⟨fun hs ↦ (Graph.Compatible.of_le hle).ext rfl
        (Set.Subset.antisymm hle.edgeSet_mono hs), fun heq ↦ heq ▸ le_rfl⟩
    have hconn_iff := (G.deleteVerts V(H)).componentCount_eq_one_iff
    refine ⟨fun h ↦ Or.inr ⟨hVH, hind_iff.1 (by omega), hconn_iff.1 (by omega)⟩, fun h ↦ ?_⟩
    rcases h with ⟨h1, _⟩ | ⟨_, h2, h3⟩
    · exact absurd h1 hVH
    · have hc0 := hind_iff.2 h2; have hc1 := hconn_iff.2 h3; omega

/-- The edges of `G` outside `E(H)` that have at least one endpoint in `V(H)`. -/
def departingEdges (G H : Graph V E) : Set E := {e ∈ E(G) \ E(H) | ∃ u ∈ V(H), G.Inc e u}

theorem departingEdges_def (G H : Graph V E) :
    departingEdges G H = {e ∈ E(G) \ E(H) | ∃ u ∈ V(H), G.Inc e u} := by
  unfold departingEdges; rfl

@[simp]
theorem mem_departingEdges_iff {G H : Graph V E} {e : E} :
    e ∈ departingEdges G H ↔ (e ∈ E(G) ∧ e ∉ E(H)) ∧ ∃ u ∈ V(H), G.Inc e u := by
  unfold departingEdges; rfl

/-- General loop-cut identity for a connected subgraph `H ≤ G` of a connected finite multigraph
`G`. -/
theorem ncard_departingEdges_add_cyclomaticNumber_general [Finite V] [Finite E]
    {G H : Graph V E} (hconn : G.Connected) (hHG : H ≤ G) (hHconn : H.Connected) :
    (departingEdges G H).ncard + H.cyclomaticNumber + (G.deleteVerts V(H)).cyclomaticNumber =
      G.cyclomaticNumber + (G.deleteVerts V(H)).componentCount := by
  have hV_part : V(G).ncard = V(H).ncard + V(G.deleteVerts V(H)).ncard := by
    have hu : V(H) ∪ V(G.deleteVerts V(H)) = V(G) := by
      rw [Graph.vertexSet_deleteVerts, Set.union_sdiff_cancel hHG.vertexSet_mono]
    rw [← hu, Set.ncard_union_eq]; rw [Graph.vertexSet_deleteVerts]; exact disjoint_sdiff_self_right
  have hE_part :
      E(G).ncard = E(H).ncard + E(G.deleteVerts V(H)).ncard + (departingEdges G H).ncard := by
    have hunion : E(H) ∪ E(G.deleteVerts V(H)) ∪ departingEdges G H = E(G) := by
      ext e; simp only [Set.mem_union, Graph.edgeSet_deleteVerts, Set.mem_ofPred_eq,
        mem_departingEdges_iff]
      refine ⟨fun h ↦ h.elim (·.elim (hHG.edgeSet_mono ·) fun ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem)
        (·.1.1), fun heG ↦ ?_⟩
      by_cases heH : e ∈ E(H)
      · exact Or.inl (Or.inl heH)
      · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
        by_cases hx : x ∈ V(H)
        · exact Or.inr ⟨⟨heG, heH⟩, x, hx, hxy.inc_left⟩
        · by_cases hy : y ∈ V(H)
          · exact Or.inr ⟨⟨heG, heH⟩, y, hy, hxy.inc_right⟩
          · exact Or.inl (Or.inr ⟨x, y, hxy, hx, hy⟩)
    have hd1 : Disjoint E(H) E(G.deleteVerts V(H)) := by
      rw [Graph.edgeSet_deleteVerts, Set.disjoint_left]
      rintro e heH ⟨x, y, hxy, hx, _⟩; exact hx (((hHG.isLink_iff heH).2 hxy).left_mem)
    have hd2 : Disjoint (E(H) ∪ E(G.deleteVerts V(H))) (departingEdges G H) := by
      rw [Graph.edgeSet_deleteVerts, Set.disjoint_left]
      rintro e (heH | ⟨x, y, hxy, hx, hy⟩) ⟨⟨_, hneH⟩, u, huH, hinc⟩
      · exact hneH heH
      · exact (hinc.eq_or_eq_of_isLink hxy).elim (fun h ↦ hx (h ▸ huH)) (fun h ↦ hy (h ▸ huH))
    rw [← hunion, Set.ncard_union_eq hd2, Set.ncard_union_eq hd1]
  have hcycG := G.ncard_vertexSet_add_cyclomaticNumber
  have hcycH := H.ncard_vertexSet_add_cyclomaticNumber
  have hcycK := (G.deleteVerts V(H)).ncard_vertexSet_add_cyclomaticNumber
  rw [Graph.componentCount_eq_one_iff.2 hconn] at hcycG
  rw [Graph.componentCount_eq_one_iff.2 hHconn] at hcycH; omega

/-- Loop-cut identity when `(G.deleteVerts V(H)).Connected`: the number of cut edges departing from
`H` plus the loop numbers of `H` and `G \ V(H)` equals `G.cyclomaticNumber + 1`. -/
theorem ncard_departingEdges_add_cyclomaticNumber [Finite V] [Finite E] {G H : Graph V E}
    (hconn : G.Connected) (hHG : H ≤ G) (hHconn : H.Connected)
    (hKconn : (G.deleteVerts V(H)).Connected) :
    (departingEdges G H).ncard + H.cyclomaticNumber + (G.deleteVerts V(H)).cyclomaticNumber =
      G.cyclomaticNumber + 1 := by
  rw [ncard_departingEdges_add_cyclomaticNumber_general hconn hHG hHconn,
    Graph.componentCount_eq_one_iff.2 hKconn]

/-- Sharp loop-cut bounds: for a proper connected subgraph `H ≤ G` with `V(H) ⊂ V(G)` and
`(G.deleteVerts V(H)).Connected`, `1 ≤ (departingEdges G H).ncard ≤ G.cyclomaticNumber + 1`. -/
theorem ncard_departingEdges_bounds [Finite V] [Finite E] {G H : Graph V E}
    (hconn : G.Connected) (hHG : H ≤ G) (hHconn : H.Connected)
    (hssub : V(H) ⊂ V(G)) (hKconn : (G.deleteVerts V(H)).Connected) :
    1 ≤ (departingEdges G H).ncard ∧ (departingEdges G H).ncard ≤ G.cyclomaticNumber + 1 := by
  have hid := ncard_departingEdges_add_cyclomaticNumber hconn hHG hHconn hKconn
  refine ⟨?_, by omega⟩
  rw [Nat.one_le_iff_ne_zero, ne_eq, Set.ncard_eq_zero]; intro hemp
  obtain ⟨u, hu⟩ := hHconn.nonempty; obtain ⟨v, hvG, hvH⟩ := Set.exists_of_ssubset hssub
  have hclosed : H ≤c G := Graph.IsClosedSubgraph.mk' hHG fun e x hinc hx ↦ by
    by_contra heH
    have hmem : e ∈ departingEdges G H := ⟨⟨hinc.edge_mem, heH⟩, x, hx, hinc⟩
    rw [hemp] at hmem; exact hmem
  exact hvH (hclosed.mem_vertexSet_of_reachable hu (hconn.reachable (hHG.vertexSet_mono hu) hvG))

/-- Nested codimension-2 outer-intersection criterion: if `H₂ ≤ H₁ ≤ G` are connected subgraphs
with `H₁.cyclomaticNumber + 1 < (departingEdges H₁ H₂).ncard`, then
$\mathcal{P}_G \cap \mathcal{W}^{(H_1)} \cap \mathcal{W}^{(H_2)}$ has codimension at least `3`. -/
theorem finrank_span_interFaceVertices_nested_le [Fintype V] [Fintype E] {G H₁ H₂ : Graph V E}
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (h21 : H₂ ≤ H₁) (h1G : H₁ ≤ G) (h1conn : H₁.Connected) (h2conn : H₂.Connected)
    (hcut_gt : H₁.cyclomaticNumber + 1 < (departingEdges H₁ H₂).ncard) :
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G ![H₁, H₂])) + 3 ≤
      Fintype.card V + Fintype.card E := by
  have hFG : ∀ i : Fin 2, (![H₁, H₂] : Fin 2 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h21.trans h1G]
  have ⟨hcomp, _⟩ := nested_pair_decomposition hE h21 h1G h2conn
  have hrank := finrank_span_interFaceVertices hE hnoIso hFG
  have hcyc := ncard_departingEdges_add_cyclomaticNumber_general h1conn h21 h2conn
  omega

end ScatteringFacetsAndLoopCut

section SteinmannAndHigherCodimension

variable {V E ι : Type*}

private theorem mem_iff_of_reachable_scatteringPieceGraph {G : Graph V E} {F : ι → Graph V E}
    (hFG : ∀ i, F i ≤ G) {u v : V} (hreach : (scatteringPieceGraph G F).Reachable u v) (i : ι) :
    u ∈ V(F i) ↔ v ∈ V(F i) := by
  rcases (reachable_def.1 hreach).2 with ⟨w⟩; clear hreach
  induction w with
  | nil => exact Iff.rfl
  | cons _ hstep _ ih =>
    obtain ⟨hGl, _, hxE, hyE⟩ := (scatteringPieceGraph_isLink_iff hFG).1 hstep
    exact ⟨fun hxi ↦ ih.1 (((hFG i).isLink_iff (hxE i hxi)).2 hGl).right_mem,
      fun hzi ↦ (((hFG i).isLink_iff (hyE i (ih.2 hzi))).2 hGl).left_mem⟩

private theorem le_componentCount_scatteringPieceGraph_of_profiles [Finite V] {G : Graph V E}
    {F : ι → Graph V E} (hFG : ∀ i, F i ≤ G) {m : ℕ} (u : Fin m → V)
    (hact : ∀ r, u r ∈ activeSiteSet F)
    (hsep : ∀ r s, (∀ i, u r ∈ V(F i) ↔ u s ∈ V(F i)) → r = s) :
    m ≤ (scatteringPieceGraph G F).componentCount := by
  have : Fintype (scatteringPieceGraph G F).ConnectedComponent := Fintype.ofFinite _
  let g : Fin m → (scatteringPieceGraph G F).ConnectedComponent :=
    fun r ↦ (scatteringPieceGraph G F).connectedComponentOf (u r) (hact r)
  rw [(scatteringPieceGraph G F).componentCount_def, Nat.card_eq_fintype_card,
    ← Fintype.card_fin m]
  exact Fintype.card_le_of_injective g fun r s hrs ↦ hsep r s
    (mem_iff_of_reachable_scatteringPieceGraph hFG
      (((scatteringPieceGraph G F).connectedComponentOf_eq_connectedComponentOf_iff
        (hact r) (hact s)).1 hrs))

/-- Two subgraphs `H₁, H₂` of `G` are partially overlapping when all four Venn regions inside
`V(G)` are nonempty. -/
def PartiallyOverlapping (G H₁ H₂ : Graph V E) : Prop :=
  (V(H₁) ∩ V(H₂)).Nonempty ∧ (V(H₁) \ V(H₂)).Nonempty ∧
    (V(H₂) \ V(H₁)).Nonempty ∧ (V(G) \ (V(H₁) ∪ V(H₂))).Nonempty

@[simp]
theorem partiallyOverlapping_iff {G H₁ H₂ : Graph V E} :
    PartiallyOverlapping G H₁ H₂ ↔
      (V(H₁) ∩ V(H₂)).Nonempty ∧ (V(H₁) \ V(H₂)).Nonempty ∧
        (V(H₂) \ V(H₁)).Nonempty ∧ (V(G) \ (V(H₁) ∪ V(H₂))).Nonempty := by
  unfold PartiallyOverlapping; rfl

/-- Whenever `V(H₁) ∩ V(H₂)`, `V(H₁) \ V(H₂)`, and `V(H₂) \ V(H₁)` are all nonempty, the
scattering-piece graph of `![H₁, H₂]` has at least `3` connected components. -/
theorem three_le_componentCount_of_three_nonempty_regions [Finite V] {G H₁ H₂ : Graph V E}
    (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (h12 : (V(H₁) ∩ V(H₂)).Nonempty)
    (h1 : (V(H₁) \ V(H₂)).Nonempty) (h2 : (V(H₂) \ V(H₁)).Nonempty) :
    3 ≤ (scatteringPieceGraph G ![H₁, H₂]).componentCount := by
  obtain ⟨x₀, hx₀1, hx₀2⟩ := h12; obtain ⟨x₁, hx₁1, hx₁2⟩ := h1; obtain ⟨x₂, hx₂2, hx₂1⟩ := h2
  have hFG : ∀ i : Fin 2, (![H₁, H₂] : Fin 2 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h2G]
  refine le_componentCount_scatteringPieceGraph_of_profiles hFG ![x₀, x₁, x₂]
    (fun r ↦ by fin_cases r <;> simp [Fin.exists_fin_two, hx₀1, hx₁1, hx₂2]) fun r s hall ↦ ?_
  have h0 := hall 0; have h1 := hall 1; fin_cases r <;> fin_cases s <;> simp_all

/-- Codimension-2 Steinmann vanishing criterion on $\mathcal{P}_G$: if `V(H₁) ∩ V(H₂)`,
`V(H₁) \ V(H₂)`, and `V(H₂) \ V(H₁)` are nonempty, then $\mathcal{P}_G \cap \mathcal{W}^{(H_1)}
\cap \mathcal{W}^{(H_2)}$ has linear span dimension at most `|V| + |E| - 3`. -/
theorem finrank_span_interFaceVertices_pair_add_three_le [Fintype V] [Fintype E]
    {G H₁ H₂ : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (h12 : (V(H₁) ∩ V(H₂)).Nonempty)
    (h1 : (V(H₁) \ V(H₂)).Nonempty) (h2 : (V(H₂) \ V(H₁)).Nonempty) :
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G ![H₁, H₂])) + 3 ≤
      Fintype.card V + Fintype.card E := by
  have hFG : ∀ i : Fin 2, (![H₁, H₂] : Fin 2 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h2G]
  have hrank := finrank_span_interFaceVertices hE hnoIso hFG
  have h3 := three_le_componentCount_of_three_nonempty_regions h1G h2G h12 h1 h2; omega

/-- Under `PartiallyOverlapping G H₁ H₂`, the scattering-facet intersection graph has at least `4`
connected components. -/
theorem four_le_componentCount_scattering_of_partiallyOverlapping [Finite V] {G H₁ H₂ : Graph V E}
    (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (hpoc : PartiallyOverlapping G H₁ H₂) :
    4 ≤ (scatteringPieceGraph G (Sum.elim (fun _ : Unit ↦ G) ![H₁, H₂])).componentCount := by
  rcases hpoc with ⟨⟨x₀, hx₀1, hx₀2⟩, ⟨x₁, hx₁1, hx₁2⟩, ⟨x₂, hx₂2, hx₂1⟩, ⟨x₃, hx₃G, hx₃u⟩⟩
  rw [Set.mem_union, not_or] at hx₃u
  have hFG : ∀ k : Unit ⊕ Fin 2, Sum.elim (fun _ : Unit ↦ G) ![H₁, H₂] k ≤ G :=
    Sum.forall.2 ⟨fun _ ↦ le_rfl, fun i ↦ by fin_cases i <;> simp [h1G, h2G]⟩
  refine le_componentCount_scatteringPieceGraph_of_profiles hFG ![x₀, x₁, x₂, x₃]
    (fun r ↦ ⟨Sum.inl (), by
      fin_cases r <;> simp [h1G.vertexSet_mono hx₀1, h1G.vertexSet_mono hx₁1,
        h2G.vertexSet_mono hx₂2, hx₃G]⟩) fun r s hall ↦ ?_
  have h0 := hall (Sum.inr 0); have h1 := hall (Sum.inr 1)
  fin_cases r <;> fin_cases s <;> simp_all

/-- Partially overlapping subgraphs never define a codimension-2 face of the scattering facet
$\mathcal{S}_G$. -/
theorem finrank_span_scatteringFaceVertices_pair_add_four_le [Fintype V] [Fintype E]
    {G H₁ H₂ : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (hpoc : PartiallyOverlapping G H₁ H₂) :
    Module.finrank ℝ (Submodule.span ℝ (scatteringFaceVertices G ![H₁, H₂])) + 4 ≤
      Fintype.card V + Fintype.card E := by
  have hFG : ∀ i : Fin 2, (![H₁, H₂] : Fin 2 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h2G]
  have hrank := finrank_span_scatteringFaceVertices hE hnoIso hFG
  have h4 := four_le_componentCount_scattering_of_partiallyOverlapping h1G h2G hpoc; omega

/-- A $k$-tuple of subgraphs `F : Fin k → Graph V E` is mutually partially overlapping when every
nonempty Venn atom `{u : V | ∀ j, u ∈ V(F j) ↔ j ∈ S}` is nonempty. -/
def MutuallyPartiallyOverlapping {k : ℕ} (F : Fin k → Graph V E) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → ∃ u : V, ∀ j : Fin k, u ∈ V(F j) ↔ j ∈ S

@[simp]
theorem mutuallyPartiallyOverlapping_iff {k : ℕ} {F : Fin k → Graph V E} :
    MutuallyPartiallyOverlapping F ↔
      ∀ S : Finset (Fin k), S.Nonempty → ∃ u : V, ∀ j : Fin k, u ∈ V(F j) ↔ j ∈ S := by
  unfold MutuallyPartiallyOverlapping; rfl

/-- For any mutually partially overlapping $k$-tuple `F : Fin k → Graph V E`, the scattering-piece
graph has at least `2 ^ k - 1` connected components. -/
theorem two_pow_sub_one_le_componentCount_of_mutuallyPartiallyOverlapping [Finite V] {k : ℕ}
    {G : Graph V E} {F : Fin k → Graph V E} (hFG : ∀ j, F j ≤ G)
    (hmpo : MutuallyPartiallyOverlapping F) :
    2 ^ k - 1 ≤ (scatteringPieceGraph G F).componentCount := by
  classical
  let A : Finset (Finset (Fin k)) := Finset.univ.erase ∅
  have hcard : Fintype.card A = 2 ^ k - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let u : Fin (Fintype.card A) → V := fun r ↦
    (hmpo (e r).1 (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase (e r).2))).choose
  have hu : ∀ r j, u r ∈ V(F j) ↔ j ∈ (e r).1 := fun r ↦
    (hmpo (e r).1 (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase (e r).2))).choose_spec
  rw [← hcard]
  refine le_componentCount_scatteringPieceGraph_of_profiles hFG u (fun r ↦ ?_) fun r s hall ↦ ?_
  · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase (e r).2)
    exact ⟨j₀, (hu r j₀).2 hj₀⟩
  · apply e.injective; apply Subtype.ext; ext j; rw [← hu r j, ← hu s j, hall j]

private theorem lt_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) : k < 2 ^ k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- Mutually partially overlapping $k$-tuples (`k ≥ 2`) never define a codimension-$k$ face of
$\mathcal{P}_G$. -/
theorem finrank_span_interFaceVertices_lt_of_mutuallyPartiallyOverlapping [Fintype V] [Fintype E]
    {k : ℕ} (hk : 2 ≤ k) {G : Graph V E} {F : Fin k → Graph V E}
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (hFG : ∀ j, F j ≤ G)
    (hmpo : MutuallyPartiallyOverlapping F) :
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G F)) <
      Fintype.card V + Fintype.card E - k := by
  have hrank := finrank_span_interFaceVertices hE hnoIso hFG
  have hcomp := two_pow_sub_one_le_componentCount_of_mutuallyPartiallyOverlapping hFG hmpo
  have hlt := lt_two_pow_sub_one hk; omega

/-- Unconditional non-degenerate witness showing `PartiallyOverlapping` and all hypotheses of
`finrank_span_scatteringFaceVertices_pair_add_four_le` are jointly satisfied on `boxGraph`. -/
theorem partiallyOverlapping_boxGraph_witness :
    let H₁ := boxGraph.induce {0, 1}
    let H₂ := boxGraph.induce {1, 2}
    E(boxGraph) = Set.univ ∧ (∀ s : Fin 4, ∃ e, boxGraph.Inc e s) ∧
      H₁ ≤ boxGraph ∧ H₂ ≤ boxGraph ∧ PartiallyOverlapping boxGraph H₁ H₂ := by
  intro H₁ H₂
  have hV : V(boxGraph) = Set.univ := boxGraph_def ▸ mkGraph_vertexSet _ _
  have hE : E(boxGraph) = Set.univ := boxGraph_def ▸ mkGraph_edgeSet _ _
  have hl0 : boxGraph.IsLink 0 0 1 := by
    rw [boxGraph_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
  have hl2 : boxGraph.IsLink 2 2 3 := by
    rw [boxGraph_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
  refine ⟨hE, fun s ↦ ?_, Graph.induce_le (hV ▸ Set.subset_univ _),
    Graph.induce_le (hV ▸ Set.subset_univ _),
    ⟨1, by simp [H₁, H₂]⟩, ⟨0, by simp [H₁, H₂]⟩, ⟨2, by simp [H₁, H₂]⟩,
    ⟨3, by simp [H₁, H₂, hV]⟩⟩
  fin_cases s
  exacts [⟨0, hl0.inc_left⟩, ⟨0, hl0.inc_right⟩, ⟨2, hl2.inc_left⟩, ⟨2, hl2.inc_right⟩]

/-- Unconditional non-degenerate witness showing `MutuallyPartiallyOverlapping` and all hypotheses
of `finrank_span_interFaceVertices_lt_of_mutuallyPartiallyOverlapping` are jointly satisfied on
`triangleGraph` (`k = 2`). -/
theorem mutuallyPartiallyOverlapping_triangleGraph_witness :
    let F : Fin 2 → Graph (Fin 3) (Fin 3) :=
      ![triangleGraph.induce {0, 1}, triangleGraph.induce {1, 2}]
    2 ≤ 2 ∧ E(triangleGraph) = Set.univ ∧ (∀ s : Fin 3, ∃ e, triangleGraph.Inc e s) ∧
      (∀ j, F j ≤ triangleGraph) ∧ MutuallyPartiallyOverlapping F := by
  intro F
  have hV : V(triangleGraph) = Set.univ := triangleGraph_def ▸ mkGraph_vertexSet _ _
  have hE : E(triangleGraph) = Set.univ := triangleGraph_def ▸ mkGraph_edgeSet _ _
  have hl0 : triangleGraph.IsLink 0 0 1 := by
    rw [triangleGraph_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
  have hl1 : triangleGraph.IsLink 1 1 2 := by
    rw [triangleGraph_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
  refine ⟨le_rfl, hE, fun s ↦ ?_, fun j ↦ ?_, fun S hS ↦ ?_⟩
  · fin_cases s
    exacts [⟨0, hl0.inc_left⟩, ⟨0, hl0.inc_right⟩, ⟨1, hl1.inc_right⟩]
  · fin_cases j <;> exact Graph.induce_le (hV ▸ Set.subset_univ _)
  · by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · refine ⟨1, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1]
    · refine ⟨0, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1]
    · refine ⟨2, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1]
    · obtain ⟨j, hj⟩ := hS; fin_cases j <;> contradiction

/-- Unconditional non-degenerate `k = 3` witness showing `MutuallyPartiallyOverlapping` and all
hypotheses of `finrank_span_interFaceVertices_lt_of_mutuallyPartiallyOverlapping` are jointly
satisfied on a connected 7-site star graph. -/
theorem mutuallyPartiallyOverlapping_three_witness :
    let G : Graph (Fin 7) (Fin 6) :=
      mkGraph (fun _ : Fin 6 ↦ (0 : Fin 7)) (fun e : Fin 6 ↦ ⟨e.1 + 1, by omega⟩)
    let F : Fin 3 → Graph (Fin 7) (Fin 6) :=
      ![G.induce {0, 1, 3, 4}, G.induce {0, 2, 3, 5}, G.induce {0, 4, 5, 6}]
    2 ≤ 3 ∧ E(G) = Set.univ ∧ (∀ s : Fin 7, ∃ e, G.Inc e s) ∧
      (∀ j, F j ≤ G) ∧ MutuallyPartiallyOverlapping F := by
  intro G F
  have hV : V(G) = Set.univ := mkGraph_vertexSet _ _
  have hE : E(G) = Set.univ := mkGraph_edgeSet _ _
  have hl (e : Fin 6) : G.IsLink e 0 ⟨e.1 + 1, by omega⟩ := by
    rw [mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
  refine ⟨by decide, hE, fun s ↦ ?_, fun j ↦ ?_, fun S hS ↦ ?_⟩
  · fin_cases s
    exacts [⟨0, (hl 0).inc_left⟩, ⟨0, (hl 0).inc_right⟩, ⟨1, (hl 1).inc_right⟩,
      ⟨2, (hl 2).inc_right⟩, ⟨3, (hl 3).inc_right⟩, ⟨4, (hl 4).inc_right⟩,
      ⟨5, (hl 5).inc_right⟩]
  · fin_cases j <;> exact Graph.induce_le (hV ▸ Set.subset_univ _)
  · by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S
    · refine ⟨0, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1, h2]
    · refine ⟨3, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1, h2]
    · refine ⟨4, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1, h2]
    · refine ⟨1, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1, h2]
    · refine ⟨5, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1, h2]
    · refine ⟨2, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1, h2]
    · refine ⟨6, fun j ↦ ?_⟩; fin_cases j <;> simp [F, h0, h1, h2]
    · obtain ⟨j, hj⟩ := hS; fin_cases j <;> contradiction

/-- Adding the intersection subgraph `H₃ = H₁ ∩ H₂` (`V(H₃) = V(H₁) ∩ V(H₂)` and
`E(H₃) = E(H₁) ∩ E(H₂)`) preserves the face vertex set. -/
theorem interFaceVertices_triple_eq_pair_of_inter [Fintype V] [Fintype E]
    {G H₁ H₂ H₃ : Graph V E} (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (h3G : H₃ ≤ G)
    (hV3 : V(H₃) = V(H₁) ∩ V(H₂)) (hE3 : E(H₃) = E(H₁) ∩ E(H₂)) :
    interFaceVertices G ![H₁, H₂, H₃] = interFaceVertices G ![H₁, H₂] := by
  have hFG3 : ∀ i : Fin 3, (![H₁, H₂, H₃] : Fin 3 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h2G, h3G]
  have hFG2 : ∀ i : Fin 2, (![H₁, H₂] : Fin 2 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h2G]
  ext z; refine ⟨fun hz ↦ ⟨hz.1, fun i ↦ ?_⟩, fun hz ↦ ?_⟩
  · fin_cases i
    · exact hz.2 0
    · exact hz.2 1
  · have hzP := hz.1; rw [mem_polytopeVertices_iff] at hzP
    rcases hzP with ⟨e, u, v, hlink, rfl | rfl⟩
    · have h2 := (edgeMidVertex_mem_interFaceVertices_iff hFG2 hlink).1 hz
      rw [edgeMidVertex_mem_interFaceVertices_iff hFG3 hlink]; intro i; fin_cases i
      · exact h2 0
      · exact h2 1
      · change e ∉ E(H₃); rw [hE3]; exact fun h ↦ h2 0 h.1
    · have h2 := (edgeEndVertex_mem_interFaceVertices_iff hFG2 hlink).1 hz
      rw [edgeEndVertex_mem_interFaceVertices_iff hFG3 hlink]; intro i; fin_cases i
      · exact h2 0
      · exact h2 1
      · change u ∈ V(H₃) → e ∈ E(H₃); rw [hV3, hE3]; exact fun ⟨hu1, hu2⟩ ↦ ⟨h2 0 hu1, h2 1 hu2⟩

private theorem four_le_componentCount_triple [Finite V] {G H₁ H₂ H₃ : Graph V E}
    (hFG : ∀ i : Fin 3, (![H₁, H₂, H₃] : Fin 3 → Graph V E) i ≤ G) (a b c d : V)
    (ha : a ∈ activeSiteSet ![H₁, H₂, H₃]) (hb : b ∈ activeSiteSet ![H₁, H₂, H₃])
    (hc : c ∈ activeSiteSet ![H₁, H₂, H₃]) (hd : d ∈ activeSiteSet ![H₁, H₂, H₃])
    (hsep : ∀ r s : Fin 4,
      (∀ i : Fin 3, (![a, b, c, d] r) ∈ V((![H₁, H₂, H₃] : Fin 3 → Graph V E) i) ↔
        (![a, b, c, d] s) ∈ V((![H₁, H₂, H₃] : Fin 3 → Graph V E) i)) → r = s) :
    4 ≤ (scatteringPieceGraph G ![H₁, H₂, H₃]).componentCount :=
  le_componentCount_scatteringPieceGraph_of_profiles hFG ![a, b, c, d]
    (fun r ↦ by fin_cases r <;> assumption) hsep

/-- Codimension-3 splitting criterion: if `(H₁, H₂)` has three nonempty active Venn regions and
`H₃` either meets `V(G) \ (V(H₁) ∪ V(H₂))` or properly splits one of the three active Venn regions,
then `![H₁, H₂, H₃]` has at least `4` scattering-piece components and linear span codimension at
least `4`. -/
theorem finrank_span_interFaceVertices_triple_add_four_le_of_split [Fintype V] [Fintype E]
    {G H₁ H₂ H₃ : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (h3G : H₃ ≤ G)
    (h12 : (V(H₁) ∩ V(H₂)).Nonempty) (h1 : (V(H₁) \ V(H₂)).Nonempty)
    (h2 : (V(H₂) \ V(H₁)).Nonempty)
    (hsplit : (V(H₃) \ (V(H₁) ∪ V(H₂))).Nonempty ∨
      ((V(H₁) ∩ V(H₂) ∩ V(H₃)).Nonempty ∧ ((V(H₁) ∩ V(H₂)) \ V(H₃)).Nonempty) ∨
      (((V(H₁) \ V(H₂)) ∩ V(H₃)).Nonempty ∧ ((V(H₁) \ V(H₂)) \ V(H₃)).Nonempty) ∨
      (((V(H₂) \ V(H₁)) ∩ V(H₃)).Nonempty ∧ ((V(H₂) \ V(H₁)) \ V(H₃)).Nonempty)) :
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G ![H₁, H₂, H₃])) + 4 ≤
      Fintype.card V + Fintype.card E := by
  have hFG : ∀ i : Fin 3, (![H₁, H₂, H₃] : Fin 3 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h2G, h3G]
  have hrank := finrank_span_interFaceVertices hE hnoIso hFG
  obtain ⟨x₀, hx₀1, hx₀2⟩ := h12; obtain ⟨x₁, hx₁1, hx₁2⟩ := h1; obtain ⟨x₂, hx₂2, hx₂1⟩ := h2
  have h4 : 4 ≤ (scatteringPieceGraph G ![H₁, H₂, H₃]).componentCount := by
    rcases hsplit with ⟨x₃, hx₃3, hx₃u⟩ | ⟨⟨y₀, ⟨hy₀1, hy₀2⟩, hy₀3⟩, ⟨z₀, ⟨hz₀1, hz₀2⟩, hz₀3⟩⟩ |
        ⟨⟨y₁, ⟨hy₁1, hy₁2⟩, hy₁3⟩, ⟨z₁, ⟨hz₁1, hz₁2⟩, hz₁3⟩⟩ |
        ⟨⟨y₂, ⟨hy₂2, hy₂1⟩, hy₂3⟩, ⟨z₂, ⟨hz₂2, hz₂1⟩, hz₂3⟩⟩
    · rw [Set.mem_union, not_or] at hx₃u
      refine four_le_componentCount_triple hFG x₀ x₁ x₂ x₃ ⟨0, hx₀1⟩ ⟨0, hx₁1⟩ ⟨1, hx₂2⟩ ⟨2, hx₃3⟩
        fun r s hall ↦ ?_
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
      fin_cases r <;> fin_cases s <;> simp_all
    · refine four_le_componentCount_triple hFG y₀ z₀ x₁ x₂ ⟨0, hy₀1⟩ ⟨0, hz₀1⟩ ⟨0, hx₁1⟩ ⟨1, hx₂2⟩
        fun r s hall ↦ ?_
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
      fin_cases r <;> fin_cases s <;> simp_all
    · refine four_le_componentCount_triple hFG x₀ y₁ z₁ x₂ ⟨0, hx₀1⟩ ⟨0, hy₁1⟩ ⟨0, hz₁1⟩ ⟨1, hx₂2⟩
        fun r s hall ↦ ?_
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
      fin_cases r <;> fin_cases s <;> simp_all
    · refine four_le_componentCount_triple hFG x₀ x₁ y₂ z₂ ⟨0, hx₀1⟩ ⟨0, hx₁1⟩ ⟨1, hy₂2⟩ ⟨1, hz₂2⟩
        fun r s hall ↦ ?_
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
      fin_cases r <;> fin_cases s <;> simp_all
  omega

/-- Shared-cut-edge membership: if `H₁, H₂ ≤ G` are vertex-disjoint and `e ∈ E(H₃)` links
`u ∈ V(H₁)` to `v ∈ V(H₂)`, then `e` is an unattached cut edge of `![H₁, H₂, H₃]`. -/
theorem mem_unattachedCutEdges_triple_of_shared_cutEdge [Fintype V] [Fintype E]
    {G H₁ H₂ H₃ : Graph V E} (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (h3G : H₃ ≤ G)
    (hdisj : Disjoint V(H₁) V(H₂)) {e : E} {u v : V} (hlink : G.IsLink e u v)
    (hu1 : u ∈ V(H₁)) (hv2 : v ∈ V(H₂)) (he3 : e ∈ E(H₃)) :
    e ∈ unattachedCutEdges G ![H₁, H₂, H₃] := by
  have hFG : ∀ i : Fin 3, (![H₁, H₂, H₃] : Fin 3 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h2G, h3G]
  rw [mem_unattachedCutEdges_iff hFG hlink]
  exact ⟨⟨2, he3⟩,
    ⟨0, fun h ↦ Set.disjoint_left.1 hdisj ((h1G.isLink_iff h).2 hlink).right_mem hv2, hu1⟩,
    ⟨1, fun h ↦ Set.disjoint_left.1 hdisj hu1 ((h2G.isLink_iff h).2 hlink).left_mem, hv2⟩⟩

/-- Shared-cut-edge codimension-3 outer intersection: if vertex-disjoint `H₁, H₂ ≤ G` share a cut
edge `e ∈ E(H₃)` and either `V(H₃) \ (V(H₁) ∪ V(H₂))` is nonempty or a second distinct cut edge
`e' ∈ E(H₃)` also links `V(H₁)` to `V(H₂)`, then the linear span of
`interFaceVertices G ![H₁, H₂, H₃]` has codimension at least `4`. -/
theorem finrank_span_interFaceVertices_triple_add_four_le_of_shared_cutEdge
    [Fintype V] [Fintype E] {G H₁ H₂ H₃ : Graph V E}
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (h3G : H₃ ≤ G)
    (hdisj : Disjoint V(H₁) V(H₂)) {e : E} {u v : V} (hlink : G.IsLink e u v)
    (hu1 : u ∈ V(H₁)) (hv2 : v ∈ V(H₂)) (he3 : e ∈ E(H₃))
    (hextra : (V(H₃) \ (V(H₁) ∪ V(H₂))).Nonempty ∨
      ∃ e' u' v', e' ≠ e ∧ G.IsLink e' u' v' ∧ u' ∈ V(H₁) ∧ v' ∈ V(H₂) ∧ e' ∈ E(H₃)) :
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G ![H₁, H₂, H₃])) + 4 ≤
      Fintype.card V + Fintype.card E := by
  have hFG : ∀ i : Fin 3, (![H₁, H₂, H₃] : Fin 3 → Graph V E) i ≤ G := fun i ↦ by
    fin_cases i <;> simp [h1G, h2G, h3G]
  have hrank := finrank_span_interFaceVertices hE hnoIso hFG
  have heU := mem_unattachedCutEdges_triple_of_shared_cutEdge h1G h2G h3G hdisj hlink hu1 hv2 he3
  have hu2 : u ∉ V(H₂) := Set.disjoint_left.1 hdisj hu1
  have hv1 : v ∉ V(H₁) := fun h ↦ Set.disjoint_left.1 hdisj h hv2
  rcases hextra with ⟨w, hw3, hwu⟩ | ⟨e', u', v', hne, hlink', hu'1, hv'2, he'3⟩
  · rw [Set.mem_union, not_or] at hwu
    have hcomp : 3 ≤ (scatteringPieceGraph G ![H₁, H₂, H₃]).componentCount := by
      refine le_componentCount_scatteringPieceGraph_of_profiles hFG ![u, v, w]
        (fun r ↦ by fin_cases r <;> simp [Fin.exists_fin_succ, hu1, hv2, hw3]) fun r s hall ↦ ?_
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
      fin_cases r <;> fin_cases s <;> simp_all
    have hUpos : 1 ≤ (unattachedCutEdges G ![H₁, H₂, H₃]).ncard := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, Set.ncard_eq_zero]
      exact Set.nonempty_iff_ne_empty.1 ⟨e, heU⟩
    omega
  · have hcomp : 2 ≤ (scatteringPieceGraph G ![H₁, H₂, H₃]).componentCount := by
      refine le_componentCount_scatteringPieceGraph_of_profiles hFG ![u, v]
        (fun r ↦ by fin_cases r <;> simp [Fin.exists_fin_succ, hu1, hv2]) fun r s hall ↦ ?_
      have h0 := hall 0; fin_cases r <;> fin_cases s <;> simp_all
    have he'U :=
      mem_unattachedCutEdges_triple_of_shared_cutEdge h1G h2G h3G hdisj hlink' hu'1 hv'2 he'3
    have hU2 : 2 ≤ (unattachedCutEdges G ![H₁, H₂, H₃]).ncard :=
      (Set.ncard_pair hne).symm.trans_le
        (Set.ncard_le_ncard fun x hx ↦ hx.elim (· ▸ he'U) (· ▸ heU))
    omega

end SteinmannAndHigherCodimension

section CanonicalFormNumerator

variable {V E : Type*}

/-- The number $\tilde{\nu}$ of connected subgraphs of `G` (equal to the number of facets of
$\mathcal{P}_G$). -/
noncomputable def connectedSubgraphCount (G : Graph V E) : ℕ :=
  {H : Graph V E | H ≤ G ∧ H.Connected}.ncard

theorem connectedSubgraphCount_def (G : Graph V E) :
    connectedSubgraphCount G = {H : Graph V E | H ≤ G ∧ H.Connected}.ncard := by
  unfold connectedSubgraphCount; rfl

/-- Every finite graph `G` with `V(G) = Set.univ` and `E(G) = Set.univ` has at least
`|V| + |E|` connected subgraphs (single-site subgraphs and single-edge subgraphs). -/
theorem card_add_card_le_connectedSubgraphCount [Fintype V] [Fintype E] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) :
    Fintype.card V + Fintype.card E ≤ connectedSubgraphCount G := by
  classical
  have hfin : {H : Graph V E | H ≤ G ∧ H.Connected}.Finite :=
    (Set.finite_univ (α := Set V × Set E)).of_injOn (f := fun H : Graph V E ↦ (V(H), E(H)))
      (fun _ _ ↦ Set.mem_univ _) fun _ h₁ _ h₂ heq ↦
        (Graph.Compatible.of_le_le h₁.1 h₂.1).ext (Prod.ext_iff.1 heq).1 (Prod.ext_iff.1 heq).2
  let g : V ⊕ E → Graph V E := fun
    | Sum.inl s => Graph.noEdge {s} E
    | Sum.inr e =>
      let h := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
      Graph.banana h.choose h.choose_spec.choose {e}
  have hg_mem : ∀ idx : V ⊕ E, g idx ∈ {H : Graph V E | H ≤ G ∧ H.Connected} := by
    rintro (s | e)
    · exact ⟨Graph.noEdge_le_iff.2 (hV ▸ Set.subset_univ _),
        Graph.connected_of_vertexSet_eq_singleton rfl⟩
    · let h := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
      refine ⟨⟨hV ▸ Set.subset_univ _, fun f x y ⟨hf, hxy⟩ ↦ ?_⟩,
        Graph.componentCount_eq_one_iff.1 (Graph.componentCount_banana (Set.singleton_nonempty e))⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Set.mem_singleton_iff.1 hf) ▸ h.choose_spec.choose_spec
      · exact (Set.mem_singleton_iff.1 hf) ▸ h.choose_spec.choose_spec.symm
  have hg_inj : Function.Injective g := by
    rintro (s₁ | e₁) (s₂ | e₂) heq
    · have hVeq := congrArg Graph.vertexSet heq; simp only [g, Graph.vertexSet_noEdge] at hVeq
      exact congrArg Sum.inl (Set.singleton_eq_singleton_iff.1 hVeq)
    · have hEeq := congrArg Graph.edgeSet heq
      simp only [g, Graph.edgeSet_noEdge, Graph.edgeSet_banana] at hEeq
      exact absurd hEeq.symm (Set.singleton_ne_empty e₂)
    · have hEeq := congrArg Graph.edgeSet heq
      simp only [g, Graph.edgeSet_noEdge, Graph.edgeSet_banana] at hEeq
      exact absurd hEeq (Set.singleton_ne_empty e₁)
    · have hEeq := congrArg Graph.edgeSet heq; simp only [g, Graph.edgeSet_banana] at hEeq
      exact congrArg Sum.inr (Set.singleton_eq_singleton_iff.1 hEeq)
  rw [connectedSubgraphCount_def, ← Fintype.card_sum, ← Nat.card_eq_fintype_card,
    ← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn g (fun x _ ↦ hg_mem x) hg_inj.injOn hfin

/-- Polynomial degree $\delta = \tilde{\nu} - (n_s + n_e)$ of the canonical-form numerator
$\mathfrak{n}_\delta(\mathcal{Y})$. -/
noncomputable def numeratorDegree [Fintype V] [Fintype E] (G : Graph V E) : ℕ :=
  connectedSubgraphCount G - (Fintype.card V + Fintype.card E)

theorem numeratorDegree_def [Fintype V] [Fintype E] (G : Graph V E) :
    numeratorDegree G = connectedSubgraphCount G - (Fintype.card V + Fintype.card E) := by
  unfold numeratorDegree; rfl

theorem numeratorDegree_add_cards [Fintype V] [Fintype E] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) :
    numeratorDegree G + (Fintype.card V + Fintype.card E) = connectedSubgraphCount G := by
  rw [numeratorDegree_def]; exact Nat.sub_add_cancel (card_add_card_le_connectedSubgraphCount hV hE)

/-- Projective parameter count $\Delta = \binom{n_s + n_e + \delta - 1}{\delta} - 1$ of the
canonical-form numerator tensor. -/
noncomputable def numeratorDOF [Fintype V] [Fintype E] (G : Graph V E) : ℕ :=
  Nat.choose (Fintype.card V + Fintype.card E + numeratorDegree G - 1) (numeratorDegree G) - 1

theorem numeratorDOF_def [Fintype V] [Fintype E] (G : Graph V E) :
    numeratorDOF G =
      Nat.choose (Fintype.card V + Fintype.card E + numeratorDegree G - 1)
        (numeratorDegree G) - 1 := by
  unfold numeratorDOF; rfl

theorem numeratorDOF_add_one [Fintype V] [Fintype E] [Nonempty V] (G : Graph V E) :
    numeratorDOF G + 1 =
      Nat.choose (Fintype.card V + Fintype.card E + numeratorDegree G - 1)
        (numeratorDegree G) := by
  rw [numeratorDOF_def]
  have hposV : 1 ≤ Fintype.card V := Fintype.card_pos
  exact Nat.sub_add_cancel (Nat.choose_pos (by omega))

end CanonicalFormNumerator

end Papers.arxiv_2112_09028

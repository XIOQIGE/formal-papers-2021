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

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_09028.Basic
public import Papers.arxiv_2112_09028.FaceIntersections
public import Papers.arxiv_2112_09028.Wavefunction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Outer Triangulations, Complementary Markings, and All-Loop OFPT Recursion

This module formalizes complementary subgraph markings, linear relations among facet covectors,
simplicial dual-cone triangulations, outer-intersection criteria for vanishing multiple residues,
and the all-loop old-fashioned perturbation theory (OFPT) edge-erasure recursion for the
wavefunction integrand, following Sections 3 and 4 of Benincasa and Torres Bobadilla
(`arXiv:2112.09028v2`, `CP_CR.tex`).

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `IsComplementaryMarking`, `polytopeFace_eq_empty_of_complementary`,
  `sum_facetVec_eq_two_of_complementary`, `sum_facetVec_eq_of_complementary`
- `IsScatteringComplementaryMarking`, `sum_facetVec_eq_two_add_smul_of_scatteringComplementary`,
  `ofptOuterFamily`, `singleSiteSubgraphs`, `coEdgeSubgraphs`, and `triangleGraph` markings
- `simplicialCone_subset_dualCone`, `simplicialCone_disjoint_of_separating`,
  `canonicalFunction_eq_sum_simplicialCones`, `canonicalFunction_eq_sum_outerTriangulation`
- `finrank_span_polytopeFace_lt_two_of_steinmann`,
  `finrank_span_polytopeFace_lt_of_mutuallyPartiallyOverlapping`
- `edgeErasedWeights`, `edgeDeletedGraph`, `subgraphEnergy_edgeDeletedGraph_edgeErasedWeights`,
  `wavefunctionIntegrand_eq_prod_noEdge`, `wavefunctionIntegrand_eq_prod_components`,
  `wavefunctionIntegrand_ofpt_step`

## Source correspondence

- `CP_CR.tex:783-826, 1944-1951`, `eq:cfOFPT` (all-loop OFPT edge-erasure recursion)
- `CP_CR.tex:840-857, 1379-1415`, `eq:slr`, `eq:trsc` (Steinmann and higher-codimension cuts)
- `CP_CR.tex:1464-1473, 1925-1940`, `eq:CFt`, `eq:lr0`, `eq:cfg`, `eq:MRCt` (outer triangulations)
- `CP_CR.tex:2267-2276, 2850-2864`, `fig:Zeros`, `fig:ZerosSg` (scattering complementary markings)
-/

public section

namespace Papers.arxiv_2112_09028

open Filter Function Graph MeasureTheory
open scoped Matrix

section ComplementaryMarkings

variable {V E κ : Type*}

/-- A finite family `F` of connected subgraphs of `G` forms a complementary marking when every
vertex of the cosmological polytope $\mathcal{P}_G$ is marked by a unique member of `F`
(`CP_CR.tex:1473`). -/
def IsComplementaryMarking [Fintype V] [Fintype E]
    (G : Graph V E) (F : κ → Graph V E) : Prop :=
  (∀ i, F i ≤ G ∧ (F i).Connected) ∧ ∀ z ∈ polytopeVertices G, ∃! i, IsMarked G (F i) z

theorem isComplementaryMarking_def [Fintype V] [Fintype E]
    (G : Graph V E) (F : κ → Graph V E) :
    IsComplementaryMarking G F ↔
      (∀ i, F i ≤ G ∧ (F i).Connected) ∧ ∀ z ∈ polytopeVertices G, ∃! i, IsMarked G (F i) z :=
  Iff.rfl

theorem interFaceVertices_eq_empty_of_complementary [Fintype V] [Fintype E]
    {G : Graph V E} {F : κ → Graph V E} (hF : IsComplementaryMarking G F) :
    interFaceVertices G F = ∅ :=
  interFaceVertices_eq_empty_of_forall_exists_isMarked fun z hz ↦ (hF.2 z hz).exists

theorem polytopeFace_eq_empty_of_complementary [Fintype V] [Fintype E]
    {G : Graph V E} {F : κ → Graph V E} (hF : IsComplementaryMarking G F) :
    polytopeFace G F = ∅ :=
  polytopeFace_eq_empty_of_forall_exists_isMarked (fun i ↦ (hF.1 i).1)
    fun z hz ↦ (hF.2 z hz).exists

private theorem dotLinear_sum_facetVec_sub_two_eq_zero [Fintype V] [Fintype E] {κ : Type*}
    [Fintype κ] {G : Graph V E} {F : κ → Graph V E} (hFG : ∀ i, F i ≤ G)
    {z : V ⊕ E → ℝ} (hz : z ∈ polytopeVertices G) (huniq : ∃! i, IsMarked G (F i) z) :
    dotLinear (∑ i, facetVec G (F i) - (2 : ℝ) • 1) z = 0 := by
  obtain ⟨i₀, hi₀, huniq'⟩ := huniq
  have hsum_F : dotLinear (∑ i, facetVec G (F i)) z = 2 := by
    have hdot : dotLinear (∑ i, facetVec G (F i)) z = ∑ i, subgraphEnergy G (F i) z := by
      simp only [dotLinear_apply, Finset.sum_apply, Finset.sum_mul, subgraphEnergy_def]
      exact Finset.sum_comm
    rw [hdot, Finset.sum_eq_single i₀
      (fun i _ hne ↦ subgraphEnergy_eq_zero_of_not_isMarked (hFG i) hz fun h ↦ hne (huniq' i h))
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    exact subgraphEnergy_eq_two_of_isMarked (hFG i₀) hz hi₀
  simp only [dotLinear_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, ← Finset.mul_sum,
    mem_unitSumHyperplane_iff.1 (polytopeVertices_subset_unitSumHyperplane G hz)] at hsum_F ⊢
  linarith

/-- The dual facet vectors of any complementary marking sum to `(2 : ℝ) • 1` on `V ⊕ E → ℝ`. -/
theorem sum_facetVec_eq_two_of_complementary [Fintype V] [Fintype E] [Fintype κ]
    {G : Graph V E} {F : κ → Graph V E} (hE : E(G) = Set.univ)
    (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (hF : IsComplementaryMarking G F) :
    ∑ i, facetVec G (F i) = (2 : ℝ) • 1 := by
  classical
  ext idx
  have hsingle : dotLinear (∑ i, facetVec G (F i) - (2 : ℝ) • 1) (Pi.single idx 1) = 0 :=
    LinearMap.mem_ker.1 ((Submodule.span_le.2 fun z hz ↦ LinearMap.mem_ker.2
      (dotLinear_sum_facetVec_sub_two_eq_zero (fun i ↦ (hF.1 i).1) hz (hF.2 z hz)))
      (span_polytopeVertices_eq_top G hE hnoIso ▸ Submodule.mem_top))
  rw [dotLinear_apply, Finset.sum_eq_single idx (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
    (fun h ↦ absurd (Finset.mem_univ idx) h)] at hsingle
  simpa [sub_eq_zero] using hsingle

/-- Linear relation between two complementary markings (`eq:lr0`, `CP_CR.tex:1927`). -/
theorem sum_facetVec_eq_of_complementary [Fintype V] [Fintype E] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] {G : Graph V E} {F₁ : κ₁ → Graph V E} {F₂ : κ₂ → Graph V E}
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (hF₁ : IsComplementaryMarking G F₁) (hF₂ : IsComplementaryMarking G F₂) :
    ∑ i, facetVec G (F₁ i) = ∑ j, facetVec G (F₂ j) :=
  (sum_facetVec_eq_two_of_complementary hE hnoIso hF₁).trans
    (sum_facetVec_eq_two_of_complementary hE hnoIso hF₂).symm

end ComplementaryMarkings

section ScatteringComplementaryAndExamples

variable {V E κ : Type*}

/-- A finite family `F` of proper connected subgraphs of `G` forms a scattering complementary
marking when every vertex of the scattering facet $\mathcal{S}_G$ is marked by a unique member
of `F` (`CP_CR.tex:2267-2276`). -/
def IsScatteringComplementaryMarking [Fintype V] [Fintype E]
    (G : Graph V E) (F : κ → Graph V E) : Prop :=
  (∀ i, F i ≤ G ∧ (F i).Connected ∧ F i ≠ G) ∧
    ∀ z ∈ scatteringVertices G, ∃! i, IsMarked G (F i) z

theorem isScatteringComplementaryMarking_def [Fintype V] [Fintype E]
    (G : Graph V E) (F : κ → Graph V E) :
    IsScatteringComplementaryMarking G F ↔
      (∀ i, F i ≤ G ∧ (F i).Connected ∧ F i ≠ G) ∧
        ∀ z ∈ scatteringVertices G, ∃! i, IsMarked G (F i) z :=
  Iff.rfl

theorem scatteringFaceVertices_eq_empty_of_scatteringComplementary [Fintype V] [Fintype E]
    {G : Graph V E} {F : κ → Graph V E} (hF : IsScatteringComplementaryMarking G F) :
    scatteringFaceVertices G F = ∅ := by
  ext z; simp only [mem_scatteringFaceVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz h0; obtain ⟨i, hi, _⟩ := hF.2 z hz; rw [isMarked_iff, h0 i] at hi; exact lt_irrefl 0 hi

theorem scatteringFace_eq_empty_of_scatteringComplementary [Fintype V] [Fintype E]
    {G : Graph V E} {F : κ → Graph V E} (hF : IsScatteringComplementaryMarking G F) :
    scatteringFace G F = ∅ := by
  rw [scatteringFace_eq_convexHull (fun i ↦ (hF.1 i).1),
    scatteringFaceVertices_eq_empty_of_scatteringComplementary hF, convexHull_empty]

/-- The dual facet vectors of any scattering complementary marking equal `(2 : ℝ) • 1` modulo a
scalar multiple of `facetVec G G` (`CP_CR.tex:2267-2276`). -/
theorem sum_facetVec_eq_two_add_smul_of_scatteringComplementary [Fintype V] [Fintype E] [Fintype κ]
    {G : Graph V E} {F : κ → Graph V E} (hE : E(G) = Set.univ)
    (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (hconn : G.Connected)
    (hF : IsScatteringComplementaryMarking G F) :
    ∃ c : ℝ, ∑ i, facetVec G (F i) = (2 : ℝ) • 1 + c • facetVec G G := by
  obtain ⟨c, hc⟩ := eq_smul_facetVec_of_vanish_on_facetVertices hE hnoIso le_rfl hconn
    (fun z hz ↦ dotLinear_sum_facetVec_sub_two_eq_zero (fun i ↦ (hF.1 i).1)
      (mem_facetVertices_iff.1 hz).1 (hF.2 z ((scatteringVertices_eq_facetVertices G).symm ▸ hz)))
  refine ⟨c, ?_⟩; ext idx; have hidx := congrFun hc idx
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hidx ⊢; linarith

/-- The canonical OFPT complementary marking family `{G} ∪ {noEdge {s} | s ∈ V}`
(`CP_CR.tex:1944`). -/
def ofptOuterFamily (G : Graph V E) : Unit ⊕ V → Graph V E
  | Sum.inl () => G
  | Sum.inr s => Graph.noEdge {s} E

@[simp] theorem ofptOuterFamily_inl (G : Graph V E) : ofptOuterFamily G (Sum.inl ()) = G := by
  unfold ofptOuterFamily; rfl
@[simp] theorem ofptOuterFamily_inr (G : Graph V E) (s : V) :
    ofptOuterFamily G (Sum.inr s) = Graph.noEdge {s} E := by
  unfold ofptOuterFamily; rfl

theorem isComplementaryMarking_ofptOuterFamily [Fintype V] [Fintype E] {G : Graph V E}
    (hconn : G.Connected) (hV : V(G) = Set.univ) :
    IsComplementaryMarking G (ofptOuterFamily G) := by
  have hsub : ∀ s : V, Graph.noEdge {s} E ≤ G := fun _ ↦
    Graph.noEdge_le_iff.2 (hV ▸ Set.subset_univ _)
  refine ⟨fun i ↦ by rcases i with _ | s <;>
    [exact ⟨le_rfl, hconn⟩; exact ⟨hsub s, Graph.connected_of_vertexSet_eq_singleton rfl⟩],
    fun z hz ↦ ?_⟩
  rcases (mem_polytopeVertices_iff).1 hz with ⟨e, u, v, hlink, rfl | rfl⟩
  · refine ⟨Sum.inl (), (isMarked_edgeMidVertex_iff le_rfl hlink).2 hlink.edge_mem, ?_⟩
    rintro (_ | s) hm <;> [rfl;
      (rw [ofptOuterFamily_inr, isMarked_edgeMidVertex_iff (hsub s) hlink] at hm; simp at hm)]
  · refine ⟨Sum.inr u, by
      dsimp only; rw [ofptOuterFamily_inr, isMarked_edgeEndVertex_iff (hsub u) hlink]; simp, ?_⟩
    rintro (_ | s) hm
    · rw [ofptOuterFamily_inl, isMarked_edgeEndVertex_iff le_rfl hlink] at hm
      exact absurd hlink.edge_mem hm.1
    · rw [ofptOuterFamily_inr, isMarked_edgeEndVertex_iff (hsub s) hlink] at hm
      simp at hm; exact congrArg Sum.inr hm.symm

/-- Single-site subgraphs `s ↦ Graph.noEdge {s} E` (`CP_CR.tex:2850`). -/
def singleSiteSubgraphs (_G : Graph V E) (s : V) : Graph V E := Graph.noEdge {s} E

theorem singleSiteSubgraphs_def (G : Graph V E) (s : V) :
    singleSiteSubgraphs G s = Graph.noEdge {s} E := by unfold singleSiteSubgraphs; rfl

theorem isScatteringComplementaryMarking_singleSiteSubgraphs [Fintype V] [Fintype E]
    {G : Graph V E} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hne : Nonempty E) :
    IsScatteringComplementaryMarking G (singleSiteSubgraphs G) := by
  have hsub : ∀ s : V, Graph.noEdge {s} E ≤ G := fun _ ↦
    Graph.noEdge_le_iff.2 (hV ▸ Set.subset_univ _)
  refine ⟨fun s ↦ ⟨hsub s, Graph.connected_of_vertexSet_eq_singleton rfl, fun heq ↦ by
    obtain ⟨e₀⟩ := hne; have hm : e₀ ∈ E(Graph.noEdge {s} E) := by
      rw [← singleSiteSubgraphs_def G s, congrArg Graph.edgeSet heq, hE]; trivial
    simp at hm⟩, fun z hz ↦ ?_⟩
  rcases (mem_scatteringVertices_iff).1 hz with ⟨e, u, v, hlink, rfl⟩
  refine ⟨u, by dsimp only; rw [singleSiteSubgraphs_def,
      isMarked_edgeEndVertex_iff (hsub u) hlink]; simp, fun s hm ↦ ?_⟩
  dsimp only at hm; rw [singleSiteSubgraphs_def, isMarked_edgeEndVertex_iff (hsub s) hlink] at hm
  simp at hm; exact hm.symm

theorem sum_facetVec_singleSiteSubgraphs [Fintype V] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) :
    ∑ s : V, facetVec G (singleSiteSubgraphs G s) = (2 : ℝ) • 1 - facetVec G G := by
  classical
  ext (t | e)
  · rw [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      facetVec_inl, ite_eq_left (hV.symm ▸ Set.mem_univ t)]
    simp_rw [singleSiteSubgraphs_def, facetVec_inl, Graph.vertexSet_noEdge, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single t (fun s _ hs ↦ by simp [Ne.symm hs])
      (fun h ↦ absurd (Finset.mem_univ t) h)]; norm_num
  · obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
    rw [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      facetVec_inr_of_mem G G (hE.symm ▸ Set.mem_univ e), sub_zero]
    simp_rw [show ∀ s : V, facetVec G (singleSiteSubgraphs G s) (Sum.inr e) =
        (if u = s then (1 : ℝ) else 0) + (if v = s then 1 else 0) from fun s ↦ by
      rw [singleSiteSubgraphs_def, facetVec_inr_of_isLink hlink (by simp)]
      simp [Graph.vertexSet_noEdge], Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp; norm_num

/-- Co-edge subgraphs `e ↦ G.deleteEdges {e}` (`CP_CR.tex:2857`). -/
def coEdgeSubgraphs (G : Graph V E) (e : E) : Graph V E := G.deleteEdges {e}

theorem coEdgeSubgraphs_def (G : Graph V E) (e : E) :
    coEdgeSubgraphs G e = G.deleteEdges {e} := by unfold coEdgeSubgraphs; rfl

theorem sum_facetVec_coEdgeSubgraphs [Fintype E] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) :
    ∑ e : E, facetVec G (coEdgeSubgraphs G e) =
      (2 : ℝ) • 1 + ((Fintype.card E : ℝ) - 2) • facetVec G G := by
  classical
  ext (s | f)
  · rw [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      smul_eq_mul, mul_one, facetVec_inl, ite_eq_left (hV.symm ▸ Set.mem_univ s), mul_one]
    simp_rw [show ∀ e : E, facetVec G (coEdgeSubgraphs G e) (Sum.inl s) = 1 from fun e ↦ by
        rw [coEdgeSubgraphs_def, facetVec_inl, ite_eq_left]; simp [hV],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring
  · obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ f)
    rw [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      smul_eq_mul, mul_one, facetVec_inr_of_mem G G (hE.symm ▸ Set.mem_univ f), mul_zero,
      add_zero, Finset.sum_eq_single f (fun e _ he ↦ by
        rw [coEdgeSubgraphs_def, facetVec_inr_of_mem]; simp [hE, Ne.symm he])
        (fun h ↦ absurd (Finset.mem_univ f) h)]
    rw [coEdgeSubgraphs_def, facetVec_inr_of_isLink hlink (by simp)]; simp [hV]; norm_num

theorem isScatteringComplementaryMarking_coEdgeSubgraphs [Fintype V] [Fintype E]
    {G : Graph V E} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hdel_conn : ∀ e, (G.deleteEdges {e}).Connected) :
    IsScatteringComplementaryMarking G (coEdgeSubgraphs G) := by
  refine ⟨fun e ↦ ⟨Graph.deleteEdges_le, hdel_conn e, fun heq ↦ by
    have hm : e ∈ E(G.deleteEdges {e}) := by
      rw [← coEdgeSubgraphs_def G e, congrArg Graph.edgeSet heq, hE]; trivial
    simp at hm⟩, fun z hz ↦ ?_⟩
  rcases (mem_scatteringVertices_iff).1 hz with ⟨f, u, v, hlink, rfl⟩
  refine ⟨f, by dsimp only; rw [coEdgeSubgraphs_def,
      isMarked_edgeEndVertex_iff Graph.deleteEdges_le hlink]; simp [hV], fun e hm ↦ ?_⟩
  dsimp only at hm
  rw [coEdgeSubgraphs_def, isMarked_edgeEndVertex_iff Graph.deleteEdges_le hlink] at hm
  simp only [Graph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
    hlink.edge_mem, true_and, not_not] at hm
  exact hm.1.symm

section TriangleMarkings

/-- Single-site subgraph at site `0` of `triangleGraph` (`fig:Zeros`, `fig:ZerosSg`). -/
def triG1 : Graph (Fin 3) (Fin 3) := singleSiteSubgraphs triangleGraph 0
/-- Single-site subgraph at site `1` of `triangleGraph`. -/
def triG2 : Graph (Fin 3) (Fin 3) := singleSiteSubgraphs triangleGraph 1
/-- Single-site subgraph at site `2` of `triangleGraph`. -/
def triG3 : Graph (Fin 3) (Fin 3) := singleSiteSubgraphs triangleGraph 2
/-- Co-edge subgraph deleting edge `0` of `triangleGraph` (`fig:Zeros`, `fig:ZerosSg`). -/
def triGa : Graph (Fin 3) (Fin 3) := coEdgeSubgraphs triangleGraph 0
/-- Co-edge subgraph deleting edge `1` of `triangleGraph`. -/
def triGb : Graph (Fin 3) (Fin 3) := coEdgeSubgraphs triangleGraph 1
/-- Co-edge subgraph deleting edge `2` of `triangleGraph`. -/
def triGc : Graph (Fin 3) (Fin 3) := coEdgeSubgraphs triangleGraph 2
/-- Two-site induced subgraph on `{0, 1}` of `triangleGraph` (`fig:Zeros`). -/
def triG12 : Graph (Fin 3) (Fin 3) := triangleGraph.induce {0, 1}
/-- Two-site induced subgraph on `{1, 2}` of `triangleGraph`. -/
def triG23 : Graph (Fin 3) (Fin 3) := triangleGraph.induce {1, 2}
/-- Two-site induced subgraph on `{2, 0}` of `triangleGraph`. -/
def triG31 : Graph (Fin 3) (Fin 3) := triangleGraph.induce {2, 0}

theorem triG1_def : triG1 = singleSiteSubgraphs triangleGraph 0 := by unfold triG1; rfl
theorem triG2_def : triG2 = singleSiteSubgraphs triangleGraph 1 := by unfold triG2; rfl
theorem triG3_def : triG3 = singleSiteSubgraphs triangleGraph 2 := by unfold triG3; rfl
theorem triGa_def : triGa = coEdgeSubgraphs triangleGraph 0 := by unfold triGa; rfl
theorem triGb_def : triGb = coEdgeSubgraphs triangleGraph 1 := by unfold triGb; rfl
theorem triGc_def : triGc = coEdgeSubgraphs triangleGraph 2 := by unfold triGc; rfl
theorem triG12_def : triG12 = triangleGraph.induce {0, 1} := by unfold triG12; rfl
theorem triG23_def : triG23 = triangleGraph.induce {1, 2} := by unfold triG23; rfl
theorem triG31_def : triG31 = triangleGraph.induce {2, 0} := by unfold triG31; rfl

private theorem triangle_isLink_0 : triangleGraph.IsLink 0 0 1 := by simp [triangleGraph_def]
private theorem triangle_isLink_1 : triangleGraph.IsLink 1 1 2 := by simp [triangleGraph_def]
private theorem triangle_isLink_2 : triangleGraph.IsLink 2 2 0 := by simp [triangleGraph_def]
private theorem triangleGraph_vertexSet : V(triangleGraph) = Set.univ := by simp [triangleGraph_def]
private theorem triangleGraph_edgeSet : E(triangleGraph) = Set.univ := by simp [triangleGraph_def]
private theorem triV_sub {s : Set (Fin 3)} : s ⊆ V(triangleGraph) :=
  triangleGraph_vertexSet ▸ Set.subset_univ _

theorem triangleGraph_connected : triangleGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, triangleGraph_vertexSet ▸ trivial⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ a : Fin 3, triangleGraph.Reachable a 0 := fun a ↦ by
    fin_cases a <;> first | exact Reachable.refl (triangleGraph_vertexSet ▸ trivial) |
      exact triangle_isLink_0.symm.reachable | exact triangle_isLink_2.reachable
  exact (h0 x).trans (h0 y).symm

theorem triGa_le : triGa ≤ triangleGraph := Graph.deleteEdges_le
theorem triGb_le : triGb ≤ triangleGraph := Graph.deleteEdges_le
theorem triGc_le : triGc ≤ triangleGraph := Graph.deleteEdges_le
theorem triG1_le : triG1 ≤ triangleGraph := Graph.noEdge_le_iff.2 triV_sub
theorem triG2_le : triG2 ≤ triangleGraph := Graph.noEdge_le_iff.2 triV_sub
theorem triG3_le : triG3 ≤ triangleGraph := Graph.noEdge_le_iff.2 triV_sub
theorem triG12_le : triG12 ≤ triangleGraph := Graph.induce_le triV_sub
theorem triG23_le : triG23 ≤ triangleGraph := Graph.induce_le triV_sub
theorem triG31_le : triG31 ≤ triangleGraph := Graph.induce_le triV_sub
theorem triG1_connected : triG1.Connected := Graph.connected_of_vertexSet_eq_singleton rfl
theorem triG2_connected : triG2.Connected := Graph.connected_of_vertexSet_eq_singleton rfl
theorem triG3_connected : triG3.Connected := Graph.connected_of_vertexSet_eq_singleton rfl

private theorem triangle_deleteEdges_connected (e₀ : Fin 3) :
    (triangleGraph.deleteEdges {e₀}).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp [triangleGraph_vertexSet]⟩, fun x y _ _ ↦ ?_⟩
  have hl : ∀ {e a b}, triangleGraph.IsLink e a b → e ≠ e₀ →
      (triangleGraph.deleteEdges {e₀}).Reachable a b := fun h hne ↦
    Graph.IsLink.reachable (by rw [Graph.deleteEdges_isLink]; exact ⟨h, hne⟩)
  have h0 : ∀ a : Fin 3, (triangleGraph.deleteEdges {e₀}).Reachable a 0 := fun a ↦ by
    fin_cases e₀ <;> fin_cases a <;> first
      | exact Reachable.refl (by simp [triangleGraph_vertexSet])
      | exact hl triangle_isLink_2 (by decide) | exact (hl triangle_isLink_0 (by decide)).symm
      | exact (hl triangle_isLink_1 (by decide)).trans (hl triangle_isLink_2 (by decide))
      | exact (hl triangle_isLink_1 (by decide)).symm.trans (hl triangle_isLink_0 (by decide)).symm
  exact (h0 x).trans (h0 y).symm

theorem triGa_connected : triGa.Connected := triangle_deleteEdges_connected 0
theorem triGb_connected : triGb.Connected := triangle_deleteEdges_connected 1
theorem triGc_connected : triGc.Connected := triangle_deleteEdges_connected 2

private theorem triangle_induce_pair_connected {a b e : Fin 3}
    (hl : triangleGraph.IsLink e a b) : (triangleGraph.induce {a, b}).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨a, by simp⟩, fun x y hx hy ↦ ?_⟩
  have rab : (triangleGraph.induce {a, b}).Reachable a b :=
    Graph.IsLink.reachable (by rw [Graph.induce_isLink]; exact ⟨hl, by simp, by simp⟩)
  simp only [Graph.vertexSet_induce, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact Reachable.refl (by simp) | exact rab | exact rab.symm

theorem triG12_connected : triG12.Connected := triangle_induce_pair_connected triangle_isLink_0
theorem triG23_connected : triG23.Connected := triangle_induce_pair_connected triangle_isLink_1
theorem triG31_connected : triG31.Connected := triangle_induce_pair_connected triangle_isLink_2

private theorem triangle_isLink_cases {e u v : Fin 3} (h : triangleGraph.IsLink e u v) :
    (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) ∨
    (e = 2 ∧ ((u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2))) := by
  rw [triangleGraph_def, mkGraph_isLink] at h; fin_cases e <;> simp_all

private theorem mem_edgeSet_triangle_induce {a b e₀ : Fin 3}
    (hl₀ : triangleGraph.IsLink e₀ a b) (e : Fin 3) :
    e ∈ E(triangleGraph.induce {a, b}) ↔ e = e₀ := by
  rw [Graph.edgeSet_induce]
  refine ⟨fun ⟨u, v, hl, hu, hv⟩ ↦ ?_, fun he ↦ by subst he; exact ⟨a, b, hl₀, by simp, by simp⟩⟩
  rcases triangle_isLink_cases hl₀ with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
  rcases triangle_isLink_cases hl with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
  first | rfl | (simp at hu hv)

private theorem existsUnique_of_card_filter_eq_one {κ : Type*} [Fintype κ] {p : κ → Bool}
    (h : (Finset.univ.filter fun i ↦ p i).card = 1) : ∃! i : κ, p i = true := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have ha' := Finset.mem_singleton_self a; rw [← ha, Finset.mem_filter] at ha'
  refine ⟨a, ha'.2, fun y hy ↦
    Finset.mem_singleton.1 (ha ▸ Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩)⟩

private theorem triangle_marking_from_bool {κ : Type*} [Fintype κ]
    {F : κ → Graph (Fin 3) (Fin 3)} (hF : ∀ i, F i ≤ triangleGraph ∧ (F i).Connected)
    (inE inV : κ → Fin 3 → Bool)
    (hE : ∀ i e, e ∈ E(F i) ↔ inE i e = true) (hV : ∀ i s, s ∈ V(F i) ↔ inV i s = true)
    (hmid : ∀ e : Fin 3, (Finset.univ.filter fun i ↦ inE i e).card = 1)
    (hend : ∀ e u : Fin 3,
      ((e == 0 && (u == 0 || u == 1)) || (e == 1 && (u == 1 || u == 2)) ||
       (e == 2 && (u == 2 || u == 0))) = true →
      (Finset.univ.filter fun i ↦ !inE i e && inV i u).card = 1) :
    IsComplementaryMarking triangleGraph F := by
  classical refine ⟨hF, fun z hz ↦ ?_⟩
  rcases (mem_polytopeVertices_iff).1 hz with ⟨e, u, v, hlink, rfl | rfl⟩
  · simp_rw [fun i ↦ isMarked_edgeMidVertex_iff (hF i).1 hlink, hE]
    exact existsUnique_of_card_filter_eq_one (hmid e)
  · simp_rw [fun i ↦ isMarked_edgeEndVertex_iff (hF i).1 hlink, hE, hV]
    have hmem : ((e == 0 && (u == 0 || u == 1)) || (e == 1 && (u == 1 || u == 2)) ||
        (e == 2 && (u == 2 || u == 0))) = true := by
      rcases triangle_isLink_cases hlink with ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ |
        ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> decide
    simpa [Bool.and_eq_true, Bool.not_eq_true'] using
      existsUnique_of_card_filter_eq_one (hend e u hmem)

theorem isComplementaryMarking_triangle_ofpt :
    IsComplementaryMarking triangleGraph ![triangleGraph, triG1, triG2, triG3] :=
  triangle_marking_from_bool (fun i ↦ by fin_cases i <;> first
      | exact ⟨le_rfl, triangleGraph_connected⟩ | exact ⟨triG1_le, triG1_connected⟩
      | exact ⟨triG2_le, triG2_connected⟩ | exact ⟨triG3_le, triG3_connected⟩)
    ![fun _ ↦ true, fun _ ↦ false, fun _ ↦ false, fun _ ↦ false]
    ![fun _ ↦ true, fun s ↦ s == 0, fun s ↦ s == 1, fun s ↦ s == 2]
    (fun i e ↦ by fin_cases i <;>
      simp [triangleGraph_edgeSet, triG1, triG2, triG3, singleSiteSubgraphs_def])
    (fun i s ↦ by fin_cases i <;>
      simp [triangleGraph_vertexSet, triG1, triG2, triG3, singleSiteSubgraphs_def])
    (by decide) (by decide)

theorem isComplementaryMarking_triangle_coEdge_pair_site :
    IsComplementaryMarking triangleGraph ![triGa, triG12, triG3] :=
  triangle_marking_from_bool (fun i ↦ by fin_cases i <;> first
      | exact ⟨triGa_le, triGa_connected⟩ | exact ⟨triG12_le, triG12_connected⟩
      | exact ⟨triG3_le, triG3_connected⟩)
    ![fun e ↦ e != 0, fun e ↦ e == 0, fun _ ↦ false]
    ![fun _ ↦ true, fun s ↦ s == 0 || s == 1, fun s ↦ s == 2]
    (fun i e ↦ by fin_cases i <;> [simp [triGa, coEdgeSubgraphs_def, triangleGraph_edgeSet];
      simpa [triG12] using mem_edgeSet_triangle_induce triangle_isLink_0 e;
      simp [triG3, singleSiteSubgraphs_def]])
    (fun i s ↦ by fin_cases i <;> [simp [triGa, coEdgeSubgraphs_def, triangleGraph_vertexSet];
      simp [triG12]; simp [triG3, singleSiteSubgraphs_def]])
    (by decide) (by decide)

theorem isComplementaryMarking_triangle_pairs :
    IsComplementaryMarking triangleGraph ![triG12, triG23, triG31] :=
  triangle_marking_from_bool (fun i ↦ by fin_cases i <;> first
      | exact ⟨triG12_le, triG12_connected⟩ | exact ⟨triG23_le, triG23_connected⟩
      | exact ⟨triG31_le, triG31_connected⟩)
    ![fun e ↦ e == 0, fun e ↦ e == 1, fun e ↦ e == 2]
    ![fun s ↦ s == 0 || s == 1, fun s ↦ s == 1 || s == 2, fun s ↦ s == 2 || s == 0]
    (fun i e ↦ by fin_cases i <;>
      [simpa [triG12] using mem_edgeSet_triangle_induce triangle_isLink_0 e;
       simpa [triG23] using mem_edgeSet_triangle_induce triangle_isLink_1 e;
       simpa [triG31] using mem_edgeSet_triangle_induce triangle_isLink_2 e])
    (fun i s ↦ by fin_cases i <;> [simp [triG12]; simp [triG23]; simp [triG31]])
    (by decide) (by decide)

theorem isScatteringComplementaryMarking_triangle_sites :
    IsScatteringComplementaryMarking triangleGraph ![triG1, triG2, triG3] :=
  (funext fun i ↦ by fin_cases i <;> rfl :
      singleSiteSubgraphs triangleGraph = ![triG1, triG2, triG3]) ▸
    isScatteringComplementaryMarking_singleSiteSubgraphs
      triangleGraph_vertexSet triangleGraph_edgeSet ⟨0⟩

theorem isScatteringComplementaryMarking_triangle_coEdges :
    IsScatteringComplementaryMarking triangleGraph ![triGa, triGb, triGc] :=
  (funext fun i ↦ by fin_cases i <;> rfl :
      coEdgeSubgraphs triangleGraph = ![triGa, triGb, triGc]) ▸
    isScatteringComplementaryMarking_coEdgeSubgraphs
      triangleGraph_vertexSet triangleGraph_edgeSet triangle_deleteEdges_connected

end TriangleMarkings

end ScatteringComplementaryAndExamples

section SimplicialTriangulationsAndOuterIntersections

variable {V E : Type*}

private theorem dotLinear_sum_smul [Fintype V] [Fintype E] {κ : Type*} [Fintype κ]
    (c : κ → ℝ) (v : κ → (V ⊕ E → ℝ)) (w : V ⊕ E → ℝ) :
    dotLinear (∑ k, c k • v k) w = ∑ k, c k * dotLinear (v k) w := by
  simp only [dotLinear_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [Finset.mul_sum, mul_assoc]

/-- Any simplicial cone generated by rays in `dualCone G` is contained in `dualCone G`. -/
theorem simplicialCone_subset_dualCone [Fintype V] [Fintype E] {κ : Type*} [Fintype κ]
    {G : Graph V E} {v : κ → (V ⊕ E → ℝ)} (hv : ∀ k, v k ∈ dualCone G) :
    simplicialCone v ⊆ dualCone G := by
  rintro W hW; rcases (mem_simplicialCone_iff).1 hW with ⟨c, hc, rfl⟩
  rw [mem_dualCone_iff_vertices]; intro z hz; rw [dotLinear_sum_smul]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hc k).le ((mem_dualCone_iff_vertices G (v k)).1 (hv k) z hz)

theorem simplicialCone_facetVec_subset_dualCone [Fintype V] [Fintype E] {κ : Type*} [Fintype κ]
    {G : Graph V E} {H : κ → Graph V E} (hH : ∀ k, H k ≤ G) :
    simplicialCone (fun k ↦ facetVec G (H k)) ⊆ dualCone G :=
  simplicialCone_subset_dualCone fun k ↦ facetVec_mem_dualCone (hH k)

/-- Two open simplicial cones separated by a hyperplane `dotLinear · w = 0` (with at least one
generating ray strictly on one side) are disjoint. -/
theorem simplicialCone_disjoint_of_separating [Fintype V] [Fintype E] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] {v₁ : κ₁ → (V ⊕ E → ℝ)} {v₂ : κ₂ → (V ⊕ E → ℝ)}
    (hsep : ∃ w : V ⊕ E → ℝ, (∀ k, 0 ≤ dotLinear (v₁ k) w) ∧ (∀ k, dotLinear (v₂ k) w ≤ 0) ∧
      ((∃ k, 0 < dotLinear (v₁ k) w) ∨ (∃ k, dotLinear (v₂ k) w < 0))) :
    Disjoint (simplicialCone v₁) (simplicialCone v₂) := by
  rcases hsep with ⟨w, h1, h2, hstrict⟩; rw [Set.disjoint_left]; rintro W hW₁ hW₂
  rcases (mem_simplicialCone_iff).1 hW₁ with ⟨c₁, hc₁, rfl⟩
  rcases (mem_simplicialCone_iff).1 hW₂ with ⟨c₂, hc₂, heq⟩
  have heq_dot : ∑ k, c₁ k * dotLinear (v₁ k) w = ∑ k, c₂ k * dotLinear (v₂ k) w := by
    rw [← dotLinear_sum_smul c₁ v₁ w, ← dotLinear_sum_smul c₂ v₂ w, heq]
  rcases hstrict with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩
  · have : ∑ k, c₂ k * dotLinear (v₂ k) w ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hc₂ k).le (h2 k)
    linarith [Finset.sum_pos' (fun k _ ↦ mul_nonneg (hc₁ k).le (h1 k))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hc₁ k₀) hk₀⟩]
  · have : 0 ≤ ∑ k, c₁ k * dotLinear (v₁ k) w :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc₁ k).le (h1 k)
    have hpos : 0 < ∑ k, -(c₂ k * dotLinear (v₂ k) w) := Finset.sum_pos'
      (fun k _ ↦ neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hc₂ k).le (h2 k)))
      ⟨k₀, Finset.mem_univ k₀, by nlinarith [hc₂ k₀]⟩
    rw [Finset.sum_neg_distrib] at hpos; linarith

theorem simplicialCone_aedisjoint_of_separating [Fintype V] [Fintype E] {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] {v₁ : κ₁ → (V ⊕ E → ℝ)} {v₂ : κ₂ → (V ⊕ E → ℝ)}
    (hsep : ∃ w : V ⊕ E → ℝ, (∀ k, 0 ≤ dotLinear (v₁ k) w) ∧ (∀ k, dotLinear (v₂ k) w ≤ 0) ∧
      ((∃ k, 0 < dotLinear (v₁ k) w) ∨ (∃ k, dotLinear (v₂ k) w < 0))) :
    AEDisjoint volume (simplicialCone v₁) (simplicialCone v₂) :=
  (simplicialCone_disjoint_of_separating hsep).aedisjoint

private def triRayMap {ι : Type*} [Fintype ι] (B : ι → (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun c := ∑ i, c i • B i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

private theorem det_triRayMap {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → (ι → ℝ)) :
    LinearMap.det (triRayMap B) = Matrix.det (Matrix.of B) := by
  have hmat : triRayMap B = Matrix.toLin' (Matrix.of B)ᵀ := by
    ext c j; simp [triRayMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      mul_comm]
  rw [hmat, LinearMap.det_toLin', Matrix.det_transpose]

private theorem isOpen_triSimplicialCone {ι : Type*} [Fintype ι] {B : ι → (ι → ℝ)}
    (hdet : LinearMap.det (triRayMap B) ≠ 0) : IsOpen (simplicialCone B) := by
  let e := ((triRayMap B).equivOfDetNeZero hdet).toContinuousLinearEquiv.toHomeomorph
  have himg : simplicialCone B = e '' positiveOrthant ι := by
    ext W; simp only [mem_simplicialCone_iff, Set.mem_image, mem_positiveOrthant_iff]
    exact ⟨fun ⟨c, hc, hW⟩ ↦ ⟨c, hc, hW.symm⟩, fun ⟨c, hc, hW⟩ ↦ ⟨c, hc, hW.symm⟩⟩
  rw [himg, show positiveOrthant ι = Set.pi Set.univ (fun _ : ι ↦ Set.Ioi (0 : ℝ)) by
    ext t; simp [mem_positiveOrthant_iff]]
  exact e.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)

private theorem integrableOn_exp_neg_triSimplicialCone [Fintype V] [Fintype E]
    [DecidableEq (V ⊕ E)] {B : (V ⊕ E) → (V ⊕ E → ℝ)} (hdet : Matrix.det (Matrix.of B) ≠ 0)
    {Y : V ⊕ E → ℝ} (hpos : ∀ i, 0 < dotLinear (B i) Y) :
    IntegrableOn (fun W ↦ Real.exp (-dotLinear W Y)) (simplicialCone B) volume := by
  have hldet : LinearMap.det (triRayMap B) ≠ 0 := by rwa [det_triRayMap]
  have hmeas_cone := (isOpen_triSimplicialCone hldet).measurableSet
  have hinj := ((triRayMap B).equivOfDetNeZero hldet).injective
  have hcomp : ((simplicialCone B).indicator fun W ↦ Real.exp (-dotLinear W Y)) ∘ triRayMap B =
      fun c : V ⊕ E → ℝ ↦ ∏ i : V ⊕ E, (Set.Ioi (0 : ℝ)).indicator
        (fun r ↦ Real.exp (-dotLinear (B i) Y * r)) (c i) := by
    ext c; simp only [Function.comp_apply]; by_cases hc : ∀ i, 0 < c i
    · rw [Set.indicator_of_mem ((mem_simplicialCone_iff).2 ⟨c, hc, rfl⟩ :
          triRayMap B c ∈ simplicialCone B),
        Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (Set.mem_Ioi.2 (hc i)) _,
        ← Real.exp_sum]
      congr 1; simp only [triRayMap, LinearMap.coe_mk, AddHom.coe_mk, dotLinear_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · obtain ⟨i₀, hi₀⟩ := not_forall.1 hc
      have hnot : triRayMap B c ∉ simplicialCone B := fun h ↦ by
        rcases (mem_simplicialCone_iff).1 h with ⟨c', hc', heq⟩; exact hc (hinj heq.symm ▸ hc')
      rw [Set.indicator_of_notMem hnot, Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem (Set.notMem_Ioi.2 (not_lt.1 hi₀)) _)]
  have hint_c : Integrable (((simplicialCone B).indicator fun W ↦ Real.exp (-dotLinear W Y)) ∘
      triRayMap B) volume := by
    rw [hcomp, volume_pi]; exact Integrable.fintype_prod fun i ↦
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (hpos i)) 0).integrable_indicator measurableSet_Ioi
  have hm := Measurable.indicator (by simp only [dotLinear_apply]; fun_prop :
    Measurable fun W ↦ Real.exp (-dotLinear W Y)) hmeas_cone
  have hint_map := (integrable_map_measure hm.aestronglyMeasurable
    (LinearMap.continuous_of_finiteDimensional _).aemeasurable).2 hint_c
  rwa [Real.map_linearMap_volume_pi_eq_smul_volume_pi hldet,
    integrable_smul_measure (by simp [hldet]) ENNReal.ofReal_ne_top,
    integrable_indicator_iff hmeas_cone] at hint_map

/-- Simplicial dual-cone triangulation formula (`eq:canformtr`, `eq:CFt`, `eq:cfg`, `eq:MRCt`):
when `dualCone G` is partitioned a.e. by open simplicial cones generated by subgraph facet
vectors `B j k`, `canonicalFunction G Y` equals the normalized sum of simplicial contributions. -/
theorem canonicalFunction_eq_sum_simplicialCones [Fintype V] [Fintype E] [DecidableEq (V ⊕ E)]
    {ι : Type*} [Fintype ι] {G : Graph V E} (B : ι → (V ⊕ E) → Graph V E) (Y : V ⊕ E → ℝ)
    (hB : ∀ j k, B j k ≤ G)
    (hdet : ∀ j, Matrix.det (Matrix.of fun k ↦ facetVec G (B j k)) ≠ 0)
    (hpos : ∀ j k, 0 < subgraphEnergy G (B j k) Y)
    (hdisj : (Set.univ : Set ι).Pairwise
      (AEDisjoint volume on fun j ↦ simplicialCone (fun k ↦ facetVec G (B j k))))
    (hcov : volume (dualCone G \ ⋃ j, simplicialCone (fun k ↦ facetVec G (B j k))) = 0) :
    canonicalFunction G Y =
      ((2 : ℝ) ^ Fintype.card E)⁻¹ *
        ∑ j, |Matrix.det (Matrix.of fun k ↦ facetVec G (B j k))| /
          ∏ k, subgraphEnergy G (B j k) Y := by
  let C (j : ι) := simplicialCone (fun k ↦ facetVec G (B j k))
  have hsub : (⋃ j ∈ (Finset.univ : Finset ι), C j) ⊆ dualCone G := fun W hW ↦ by
    simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and] at hW
    rcases hW with ⟨j, hj⟩; exact simplicialCone_facetVec_subset_dualCone (hB j) hj
  have hae_cov : (⋃ j ∈ (Finset.univ : Finset ι), C j) =ᵐ[volume] dualCone G :=
    ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty], by simpa [C] using hcov⟩
  have hpos_dot (j : ι) (k : V ⊕ E) : 0 < dotLinear (facetVec G (B j k)) Y := by
    simpa [subgraphEnergy_eq_facetCovector, facetCovector_apply] using hpos j k
  rw [canonicalFunction_eq_sum_of_subdivision Finset.univ C Y (fun j _ ↦ (isOpen_triSimplicialCone
      (by rw [det_triRayMap]; exact hdet j)).measurableSet.nullMeasurableSet)
    (by simpa [C] using hdisj) hae_cov
    (fun j _ ↦ integrableOn_exp_neg_triSimplicialCone (hdet j) (hpos_dot j)), ← Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_exp_neg_simplicialCone (hdet j) (hpos_dot j)]
  simp [subgraphEnergy_eq_facetCovector, facetCovector_apply]

/-- Outer-triangulation factorization (`eq:CFt`, `eq:cfg`): when all simplices in a dual-cone
triangulation share a fixed family `F₀ : κ₀ → Graph V E` of rays (with complement `Bc j`), the
shared denominator `∏ a, subgraphEnergy G (F₀ a) Y` factors out of the sum. -/
theorem canonicalFunction_eq_sum_outerTriangulation [Fintype V] [Fintype E] [DecidableEq (V ⊕ E)]
    {ι κ₀ κc : Type*} [Fintype ι] [Fintype κ₀] [Fintype κc]
    {G : Graph V E} (e : κ₀ ⊕ κc ≃ V ⊕ E) (F₀ : κ₀ → Graph V E) (Bc : ι → κc → Graph V E)
    (Y : V ⊕ E → ℝ) (hF₀ : ∀ a, F₀ a ≤ G) (hBc : ∀ j b, Bc j b ≤ G)
    (hdet : ∀ j, Matrix.det (Matrix.of fun k ↦
      facetVec G ((Sum.elim F₀ (Bc j)) (e.symm k))) ≠ 0)
    (hpos₀ : ∀ a, 0 < subgraphEnergy G (F₀ a) Y)
    (hpos_c : ∀ j b, 0 < subgraphEnergy G (Bc j b) Y)
    (hdisj : (Set.univ : Set ι).Pairwise (AEDisjoint volume on fun j ↦
      simplicialCone (fun k ↦ facetVec G ((Sum.elim F₀ (Bc j)) (e.symm k)))))
    (hcov : volume (dualCone G \ ⋃ j,
      simplicialCone (fun k ↦ facetVec G ((Sum.elim F₀ (Bc j)) (e.symm k)))) = 0) :
    canonicalFunction G Y =
      ((2 : ℝ) ^ Fintype.card E * ∏ a, subgraphEnergy G (F₀ a) Y)⁻¹ *
        ∑ j, |Matrix.det (Matrix.of fun k ↦ facetVec G ((Sum.elim F₀ (Bc j)) (e.symm k)))| /
          ∏ b, subgraphEnergy G (Bc j b) Y := by
  let B : ι → (V ⊕ E) → Graph V E := fun j k ↦ (Sum.elim F₀ (Bc j)) (e.symm k)
  rw [canonicalFunction_eq_sum_simplicialCones B Y
    (fun j k ↦ by cases hk : e.symm k <;> simp [B, hk, hF₀, hBc]) hdet
    (fun j k ↦ by cases hk : e.symm k <;> simp [B, hk, hpos₀, hpos_c]) hdisj hcov,
    mul_inv, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (∏ k : V ⊕ E, subgraphEnergy G (B j k) Y) =
      (∏ a : κ₀, subgraphEnergy G (F₀ a) Y) * (∏ b : κc, subgraphEnergy G (Bc j b) Y) by
    rw [Fintype.prod_equiv e.symm _ (fun z ↦ subgraphEnergy G ((Sum.elim F₀ (Bc j)) z) Y)
      (fun _ ↦ rfl), Fintype.prod_sum_type]; rfl]; ring

theorem span_polytopeFace_eq_span_interFaceVertices [Fintype V] [Fintype E] {ι : Type*}
    {G : Graph V E} {F : ι → Graph V E} (hFG : ∀ i, F i ≤ G) :
    Submodule.span ℝ (polytopeFace G F) = Submodule.span ℝ (interFaceVertices G F) := by
  rw [polytopeFace_eq_convexHull hFG]
  exact le_antisymm (Submodule.span_le.2 (convexHull_min (fun _ hz ↦ Submodule.subset_span hz)
    (Submodule.span ℝ (interFaceVertices G F)).convex))
    (Submodule.span_mono (subset_convexHull ℝ _))

theorem interFaceVertices_eq_empty_iff_finrank_eq_zero [Fintype V] [Fintype E] {ι : Type*}
    (G : Graph V E) (F : ι → Graph V E) :
    interFaceVertices G F = ∅ ↔
      Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G F)) = 0 := by
  refine ⟨fun h ↦ by rw [h, Submodule.span_empty, finrank_bot], fun h ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hz0 : z = 0 := (Submodule.mem_bot ℝ).1
    (Submodule.finrank_eq_zero.1 h ▸ Submodule.subset_span hz)
  have hsum := mem_unitSumHyperplane_iff.1 (polytopeVertices_subset_unitSumHyperplane G
    (mem_interFaceVertices_iff.1 hz).1); rw [hz0] at hsum; simp at hsum

theorem polytopeFace_eq_empty_of_interFaceVertices_eq_empty [Fintype V] [Fintype E] {ι : Type*}
    {G : Graph V E} {F : ι → Graph V E} (hFG : ∀ i, F i ≤ G)
    (h : interFaceVertices G F = ∅) : polytopeFace G F = ∅ :=
  (polytopeFace_eq_empty_iff hFG).2 h

theorem polytopeFace_eq_empty_iff_finrank_eq_zero [Fintype V] [Fintype E] {ι : Type*}
    {G : Graph V E} {F : ι → Graph V E} (hFG : ∀ i, F i ≤ G) :
    polytopeFace G F = ∅ ↔
      Module.finrank ℝ (Submodule.span ℝ (interFaceVertices G F)) = 0 :=
  (polytopeFace_eq_empty_iff hFG).trans (interFaceVertices_eq_empty_iff_finrank_eq_zero G F)

theorem polytopeFace_eq_empty_of_componentCount_add_ncard_ge [Fintype V] [Fintype E] {ι : Type*}
    {G : Graph V E} {F : ι → Graph V E} (hE : E(G) = Set.univ)
    (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (hFG : ∀ i, F i ≤ G)
    (hle : Fintype.card V + Fintype.card E ≤
      (scatteringPieceGraph G F).componentCount + (unattachedCutEdges G F).ncard) :
    polytopeFace G F = ∅ :=
  (polytopeFace_eq_empty_iff_finrank_eq_zero hFG).2
    (by have := finrank_span_interFaceVertices hE hnoIso hFG; omega)

/-- Steinmann outer-intersection criterion (`eq:slr`, `CP_CR.tex:847-856`): if `H₁, H₂ ≤ G`
have nonempty intersection and both proper differences, their face cannot have codimension `2`
(`finrank < |V| + |E| - 2`), and vanishes whenever `interFaceVertices G ![H₁, H₂] = ∅`. -/
theorem finrank_span_polytopeFace_lt_two_of_steinmann [Fintype V] [Fintype E]
    {G H₁ H₂ : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (h1G : H₁ ≤ G) (h2G : H₂ ≤ G) (h12 : (V(H₁) ∩ V(H₂)).Nonempty)
    (h1 : (V(H₁) \ V(H₂)).Nonempty) (h2 : (V(H₂) \ V(H₁)).Nonempty) :
    Module.finrank ℝ (Submodule.span ℝ (polytopeFace G ![H₁, H₂])) + 3 ≤
      Fintype.card V + Fintype.card E := by
  rw [span_polytopeFace_eq_span_interFaceVertices
    (by intro i; fin_cases i <;> [exact h1G; exact h2G])]
  exact finrank_span_interFaceVertices_pair_add_three_le hE hnoIso h1G h2G h12 h1 h2

/-- Codimension-`k` outer-intersection criterion (`eq:trsc`, `CP_CR.tex:1040, 1412`): a mutually
partially overlapping $k$-tuple (`2 ≤ k`) never spans a codimension-`k` face of
$\mathcal{P}_G$. -/
theorem finrank_span_polytopeFace_lt_of_mutuallyPartiallyOverlapping [Fintype V] [Fintype E]
    {k : ℕ} (hk : 2 ≤ k) {G : Graph V E} {F : Fin k → Graph V E}
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (hFG : ∀ j, F j ≤ G)
    (hmpo : MutuallyPartiallyOverlapping F) :
    Module.finrank ℝ (Submodule.span ℝ (polytopeFace G F)) <
      Fintype.card V + Fintype.card E - k := by
  rw [span_polytopeFace_eq_span_interFaceVertices hFG]
  exact finrank_span_interFaceVertices_lt_of_mutuallyPartiallyOverlapping hk hE hnoIso hFG hmpo

end SimplicialTriangulationsAndOuterIntersections

section AllLoopOFPT

variable {V E : Type*}

/-- Canonical edge-erased site weights `x s + (if G.Inc e s then y e else 0)` arising in one step
of the all-loop OFPT recursion (`CP_CR.tex:1944-1951`). -/
noncomputable def edgeErasedWeights (G : Graph V E) (x : V → ℝ) (y : E → ℝ) (e : E) (s : V) :
    ℝ := by classical exact x s + if G.Inc e s then y e else 0

theorem edgeErasedWeights_def (G : Graph V E) (x : V → ℝ) (y : E → ℝ) (e : E) :
    edgeErasedWeights G x y e =
      fun s ↦ by classical exact x s + if G.Inc e s then y e else 0 := by
  ext s; unfold edgeErasedWeights; rfl

@[simp] theorem edgeErasedWeights_apply (G : Graph V E) (x : V → ℝ) (y : E → ℝ) (e : E) (s : V)
    [Decidable (G.Inc e s)] :
    edgeErasedWeights G x y e s = x s + if G.Inc e s then y e else 0 := by
  unfold edgeErasedWeights; by_cases h : G.Inc e s <;> simp [h]

theorem edgeErasedWeights_pos {G : Graph V E} {x : V → ℝ} {y : E → ℝ} (e : E)
    (hx : ∀ s, 0 < x s) (hy : 0 ≤ y e) (s : V) : 0 < edgeErasedWeights G x y e s := by
  classical rw [edgeErasedWeights_apply]; split_ifs <;> linarith [hx s]

private theorem sum_ite_inc_mul [Fintype V] {G : Graph V E} [G.Loopless] {e : E} {u v : V}
    [∀ s, Decidable (G.Inc e s)] (hlink : G.IsLink e u v) (a : V → ℝ) :
    (∑ s : V, (if G.Inc e s then a s else 0)) = a u + a v := by
  classical
  have hterm (s : V) : (if G.Inc e s then a s else 0) =
      (if s = u then a u else 0) + (if s = v then a v else 0) := by
    by_cases hinc : G.Inc e s
    · rcases hinc.eq_or_eq_of_isLink hlink with rfl | rfl <;>
        [simp [hinc, hlink.ne]; simp [hinc, hlink.ne.symm]]
    · simp [hinc, show s ≠ u from fun h ↦ hinc (h ▸ hlink.inc_left),
        show s ≠ v from fun h ↦ hinc (h ▸ hlink.inc_right)]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Reduced graph obtained by deleting an edge `e₀` at the type level (`{e : E // e ≠ e₀}`),
preserving `E(G') = Set.univ` when `E(G) = Set.univ`. -/
def edgeDeletedGraph (G : Graph V E) (e₀ : E) : Graph V {e : E // e ≠ e₀} where
  vertexSet := V(G); edgeSet := {e : {e : E // e ≠ e₀} | e.1 ∈ E(G)}
  IsLink e u v := G.IsLink e.1 u v; isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := h1.left_eq_or_eq h2
  edge_mem_iff_exists_isLink e := G.edge_mem_iff_exists_isLink e.1
  left_mem_of_isLink _ _ _ h := h.left_mem

@[simp] theorem edgeDeletedGraph_vertexSet (G : Graph V E) (e₀ : E) :
    V(edgeDeletedGraph G e₀) = V(G) := by unfold edgeDeletedGraph; rfl
@[simp] theorem edgeDeletedGraph_edgeSet (G : Graph V E) (e₀ : E) :
    E(edgeDeletedGraph G e₀) = {e : {e : E // e ≠ e₀} | e.1 ∈ E(G)} := by
  unfold edgeDeletedGraph; rfl
@[simp] theorem edgeDeletedGraph_isLink (G : Graph V E) (e₀ : E) (e : {e : E // e ≠ e₀})
    (u v : V) : (edgeDeletedGraph G e₀).IsLink e u v ↔ G.IsLink e.1 u v := by
  unfold edgeDeletedGraph; rfl

/-- Embed a subgraph `H` of `edgeDeletedGraph G e₀` into `Graph V E` by setting `e₀ ∉ E`. -/
def liftEdgeDeletedSubgraph {e₀ : E} (H : Graph V {e : E // e ≠ e₀}) : Graph V E where
  vertexSet := V(H); edgeSet := {e : E | ∃ h : e ≠ e₀, ⟨e, h⟩ ∈ E(H)}
  IsLink e u v := ∃ h : e ≠ e₀, H.IsLink ⟨e, h⟩ u v
  isLink_symm _ _ := ⟨fun _ _ ⟨h, hl⟩ ↦ ⟨h, hl.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := h1.2.left_eq_or_eq h2.2
  edge_mem_iff_exists_isLink _ := ⟨fun ⟨h, he⟩ ↦
    let ⟨u, v, hl⟩ := H.exists_isLink_of_mem_edgeSet he; ⟨u, v, h, hl⟩,
    fun ⟨_, _, h, hl⟩ ↦ ⟨h, hl.edge_mem⟩⟩
  left_mem_of_isLink _ _ _ := fun ⟨_, hl⟩ ↦ hl.left_mem

@[simp] theorem liftEdgeDeletedSubgraph_vertexSet {e₀ : E} (H : Graph V {e : E // e ≠ e₀}) :
    V(liftEdgeDeletedSubgraph H) = V(H) := by unfold liftEdgeDeletedSubgraph; rfl
@[simp] theorem liftEdgeDeletedSubgraph_edgeSet {e₀ : E} (H : Graph V {e : E // e ≠ e₀}) :
    E(liftEdgeDeletedSubgraph H) = {e : E | ∃ h : e ≠ e₀, ⟨e, h⟩ ∈ E(H)} := by
  unfold liftEdgeDeletedSubgraph; rfl

/-- Invariance of subgraph energies under OFPT edge erasure on `edgeDeletedGraph G e₀`. -/
theorem subgraphEnergy_edgeDeletedGraph_edgeErasedWeights [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} [G.Loopless] (hE : E(G) = Set.univ) (e₀ : E)
    (H : Graph V {e : E // e ≠ e₀}) (x : V → ℝ) (y : E → ℝ) :
    subgraphEnergy (edgeDeletedGraph G e₀) H
        (Sum.elim (edgeErasedWeights G x y e₀) (fun e ↦ y e.1)) =
      subgraphEnergy G (liftEdgeDeletedSubgraph H) (Sum.elim x y) := by
  classical
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e₀)
  let H' := liftEdgeDeletedSubgraph H
  rw [subgraphEnergy_def, subgraphEnergy_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hsite : (∑ s : V, facetVec (edgeDeletedGraph G e₀) H (Sum.inl s) *
      edgeErasedWeights G x y e₀ s) =
      (∑ s : V, facetVec G H' (Sum.inl s) * x s) + facetVec G H' (Sum.inr e₀) * y e₀ := by
    simp_rw [show ∀ s : V, facetVec (edgeDeletedGraph G e₀) H (Sum.inl s) *
        edgeErasedWeights G x y e₀ s = facetVec G H' (Sum.inl s) * x s +
          if G.Inc e₀ s then (if s ∈ V(H) then y e₀ else 0) else 0 from fun s ↦ by
      rw [facetVec_inl, facetVec_inl, edgeErasedWeights_apply]
      by_cases hs : s ∈ V(H) <;> by_cases hinc : G.Inc e₀ s <;> simp [H', hs, hinc],
      Finset.sum_add_distrib]
    rw [sum_ite_inc_mul hlink, facetVec_inr_of_isLink hlink (by simp [H'])]; simp [H', add_mul]
  have hedge : (∑ f : {e : E // e ≠ e₀}, facetVec (edgeDeletedGraph G e₀) H (Sum.inr f) * y f.1) +
      facetVec G H' (Sum.inr e₀) * y e₀ = ∑ f : E, facetVec G H' (Sum.inr f) * y f := by
    rw [← Finset.add_sum_erase Finset.univ (fun f ↦ facetVec G H' (Sum.inr f) * y f)
      (Finset.mem_univ e₀), add_comm]; congr 1
    refine Finset.sum_bij (fun (f : {e : E // e ≠ e₀}) _ ↦ f.1)
      (fun f _ ↦ Finset.mem_erase.2 ⟨f.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun f hf ↦ ⟨⟨f, (Finset.mem_erase.1 hf).1⟩, Finset.mem_univ _, rfl⟩) fun ⟨f, hfe⟩ _ ↦ ?_
    by_cases hfH : (⟨f, hfe⟩ : {e : E // e ≠ e₀}) ∈ E(H)
    · rw [facetVec_inr_of_mem _ H hfH, facetVec_inr_of_mem _ H' (by simp [H', hfe, hfH])]
    · obtain ⟨a, b, hl⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ f)
      rw [facetVec_inr_of_isLink ((edgeDeletedGraph_isLink G e₀ _ _ _).2 hl) hfH,
        facetVec_inr_of_isLink hl (by simp [H', hfH])]; simp [H']
  linarith

private noncomputable def wfIntegrand [Fintype V] [Fintype E] (G : Graph V E)
    (x : V → ℝ) (y : E → ℝ) (t : V → ℝ) : ℝ :=
  (∏ s : V, Real.exp (-x s * t s)) * (∏ e : E, edgePropagator G y t e)

private theorem integrable_indicator_Ioi_exp_neg {a : ℝ} (ha : 0 < a) :
    Integrable ((Set.Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-a * r))) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0).integrable_indicator measurableSet_Ioi

private theorem integrable_prod_Ioi_exp_neg [Fintype V] {x : V → ℝ} (hx : ∀ s, 0 < x s) :
    Integrable (fun t : V → ℝ ↦
      ∏ s : V, (Set.Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-x s * r)) (t s)) volume := by
  rw [volume_pi]; exact Integrable.fintype_prod fun s ↦ integrable_indicator_Ioi_exp_neg (hx s)

private theorem measurableSet_positiveOrthant (V : Type*) [Countable V] :
    MeasurableSet (positiveOrthant V) := by
  rw [show positiveOrthant V = Set.pi Set.univ (fun _ : V ↦ Set.Ioi (0 : ℝ)) by
    ext t; simp [mem_positiveOrthant_iff]]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

private theorem indicator_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    (S : ∀ i, Set (α i)) (f : ∀ i, α i → ℝ) (t : ∀ i, α i) :
    (Set.pi Set.univ S).indicator (fun u ↦ ∏ i, f i (u i)) t =
      ∏ i, (S i).indicator (f i) (t i) := by
  by_cases ht : t ∈ Set.pi Set.univ S
  · rw [Set.indicator_of_mem ht]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (ht i (Set.mem_univ i)) _).symm
  · obtain ⟨i₀, hi₀⟩ := not_forall.1 ((Set.mem_univ_pi).not.1 ht)
    rw [Set.indicator_of_notMem ht, Finset.prod_eq_zero (Finset.mem_univ i₀)
      (Set.indicator_of_notMem hi₀ _)]

private theorem bulkPropagator_nonneg_and_le {y a b : ℝ} (hy : 0 < y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    0 ≤ bulkPropagator y a b ∧ bulkPropagator y a b ≤ (2 * y)⁻¹ ∧ bulkPropagator y a b ≤ a := by
  rw [bulkPropagator_def]
  have hab : |a - b| ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩
  have hle2 : Real.exp (-y * |a - b|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (a - b)])
  refine ⟨div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))) (by positivity),
    (div_le_iff₀ (by positivity)).2
      (by linarith [Real.exp_pos (-y * (a + b)), mul_inv_cancel₀ (by positivity : 2 * y ≠ 0)]), ?_⟩
  have hmin : (a + b) - |a - b| ≤ 2 * a := by
    rcases le_or_gt a b with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.2 h)]; rw [abs_of_pos (sub_pos.2 h)]] <;> linarith
  rw [div_le_iff₀ (by positivity), show Real.exp (-y * |a - b|) - Real.exp (-y * (a + b)) =
      Real.exp (-y * |a - b|) * (1 - Real.exp (-(y * ((a + b) - |a - b|)))) by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  calc Real.exp (-y * |a - b|) * (1 - Real.exp (-(y * ((a + b) - |a - b|))))
      ≤ 1 * (y * ((a + b) - |a - b|)) := mul_le_mul hle2
        (by linarith [Real.add_one_le_exp (-(y * ((a + b) - |a - b|)))])
        (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))) zero_le_one
    _ ≤ a * (2 * y) := by nlinarith [hy.le]

private theorem bulkPropagator_add_const (y a b r : ℝ) : bulkPropagator y (a + r) (b + r) =
    bulkPropagator y a b +
      ((1 - Real.exp (-2 * y * r)) / (2 * y)) * Real.exp (-y * (a + b)) := by
  by_cases hy : y = 0
  · simp [bulkPropagator_def, hy]
  · rw [bulkPropagator_def, bulkPropagator_def, show (a + r) - (b + r) = a - b by ring,
      show Real.exp (-y * ((a + r) + (b + r))) = Real.exp (-2 * y * r) * Real.exp (-y * (a + b))
        by rw [← Real.exp_add]; congr 1; ring]; field_simp; ring

private noncomputable def edgePropBound (G : Graph V E) (y : E → ℝ) (e : E) : ℝ := by
  classical exact if e ∈ E(G) then (2 * y e)⁻¹ else 1

private theorem edgePropBound_nonneg {G : Graph V E} {y : E → ℝ} (hy : ∀ e ∈ E(G), 0 < y e)
    (e : E) : 0 ≤ edgePropBound G y e := by
  classical unfold edgePropBound
  split_ifs with he <;> [exact inv_nonneg.2 (by positivity [hy e he]); exact zero_le_one]

private theorem edgePropagator_bounds {G : Graph V E} {y : E → ℝ} (hy : ∀ e ∈ E(G), 0 < y e)
    {t : V → ℝ} (ht : ∀ s, 0 ≤ t s) (e : E) :
    0 ≤ edgePropagator G y t e ∧ edgePropagator G y t e ≤ edgePropBound G y e := by
  classical unfold edgePropBound; by_cases he : e ∈ E(G)
  · obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
    rw [edgePropagator_of_isLink hlink, ite_eq_left he]
    exact ⟨(bulkPropagator_nonneg_and_le (hy e he) (ht u) (ht v)).1,
      (bulkPropagator_nonneg_and_le (hy e he) (ht u) (ht v)).2.1⟩
  · rw [edgePropagator_of_not_mem he, ite_eq_right he]; exact ⟨zero_le_one, le_rfl⟩

private theorem wfIntegrand_nonneg [Fintype V] [Fintype E] {G : Graph V E} {x : V → ℝ}
    {y : E → ℝ} (hy : ∀ e ∈ E(G), 0 < y e) {t : V → ℝ} (ht : t ∈ positiveOrthant V) :
    0 ≤ wfIntegrand G x y t :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Finset.prod_nonneg fun e _ ↦
    (edgePropagator_bounds hy (fun s ↦ (mem_positiveOrthant_iff.1 ht s).le) e).1)

private theorem integrableOn_wfIntegrand [Fintype V] [Fintype E] (G : Graph V E)
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e ∈ E(G), 0 < y e) :
    IntegrableOn (wfIntegrand G x y) (positiveOrthant V) volume := by
  classical rw [← integrable_indicator_iff (measurableSet_positiveOrthant V)]
  have hm : Measurable (wfIntegrand G x y) := Measurable.mul
    (Finset.measurable_prod _ fun _ _ ↦ by fun_prop) (Finset.measurable_prod _ fun e _ ↦ by
      by_cases he : e ∈ E(G)
      · obtain ⟨_, _, hl⟩ := G.exists_isLink_of_mem_edgeSet he
        simp_rw [edgePropagator_of_isLink hl, bulkPropagator_def]; fun_prop
      · simp_rw [edgePropagator_of_not_mem he]; exact measurable_const)
  refine ((integrable_prod_Ioi_exp_neg hx).const_mul (∏ e : E, edgePropBound G y e)).mono'
    (hm.indicator (measurableSet_positiveOrthant V)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ positiveOrthant V
  · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (wfIntegrand_nonneg hy ht)]
    have hp := mem_positiveOrthant_iff.1 ht
    have hb := fun e ↦ edgePropagator_bounds hy (fun s ↦ (hp s).le) e
    dsimp only [wfIntegrand]; rw [Finset.prod_congr rfl fun s _ ↦
      Set.indicator_of_mem (Set.mem_Ioi.2 (hp s)) _, mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun e _ ↦ (hb e).1) fun e _ ↦
      (hb e).2) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun e _ ↦ edgePropBound_nonneg hy e)
      (Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)

/-- Base case of the OFPT recursion: a graph with no edges has factorized wavefunction integrand
`∏ s, (x s)⁻¹`. -/
theorem wavefunctionIntegrand_eq_prod_noEdge [Fintype V] [Fintype E] {G : Graph V E}
    (hE : E(G) = ∅) {x : V → ℝ} (hx : ∀ s, 0 < x s) (y : E → ℝ) :
    wavefunctionIntegrand G x y = ∏ s : V, (x s)⁻¹ := by
  rw [wavefunctionIntegrand_def]
  simp_rw [show ∀ t : V → ℝ, (∏ s : V, Real.exp (-x s * t s)) *
      (∏ e : E, edgePropagator G y t e) = ∏ s : V, Real.exp (-x s * t s) from fun t ↦ by
    simp [fun e : E ↦ edgePropagator_of_not_mem (hE ▸ Set.notMem_empty e) y t],
    ← integral_indicator (measurableSet_positiveOrthant V), show positiveOrthant V =
      Set.pi Set.univ (fun _ : V ↦ Set.Ioi (0 : ℝ)) by ext t; simp [mem_positiveOrthant_iff],
    indicator_pi_prod (fun _ : V ↦ Set.Ioi (0 : ℝ)) (fun s r ↦ Real.exp (-x s * r)),
    integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun s _ ↦ by
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (neg_lt_zero.2 (hx s)) 0]
    simp [div_eq_mul_inv]

/-- Connected subgraph induced on a single connected component `C : G.ConnectedComponent` as a
standalone graph on `V(C.1)` and `E(C.1)`. -/
def componentSubgraph (G : Graph V E) (C : G.ConnectedComponent) : Graph V(C.1) E(C.1) where
  vertexSet := Set.univ; edgeSet := Set.univ; IsLink e u v := C.1.IsLink e.1 u.1 v.1
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (h1.left_eq_or_eq h2).imp Subtype.ext Subtype.ext
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ let ⟨u, v, hl⟩ := C.1.exists_isLink_of_mem_edgeSet e.2
    ⟨⟨u, hl.left_mem⟩, ⟨v, hl.right_mem⟩, hl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp] theorem componentSubgraph_vertexSet (G : Graph V E) (C : G.ConnectedComponent) :
    V(componentSubgraph G C) = Set.univ := by unfold componentSubgraph; rfl
@[simp] theorem componentSubgraph_edgeSet (G : Graph V E) (C : G.ConnectedComponent) :
    E(componentSubgraph G C) = Set.univ := by unfold componentSubgraph; rfl
@[simp] theorem componentSubgraph_isLink (G : Graph V E) (C : G.ConnectedComponent)
    (e : E(C.1)) (u v : V(C.1)) :
    (componentSubgraph G C).IsLink e u v ↔ C.1.IsLink e.1 u.1 v.1 := by
  unfold componentSubgraph; rfl

theorem componentSubgraph_loopless {G : Graph V E} [G.Loopless] (C : G.ConnectedComponent) :
    (componentSubgraph G C).Loopless where
  not_isLoopAt e x h := G.not_isLoopAt e.1 x.1
    (((componentSubgraph_isLink G C e x x).1 h).mono C.property.le)

theorem componentSubgraph_connected (G : Graph V E) (C : G.ConnectedComponent) :
    (componentSubgraph G C).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨u₀, hu₀⟩ := C.property.connected.nonempty
  refine ⟨⟨⟨u₀, hu₀⟩, by simp⟩, fun ⟨x, hx⟩ ⟨y, hy⟩ _ _ ↦ ?_⟩
  obtain ⟨w⟩ := (reachable_def.1 (C.property.connected.reachable hx hy)).2
  have hwalk : ∀ {a b : V} (ha : a ∈ V(C.1)) (hb : b ∈ V(C.1)), C.1.Walk a b →
      (componentSubgraph G C).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun ha hb p ↦ by
    induction p with
    | nil => exact Reachable.refl (by simp)
    | @cons _ _ _ _ h _ ih => exact ((componentSubgraph_isLink G C ⟨_, h.edge_mem⟩
        ⟨_, ha⟩ ⟨_, h.right_mem⟩).2 h).reachable.trans (ih h.right_mem hb)
  exact hwalk hx hy w

/-- Connected-component factorization of the wavefunction integrand (`CP_CR.tex:1944-1951`). -/
theorem wavefunctionIntegrand_eq_prod_components [Fintype V] [Fintype E] {G : Graph V E}
    (hV : V(G) = Set.univ) {x : V → ℝ} {y : E → ℝ}
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype V(C.1)]
    [∀ C : G.ConnectedComponent, Fintype E(C.1)] :
    wavefunctionIntegrand G x y =
      ∏ C : G.ConnectedComponent,
        wavefunctionIntegrand (componentSubgraph G C) (fun s ↦ x s.1) (fun e ↦ y e.1) := by
  classical
  let eV : (Σ C : G.ConnectedComponent, V(C.1)) ≃ V :=
    ⟨fun p ↦ p.2.1, fun s ↦ ⟨G.connectedComponentOf s (hV ▸ trivial),
      ⟨s, G.mem_vertexSet_connectedComponentOf_self _⟩⟩, fun ⟨C, ⟨s, hs⟩⟩ ↦ by
        have hC : G.connectedComponentOf s (hV ▸ trivial) = C :=
          (C.eq_connectedComponentOf hs).symm
        cases hC; rfl, fun _ ↦ rfl⟩
  let eE : (Σ C : G.ConnectedComponent, E(C.1)) ≃ {e : E // e ∈ E(G)} :=
    ⟨fun p ↦ ⟨p.2.1, p.1.property.le.edgeSet_mono p.2.2⟩, fun ⟨e, he⟩ ↦
      let h := G.exists_isLink_of_mem_edgeSet he
      let C := G.connectedComponentOf h.choose h.choose_spec.choose_spec.left_mem
      ⟨C, ⟨e, C.property.isClosedSubgraph.closed h.choose_spec.choose_spec.inc_left
        (G.mem_vertexSet_connectedComponentOf_self _)⟩⟩, fun ⟨C, ⟨e, he⟩⟩ ↦ by
      have h := G.exists_isLink_of_mem_edgeSet (C.property.le.edgeSet_mono he)
      have hC : G.connectedComponentOf h.choose h.choose_spec.choose_spec.left_mem = C :=
        (C.eq_connectedComponentOf ((C.property.le.isLink_iff he).2
          h.choose_spec.choose_spec).left_mem).symm
      cases hC; rfl, fun _ ↦ rfl⟩
  let eqv := (MeasurableEquiv.piCurry (fun _ _ ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eV)
  have hmp : MeasurePreserving eqv volume volume := by
    change MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eV ∘
      (MeasurableEquiv.piCurry (fun _ _ ↦ ℝ)).symm) volume volume
    rw [volume_pi (α := fun C : G.ConnectedComponent ↦ V(C.1) → ℝ),
      volume_pi (α := fun _ : V ↦ ℝ),
      show (fun C : G.ConnectedComponent ↦ (volume : Measure (V(C.1) → ℝ))) =
        fun _ ↦ Measure.pi fun _ ↦ volume from funext fun _ ↦ volume_pi]
    exact (measurePreserving_piCongrLeft (fun _ : V ↦ (volume : Measure ℝ)) eV).comp
      (TauCeti.measurePreserving_piCurry (X := fun (C : G.ConnectedComponent) (_ : V(C.1)) ↦ ℝ)
        (fun _ _ ↦ (volume : Measure ℝ))).symm
  have heqv_apply (t : (C : G.ConnectedComponent) → V(C.1) → ℝ) (C) (s : V(C.1)) :
      eqv t s.1 = t C s := by
    change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eV)
      ((MeasurableEquiv.piCurry (fun _ _ ↦ ℝ)).symm t) (eV ⟨C, s⟩) = t C s
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; rfl
  have hpre : eqv ⁻¹' positiveOrthant V =
      Set.pi Set.univ fun C : G.ConnectedComponent ↦ positiveOrthant V(C.1) := by
    ext t; simp only [Set.mem_preimage, mem_positiveOrthant_iff, Set.mem_univ_pi]
    exact ⟨fun h C s ↦ heqv_apply t C s ▸ h s.1, fun h s ↦ by
      obtain ⟨⟨C, sc⟩, rfl⟩ := eV.surjective s; exact (heqv_apply t C sc).symm ▸ h C sc⟩
  have hfactor (t : (C : G.ConnectedComponent) → V(C.1) → ℝ) :
      (∏ s : V, Real.exp (-x s * eqv t s)) * (∏ e : E, edgePropagator G y (eqv t) e) =
        ∏ C : G.ConnectedComponent, (∏ s : V(C.1), Real.exp (-x s.1 * t C s)) *
          (∏ e : E(C.1), edgePropagator (componentSubgraph G C) (fun e ↦ y e.1) (t C) e) := by
    rw [Finset.prod_mul_distrib]; congr 1
    · rw [← Fintype.prod_equiv eV (fun p ↦ Real.exp (-x p.2.1 * eqv t p.2.1))
        (fun s ↦ Real.exp (-x s * eqv t s)) (fun _ ↦ rfl), Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun C _ ↦ Finset.prod_congr rfl fun s _ ↦ by rw [heqv_apply]
    · have : Fintype {e : E // e ∈ E(G)} := Fintype.ofFinite _
      rw [show (∏ e : E, edgePropagator G y (eqv t) e) =
          ∏ e : {e : E // e ∈ E(G)}, edgePropagator G y (eqv t) e.1 from
        (Finset.prod_subset (Finset.subset_univ (Finset.univ.filter (· ∈ E(G)))) fun e _ he ↦
          edgePropagator_of_not_mem (by simpa using he) y (eqv t)).symm.trans
          (Finset.prod_subtype _ (fun _ ↦ by simp) _),
        ← Fintype.prod_equiv eE (fun p ↦ edgePropagator G y (eqv t) p.2.1) _ (fun _ ↦ rfl),
        Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun C _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
      obtain ⟨u, v, hl⟩ := C.1.exists_isLink_of_mem_edgeSet e.2
      rw [edgePropagator_of_isLink (hl.mono C.property.le), edgePropagator_of_isLink
        ((componentSubgraph_isLink G C e ⟨u, hl.left_mem⟩ ⟨v, hl.right_mem⟩).2 hl),
        heqv_apply t C ⟨u, hl.left_mem⟩, heqv_apply t C ⟨v, hl.right_mem⟩]
  rw [wavefunctionIntegrand_def, ← hmp.setIntegral_preimage_emb eqv.measurableEmbedding, hpre]
  simp_rw [hfactor, ← integral_indicator (MeasurableSet.univ_pi fun _ ↦
      measurableSet_positiveOrthant _),
    indicator_pi_prod (fun C : G.ConnectedComponent ↦ positiveOrthant V(C.1)) (fun C u ↦
      (∏ s : V(C.1), Real.exp (-x s.1 * u s)) *
        (∏ e : E(C.1), edgePropagator (componentSubgraph G C) (fun e ↦ y e.1) u e)),
    integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun C _ ↦ by
    rw [integral_indicator (measurableSet_positiveOrthant _), wavefunctionIntegrand_def]

private theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {M r : ℝ}
    (hM1 : 1 ≤ M) (ha : ∀ i ∈ s, |a i| ≤ M) (hb : ∀ i ∈ s, |b i| ≤ M)
    (hdiff : ∀ i ∈ s, |a i - b i| ≤ r) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * r * M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have ha_s : ∀ i ∈ s, |a i| ≤ M := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hr0 : 0 ≤ r := (abs_nonneg _).trans (hdiff x (Finset.mem_insert_self x s))
    have hih := ih ha_s (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
    have hprod : |∏ i ∈ s, a i| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ha_s).trans_eq (by simp)
    have h1 := mul_le_mul_of_nonneg_left ((pow_succ M s.card).symm ▸
      le_mul_of_one_le_right (pow_nonneg (by linarith) _) hM1) hr0
    have := hdiff x (Finset.mem_insert_self x s); have := hb x (Finset.mem_insert_self x s)
    calc |a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i|
        = |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := by congr 1; ring
      _ ≤ |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ r * M ^ s.card + M * ((s.card : ℝ) * r * M ^ s.card) := by gcongr
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * r * M ^ (s.card + 1) := by
          rw [pow_succ] at h1 ⊢; push_cast; linarith

private theorem ofpt_slab_integral_bound [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e ∈ E(G), 0 < y e)
    (eOf : V → E) (vOf : V → V) (hlinkOf : ∀ s : V, G.IsLink (eOf s) s (vOf s))
    (hf_int : IntegrableOn (wfIntegrand G x y) (positiveOrthant V) volume)
    (s₀ : V) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable ({u ∈ positiveOrthant V | u s₀ ≤ ρ}.indicator (wfIntegrand G x y)) volume ∧
      ∫ u, {u ∈ positiveOrthant V | u s₀ ≤ ρ}.indicator (wfIntegrand G x y) u ≤
        ((∏ e ∈ Finset.univ.erase (eOf s₀), edgePropBound G y e) *
          ∏ s ∈ Finset.univ.erase s₀, (x s)⁻¹) * ρ ^ 2 := by
  let slab : Set (V → ℝ) := {u ∈ positiveOrthant V | u s₀ ≤ ρ}
  let C_er : ℝ := ∏ e ∈ Finset.univ.erase (eOf s₀), edgePropBound G y e
  let fac : V → ℝ → ℝ := fun s a ↦ if s = s₀ then (Set.Ioc (0 : ℝ) ρ).indicator (fun _ ↦ 1) a
    else (Set.Ioi (0 : ℝ)).indicator (fun b ↦ Real.exp (-x s * b)) a
  have hfac0 (s : V) (a : ℝ) : 0 ≤ fac s a := by
    dsimp only [fac]; split_ifs <;> exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  let dom (u : V → ℝ) : ℝ := (ρ * C_er) * ∏ s : V, fac s (u s)
  have hslab_int : Integrable (slab.indicator (wfIntegrand G x y)) volume :=
    (hf_int.mono_set (fun _ (h : _ ∈ slab) ↦ h.1)).integrable_indicator
      ((measurableSet_positiveOrthant V).inter (measurableSet_le (measurable_pi_apply s₀)
        measurable_const))
  have hdom_int : Integrable dom volume := by
    refine Integrable.const_mul ?_ (ρ * C_er); rw [volume_pi]
    exact Integrable.fintype_prod fun s ↦ by
      by_cases hs : s = s₀ <;> simp only [fac, hs, ↓reduceIte]
      exacts [(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc,
        integrable_indicator_Ioi_exp_neg (hx s)]
  have hle_dom (u : V → ℝ) : slab.indicator (wfIntegrand G x y) u ≤ dom u := by
    by_cases hu : u ∈ slab
    · rw [Set.indicator_of_mem hu]; dsimp only [wfIntegrand, dom]; rw [mul_comm (ρ * C_er)]
      have hp := mem_positiveOrthant_iff.1 hu.1
      have hb := fun e ↦ edgePropagator_bounds hy (fun s ↦ (hp s).le) e
      refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun s _ ↦ ?_) ?_
        (Finset.prod_nonneg fun e _ ↦ (hb e).1) (Finset.prod_nonneg fun s _ ↦ hfac0 s (u s))
      · dsimp only [fac]; by_cases hs : s = s₀
        · subst hs; rw [ite_eq_left rfl, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hp s, hu.2⟩)]
          exact Real.exp_le_one_iff.2 (by nlinarith [hx s, hp s])
        · rw [ite_eq_right hs, Set.indicator_of_mem (Set.mem_Ioi.2 (hp s))]
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (eOf s₀))]
        exact mul_le_mul (by rw [edgePropagator_of_isLink (hlinkOf s₀)]; exact
            (bulkPropagator_nonneg_and_le (hy _ (hlinkOf s₀).edge_mem) (hp s₀).le
              (hp (vOf s₀)).le).2.2.trans hu.2)
          (Finset.prod_le_prod₀ (fun e _ ↦ (hb e).1) fun e _ ↦ (hb e).2)
          (Finset.prod_nonneg fun e _ ↦ (hb e).1) hρ.le
    · rw [Set.indicator_of_notMem hu]; exact mul_nonneg (mul_nonneg hρ.le
        (Finset.prod_nonneg fun e _ ↦ edgePropBound_nonneg hy e))
        (Finset.prod_nonneg fun s _ ↦ hfac0 s (u s))
  have hdom_eval : ∫ u, dom u = (C_er * ∏ s ∈ Finset.univ.erase s₀, (x s)⁻¹) * ρ ^ 2 := by
    dsimp only [dom]; rw [integral_const_mul, integral_fintype_prod_volume_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
      show ∫ a, fac s₀ a = ρ by simp [fac, Measure.real_def, ENNReal.toReal_ofReal hρ.le],
      Finset.prod_congr rfl fun s hs ↦ show ∫ a, fac s a = (x s)⁻¹ by
        simp only [fac, ite_eq_right (Finset.mem_erase.1 hs).1, integral_indicator
          measurableSet_Ioi, integral_exp_mul_Ioi (neg_lt_zero.2 (hx s)) 0]
        simp [div_eq_mul_inv]]; ring
  exact ⟨hslab_int, (integral_mono hslab_int hdom_int hle_dom).trans_eq hdom_eval⟩

private theorem ofpt_shift_diff_bound [Fintype V] [Fintype E]
    {G : Graph V E} (hnoIso : ∀ s : V, ∃ e, G.Inc e s) {x : V → ℝ} {y : E → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e ∈ E(G), 0 < y e)
    (hf_int : IntegrableOn (wfIntegrand G x y) (positiveOrthant V) volume) :
    ∃ C_bd : ℝ,
      (∀ ρ : ℝ, 0 < ρ → Integrable ((positiveOrthant V).indicator fun t : V → ℝ ↦
        wfIntegrand G x y (fun s ↦ t s + ρ)) volume) ∧
      (∀ ρ : ℝ, 0 < ρ →
        0 ≤ (∫ t in positiveOrthant V, wfIntegrand G x y t) -
          ∫ t in positiveOrthant V, wfIntegrand G x y (fun s ↦ t s + ρ) ∧
        (∫ t in positiveOrthant V, wfIntegrand G x y t) -
          ∫ t in positiveOrthant V, wfIntegrand G x y (fun s ↦ t s + ρ) ≤ C_bd * ρ ^ 2) := by
  classical
  let eOf : V → E := fun s ↦ (hnoIso s).choose
  let S_r (ρ : ℝ) : Set (V → ℝ) := {u | ∀ s, ρ < u s}
  have hS_meas (ρ : ℝ) : MeasurableSet (S_r ρ) := (show S_r ρ = Set.pi Set.univ
    fun _ : V ↦ Set.Ioi ρ by ext; simp [S_r]) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hS_sub {ρ : ℝ} (hρ : 0 < ρ) : S_r ρ ⊆ positiveOrthant V :=
    fun _ hu ↦ mem_positiveOrthant_iff.2 fun s ↦ lt_trans hρ (hu s)
  have hshift_ind (ρ : ℝ) : (positiveOrthant V).indicator
      (fun t : V → ℝ ↦ wfIntegrand G x y (fun s ↦ t s + ρ)) =
      fun t ↦ (S_r ρ).indicator (wfIntegrand G x y) (t + fun _ ↦ ρ) := by
    ext t; by_cases ht : t ∈ positiveOrthant V
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem fun s ↦ by
        simpa [S_r] using mem_positiveOrthant_iff.1 ht s]; rfl
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem fun h ↦ ht <|
        mem_positiveOrthant_iff.2 fun s ↦ by have := h s; dsimp [S_r] at this; linarith]
  refine ⟨∑ s₀ : V, (∏ e ∈ Finset.univ.erase (eOf s₀), edgePropBound G y e) *
      ∏ s ∈ Finset.univ.erase s₀, (x s)⁻¹, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · rw [hshift_ind ρ]
    exact ((measurePreserving_add_right volume (fun _ : V ↦ ρ)).integrable_comp_emb
      (MeasurableEquiv.addRight (fun _ : V ↦ ρ)).measurableEmbedding).2
      ((hf_int.mono_set (hS_sub hρ)).integrable_indicator (hS_meas ρ))
  · have hsub_int : (∫ t in positiveOrthant V, wfIntegrand G x y t) -
        ∫ t in positiveOrthant V, wfIntegrand G x y (fun s ↦ t s + ρ) =
        ∫ u in positiveOrthant V \ S_r ρ, wfIntegrand G x y u := by
      rw [show ∫ t in positiveOrthant V, wfIntegrand G x y (fun s ↦ t s + ρ) =
          ∫ u in S_r ρ, wfIntegrand G x y u from by
        rw [← integral_indicator (measurableSet_positiveOrthant V), hshift_ind ρ,
          integral_add_right_eq_self (fun u ↦ (S_r ρ).indicator (wfIntegrand G x y) u) _,
          integral_indicator (hS_meas ρ)], ← setIntegral_sdiff (hS_meas ρ) hf_int (hS_sub hρ)]
    refine ⟨hsub_int ▸ setIntegral_nonneg ((measurableSet_positiveOrthant V).diff (hS_meas ρ))
      (fun u hu ↦ wfIntegrand_nonneg hy hu.1), ?_⟩
    let slab (s₀ : V) : Set (V → ℝ) := {u ∈ positiveOrthant V | u s₀ ≤ ρ}
    have hslab (s₀ : V) := ofpt_slab_integral_bound hx hy eOf
      (fun s ↦ (hnoIso s).choose_spec.other) (fun s ↦ (hnoIso s).choose_spec.isLink_other)
      hf_int s₀ hρ
    have h0 (s) (u) : 0 ≤ (slab s).indicator (wfIntegrand G x y) u :=
      Set.indicator_nonneg (fun (_ : V → ℝ) (hv : _ ∈ slab s) ↦ wfIntegrand_nonneg hy hv.1) _
    rw [hsub_int, ← integral_indicator ((measurableSet_positiveOrthant V).diff (hS_meas ρ))]
    refine (integral_mono ((hf_int.mono_set Set.sdiff_subset).integrable_indicator
        ((measurableSet_positiveOrthant V).diff (hS_meas ρ)))
        (integrable_finsetSum Finset.univ fun s₀ _ ↦ (hslab s₀).1) fun u ↦ ?_).trans
        ((integral_finsetSum Finset.univ fun s₀ _ ↦ (hslab s₀).1).symm ▸
          (Finset.sum_le_sum fun s₀ _ ↦ (hslab s₀).2).trans_eq (by rw [← Finset.sum_mul]))
    by_cases hu : u ∈ positiveOrthant V \ S_r ρ
    · obtain ⟨s₀, hs₀⟩ := not_forall.1 hu.2; rw [Set.indicator_of_mem hu]
      exact (Set.indicator_of_mem (⟨hu.1, not_lt.1 hs₀⟩ : u ∈ slab s₀) _).symm.trans_le
        (Finset.single_le_sum (fun s _ ↦ h0 s u) (Finset.mem_univ s₀))
    · rw [Set.indicator_of_notMem hu]; exact Finset.sum_nonneg fun s _ ↦ h0 s u

private theorem edgePropagator_shift_sub_le {G : Graph V E} {y : E → ℝ}
    (hy : ∀ e ∈ E(G), 0 < y e) {t : V → ℝ} (ht : ∀ s, 0 < t s) {r : ℝ} (hr : 0 < r) (e : E) :
    |edgePropagator G y (fun s ↦ t s + r) e - edgePropagator G y t e| ≤ r := by
  by_cases he : e ∈ E(G)
  · obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
    simp only [edgePropagator_of_isLink hlink, bulkPropagator_add_const, add_sub_cancel_left]
    have hypos := hy e he
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2
      (by nlinarith))) (by positivity)) (Real.exp_pos _).le)]
    exact (mul_le_mul ((div_le_iff₀ (by positivity)).2
        (by linarith [Real.add_one_le_exp (-2 * y e * r)]))
      (Real.exp_le_one_iff.2 (by nlinarith [ht u, ht v]))
      (Real.exp_pos _).le hr.le).trans_eq (mul_one _)
  · simp [edgePropagator_of_not_mem he, hr.le]

private noncomputable def wfShiftLipConst [Fintype V] [Fintype E]
    (G : Graph V E) (x : V → ℝ) (y : E → ℝ) : ℝ :=
  (∑ s : V, x s) * (∏ e : E, edgePropBound G y e) +
    (Fintype.card E : ℝ) * (1 + ∑ e : E, edgePropBound G y e) ^ Fintype.card E

private theorem abs_wfIntegrand_shift_sub_le [Fintype V] [Fintype E] {G : Graph V E}
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e ∈ E(G), 0 < y e)
    {t : V → ℝ} (ht : ∀ s, 0 < t s) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    |wfIntegrand G x y (fun s ↦ t s + r₀) - wfIntegrand G x y t| ≤
      (wfShiftLipConst G x y * ∏ s : V, Real.exp (-x s * t s)) * r₀ := by
  let X : ℝ := ∑ s : V, x s; let M : ℝ := 1 + ∑ e : E, edgePropBound G y e
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun e _ ↦ edgePropBound_nonneg hy e)
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun s _ ↦ (hx s).le
  have hCe_le_M (e : E) : edgePropBound G y e ≤ M := (Finset.single_le_sum
    (fun e' _ ↦ edgePropBound_nonneg hy e') (Finset.mem_univ e)).trans (by linarith)
  let P (ρ : ℝ) : ℝ := ∏ s : V, Real.exp (-x s * (t s + ρ))
  let Q (ρ : ℝ) : ℝ := ∏ e : E, edgePropagator G y (fun s ↦ t s + ρ) e
  have hP0 : P 0 = ∏ s : V, Real.exp (-x s * t s) := by simp [P]
  have hP_pos : 0 ≤ P 0 := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hP_diff : |P r₀ - P 0| ≤ (X * r₀) * P 0 := by
    rw [show P r₀ = Real.exp (-X * r₀) * P 0 from by
        simp only [P, ← Real.exp_sum, ← Real.exp_add]; congr 1
        simp only [X, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← sub_one_mul, abs_mul,
      abs_of_nonneg hP_pos, abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 (by nlinarith)))]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-X * r₀)]) hP_pos
  have hb_r₀ := fun e ↦
    edgePropagator_bounds (t := fun s ↦ t s + r₀) hy (fun s ↦ by linarith [ht s]) e
  have hQr₀_nonneg : 0 ≤ Q r₀ := Finset.prod_nonneg fun e _ ↦ (hb_r₀ e).1
  have hQr₀_le : Q r₀ ≤ ∏ e : E, edgePropBound G y e :=
    Finset.prod_le_prod₀ (fun e _ ↦ (hb_r₀ e).1) fun e _ ↦ (hb_r₀ e).2
  have hQ_diff : |Q r₀ - Q 0| ≤ (Fintype.card E : ℝ) * r₀ * M ^ Fintype.card E := by
    simpa only [Finset.card_univ] using abs_prod_sub_prod_le Finset.univ hM1
      (fun e _ ↦ by rw [abs_of_nonneg (hb_r₀ e).1]; exact (hb_r₀ e).2.trans (hCe_le_M e))
      (fun e _ ↦ by have hb := edgePropagator_bounds (t := t) hy (fun s ↦ (ht s).le) e
                    simpa [abs_of_nonneg hb.1] using hb.2.trans (hCe_le_M e))
      fun e _ ↦ by simpa only [add_zero] using edgePropagator_shift_sub_le hy ht hr₀ e
  calc |wfIntegrand G x y (fun s ↦ t s + r₀) - wfIntegrand G x y t|
      = |(P r₀ - P 0) * Q r₀ + P 0 * (Q r₀ - Q 0)| := by
        dsimp only [wfIntegrand, P, Q]; simp only [add_zero]; congr 1; ring
    _ ≤ |P r₀ - P 0| * |Q r₀| + |P 0| * |Q r₀ - Q 0| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ ((X * r₀) * P 0) * (∏ e : E, edgePropBound G y e) +
          P 0 * ((Fintype.card E : ℝ) * r₀ * M ^ Fintype.card E) := by
        rw [abs_of_nonneg hQr₀_nonneg, abs_of_nonneg hP_pos]; gcongr
    _ = (wfShiftLipConst G x y * ∏ s : V, Real.exp (-x s * t s)) * r₀ := by
        dsimp only [wfShiftLipConst, X, M]; rw [hP0]; ring

private theorem hasDerivAt_exp_neg_mul (c : ℝ) :
    HasDerivAt (fun ρ ↦ Real.exp (-c * ρ)) (-c) 0 := by
  convert (Real.hasDerivAt_exp (-c * 0)).comp 0 ((hasDerivAt_id 0).const_mul (-c)) using 1
  · ext ρ; simp [neg_mul]
  · simp

private noncomputable def edgeShiftDeriv (G : Graph V E) (y : E → ℝ) (t : V → ℝ) (e : E) : ℝ := by
  classical exact if he : e ∈ E(G) then
    let h := G.exists_isLink_of_mem_edgeSet he
    Real.exp (-y e * (t h.choose + t h.choose_spec.choose)) else 0

private theorem hasDerivAt_edgePropagator_shift {G : Graph V E} {y : E → ℝ}
    (hy : ∀ e ∈ E(G), 0 < y e) (t : V → ℝ) (e : E) :
    HasDerivAt (fun ρ ↦ edgePropagator G y (fun s ↦ t s + ρ) e) (edgeShiftDeriv G y t e) 0 := by
  classical unfold edgeShiftDeriv; by_cases he : e ∈ E(G)
  · let h := G.exists_isLink_of_mem_edgeSet he; let u := h.choose; let v := h.choose_spec.choose
    rw [show (fun ρ ↦ edgePropagator G y (fun s ↦ t s + ρ) e) = fun ρ ↦
        bulkPropagator (y e) (t u) (t v) +
          ((1 - Real.exp (-2 * y e * ρ)) / (2 * y e)) * Real.exp (-y e * (t u + t v)) from
      funext fun ρ ↦ by
        rw [edgePropagator_of_isLink h.choose_spec.choose_spec, bulkPropagator_add_const]]
    have hfrac : HasDerivAt (fun ρ ↦ (1 - Real.exp (-2 * y e * ρ)) / (2 * y e)) 1 0 := by
      have hExp := hasDerivAt_exp_neg_mul (2 * y e); simp_rw [neg_mul] at hExp ⊢
      have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hExp).div_const (2 * y e)
      rwa [show (0 - -(2 * y e)) / (2 * y e) = 1 from by field_simp [(hy e he).ne']; ring] at hd
    convert (hasDerivAt_const (0 : ℝ) (bulkPropagator (y e) (t u) (t v))).add
      (hfrac.mul_const (Real.exp (-y e * (t u + t v)))) using 1; simp [he, u, v]
  · rw [show (fun ρ ↦ edgePropagator G y (fun s ↦ t s + ρ) e) = fun _ ↦ 1 from
      funext fun _ ↦ edgePropagator_of_not_mem he y _]
    convert hasDerivAt_const (0 : ℝ) (1 : ℝ) using 1; simp [he]

private theorem hasDerivAt_wfIntegrand_shift [Fintype V] [Fintype E] {G : Graph V E}
    [G.Loopless] (E_fin : Finset E) (hE_fin : ∀ e, e ∈ E_fin ↔ e ∈ E(G))
    {x : V → ℝ} {y : E → ℝ} (hy : ∀ e ∈ E(G), 0 < y e) (t : V → ℝ) :
    HasDerivAt (fun ρ ↦ wfIntegrand G x y (fun s ↦ t s + ρ))
      (-(∑ s : V, x s) * wfIntegrand G x y t +
        ∑ e ∈ E_fin, wfIntegrand (G.deleteEdges {e}) (edgeErasedWeights G x y e) y t) 0 := by
  classical
  let X : ℝ := ∑ s : V, x s; let P (ρ : ℝ) : ℝ := ∏ s : V, Real.exp (-x s * (t s + ρ))
  let Q (ρ : ℝ) : ℝ := ∏ e : E, edgePropagator G y (fun s ↦ t s + ρ) e
  have hP : HasDerivAt P (-X * P 0) 0 := by
    convert (hasDerivAt_exp_neg_mul X).mul_const (∏ s : V, Real.exp (-x s * t s)) using 1
    · funext ρ; simp only [P, ← Real.exp_sum, ← Real.exp_add]; congr 1
      simp only [X, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [P]
  have hQ : HasDerivAt Q (∑ e ∈ Finset.univ,
      (∏ e' ∈ Finset.univ.erase e, edgePropagator G y t e') * edgeShiftDeriv G y t e) 0 := by
    simpa [Q, smul_eq_mul, add_zero] using
      HasDerivAt.fun_finsetProd fun e _ ↦ hasDerivAt_edgePropagator_shift hy t e
  have hsum_eq : P 0 * (∑ e ∈ Finset.univ,
      (∏ e' ∈ Finset.univ.erase e, edgePropagator G y t e') * edgeShiftDeriv G y t e) =
      ∑ e ∈ E_fin, wfIntegrand (G.deleteEdges {e}) (edgeErasedWeights G x y e) y t := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ E_fin) fun e _ he ↦ by
      simp [edgeShiftDeriv, mt (hE_fin e).2 he]]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heG := (hE_fin e).1 he; let h := G.exists_isLink_of_mem_edgeSet heG
    let u := h.choose; let v := h.choose_spec.choose
    have hV_del : P 0 * Real.exp (-y e * (t u + t v)) =
        ∏ s : V, Real.exp (-edgeErasedWeights G x y e s * t s) := by
      simp only [P, add_zero, ← Real.exp_sum, ← Real.exp_add]; congr 1
      rw [← show (∑ s : V, (if G.Inc e s then -y e * t s else 0)) = -y e * (t u + t v) by
          rw [sum_ite_inc_mul h.choose_spec.choose_spec]; ring, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [edgeErasedWeights_apply]; split_ifs <;> ring
    have hE_del : (∏ e' ∈ Finset.univ.erase e, edgePropagator G y t e') =
        ∏ e' : E, edgePropagator (G.deleteEdges {e}) y t e' := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
        edgePropagator_of_not_mem (by simp : e ∉ E(G.deleteEdges {e})), one_mul]
      refine Finset.prod_congr rfl fun e' he' ↦ ?_
      by_cases he'G : e' ∈ E(G)
      · obtain ⟨_, _, hl⟩ := G.exists_isLink_of_mem_edgeSet he'G
        rw [edgePropagator_of_isLink hl, edgePropagator_of_isLink
          (by rw [Graph.deleteEdges_isLink]; exact ⟨hl, (Finset.mem_erase.1 he').1⟩)]
      · rw [edgePropagator_of_not_mem he'G,
          edgePropagator_of_not_mem fun hm ↦ he'G (Graph.deleteEdges_le.edgeSet_mono hm)]
    rw [show edgeShiftDeriv G y t e = Real.exp (-y e * (t u + t v)) by
      unfold edgeShiftDeriv; simp [heG, u, v]]
    dsimp only [wfIntegrand]; rw [← hV_del, ← hE_del]; ring
  convert hP.mul hQ using 1
  · funext ρ; rfl
  · rw [hsum_eq]; simp [X, P, Q, wfIntegrand]; ring

/-- General all-loop OFPT edge-erasure recursion on arbitrary `E(G) ⊆ Set.univ`
(`eq:cfOFPT`, `CP_CR.tex:783-826, 1944-1951`). -/
theorem wavefunctionIntegrand_ofpt_step_on_edgeSet [Fintype V] [Fintype E] [Nonempty V]
    {G : Graph V E} [G.Loopless] (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (E_fin : Finset E) (hE_fin : ∀ e, e ∈ E_fin ↔ e ∈ E(G))
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e ∈ E(G), 0 < y e) :
    wavefunctionIntegrand G x y =
      (∑ s : V, x s)⁻¹ *
        ∑ e ∈ E_fin,
          wavefunctionIntegrand (G.deleteEdges {e}) (edgeErasedWeights G x y e) y := by
  classical
  let f := wfIntegrand G x y; let I (ρ : ℝ) := ∫ t in positiveOrthant V, f (fun s ↦ t s + ρ)
  have hf_int := integrableOn_wfIntegrand G hx hy
  obtain ⟨C_bd, hshift_int, hdiff_bound⟩ := ofpt_shift_diff_bound hnoIso hx hy hf_int
  let X : ℝ := ∑ s : V, x s
  have hX : 0 < X := Finset.sum_pos (fun s _ ↦ hx s) Finset.univ_nonempty
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1); have hr_pos (n) : 0 < r n := by positivity
  have hr_tendsto : Tendsto r atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_zero : Tendsto (fun n ↦ (I (r n) - I 0) / r n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (hr_tendsto.const_mul C_bd).neg)
      tendsto_const_nhds
      (fun n ↦ (le_div_iff₀ (hr_pos n)).2 (by
        have h := (hdiff_bound (r n) (hr_pos n)).2; simp only [I, add_zero] at h ⊢; nlinarith))
      (fun n ↦ div_nonpos_of_nonpos_of_nonneg (by
        have h := (hdiff_bound (r n) (hr_pos n)).1; simp only [I, add_zero] at h ⊢; linarith)
        (hr_pos n).le)
  let g (ρ : ℝ) := (positiveOrthant V).indicator fun u ↦ f fun s ↦ u s + ρ
  let F (n : ℕ) (t : V → ℝ) := (g (r n) t - g 0 t) / r n
  let D_raw (t : V → ℝ) :=
    -X * f t + ∑ e ∈ E_fin, wfIntegrand (G.deleteEdges {e}) (edgeErasedWeights G x y e) y t
  let D := (positiveOrthant V).indicator D_raw
  have hg0_int : Integrable (g 0) volume := by
    rw [show g 0 = (positiveOrthant V).indicator f by simp [g]]
    exact hf_int.integrable_indicator (measurableSet_positiveOrthant V)
  let K := wfShiftLipConst G x y
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg hX.le
      (Finset.prod_nonneg fun e _ ↦ edgePropBound_nonneg hy e)) (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (add_nonneg zero_le_one
        (Finset.sum_nonneg fun e _ ↦ edgePropBound_nonneg hy e)) _))
  let bound (t : V → ℝ) :=
    K * ∏ s : V, (Set.Ioi (0 : ℝ)).indicator (fun a ↦ Real.exp (-x s * a)) (t s)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (((hshift_int (r n) (hr_pos n)).sub hg0_int).div_const (r n)).aestronglyMeasurable
  have hdom_tendsto : Tendsto (fun n ↦ (I (r n) - I 0) / r n) atTop (nhds (∫ t, D t)) := by
    refine (tendsto_integral_of_dominated_convergence bound hF_meas
      ((integrable_prod_Ioi_exp_neg hx).const_mul K) (fun n ↦ Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun t ↦ ?_)).congr fun n ↦ ?_
    · by_cases ht : t ∈ positiveOrthant V
      · have ht_pos := mem_positiveOrthant_iff.1 ht; have hr₀ := hr_pos n
        rw [show ‖F n t‖ = |f (fun s ↦ t s + r n) - f t| / r n by simp only [F, g,
          Set.indicator_of_mem ht, add_zero, Real.norm_eq_abs, abs_div, abs_of_pos hr₀],
          div_le_iff₀ hr₀]
        exact (abs_wfIntegrand_shift_sub_le hx hy ht_pos hr₀).trans_eq (by dsimp [bound, K]; rw
          [Finset.prod_congr rfl fun s _ ↦ Set.indicator_of_mem (Set.mem_Ioi.2 (ht_pos s)) _])
      · simp only [F, g, Set.indicator_of_notMem ht, sub_zero, zero_div, norm_zero]
        exact mul_nonneg hK0 (Finset.prod_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
    · by_cases ht : t ∈ positiveOrthant V
      · convert (hasDerivAt_wfIntegrand_shift (x := x) E_fin hE_fin hy t).tendsto_slope_zero.comp
          (tendsto_nhdsWithin_iff.2 ⟨hr_tendsto, Eventually.of_forall fun n ↦ (hr_pos n).ne'⟩)
          using 1
        · funext n; simp [F, g, Set.indicator_of_mem ht, smul_eq_mul, div_eq_inv_mul, f]
        · congr 1; simp [D, D_raw, f, X, Set.indicator_of_mem ht]
      · simp [F, g, D, Set.indicator_of_notMem ht]
    · dsimp only [F, g, I]; rw [integral_div, integral_sub (hshift_int (r n) (hr_pos n)) hg0_int,
        integral_indicator (measurableSet_positiveOrthant V),
        integral_indicator (measurableSet_positiveOrthant V)]
  have hD_zero : ∫ t, D t = 0 := tendsto_nhds_unique hdom_tendsto hlim_zero
  rw [integral_indicator (measurableSet_positiveOrthant V)] at hD_zero
  have hf_del_int (e : E) (he : e ∈ E_fin) :
      IntegrableOn (wfIntegrand (G.deleteEdges {e}) (edgeErasedWeights G x y e) y)
        (positiveOrthant V) volume := integrableOn_wfIntegrand (G.deleteEdges {e})
    (fun s ↦ edgeErasedWeights_pos e hx (hy e ((hE_fin e).1 he)).le s)
    fun e' he' ↦ hy e' (Graph.deleteEdges_le.edgeSet_mono he')
  have hD_split : ∫ t in positiveOrthant V, D_raw t = -X * wavefunctionIntegrand G x y +
      ∑ e ∈ E_fin, wavefunctionIntegrand (G.deleteEdges {e}) (edgeErasedWeights G x y e) y := by
    dsimp only [D_raw]; rw [integral_add (hf_int.const_mul (-X))
      (integrable_finsetSum E_fin hf_del_int), integral_const_mul,
      integral_finsetSum E_fin hf_del_int]; simp only [wavefunctionIntegrand_def, wfIntegrand]
  rw [hD_split] at hD_zero; rw [eq_inv_mul_iff_mul_eq₀ hX.ne']; linarith

theorem wavefunctionIntegrand_ofpt_step [Fintype V] [Fintype E] [Nonempty V]
    {G : Graph V E} [G.Loopless] (hE : E(G) = Set.univ)
    (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand G x y =
      (∑ s : V, x s)⁻¹ *
        ∑ e : E, wavefunctionIntegrand (G.deleteEdges {e}) (edgeErasedWeights G x y e) y :=
  wavefunctionIntegrand_ofpt_step_on_edgeSet hnoIso Finset.univ (fun e ↦ by simp [hE])
    hx fun e _ ↦ hy e

end AllLoopOFPT

end Papers.arxiv_2112_09028

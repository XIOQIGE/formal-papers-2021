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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2112_09028.Basic
public import Papers.arxiv_2112_09028.FaceIntersections
public import Papers.arxiv_2112_09028.OuterTriangulations
public import Papers.arxiv_2112_09028.Wavefunction
import PaperLib.Combinatorics.Graph.Tree
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2112_09028.AmplitudeExamples
import Papers.arxiv_2112_09028.LineAndBananaWavefunction
import Papers.arxiv_2112_09028.TriangleWavefunction
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Verified Source Discrepancies, Counterexamples, and Sharp Repairs

Concrete counterexamples on canonical cosmological-polytope carriers (`Graph V E`,
`cosmologicalPolytope`, `interFaceVertices`, `scatteringFaceVertices`, `facetVec`,
`canonicalFunction`) and sharp repairs for verified discrepancies in Benincasa and Torres
Bobadilla (`arXiv:2112.09028v2`, `CP_CR.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Nested subgraph edge-count bounds (`CP_CR.tex:972, 4011`)**: counterexamples on
   `lineGraph2` and `triangleGraph` (`{g_b, g_{31}}`, `eq:1l3sSgGc`) and sharp scattering repair
   `finrank_span_scatteringFaceVertices_nested_le` (`L + 1 < n`).
2. **Scattering-facet edge-cut threshold (`CP_CR.tex:1962`)**: counterexamples on `lineGraph2`
   and `bananaGraph 1` (`1 ≤ n_g ≤ L + 1`), and sharp repair `scattering_facet_departingEdges_le`.
3. **Missing terms in 1-loop triangle `{g_a, g_{12}, g_3}` (`CP_CR.tex:3614-3652`, `eq:1L3sGcRa`,
   `eq:1l3sRaF`)**: 6-term `canonicalFunction` evaluation, 3-vertex faces `{g_1, g_2, g_{23}}` and
   `{g_1, g_2, g_{31}}` (`|det| = 8`), repaired 10-term identity
   `erratum_triangle_ra_repaired_eq_paperSum`, and strict inequality
   (`1 / 360 < 1 / 270` at `x = y = fun _ ↦ 1`).
4. **Omission of transversality (`CP_CR.tex:1464, 1939, 2274`, `eq:CFt`/`eq:cfg`/`eq:Sgcf`)**:
   explicit `det = 0` codimension-3 faces `![g_b, g_{31}, g_1]` and `![g_c, g_{23}, g_2]`.
5. **Non-simple face overcounting (`boxGraph`, `CP_CR.tex:1464, 1939, 1947`) and projective DOF
   count (`lineGraph3`, `CP_CR.tex:3216`)**: four distinct triples cutting out the same 5-vertex
   face (`|det| = 16`, overlapping cones), plus `erratum_lineGraph3_numeratorDOF`.
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory
open scoped Matrix

section GeneralHelpers

private def e44 : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3
        | .inr 0 => 4 | .inr 1 => 5 | .inr 2 => 6 | .inr 3 => 7
  invFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3
         | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3
  left_inv x := by rcases x with x | x <;> fin_cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem finrank_span_pair_eq_two {V E : Type*} {v₀ v₁ : V ⊕ E → ℝ}
    (hli : LinearIndependent ℝ ![v₀, v₁]) :
    Module.finrank ℝ (Submodule.span ℝ ({v₀, v₁} : Set (V ⊕ E → ℝ))) = 2 := by
  rw [show ({v₀, v₁} : Set (V ⊕ E → ℝ)) = Set.range ![v₀, v₁] from by
      ext z; exact ⟨by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩,
    finrank_span_eq_card hli, Fintype.card_fin]

private theorem det_zero_of_four_row_relation {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hrel : M a + M b = M c + M d) : M.det = 0 := by
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows; intro hli
  let coeff : Fin n → ℝ := fun i ↦
    if i = a then 1 else if i = b then 1 else if i = c then -1 else if i = d then -1 else 0
  have hsum : ∑ i : Fin n, coeff i • M i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n))) (fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [coeff, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]),
      Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    simp only [coeff, ↓reduceIte, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
      one_smul, neg_one_smul]
    ext j; have hj := congrFun hrel j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at *; linarith
  have ha0 := (Fintype.linearIndependent_iff.1 hli coeff hsum) a; simp [coeff] at ha0

private theorem singleSite_le {V E : Type*} {G : Graph V E} (hV : V(G) = Set.univ) (s : V) :
    singleSiteSubgraphs G s ≤ G := by
  rw [singleSiteSubgraphs_def, Graph.noEdge_le_iff, hV]; exact Set.subset_univ _

private theorem singleSite_connected {V E : Type*} (G : Graph V E) (s : V) :
    (singleSiteSubgraphs G s).Connected := by
  rw [singleSiteSubgraphs_def]; exact Graph.connected_of_vertexSet_eq_singleton rfl

private theorem singleSite_departing_univ {V E : Type*} {G : Graph V E}
    (hE : E(G) = Set.univ) (s : V) (hinc : ∀ e : E, G.Inc e s) :
    departingEdges G (singleSiteSubgraphs G s) = Set.univ := by
  ext e; simp [mem_departingEdges_iff, hE, singleSiteSubgraphs_def, hinc e]

private theorem lineGraph2_vertexSet : V(lineGraph2) = Set.univ :=
  lineGraph2_def ▸ mkGraph_vertexSet _ _
private theorem lineGraph2_edgeSet : E(lineGraph2) = Set.univ :=
  lineGraph2_def ▸ mkGraph_edgeSet _ _
private theorem lineGraph2_isLink_zero : lineGraph2.IsLink 0 0 1 := by
  rw [lineGraph2_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
private theorem lineGraph2_connected : lineGraph2.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, lineGraph2_vertexSet ▸ trivial⟩, fun x y _ _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> first
    | exact Graph.Reachable.refl (by simp [lineGraph2_vertexSet])
    | exact lineGraph2_isLink_zero.reachable | exact lineGraph2_isLink_zero.symm.reachable
private theorem lineGraph2_cyclomaticNumber : lineGraph2.cyclomaticNumber = 0 := by
  simp only [Graph.cyclomaticNumber_def, lineGraph2_edgeSet, lineGraph2_vertexSet,
    Graph.componentCount_eq_one_iff.2 lineGraph2_connected, Set.ncard_univ, Nat.card_fin]
private theorem bananaGraph1_cyclomaticNumber : (bananaGraph 1).cyclomaticNumber = 1 := by
  simp only [Graph.cyclomaticNumber_def, bananaGraph_edgeSet 1, bananaGraph_vertexSet 1,
    Graph.componentCount_eq_one_iff.2 (bananaGraph_connected 1), Set.ncard_univ, Nat.card_fin]

private theorem lineGraph2_singleSite_dep :
    (departingEdges lineGraph2 (singleSiteSubgraphs lineGraph2 0)).ncard = 1 := by
  rw [singleSite_departing_univ lineGraph2_edgeSet 0
      (fun e ↦ by fin_cases e; exact lineGraph2_isLink_zero.inc_left),
    Set.ncard_univ, Nat.card_fin]

private def dual345 : Fin 3 → Fin 6 → ℤ :=
  ![ ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1] ]

private theorem triVertex_linIndep {m₀ m₁ m₂ : Fin 9} (D : Fin 3 → Fin 6 → ℤ)
    (h : ∀ i j : Fin 3, (∑ k : Fin 6, triVertexInt (![m₀, m₁, m₂] i) k * D j k) = 0 ↔
      i ≠ j) :
    LinearIndependent ℝ ![triVertex m₀, triVertex m₁, triVertex m₂] := by
  convert triVertex_linearIndependent_of_intDual ![m₀, m₁, m₂] D h using 1
  funext i; fin_cases i <;> rfl

end GeneralHelpers

section Erratum1aNestedBounds

/-- **Erratum 1a (`CP_CR.tex:972`), counterexample on `lineGraph2`**: for `H₂ := {0}` nested in
`H₁ := lineGraph2`, `H₁.cyclomaticNumber = 0` and `(departingEdges H₁ H₂).ncard = 1 > 0`, yet
`interFaceVertices lineGraph2 ![H₁, H₂] = {edgeEndVertex 0 1 0}` is nonempty and spans a true
codimension-2 face (`finrank = 1 = 2 + 1 - 2`). -/
theorem erratum_nested_lineGraph2_counterexample :
    let H₁ := lineGraph2
    let H₂ := singleSiteSubgraphs lineGraph2 0
    H₂ ≤ H₁ ∧ H₂ ≠ H₁ ∧ H₁.Connected ∧ H₂.Connected ∧
      H₁.cyclomaticNumber = 0 ∧ H₁.cyclomaticNumber < (departingEdges H₁ H₂).ncard ∧
      interFaceVertices lineGraph2 ![H₁, H₂] = {edgeEndVertex 0 1 0} ∧
      (interFaceVertices lineGraph2 ![H₁, H₂]).Nonempty ∧
      Module.finrank ℝ (Submodule.span ℝ (interFaceVertices lineGraph2 ![H₁, H₂])) =
        Fintype.card (Fin 2) + Fintype.card (Fin 1) - 2 := by
  intro H₁ H₂
  have h21 : H₂ ≤ H₁ := singleSite_le lineGraph2_vertexSet 0
  have hne : H₂ ≠ H₁ := fun h ↦ by
    have hm : (1 : Fin 2) ∈ V(H₂) := h ▸ lineGraph2_vertexSet ▸ trivial
    simp [H₂, singleSiteSubgraphs_def] at hm
  have hinter : interFaceVertices lineGraph2 ![H₁, H₂] = {edgeEndVertex 0 1 0} := by
    have hFG : ∀ i : Fin 2, (![H₁, H₂] : Fin 2 → Graph (Fin 2) (Fin 1)) i ≤ lineGraph2 :=
      fun i ↦ by fin_cases i; exacts [le_rfl, h21]
    ext z; constructor
    · intro hz
      rcases mem_polytopeVertices_iff.1 (mem_interFaceVertices_iff.1 hz).1 with
        ⟨e, u, v, hl, rfl | rfl⟩
      · exact absurd (by simp [H₁, lineGraph2_edgeSet] : e ∈ E(H₁))
          ((edgeMidVertex_mem_interFaceVertices_iff hFG hl).1 hz 0)
      · rw [edgeEndVertex_mem_interFaceVertices_iff hFG hl] at hz; fin_cases e
        rw [lineGraph2_def, mkGraph_isLink] at hl; rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (hz 1 (by simp [H₂, singleSiteSubgraphs_def]))
            (by simp [H₂, singleSiteSubgraphs_def])
        · rfl
    · intro hz; rw [Set.mem_singleton_iff.1 hz,
        edgeEndVertex_mem_interFaceVertices_iff hFG lineGraph2_isLink_zero.symm]
      intro i hi; fin_cases i
      exacts [by simp [H₁, lineGraph2_edgeSet], by simp [H₂, singleSiteSubgraphs_def] at hi]
  refine ⟨h21, hne, lineGraph2_connected, singleSite_connected _ 0, lineGraph2_cyclomaticNumber,
    by rw [lineGraph2_cyclomaticNumber, lineGraph2_singleSite_dep]; omega, hinter,
    hinter ▸ Set.singleton_nonempty _, ?_⟩
  rw [hinter, finrank_span_singleton (fun h ↦ by simpa using congrFun h (Sum.inr 0)),
    Fintype.card_fin, Fintype.card_fin]

/-- **Erratum 1a (`CP_CR.tex:4011`), counterexample on `triangleGraph`**: for
`g := coEdgeSubgraphs triangleGraph 1` (`g_b`, `L_g = 0`) and
`g' := triangleGraph.induce {2, 0}` (`g_{31}`, `n_{g'} = 1`, matching `{g_b, g_{31}}` in
`eq:1l3sSgGc`), `n_{g'} < L_g` fails (`¬ 1 < 0`), yet
`scatteringFaceVertices triangleGraph ![g, g']` is a 3-vertex codimension-2 face of
`S_{triangleGraph}` (`finrank = 3 = 3 + 3 - 3`). -/
theorem erratum_scattering_nested_triangle_counterexample :
    let g := coEdgeSubgraphs triangleGraph 1
    let g' := triangleGraph.induce {2, 0}
    g' ≤ g ∧ g' ≠ g ∧ g.Connected ∧ g'.Connected ∧
      g.cyclomaticNumber = 0 ∧ (departingEdges g g').ncard = 1 ∧
      ¬ (departingEdges g g').ncard < g.cyclomaticNumber ∧
      scatteringFaceVertices triangleGraph ![g, g'] =
        {edgeEndVertex 0 1 0, edgeEndVertex 2 2 0, edgeEndVertex 2 0 2} ∧
      Module.finrank ℝ (Submodule.span ℝ (scatteringFaceVertices triangleGraph ![g, g'])) =
        Fintype.card (Fin 3) + Fintype.card (Fin 3) - 3 := by
  classical
  intro g g'
  have htriV : V(triangleGraph) = Set.univ := triangleGraph_def ▸ mkGraph_vertexSet _ _
  have htriE : E(triangleGraph) = Set.univ := triangleGraph_def ▸ mkGraph_edgeSet _ _
  have hl0 : triangleGraph.IsLink 0 0 1 := by
    rw [triangleGraph_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
  have hl2 : triangleGraph.IsLink 2 2 0 := by
    rw [triangleGraph_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
  have hgV : V(g) = Set.univ := by simp [g, coEdgeSubgraphs_def, htriV]
  have hgE : E(g) = {0, 2} := by
    ext e; simp only [g, coEdgeSubgraphs_def, Graph.edgeSet_deleteEdges, htriE]
    fin_cases e <;> decide
  have hg'E : E(g') = {2} := by
    ext e; simp only [g', Graph.edgeSet_induce, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, v, hl, hu, hv⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨2, 0, hl2, by simp, by simp⟩⟩
    rw [triangleGraph_def, mkGraph_isLink] at hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    fin_cases e <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  have hle : g' ≤ g := ⟨hgV ▸ Set.subset_univ _, fun e u v hl ↦ by
    dsimp only [g, g'] at hl ⊢; rw [Graph.induce_isLink] at hl
    rw [coEdgeSubgraphs_def, Graph.deleteEdges_isLink]
    have he : e ∈ E(g') := by rw [Graph.edgeSet_induce]; exact ⟨u, v, hl.1, hl.2.1, hl.2.2⟩
    rw [hg'E, Set.mem_singleton_iff] at he; exact ⟨hl.1, by simp [he]⟩⟩
  have hne : g' ≠ g := fun h ↦ by
    have hm : (1 : Fin 3) ∈ V(g') := h ▸ hgV ▸ trivial; simp [g'] at hm
  have hg_conn : g.Connected := by
    simpa only [g, ← triGb_def, ← triSubgraph_five] using triSubgraph_connected 5
  have hg'_conn : g'.Connected := by
    simpa only [g', ← triG31_def, ← triSubgraph_nine] using triSubgraph_connected 9
  have hg_cyc : g.cyclomaticNumber = 0 := by
    rw [Graph.cyclomaticNumber_def, hgE, hgV, Graph.componentCount_eq_one_iff.2 hg_conn,
      Set.ncard_pair (by decide), Set.ncard_univ, Nat.card_fin]
  have hdep : (departingEdges g g').ncard = 1 := by
    rw [show departingEdges g g' = {0} from by
      ext e; simp only [mem_departingEdges_iff, hgE, hg'E, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      fin_cases e
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨.inl rfl, by decide⟩, 0, by simp [g'], ?_⟩⟩
        dsimp only [g]; rw [coEdgeSubgraphs_def]
        exact Graph.IsLink.inc_left
          (by rw [Graph.deleteEdges_isLink]; exact ⟨hl0, by decide⟩)
      all_goals simp, Set.ncard_singleton]
  have hface : scatteringFaceVertices triangleGraph ![g, g'] =
      {edgeEndVertex 0 1 0, edgeEndVertex 2 2 0, edgeEndVertex 2 0 2} := by
    rw [show ![g, g'] = ![triSubgraph 5, triSubgraph 9] from by
      funext i; fin_cases i <;> simp [g, g', triGb_def, triG31_def, triSubgraph_five,
        triSubgraph_nine]]
    rw [triScatteringFaceVertices_pair 5 9 4 7 8 (by
      simp_rw [Fin.sum_univ_six, triFacetInt_def, triVertexInt_def]; decide),
      triVertex_four, triVertex_seven, triVertex_eight]
  have hli : LinearIndependent ℝ ![triVertex 4, triVertex 7, triVertex 8] :=
    triVertex_linIndep ![ ![0, 0, 0, 1, 0, 0], ![-1, 0, 0, -1, 0, 1], ![1, 0, 0, 1, 0, 1] ]
      (by simp_rw [Fin.sum_univ_six, triVertexInt_def]; decide)
  refine ⟨hle, hne, hg_conn, hg'_conn, hg_cyc, hdep, by rw [hg_cyc, hdep]; omega, hface, ?_⟩
  rw [hface, ← triVertex_four, ← triVertex_seven, ← triVertex_eight]
  exact (finrank_span_triple_eq_three hli).trans (by simp)

/-- **Sharp repair of `CP_CR.tex:4011`**: for connected nested proper subgraphs `H₂ ≤ H₁ < G` of
a connected graph `G`, if `H₁.cyclomaticNumber + 1 < (departingEdges H₁ H₂).ncard`, then the
nested scattering intersection `scatteringFaceVertices G ![H₁, H₂]` has codimension at least `4`
in `V ⊕ E → ℝ` (hence cannot be a codimension-2 face of `S_G`). -/
theorem finrank_span_scatteringFaceVertices_nested_le {V E : Type*} [Fintype V] [Fintype E]
    {G H₁ H₂ : Graph V E} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (h21 : H₂ ≤ H₁) (h1G : H₁ ≤ G) (h1ne : H₁ ≠ G)
    (h1conn : H₁.Connected) (h2conn : H₂.Connected)
    (hcut_gt : H₁.cyclomaticNumber + 1 < (departingEdges H₁ H₂).ncard) :
    Module.finrank ℝ (Submodule.span ℝ (scatteringFaceVertices G ![H₁, H₂])) + 4 ≤
      Fintype.card V + Fintype.card E := by
  let F₃ : Unit ⊕ Fin 2 → Graph V E := Sum.elim (fun _ ↦ G) ![H₁, H₂]
  let P := scatteringPieceGraph G F₃
  have hFG3 : ∀ k, F₃ k ≤ G :=
    Sum.forall.2 ⟨fun _ ↦ le_rfl, fun i ↦ by fin_cases i; exacts [h1G, h21.trans h1G]⟩
  have hrank := finrank_span_scatteringFaceVertices (F := ![H₁, H₂]) hE hnoIso
    (fun i ↦ by fin_cases i; exacts [h1G, h21.trans h1G])
  change Module.finrank ℝ (Submodule.span ℝ (scatteringFaceVertices G ![H₁, H₂])) +
      P.componentCount + (unattachedCutEdges G F₃).ncard =
    Fintype.card V + Fintype.card E at hrank
  have hcyc := ncard_departingEdges_add_cyclomaticNumber_general h1conn h21 h2conn
  have hdel2 : 2 ≤ (H₁.deleteVerts V(H₂)).componentCount := by omega
  have hVP : V(P) = Set.univ := by
    ext s; simp only [P, scatteringPieceGraph_vertexSet, mem_activeSiteSet_iff, Set.mem_univ,
      iff_true]; exact ⟨.inl (), hV ▸ trivial⟩
  have hP_link {e a b} (hl : P.IsLink e a b) :
      G.IsLink e a b ∧ (a ∈ V(H₁) → e ∈ E(H₁)) ∧ (b ∈ V(H₁) → e ∈ E(H₁)) ∧
      (a ∈ V(H₂) → e ∈ E(H₂)) ∧ (b ∈ V(H₂) → e ∈ E(H₂)) := by
    obtain ⟨hGl, _, ha, hb⟩ := (scatteringPieceGraph_isLink_iff hFG3).1 hl
    exact ⟨hGl, ha (.inr 0), hb (.inr 0), ha (.inr 1), hb (.inr 1)⟩
  have hreach_sub {H' : Graph V E} (hle' : H' ≤ G)
      (hstep : ∀ {e a b}, P.IsLink e a b → a ∈ V(H') → e ∈ E(H'))
      {x y : V} (hr : P.Reachable x y) (hx : x ∈ V(H')) : y ∈ V(H') := by
    obtain ⟨w⟩ := (Graph.reachable_def.1 hr).2; clear hr; revert hx
    induction w with
    | nil => exact fun ha ↦ ha
    | cons _ hs _ ih =>
      exact fun ha ↦ ih ((hle'.isLink_iff (hstep hs ha)).2 (hP_link hs).1).right_mem
  have hreach_del {x y : V} (hr : P.Reachable x y) (hx : x ∈ V(H₁) \ V(H₂)) :
      (H₁.deleteVerts V(H₂)).Reachable x y := by
    obtain ⟨w⟩ := (Graph.reachable_def.1 hr).2; clear hr; revert hx
    induction w with
    | nil => exact fun hu ↦ .refl (by simpa [Graph.vertexSet_deleteVerts] using hu)
    | @cons a b _ e hs _ ih =>
      intro hu; obtain ⟨hGl, ha1, _, _, hb2⟩ := hP_link hs
      have h1l : H₁.IsLink e a b := (h1G.isLink_iff (ha1 hu.1)).2 hGl
      have hb_not : b ∉ V(H₂) :=
        fun hb ↦ hu.2 (((h21.trans h1G).isLink_iff (hb2 hb)).2 hGl).left_mem
      exact (by rw [Graph.deleteVerts_isLink]; exact ⟨h1l, hu.2, hb_not⟩ :
        (H₁.deleteVerts V(H₂)).IsLink e a b).reachable.trans (ih ⟨h1l.right_mem, hb_not⟩)
  obtain ⟨u₀, hu₀⟩ := h2conn.nonempty
  have := Fintype.ofFinite P.ConnectedComponent
  have := Fintype.ofFinite (H₁.deleteVerts V(H₂)).ConnectedComponent
  have hmemC (C : (H₁.deleteVerts V(H₂)).ConnectedComponent) :
      C.property.connected.nonempty.choose ∈ V(H₁) \ V(H₂) := by
    simpa [Graph.vertexSet_deleteVerts] using
      C.property.le.vertexSet_mono C.property.connected.nonempty.choose_spec
  let gMap : Unit ⊕ (H₁.deleteVerts V(H₂)).ConnectedComponent → P.ConnectedComponent :=
    Sum.elim (fun _ ↦ P.connectedComponentOf u₀ (hVP ▸ trivial))
      fun C ↦ P.connectedComponentOf C.property.connected.nonempty.choose (hVP ▸ trivial)
  have hgMap_inj : Function.Injective gMap := by
    rintro (_ | C₁) (_ | C₂) heq
    · rfl
    all_goals dsimp [gMap] at heq; rw [P.connectedComponentOf_eq_connectedComponentOf_iff] at heq
    · exact absurd (hreach_sub (h21.trans h1G) (fun hs ↦ (hP_link hs).2.2.2.1) heq hu₀)
        (hmemC C₂).2
    · exact absurd (hreach_sub (h21.trans h1G) (fun hs ↦ (hP_link hs).2.2.2.1) heq.symm hu₀)
        (hmemC C₁).2
    · have hr := hreach_del heq (hmemC C₁)
      rw [← (H₁.deleteVerts V(H₂)).connectedComponentOf_eq_connectedComponentOf_iff
          (C₁.property.le.vertexSet_mono C₁.property.connected.nonempty.choose_spec)
          (C₂.property.le.vertexSet_mono C₂.property.connected.nonempty.choose_spec),
        ← C₁.eq_connectedComponentOf C₁.property.connected.nonempty.choose_spec,
        ← C₂.eq_connectedComponentOf C₂.property.connected.nonempty.choose_spec] at hr
      exact congrArg Sum.inr hr
  have hcard_P : Fintype.card P.ConnectedComponent = P.componentCount := by
    rw [← Nat.card_eq_fintype_card, P.componentCount_def]
  have hcard_del : Fintype.card (H₁.deleteVerts V(H₂)).ConnectedComponent =
      (H₁.deleteVerts V(H₂)).componentCount := by
    rw [← Nat.card_eq_fintype_card, (H₁.deleteVerts V(H₂)).componentCount_def]
  by_cases hVH₁ : V(H₁) = Set.univ
  · have hP3 := Fintype.card_le_of_injective gMap hgMap_inj
    rw [Fintype.card_sum, Fintype.card_unique, hcard_del, hcard_P] at hP3
    obtain ⟨e, heG, heH₁⟩ : ∃ e, e ∈ E(G) ∧ e ∉ E(H₁) := by
      by_contra hno; push Not at hno
      exact h1ne ((Graph.Compatible.of_le h1G).ext (hVH₁.trans hV.symm)
        (Set.Subset.antisymm h1G.edgeSet_mono hno))
    obtain ⟨_, _, hl⟩ := G.exists_isLink_of_mem_edgeSet heG
    have hUpos : 1 ≤ (unattachedCutEdges G F₃).ncard := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, Set.ncard_eq_zero]
      exact Set.nonempty_iff_ne_empty.1 ⟨e, (mem_unattachedCutEdges_iff hFG3 hl).2
        ⟨⟨.inl (), heG⟩, ⟨.inr 0, heH₁, hVH₁ ▸ trivial⟩, ⟨.inr 0, heH₁, hVH₁ ▸ trivial⟩⟩⟩
    omega
  · obtain ⟨w, hw⟩ : ∃ w : V, w ∉ V(H₁) := by
      by_contra hno; push Not at hno; exact hVH₁ (Set.eq_univ_iff_forall.2 hno)
    have hnot_w : ∀ z, P.connectedComponentOf w (hVP ▸ trivial) ≠ gMap z := by
      rintro (_ | C) heq <;> dsimp [gMap] at heq <;>
        rw [P.connectedComponentOf_eq_connectedComponentOf_iff] at heq
      · exact hw (hreach_sub h1G (fun hs ↦ (hP_link hs).2.1) heq.symm (h21.vertexSet_mono hu₀))
      · exact hw (hreach_sub h1G (fun hs ↦ (hP_link hs).2.1) heq.symm (hmemC C).1)
    let gOpt : Option (Unit ⊕ (H₁.deleteVerts V(H₂)).ConnectedComponent) → P.ConnectedComponent
      | none => P.connectedComponentOf w (hVP ▸ trivial) | some z => gMap z
    have hP4 := Fintype.card_le_of_injective gOpt (by
      rintro (_ | a) (_ | b) heq; exacts [rfl, absurd heq (hnot_w b),
        absurd heq.symm (hnot_w a), congrArg some (hgMap_inj heq)])
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_unique, hcard_del, hcard_P] at hP4
    omega

end Erratum1aNestedBounds

section Erratum1bScatteringBounds

private theorem singleSite_scattering_zero {V E : Type*} [Fintype V] [Fintype E]
    {G : Graph V E} (hV : V(G) = Set.univ) (s₀ : V) (z : V ⊕ E → ℝ) :
    z ∈ scatteringFaceVertices G (fun _ : Unit ↦ singleSiteSubgraphs G s₀) ↔
      ∃ e u v, G.IsLink e u v ∧ u ≠ s₀ ∧ z = edgeEndVertex e u v := by
  classical
  have hle := singleSite_le hV s₀
  simp only [mem_scatteringFaceVertices_iff, mem_scatteringVertices_iff]
  constructor
  · rintro ⟨⟨e, u, v, hl, rfl⟩, h0⟩
    have h0' := h0 (); rw [subgraphEnergy_edgeEndVertex hle hl] at h0'
    simp only [singleSiteSubgraphs_def, Graph.edgeSet_noEdge, Set.mem_empty_iff_false,
      not_false_eq_true, true_and, Graph.vertexSet_noEdge, Set.mem_singleton_iff,
      ite_eq_right_iff, OfNat.ofNat_ne_zero, imp_false] at h0'
    exact ⟨e, u, v, hl, h0', rfl⟩
  · rintro ⟨e, u, v, hl, hu, rfl⟩
    refine ⟨⟨e, u, v, hl, rfl⟩, fun _ ↦ ?_⟩
    rw [subgraphEnergy_edgeEndVertex hle hl]; simp [singleSiteSubgraphs_def, hu]

/-- **Erratum 1b (`CP_CR.tex:1962`), counterexample on `lineGraph2`**: for `H := {0}`,
`1 ≤ (departingEdges lineGraph2 H).ncard ≤ lineGraph2.cyclomaticNumber + 1` (`1 ≤ 1 ≤ 1`), yet
`scatteringFaceVertices lineGraph2 (fun _ : Unit ↦ H) = {edgeEndVertex 0 1 0}` is a nonempty
codimension-1 facet of `S_{lineGraph2}`. -/
theorem erratum_scattering_bound_lineGraph2 :
    let H := singleSiteSubgraphs lineGraph2 0
    H ≤ lineGraph2 ∧ H.Connected ∧ lineGraph2.cyclomaticNumber = 0 ∧
      (departingEdges lineGraph2 H).ncard = 1 ∧ 1 ≤ (departingEdges lineGraph2 H).ncard ∧
      (departingEdges lineGraph2 H).ncard ≤ lineGraph2.cyclomaticNumber + 1 ∧
      scatteringFaceVertices lineGraph2 (fun _ : Unit ↦ H) = {edgeEndVertex 0 1 0} ∧
      Module.finrank ℝ
        (Submodule.span ℝ (scatteringFaceVertices lineGraph2 (fun _ : Unit ↦ H))) =
        Fintype.card (Fin 2) + Fintype.card (Fin 1) - 2 := by
  classical
  intro H
  have hface : scatteringFaceVertices lineGraph2 (fun _ : Unit ↦ H) = {edgeEndVertex 0 1 0} := by
    ext z; rw [singleSite_scattering_zero lineGraph2_vertexSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨e, u, v, hl, hu, hz⟩ ↦ ?_,
      fun h ↦ ⟨0, 1, 0, lineGraph2_isLink_zero.symm, by decide, h⟩⟩
    obtain rfl : e = 0 := Subsingleton.elim e 0
    rw [lineGraph2_def, mkGraph_isLink] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [absurd rfl hu, hz]
  refine ⟨singleSite_le lineGraph2_vertexSet 0, singleSite_connected _ 0,
    lineGraph2_cyclomaticNumber, lineGraph2_singleSite_dep,
    by rw [lineGraph2_singleSite_dep],
    by rw [lineGraph2_cyclomaticNumber, lineGraph2_singleSite_dep], hface, ?_⟩
  rw [hface, finrank_span_singleton (fun h ↦ by simpa using congrFun h (Sum.inr 0)),
    Fintype.card_fin, Fintype.card_fin]

/-- **Erratum 1b (`CP_CR.tex:1962`), counterexample on `bananaGraph 1`**: for `H := {0}`,
`1 ≤ (departingEdges (bananaGraph 1) H).ncard ≤ (bananaGraph 1).cyclomaticNumber + 1`
(`1 ≤ 2 ≤ 2`), yet `scatteringFaceVertices (bananaGraph 1) (fun _ : Unit ↦ H)` spans a true
codimension-1 facet of `S_{bananaGraph 1}` (`finrank = 2 = 2 + 2 - 2`). -/
theorem erratum_scattering_bound_bananaGraph1 :
    let H := singleSiteSubgraphs (bananaGraph 1) 0
    H ≤ bananaGraph 1 ∧ H.Connected ∧ (bananaGraph 1).cyclomaticNumber = 1 ∧
      (departingEdges (bananaGraph 1) H).ncard = 2 ∧
      1 ≤ (departingEdges (bananaGraph 1) H).ncard ∧
      (departingEdges (bananaGraph 1) H).ncard ≤ (bananaGraph 1).cyclomaticNumber + 1 ∧
      scatteringFaceVertices (bananaGraph 1) (fun _ : Unit ↦ H) =
        {edgeEndVertex 0 1 0, edgeEndVertex 1 1 0} ∧
      Module.finrank ℝ
        (Submodule.span ℝ (scatteringFaceVertices (bananaGraph 1) (fun _ : Unit ↦ H))) =
        Fintype.card (Fin 2) + Fintype.card (Fin 2) - 2 := by
  classical
  intro H
  have hdep : (departingEdges (bananaGraph 1) H).ncard = 2 := by
    rw [singleSite_departing_univ (bananaGraph_edgeSet 1) 0
        (fun e ↦ (bananaGraph_isLink 1 e).inc_left), Set.ncard_univ, Nat.card_fin]
  have hface : scatteringFaceVertices (bananaGraph 1) (fun _ : Unit ↦ H) =
      {edgeEndVertex 0 1 0, edgeEndVertex 1 1 0} := by
    ext z; rw [singleSite_scattering_zero (bananaGraph_vertexSet 1),
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨e, u, v, hl, hu, hz⟩ ↦ ?_, fun h ↦ h.elim
      (fun h ↦ ⟨0, 1, 0, (bananaGraph_isLink 1 0).symm, by decide, h⟩)
      (fun h ↦ ⟨1, 1, 0, (bananaGraph_isLink 1 1).symm, by decide, h⟩)⟩
    rw [bananaGraph_def, mkGraph_isLink] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [absurd rfl hu, by fin_cases e <;> simp [hz]]
  have hli : LinearIndependent ℝ ![edgeEndVertex (V := Fin 2) (E := Fin 2) 0 1 0,
      edgeEndVertex (V := Fin 2) (E := Fin 2) 1 1 0] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 := congrFun hc (.inr 0); have h1 := congrFun hc (.inr 1)
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, edgeEndVertex_inr,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases j <;> assumption
  refine ⟨singleSite_le (bananaGraph_vertexSet 1) 0, singleSite_connected _ 0,
    bananaGraph1_cyclomaticNumber, hdep, by omega, by rw [bananaGraph1_cyclomaticNumber, hdep],
    hface, ?_⟩
  rw [hface, finrank_span_pair_eq_two hli, Fintype.card_fin]

/-- **Sharp repair of `CP_CR.tex:1962`**: every connected subgraph `H ≤ G` defining a
codimension-1 facet of the scattering facet `S_G` satisfies
`1 ≤ (departingEdges G H).ncard ≤ G.cyclomaticNumber + 1` (the opposite inequality to the claim in
`CP_CR.tex:1962`). -/
theorem scattering_facet_departingEdges_le {V E : Type*} [Fintype V] [Fintype E]
    {G H : Graph V E} (hconn : G.Connected) (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hne : Nonempty E) (hHG : H ≤ G) (hHconn : H.Connected)
    (hfacet : Module.finrank ℝ
        (Submodule.span ℝ (scatteringFaceVertices G (fun _ : Unit ↦ H))) + 2 =
      Fintype.card V + Fintype.card E) :
    1 ≤ (departingEdges G H).ncard ∧ (departingEdges G H).ncard ≤ G.cyclomaticNumber + 1 := by
  rcases (finrank_span_scatteringFaceVertices_singleton_eq hconn hV hE hne hHG hHconn).1
      hfacet with ⟨hVH, hcard⟩ | ⟨hVH, _, hKconn⟩
  · have hdep : departingEdges G H = E(G) \ E(H) := by
      ext e; simp only [mem_departingEdges_iff, Set.mem_sdiff, and_iff_left_iff_imp]
      intro ⟨heG, _⟩; obtain ⟨u, _, hl⟩ := G.exists_isLink_of_mem_edgeSet heG
      exact ⟨u, hVH ▸ trivial, hl.inc_left⟩
    rw [hdep, hcard]; exact ⟨le_rfl, Nat.le_add_left 1 G.cyclomaticNumber⟩
  · exact ncard_departingEdges_bounds hconn hHG hHconn
      (ssubset_iff_subset_ne.2 ⟨hHG.vertexSet_mono, fun h ↦ hVH (h.trans hV)⟩) hKconn

end Erratum1bScatteringBounds

section Erratum2TriangleMissingTerms

/-- The 8-term `CP_CR.tex:3633-3652` (`eq:1l3sRaF`) formula anchored at `{g_a, g_{12}, g_3}` on
`triangleGraph`, omitting `{g_1, g_2, g_{23}}` and `{g_1, g_2, g_{31}}`. -/
noncomputable def paperSum1l3sRaF (x y : Fin 3 → ℝ) : ℝ :=
  let q (H : Graph (Fin 3) (Fin 3)) := subgraphEnergy triangleGraph H (Sum.elim x y)
  (q (coEdgeSubgraphs triangleGraph 0) * q (triangleGraph.induce {0, 1}) *
      q (singleSiteSubgraphs triangleGraph 2))⁻¹ *
    ((q triangleGraph)⁻¹ * ((q (coEdgeSubgraphs triangleGraph 1))⁻¹ *
        ((q (triangleGraph.induce {2, 0}))⁻¹ + (q (singleSiteSubgraphs triangleGraph 1))⁻¹) +
      (q (coEdgeSubgraphs triangleGraph 2))⁻¹ *
        ((q (triangleGraph.induce {1, 2}))⁻¹ + (q (singleSiteSubgraphs triangleGraph 0))⁻¹) +
      (q (triangleGraph.induce {1, 2}) * q (singleSiteSubgraphs triangleGraph 1))⁻¹ +
      (q (triangleGraph.induce {2, 0}) * q (singleSiteSubgraphs triangleGraph 0))⁻¹) +
     (q (coEdgeSubgraphs triangleGraph 1) * q (triangleGraph.induce {2, 0}) *
       q (singleSiteSubgraphs triangleGraph 1))⁻¹ +
     (q (coEdgeSubgraphs triangleGraph 2) * q (triangleGraph.induce {1, 2}) *
       q (singleSiteSubgraphs triangleGraph 0))⁻¹)

theorem paperSum1l3sRaF_def (x y : Fin 3 → ℝ) :
    paperSum1l3sRaF x y =
      (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y) *
        subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph triangleGraph (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1)
               (Sum.elim x y))⁻¹) +
           (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
            ((subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹ +
             (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0)
               (Sum.elim x y))⁻¹) +
           (subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) *
            subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) *
            subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0)
              (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y) *
          subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y) *
          subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0)
            (Sum.elim x y))⁻¹) := by
  unfold paperSum1l3sRaF; rfl

/-- **Erratum 2 (`CP_CR.tex:3614-3652`, `eq:1L3sGcRa`)**: both missing triples
`M₁ := ![g_1, g_2, g_{23}]` and `M₂ := ![g_1, g_2, g_{31}]` consist of connected subgraphs outside
`G₀ := ![g_a, g_{12}, g_3]`, cut out 3-vertex codimension-3 faces of `triangleGraph`, and give
non-degenerate `6 × 6` simplex matrices with `|det| = 8 ≠ 0`. -/
theorem erratum_triangle_missing_faces :
    let g1 := singleSiteSubgraphs triangleGraph 0
    let g2 := singleSiteSubgraphs triangleGraph 1
    let g3 := singleSiteSubgraphs triangleGraph 2
    let ga := coEdgeSubgraphs triangleGraph 0
    let g12 := triangleGraph.induce {0, 1}
    let g23 := triangleGraph.induce {1, 2}
    let g31 := triangleGraph.induce {2, 0}
    let G₀ : Fin 3 → Graph (Fin 3) (Fin 3) := ![ga, g12, g3]
    let M₁ : Fin 3 → Graph (Fin 3) (Fin 3) := ![g1, g2, g23]
    let M₂ : Fin 3 → Graph (Fin 3) (Fin 3) := ![g1, g2, g31]
    (∀ i, M₁ i ≤ triangleGraph ∧ (M₁ i).Connected ∧ ∀ j, M₁ i ≠ G₀ j) ∧
    (∀ i, M₂ i ≤ triangleGraph ∧ (M₂ i).Connected ∧ ∀ j, M₂ i ≠ G₀ j) ∧
    interFaceVertices triangleGraph M₁ =
      {edgeMidVertex 0 0 1, edgeEndVertex 1 2 1, edgeMidVertex 2 2 0} ∧
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices triangleGraph M₁)) =
      Fintype.card (Fin 3) + Fintype.card (Fin 3) - 3 ∧
    interFaceVertices triangleGraph M₂ =
      {edgeMidVertex 0 0 1, edgeMidVertex 1 1 2, edgeEndVertex 2 2 0} ∧
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices triangleGraph M₂)) =
      Fintype.card (Fin 3) + Fintype.card (Fin 3) - 3 ∧
    |Matrix.det (Matrix.of fun k ↦ facetVec triangleGraph (Sum.elim G₀ M₁ k))| = 8 ∧
    |Matrix.det (Matrix.of fun k ↦ facetVec triangleGraph (Sum.elim G₀ M₂ k))| = 8 := by
  intro g1 g2 g3 ga g12 g23 g31 G₀ M₁ M₂
  have hG0 : G₀ = ![triSubgraph 4, triSubgraph 7, triSubgraph 3] := by
    funext i; fin_cases i <;> simp [G₀, ga, g12, g3, triGa_def, triG12_def, triG3_def,
      triSubgraph_four, triSubgraph_seven, triSubgraph_three]
  have hM1 : M₁ = ![triSubgraph 1, triSubgraph 2, triSubgraph 8] := by
    funext i; fin_cases i <;> simp [M₁, g1, g2, g23, triG1_def, triG2_def, triG23_def,
      triSubgraph_one, triSubgraph_two, triSubgraph_eight]
  have hM2 : M₂ = ![triSubgraph 1, triSubgraph 2, triSubgraph 9] := by
    funext i; fin_cases i <;> simp [M₂, g1, g2, g31, triG1_def, triG2_def, triG31_def,
      triSubgraph_one, triSubgraph_two, triSubgraph_nine]
  have hdisj (a b c : Fin 10)
      (h : a ≠ 4 ∧ a ≠ 7 ∧ a ≠ 3 ∧ b ≠ 4 ∧ b ≠ 7 ∧ b ≠ 3 ∧ c ≠ 4 ∧ c ≠ 7 ∧ c ≠ 3) :
      ∀ i, ![triSubgraph a, triSubgraph b, triSubgraph c] i ≤ triangleGraph ∧
        (![triSubgraph a, triSubgraph b, triSubgraph c] i).Connected ∧
        ∀ j, ![triSubgraph a, triSubgraph b, triSubgraph c] i ≠
          ![triSubgraph 4, triSubgraph 7, triSubgraph 3] j := by
    intro i; refine ⟨by fin_cases i <;> exact triSubgraph_le _,
      by fin_cases i <;> exact triSubgraph_connected _, fun j heq ↦ ?_⟩
    have hij := triSubgraph_injective (show triSubgraph (![a, b, c] i) =
      triSubgraph (![4, 7, 3] j) by fin_cases i <;> fin_cases j <;> exact heq)
    fin_cases i <;> fin_cases j <;> simp_all
  have hface1 : interFaceVertices triangleGraph M₁ =
      {edgeMidVertex 0 0 1, edgeEndVertex 1 2 1, edgeMidVertex 2 2 0} := by
    rw [hM1, triInterFaceVertices_triple 1 2 8 0 6 2 (by
        simp_rw [Fin.sum_univ_six, triFacetInt_def, triVertexInt_def]; decide),
      triVertex_zero, triVertex_six, triVertex_two]
  have hface2 : interFaceVertices triangleGraph M₂ =
      {edgeMidVertex 0 0 1, edgeMidVertex 1 1 2, edgeEndVertex 2 2 0} := by
    rw [hM2, triInterFaceVertices_triple 1 2 9 0 1 7 (by
        simp_rw [Fin.sum_univ_six, triFacetInt_def, triVertexInt_def]; decide),
      triVertex_zero, triVertex_one, triVertex_seven]
  have hli1 : LinearIndependent ℝ ![triVertex 0, triVertex 6, triVertex 2] :=
    triVertex_linIndep dual345 (by simp_rw [Fin.sum_univ_six, triVertexInt_def, dual345]; decide)
  have hli2 : LinearIndependent ℝ ![triVertex 0, triVertex 1, triVertex 7] :=
    triVertex_linIndep dual345 (by simp_rw [Fin.sum_univ_six, triVertexInt_def, dual345]; decide)
  let fL : Fin 6 → Fin 6 → ℤ := ![ ![1,0,0,0,0,0], ![1,1,0,0,0,0], ![0,0,1,0,0,0],
    ![1,0,-1,1,0,0], ![0,-1,-1,0,1,0], ![0,-1,0,0,0,1] ]
  let fL2 : Fin 6 → Fin 6 → ℤ := ![ ![1,0,0,0,0,0], ![1,1,0,0,0,0], ![0,0,1,0,0,0],
    ![1,0,-1,1,0,0], ![0,-1,-1,0,1,0], ![1,1,1,0,0,1] ]
  let fU : Fin 6 → Fin 6 → ℤ := ![ ![1,1,1,2,0,0], ![0,-1,-1,-1,0,1], ![0,0,1,0,1,1],
    ![0,0,0,-2,2,2], ![0,0,0,0,2,2], ![0,0,0,0,0,2] ]
  let fU2 : Fin 6 → Fin 6 → ℤ := ![ ![1,1,1,2,0,0], ![0,-1,-1,-1,0,1], ![0,0,1,0,1,1],
    ![0,0,0,-2,2,2], ![0,0,0,0,2,2], ![0,0,0,0,0,-2] ]
  have hdet1 := triDet_eq_eight ![4, 7, 3, 1, 2, 8] (fun k ↦ Sum.elim G₀ M₁ k)
    (fun i ↦ by
      rcases i with i | i <;> fin_cases i <;>
        simp [G₀, M₁, ga, g12, g3, g1, g2, g23, triCoordEquiv_apply, triGa_def, triG12_def,
          triG3_def, triG1_def, triG2_def, triG23_def, triSubgraph_four, triSubgraph_seven,
          triSubgraph_three, triSubgraph_one, triSubgraph_two, triSubgraph_eight])
    fL fU (Equiv.swap 1 3) (by decide) (by decide)
    (by simp_rw [Fin.sum_univ_six, triFacetInt_def]; decide) (by decide)
  have hdet2 := triDet_eq_eight ![4, 7, 3, 1, 2, 9] (fun k ↦ Sum.elim G₀ M₂ k)
    (fun i ↦ by
      rcases i with i | i <;> fin_cases i <;>
        simp [G₀, M₂, ga, g12, g3, g1, g2, g31, triCoordEquiv_apply, triGa_def, triG12_def,
          triG3_def, triG1_def, triG2_def, triG31_def, triSubgraph_four, triSubgraph_seven,
          triSubgraph_three, triSubgraph_one, triSubgraph_two, triSubgraph_nine])
    fL2 fU2 (Equiv.swap 1 3) (by decide) (by decide)
    (by simp_rw [Fin.sum_univ_six, triFacetInt_def]; decide) (by decide)
  refine ⟨hG0 ▸ hM1 ▸ hdisj 1 2 8 (by decide), hG0 ▸ hM2 ▸ hdisj 1 2 9 (by decide),
    hface1, ?_, hface2, ?_, hdet1, hdet2⟩
  · rw [hface1, ← triVertex_zero, ← triVertex_six, ← triVertex_two]
    exact (finrank_span_triple_eq_three hli1).trans (by simp)
  · rw [hface2, ← triVertex_zero, ← triVertex_one, ← triVertex_seven]
    exact (finrank_span_triple_eq_three hli2).trans (by simp)

/-- **Repaired `eq:1l3sRaF` identity (`CP_CR.tex:3633-3652`)**: adding the two missing terms
corresponding to `{g_1, g_2, g_{23}}` and `{g_1, g_2, g_{31}}` to the 8-term `paperSum1l3sRaF`
recovers `canonicalFunction triangleGraph (Sum.elim x y)` identically for all `x > 0, y > 0`. -/
theorem erratum_triangle_ra_repaired_eq_paperSum {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction triangleGraph (Sum.elim x y) =
      paperSum1l3sRaF x y +
        (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y) *
          subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) *
          subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹ +
        (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y) *
          subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) *
          subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ := by
  rw [canonicalFunction_triangleGraph_repaired_ra hx hy, triangleWfRa_def, paperSum1l3sRaF_def]
  simp only [zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (0 + 2 : Fin 3) = 2 from rfl, mul_add]
  simp only [mul_inv_rev, mul_assoc]
  ring

/-- **Erratum 2 (`CP_CR.tex:3614-3652`, `eq:1l3sRaF`), universal strict inequality**: for all
`x > 0, y > 0`, the 8-term paper formula `paperSum1l3sRaF x y` is strictly smaller than the true
canonical function `canonicalFunction triangleGraph (Sum.elim x y)`. -/
theorem erratum_triangle_ra_strict_lt {x y : Fin 3 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    paperSum1l3sRaF x y < canonicalFunction triangleGraph (Sum.elim x y) := by
  rw [erratum_triangle_ra_repaired_eq_paperSum hx hy]
  have hq (k : Fin 10) : 0 < subgraphEnergy triangleGraph (triSubgraph k) (Sum.elim x y) :=
    subgraphEnergy_triSubgraph_pos hx hy k
  have h1 := hq 1; have h2 := hq 2; have h3 := hq 3; have h4 := hq 4
  have h7 := hq 7; have h8 := hq 8; have h9 := hq 9
  simp only [triSubgraph_one, triSubgraph_two, triSubgraph_three, triSubgraph_four,
    triSubgraph_seven, triSubgraph_eight, triSubgraph_nine, triG1_def, triG2_def, triG3_def,
    triGa_def, triG12_def, triG23_def, triG31_def] at h1 h2 h3 h4 h7 h8 h9
  linarith [inv_pos.2 (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h4 h7) h3) h1) h2) h8),
    inv_pos.2 (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h4 h7) h3) h1) h2) h9)]

/-- **Erratum 2, concrete witness**: at `x = y = fun _ ↦ 1`, `paperSum1l3sRaF = 1 / 360`,
strictly smaller than `canonicalFunction triangleGraph = 1 / 270`. -/
theorem erratum_triangle_ra_concrete_witness :
    let x : Fin 3 → ℝ := fun _ ↦ 1
    let y : Fin 3 → ℝ := fun _ ↦ 1
    paperSum1l3sRaF x y = 1 / 360 ∧
      canonicalFunction triangleGraph (Sum.elim x y) = 1 / 270 ∧
      paperSum1l3sRaF x y < canonicalFunction triangleGraph (Sum.elim x y) := by
  intro x y
  dsimp only [x, y]
  have e0 : subgraphEnergy triangleGraph (triangleGraph.induce {0, 1})
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) = 4 :=
    (subgraphEnergy_triangle_pair 0 (fun _ ↦ 1) (fun _ ↦ 1)).trans (by norm_num)
  have e1 : subgraphEnergy triangleGraph (triangleGraph.induce {1, 2})
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) = 4 :=
    (subgraphEnergy_triangle_pair 1 (fun _ ↦ 1) (fun _ ↦ 1)).trans (by norm_num)
  have e2 : subgraphEnergy triangleGraph (triangleGraph.induce {2, 0})
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) = 4 := by
    simpa [Set.pair_comm] using
      (subgraphEnergy_triangle_pair 2 (fun _ ↦ 1) (fun _ ↦ 1)).trans (by norm_num)
  refine ⟨?_, ?_, erratum_triangle_ra_strict_lt (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)⟩
  · rw [paperSum1l3sRaF_def, subgraphEnergy_triangle_self, e0, e1, e2,
      subgraphEnergy_triangle_singleSite 0, subgraphEnergy_triangle_singleSite 1,
      subgraphEnergy_triangle_singleSite 2, subgraphEnergy_triangle_coEdge 0,
      subgraphEnergy_triangle_coEdge 1, subgraphEnergy_triangle_coEdge 2]
    norm_num
  · rw [canonicalFunction_triangleGraph_ofpt (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one),
      subgraphEnergy_triangle_self, e0, e1, e2, subgraphEnergy_triangle_singleSite 0,
      subgraphEnergy_triangle_singleSite 1, subgraphEnergy_triangle_singleSite 2,
      subgraphEnergy_triangle_coEdge 0, subgraphEnergy_triangle_coEdge 1,
      subgraphEnergy_triangle_coEdge 2]
    norm_num

end Erratum2TriangleMissingTerms

section Erratum3aTransversality

/-- **Erratum 3a (`CP_CR.tex:1464, 1939, 2274`, `eq:CFt`/`eq:cfg`/`eq:Sgcf`)**: on `triangleGraph`
with `G₀ := ![g_a, g_{12}, g_3]`, both `G_bad1 := ![g_b, g_{31}, g_1]` and
`G_bad2 := ![g_c, g_{23}, g_2]` consist of connected subgraphs outside `G₀` and cut out true
3-vertex codimension-3 faces of `P_{triangleGraph}` (`finrank = 3`), yet the `6 × 6` determinant
of `[facetVec G₀; facetVec G_bad]` vanishes identically because
`W^{g_b} + W^{g_1} = W^{g_{12}} + W^{g_{31}}` and
`W^{g_c} + W^{g_2} = W^{g_{12}} + W^{g_{23}}`. -/
theorem erratum_triangle_non_transversal_bad_tuple :
    let g1 := singleSiteSubgraphs triangleGraph 0
    let g2 := singleSiteSubgraphs triangleGraph 1
    let g3 := singleSiteSubgraphs triangleGraph 2
    let ga := coEdgeSubgraphs triangleGraph 0
    let gb := coEdgeSubgraphs triangleGraph 1
    let gc := coEdgeSubgraphs triangleGraph 2
    let g12 := triangleGraph.induce {0, 1}
    let g23 := triangleGraph.induce {1, 2}
    let g31 := triangleGraph.induce {2, 0}
    let G₀ : Fin 3 → Graph (Fin 3) (Fin 3) := ![ga, g12, g3]
    let G_bad1 : Fin 3 → Graph (Fin 3) (Fin 3) := ![gb, g31, g1]
    let G_bad2 : Fin 3 → Graph (Fin 3) (Fin 3) := ![gc, g23, g2]
    (∀ i, G_bad1 i ≤ triangleGraph ∧ (G_bad1 i).Connected ∧ ∀ j, G_bad1 i ≠ G₀ j) ∧
    (∀ i, G_bad2 i ≤ triangleGraph ∧ (G_bad2 i).Connected ∧ ∀ j, G_bad2 i ≠ G₀ j) ∧
    interFaceVertices triangleGraph G_bad1 =
      {edgeEndVertex 0 1 0, edgeMidVertex 1 1 2, edgeEndVertex 2 2 0} ∧
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices triangleGraph G_bad1)) =
      Fintype.card (Fin 3) + Fintype.card (Fin 3) - 3 ∧
    interFaceVertices triangleGraph G_bad2 =
      {edgeEndVertex 0 0 1, edgeEndVertex 1 2 1, edgeMidVertex 2 2 0} ∧
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices triangleGraph G_bad2)) =
      Fintype.card (Fin 3) + Fintype.card (Fin 3) - 3 ∧
    Matrix.det (Matrix.of fun k ↦ facetVec triangleGraph (Sum.elim G₀ G_bad1 k)) = 0 ∧
    Matrix.det (Matrix.of fun k ↦ facetVec triangleGraph (Sum.elim G₀ G_bad2 k)) = 0 := by
  intro g1 g2 g3 ga gb gc g12 g23 g31 G₀ G_bad1 G_bad2
  have hG0 : G₀ = ![triSubgraph 4, triSubgraph 7, triSubgraph 3] := by
    funext i; fin_cases i <;> simp [G₀, ga, g12, g3, triGa_def, triG12_def, triG3_def,
      triSubgraph_four, triSubgraph_seven, triSubgraph_three]
  have hB1 : G_bad1 = ![triSubgraph 5, triSubgraph 9, triSubgraph 1] := by
    funext i; fin_cases i <;> simp [G_bad1, gb, g31, g1, triGb_def, triG31_def, triG1_def,
      triSubgraph_five, triSubgraph_nine, triSubgraph_one]
  have hB2 : G_bad2 = ![triSubgraph 6, triSubgraph 8, triSubgraph 2] := by
    funext i; fin_cases i <;> simp [G_bad2, gc, g23, g2, triGc_def, triG23_def, triG2_def,
      triSubgraph_six, triSubgraph_eight, triSubgraph_two]
  have hprop (a b c : Fin 10)
      (h : a ≠ 4 ∧ a ≠ 7 ∧ a ≠ 3 ∧ b ≠ 4 ∧ b ≠ 7 ∧ b ≠ 3 ∧ c ≠ 4 ∧ c ≠ 7 ∧ c ≠ 3) :
      ∀ i, ![triSubgraph a, triSubgraph b, triSubgraph c] i ≤ triangleGraph ∧
        (![triSubgraph a, triSubgraph b, triSubgraph c] i).Connected ∧
        ∀ j, ![triSubgraph a, triSubgraph b, triSubgraph c] i ≠
          ![triSubgraph 4, triSubgraph 7, triSubgraph 3] j := by
    intro i; refine ⟨by fin_cases i <;> exact triSubgraph_le _,
      by fin_cases i <;> exact triSubgraph_connected _, fun j heq ↦ ?_⟩
    have hij := triSubgraph_injective (show triSubgraph (![a, b, c] i) =
      triSubgraph (![4, 7, 3] j) by fin_cases i <;> fin_cases j <;> exact heq)
    fin_cases i <;> fin_cases j <;> simp_all
  have hface1 : interFaceVertices triangleGraph G_bad1 =
      {edgeEndVertex 0 1 0, edgeMidVertex 1 1 2, edgeEndVertex 2 2 0} := by
    rw [hB1, triInterFaceVertices_triple 5 9 1 4 1 7 (by
        simp_rw [Fin.sum_univ_six, triFacetInt_def, triVertexInt_def]; decide),
      triVertex_four, triVertex_one, triVertex_seven]
  have hface2 : interFaceVertices triangleGraph G_bad2 =
      {edgeEndVertex 0 0 1, edgeEndVertex 1 2 1, edgeMidVertex 2 2 0} := by
    rw [hB2, triInterFaceVertices_triple 6 8 2 3 6 2 (by
        simp_rw [Fin.sum_univ_six, triFacetInt_def, triVertexInt_def]; decide),
      triVertex_three, triVertex_six, triVertex_two]
  have hli1 : LinearIndependent ℝ ![triVertex 4, triVertex 1, triVertex 7] :=
    triVertex_linIndep dual345 (by simp_rw [Fin.sum_univ_six, triVertexInt_def, dual345]; decide)
  have hli2 : LinearIndependent ℝ ![triVertex 3, triVertex 6, triVertex 2] :=
    triVertex_linIndep dual345 (by simp_rw [Fin.sum_univ_six, triVertexInt_def, dual345]; decide)
  have hdet_rel (B : Fin 3 → Graph (Fin 3) (Fin 3)) (a b d : Fin 10)
      (hBa : B 0 = triSubgraph a) (hBb : B 2 = triSubgraph b) (hBd : B 1 = triSubgraph d)
      (hvec : ∀ j : Fin 6, triFacetInt a j + triFacetInt b j =
        triFacetInt 7 j + triFacetInt d j) :
      Matrix.det (Matrix.of fun k ↦ facetVec triangleGraph (Sum.elim G₀ B k)) = 0 := by
    rw [← Matrix.det_reindex_self triCoordEquiv]
    refine det_zero_of_four_row_relation (a := (3 : Fin 6)) (b := 5) (c := 1) (d := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (funext fun j ↦ ?_)
    have hs1 : triCoordEquiv.symm 1 = Sum.inl 1 :=
      triCoordEquiv.symm_apply_eq.2 (by rw [triCoordEquiv_apply])
    have hs3 : triCoordEquiv.symm 3 = Sum.inr 0 :=
      triCoordEquiv.symm_apply_eq.2 (by rw [triCoordEquiv_apply])
    have hs4 : triCoordEquiv.symm 4 = Sum.inr 1 :=
      triCoordEquiv.symm_apply_eq.2 (by rw [triCoordEquiv_apply])
    have hs5 : triCoordEquiv.symm 5 = Sum.inr 2 :=
      triCoordEquiv.symm_apply_eq.2 (by rw [triCoordEquiv_apply])
    simp only [Pi.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      hs1, hs3, hs4, hs5, Sum.elim_inl, Sum.elim_inr]
    have hg12 : G₀ 1 = triSubgraph 7 := by simp [G₀, g12, triG12_def, triSubgraph_seven]
    rw [hBa, hBb, hg12, hBd, ← triSubgraph_facetVec a, ← triSubgraph_facetVec b,
      ← triSubgraph_facetVec 7, ← triSubgraph_facetVec d, Equiv.apply_symm_apply]
    exact_mod_cast hvec j
  refine ⟨hB1 ▸ hG0 ▸ hprop 5 9 1 (by decide), hB2 ▸ hG0 ▸ hprop 6 8 2 (by decide),
    hface1, ?_, hface2, ?_,
    hdet_rel G_bad1 5 1 9
      (by simp [G_bad1, gb, triGb_def, triSubgraph_five])
      (by simp [G_bad1, g1, triG1_def, triSubgraph_one])
      (by simp [G_bad1, g31, triG31_def, triSubgraph_nine])
      (by rw [triFacetInt_def]; decide),
    hdet_rel G_bad2 6 2 8
      (by simp [G_bad2, gc, triGc_def, triSubgraph_six])
      (by simp [G_bad2, g2, triG2_def, triSubgraph_two])
      (by simp [G_bad2, g23, triG23_def, triSubgraph_eight])
      (by rw [triFacetInt_def]; decide)⟩
  · rw [hface1, ← triVertex_four, ← triVertex_one, ← triVertex_seven]
    exact (finrank_span_triple_eq_three hli1).trans (by simp)
  · rw [hface2, ← triVertex_three, ← triVertex_six, ← triVertex_two]
    exact (finrank_span_triple_eq_three hli2).trans (by simp)

end Erratum3aTransversality

section Erratum3bBoxOvercountingAndDOF

/-- Two-site induced subgraph `{0, 1}` of `boxGraph` (`p01`). -/
def boxP01 : Graph (Fin 4) (Fin 4) := boxGraph.induce {0, 1}
/-- Three-site induced subgraph `{0, 1, 3}` of `boxGraph` (`t_no2`). -/
def boxTNo2 : Graph (Fin 4) (Fin 4) := boxGraph.induce {0, 1, 3}
/-- Three-site induced subgraph `{0, 1, 2}` of `boxGraph` (`t_no3`). -/
def boxTNo3 : Graph (Fin 4) (Fin 4) := boxGraph.induce {0, 1, 2}
/-- Co-edge subgraph of `boxGraph` deleting edge `2` (`co2`). -/
def boxCo2 : Graph (Fin 4) (Fin 4) := boxGraph.deleteEdges {2}

theorem boxP01_def : boxP01 = boxGraph.induce {0, 1} := by unfold boxP01; rfl
theorem boxTNo2_def : boxTNo2 = boxGraph.induce {0, 1, 3} := by unfold boxTNo2; rfl
theorem boxTNo3_def : boxTNo3 = boxGraph.induce {0, 1, 2} := by unfold boxTNo3; rfl
theorem boxCo2_def : boxCo2 = boxGraph.deleteEdges {2} := by unfold boxCo2; rfl

/-- The 8-element OFPT-augmented subgraph family combining `ofptOuterFamily boxGraph` (`5` rays)
with a 3-tuple `T : Fin 3 → Graph (Fin 4) (Fin 4)`. -/
def boxOFPTBasis (T : Fin 3 → Graph (Fin 4) (Fin 4)) :
    Fin 4 ⊕ Fin 4 → Graph (Fin 4) (Fin 4) :=
  Sum.elim
    ![ofptOuterFamily boxGraph (Sum.inl ()), ofptOuterFamily boxGraph (Sum.inr 0),
      ofptOuterFamily boxGraph (Sum.inr 1), ofptOuterFamily boxGraph (Sum.inr 2)]
    ![ofptOuterFamily boxGraph (Sum.inr 3), T 0, T 1, T 2]

theorem boxOFPTBasis_def (T : Fin 3 → Graph (Fin 4) (Fin 4)) :
    boxOFPTBasis T = Sum.elim
      ![ofptOuterFamily boxGraph (Sum.inl ()), ofptOuterFamily boxGraph (Sum.inr 0),
        ofptOuterFamily boxGraph (Sum.inr 1), ofptOuterFamily boxGraph (Sum.inr 2)]
      ![ofptOuterFamily boxGraph (Sum.inr 3), T 0, T 1, T 2] := by unfold boxOFPTBasis; rfl

private theorem boxGraph_vertexSet : V(boxGraph) = Set.univ :=
  boxGraph_def ▸ mkGraph_vertexSet _ _
private theorem boxGraph_edgeSet : E(boxGraph) = Set.univ := boxGraph_def ▸ mkGraph_edgeSet _ _
private theorem boxGraph_isLink (e : Fin 4) : boxGraph.IsLink e e (e + 1) := by
  rw [boxGraph_def, mkGraph_isLink]; fin_cases e <;> exact Or.inl ⟨rfl, rfl⟩

private theorem boxGraph_isLink_iff (e u v : Fin 4) :
    boxGraph.IsLink e u v ↔
      (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) ∨
      (e = 2 ∧ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) ∨
      (e = 3 ∧ ((u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3))) := by
  rw [boxGraph_def, mkGraph_isLink]; fin_cases e <;> simp

private theorem boxGraph_connected : boxGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, boxGraph_vertexSet ▸ trivial⟩, fun x y _ _ ↦ ?_⟩
  have h01 := (boxGraph_isLink 0).reachable; have h12 := (boxGraph_isLink 1).reachable
  have h0 : ∀ a : Fin 4, boxGraph.Reachable a 0 := fun a ↦ by
    fin_cases a; exacts [Graph.Reachable.refl (by simp [boxGraph_vertexSet]), h01.symm,
      h12.symm.trans h01.symm, (boxGraph_isLink 3).reachable]
  exact (h0 x).trans (h0 y).symm

private noncomputable def boxSub : Fin 9 → Graph (Fin 4) (Fin 4)
  | 0 => boxGraph | 1 => ofptOuterFamily boxGraph (Sum.inr 0)
  | 2 => ofptOuterFamily boxGraph (Sum.inr 1) | 3 => ofptOuterFamily boxGraph (Sum.inr 2)
  | 4 => ofptOuterFamily boxGraph (Sum.inr 3) | 5 => boxP01
  | 6 => boxTNo2 | 7 => boxTNo3 | 8 => boxCo2

private def boxVec : Fin 9 → Fin 8 → ℤ :=
  ![ ![1, 1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 1], ![0, 1, 0, 0, 1, 1, 0, 0],
     ![0, 0, 1, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 0, 1, 1], ![1, 1, 0, 0, 0, 1, 0, 1],
     ![1, 1, 0, 1, 0, 1, 1, 0], ![1, 1, 1, 0, 0, 0, 1, 1], ![1, 1, 1, 1, 0, 0, 2, 0] ]

private theorem boxP01_edgeSet : E(boxP01) = {0} := by
  ext e; simp only [boxP01_def, Graph.edgeSet_induce, Set.mem_ofPred_eq, boxGraph_isLink_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; fin_cases e <;> decide
private theorem boxTNo2_edgeSet : E(boxTNo2) = {0, 3} := by
  ext e; simp only [boxTNo2_def, Graph.edgeSet_induce, Set.mem_ofPred_eq, boxGraph_isLink_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; fin_cases e <;> decide
private theorem boxTNo3_edgeSet : E(boxTNo3) = {0, 1} := by
  ext e; simp only [boxTNo3_def, Graph.edgeSet_induce, Set.mem_ofPred_eq, boxGraph_isLink_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; fin_cases e <;> decide
private theorem boxCo2_edgeSet : E(boxCo2) = {0, 1, 3} := by
  ext e; rw [boxCo2_def, Graph.edgeSet_deleteEdges, boxGraph_edgeSet]; fin_cases e <;> decide

private theorem boxSub_le : ∀ k : Fin 9, boxSub k ≤ boxGraph
  | 0 => le_rfl
  | 1 | 2 | 3 | 4 => by
    rw [boxSub, ofptOuterFamily_inr, Graph.noEdge_le_iff, boxGraph_vertexSet]
    exact Set.subset_univ _
  | 5 | 6 | 7 => by
    dsimp only [boxSub]; simp only [boxP01_def, boxTNo2_def, boxTNo3_def]
    exact Graph.induce_le (boxGraph_vertexSet ▸ Set.subset_univ _)
  | 8 => by rw [boxSub, boxCo2_def]; exact Graph.deleteEdges_le

private theorem boxSub_connected (k : Fin 9) : (boxSub k).Connected := by
  have hind {S : Set (Fin 4)} (h0S : (0 : Fin 4) ∈ S)
      (h : ∀ x ∈ S, (boxGraph.induce S).Reachable x 0) : (boxGraph.induce S).Connected :=
    Graph.connected_iff_forall_reachable.2
      ⟨⟨0, by simpa using h0S⟩, fun x y hx hy ↦ (h x hx).trans (h y hy).symm⟩
  have hl {S : Set (Fin 4)} {e u v : Fin 4} (h : boxGraph.IsLink e u v) (hu : u ∈ S)
      (hv : v ∈ S) : (boxGraph.induce S).Reachable u v :=
    Graph.IsLink.reachable (by rw [Graph.induce_isLink]; exact ⟨h, hu, hv⟩)
  match k with
  | 0 => exact boxGraph_connected
  | 1 | 2 | 3 | 4 =>
    dsimp only [boxSub]; rw [ofptOuterFamily_inr]
    exact Graph.connected_of_vertexSet_eq_singleton rfl
  | 5 =>
    rw [boxSub, boxP01_def]; refine hind (by simp) fun x hx ↦ ?_; rcases hx with rfl | rfl
    exacts [.refl (by simp), (hl (boxGraph_isLink 0) (by simp) (by simp)).symm]
  | 6 =>
    rw [boxSub, boxTNo2_def]; refine hind (by simp) fun x hx ↦ ?_; rcases hx with rfl | rfl | rfl
    exacts [.refl (by simp), (hl (boxGraph_isLink 0) (by simp) (by simp)).symm,
      hl (boxGraph_isLink 3) (by simp) (by simp)]
  | 7 =>
    rw [boxSub, boxTNo3_def]; refine hind (by simp) fun x hx ↦ ?_; rcases hx with rfl | rfl | rfl
    exacts [.refl (by simp), (hl (boxGraph_isLink 0) (by simp) (by simp)).symm,
      (hl (boxGraph_isLink 1) (by simp) (by simp)).symm.trans
        (hl (boxGraph_isLink 0) (by simp) (by simp)).symm]
  | 8 =>
    rw [boxSub, boxCo2_def, Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, by simp [boxGraph_vertexSet]⟩, fun x y _ _ ↦ ?_⟩
    have hd {e a b} (h : boxGraph.IsLink e a b) (hne : e ≠ 2) :
        (boxGraph.deleteEdges {2}).Reachable a b :=
      Graph.IsLink.reachable (by rw [Graph.deleteEdges_isLink]; exact ⟨h, hne⟩)
    have h0 : ∀ a : Fin 4, (boxGraph.deleteEdges {2}).Reachable a 0 := fun a ↦ by
      fin_cases a
      exacts [.refl (by simp [boxGraph_vertexSet]), (hd (boxGraph_isLink 0) (by decide)).symm,
        (hd (boxGraph_isLink 1) (by decide)).symm.trans (hd (boxGraph_isLink 0) (by decide)).symm,
        hd (boxGraph_isLink 3) (by decide)]
    exact (h0 x).trans (h0 y).symm

private theorem boxSub_facetVec (k : Fin 9) (idx : Fin 4 ⊕ Fin 4) :
    (boxVec k (e44 idx) : ℝ) = facetVec boxGraph (boxSub k) idx := by
  have hG := facetVec_of_bool (G := boxGraph) (H := boxGraph) (pS := fun _ ↦ true)
    (pES := fun _ ↦ true) (fun _ ↦ by simp [boxGraph_vertexSet])
    (fun _ ↦ by simp [boxGraph_edgeSet]) boxGraph_isLink idx
  have hsite (s₀ : Fin 4) := facetVec_of_bool (G := boxGraph)
    (H := ofptOuterFamily boxGraph (Sum.inr s₀)) (pS := fun s ↦ decide (s = s₀))
    (pES := fun _ ↦ false) (fun _ ↦ by simp [ofptOuterFamily_inr])
    (fun _ ↦ by simp [ofptOuterFamily_inr]) boxGraph_isLink idx
  have hP01 := facetVec_of_bool (G := boxGraph) (H := boxP01)
    (pS := fun s ↦ decide (s = 0 ∨ s = 1)) (pES := fun f ↦ decide (f = 0))
    (fun _ ↦ by simp [boxP01_def]) (fun _ ↦ by simp [boxP01_edgeSet]) boxGraph_isLink idx
  have hT2 := facetVec_of_bool (G := boxGraph) (H := boxTNo2)
    (pS := fun s ↦ decide (s = 0 ∨ s = 1 ∨ s = 3)) (pES := fun f ↦ decide (f = 0 ∨ f = 3))
    (fun _ ↦ by simp [boxTNo2_def]) (fun _ ↦ by simp [boxTNo2_edgeSet]) boxGraph_isLink idx
  have hT3 := facetVec_of_bool (G := boxGraph) (H := boxTNo3)
    (pS := fun s ↦ decide (s = 0 ∨ s = 1 ∨ s = 2)) (pES := fun f ↦ decide (f = 0 ∨ f = 1))
    (fun _ ↦ by simp [boxTNo3_def]) (fun _ ↦ by simp [boxTNo3_edgeSet]) boxGraph_isLink idx
  have hCo2 := facetVec_of_bool (G := boxGraph) (H := boxCo2) (pS := fun _ ↦ true)
    (pES := fun f ↦ decide (f = 0 ∨ f = 1 ∨ f = 3))
    (fun _ ↦ by simp [boxCo2_def, boxGraph_vertexSet]) (fun _ ↦ by simp [boxCo2_edgeSet])
    boxGraph_isLink idx
  fin_cases k <;> dsimp only [boxSub] <;> first
    | rw [hG] | rw [hsite] | rw [hP01] | rw [hT2] | rw [hT3] | rw [hCo2]
  all_goals (rcases idx with s | f <;> [fin_cases s; fin_cases f] <;>
    dsimp [boxVec, e44] <;> norm_num)

private noncomputable def boxVert : Fin 12 → Fin 4 ⊕ Fin 4 → ℝ
  | 0 => edgeMidVertex 0 0 1 | 1 => edgeMidVertex 1 1 2 | 2 => edgeMidVertex 2 2 3
  | 3 => edgeMidVertex 3 3 0 | 4 => edgeEndVertex 0 0 1 | 5 => edgeEndVertex 0 1 0
  | 6 => edgeEndVertex 1 1 2 | 7 => edgeEndVertex 1 2 1 | 8 => edgeEndVertex 2 2 3
  | 9 => edgeEndVertex 2 3 2 | 10 => edgeEndVertex 3 3 0 | 11 => edgeEndVertex 3 0 3

private def boxVertVec : Fin 12 → Fin 8 → ℤ :=
  ![ ![1, 1, 0, 0, -1, 0, 0, 0], ![0, 1, 1, 0, 0, -1, 0, 0], ![0, 0, 1, 1, 0, 0, -1, 0],
     ![1, 0, 0, 1, 0, 0, 0, -1], ![1, -1, 0, 0, 1, 0, 0, 0], ![-1, 1, 0, 0, 1, 0, 0, 0],
     ![0, 1, -1, 0, 0, 1, 0, 0], ![0, -1, 1, 0, 0, 1, 0, 0], ![0, 0, 1, -1, 0, 0, 1, 0],
     ![0, 0, -1, 1, 0, 0, 1, 0], ![-1, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 0, -1, 0, 0, 0, 1] ]

private theorem boxVert_apply (m : Fin 12) (idx : Fin 4 ⊕ Fin 4) :
    boxVert m idx = (boxVertVec m (e44 idx) : ℝ) := by
  fin_cases m <;> (rcases idx with s | e <;> [fin_cases s; fin_cases e]) <;>
    simp [boxVert, boxVertVec, e44]

private theorem polytopeVertices_boxGraph_eq_range :
    polytopeVertices boxGraph = Set.range boxVert := by
  ext z; simp only [mem_polytopeVertices_iff, Set.mem_range]
  refine ⟨fun ⟨e, u, v, hl, hz⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · rw [boxGraph_isLink_iff] at hl
    rcases hz with rfl | rfl <;> rcases hl with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨0, rfl⟩, ⟨0, edgeMidVertex_comm _ _ _⟩, ⟨1, rfl⟩, ⟨1, edgeMidVertex_comm _ _ _⟩,
      ⟨2, rfl⟩, ⟨2, edgeMidVertex_comm _ _ _⟩, ⟨3, rfl⟩, ⟨3, edgeMidVertex_comm _ _ _⟩,
      ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨11, rfl⟩]
  · rw [← hm]; fin_cases m
    exacts [⟨0, 0, 1, boxGraph_isLink 0, .inl rfl⟩, ⟨1, 1, 2, boxGraph_isLink 1, .inl rfl⟩,
      ⟨2, 2, 3, boxGraph_isLink 2, .inl rfl⟩, ⟨3, 3, 0, boxGraph_isLink 3, .inl rfl⟩,
      ⟨0, 0, 1, boxGraph_isLink 0, .inr rfl⟩, ⟨0, 1, 0, (boxGraph_isLink 0).symm, .inr rfl⟩,
      ⟨1, 1, 2, boxGraph_isLink 1, .inr rfl⟩, ⟨1, 2, 1, (boxGraph_isLink 1).symm, .inr rfl⟩,
      ⟨2, 2, 3, boxGraph_isLink 2, .inr rfl⟩, ⟨2, 3, 2, (boxGraph_isLink 2).symm, .inr rfl⟩,
      ⟨3, 3, 0, boxGraph_isLink 3, .inr rfl⟩, ⟨3, 0, 3, (boxGraph_isLink 3).symm, .inr rfl⟩]

private def boxTripleIdx : Fin 4 → Fin 3 → Fin 9 :=
  ![ ![5, 6, 7], ![5, 6, 8], ![5, 7, 8], ![6, 7, 8] ]

private def mkBoxL (r5 r6 r7 : Fin 8 → ℤ) : Fin 8 → Fin 8 → ℤ :=
  ![ ![1,0,0,0,0,0,0,0], ![1,1,0,0,0,0,0,0], ![0,-1,1,0,0,0,0,0],
     ![0,0,-1,1,0,0,0,0], ![0,0,0,-1,1,0,0,0], r5, r6, r7 ]

private def mkBoxU (r5 r6 : Fin 8 → ℤ) : Fin 8 → Fin 8 → ℤ :=
  ![ ![1,1,1,1,0,0,0,0], ![0,-1,-1,-1,1,0,0,1], ![0,0,-1,-1,2,1,0,1],
     ![0,0,0,-1,2,2,1,1], ![0,0,0,0,2,2,2,2], r5, r6, ![0,0,0,0,0,0,0,-2] ]

private def boxTripleL : Fin 4 → Fin 8 → Fin 8 → ℤ :=
  ![mkBoxL ![1,0,1,0,-1,1,0,0] ![1,0,0,1,-1,0,1,0] ![1,0,1,-1,0,1,0,1],
    mkBoxL ![1,0,1,0,-1,1,0,0] ![1,0,0,0,0,0,1,0] ![1,0,1,-1,0,1,0,1],
    mkBoxL ![1,0,1,0,-1,1,0,0] ![1,0,0,1,-1,0,1,0] ![1,0,0,0,0,0,1,1],
    mkBoxL ![1,0,1,-1,0,1,0,0] ![1,0,0,1,-1,0,1,0] ![1,0,0,0,0,0,1,1]]

private def boxTripleU : Fin 4 → Fin 8 → Fin 8 → ℤ :=
  ![mkBoxU ![0,0,0,0,0,2,2,2] ![0,0,0,0,0,0,2,2],
    mkBoxU ![0,0,0,0,0,2,2,2] ![0,0,0,0,0,0,2,0],
    mkBoxU ![0,0,0,0,0,2,2,2] ![0,0,0,0,0,0,2,2],
    mkBoxU ![0,0,0,0,0,2,2,0] ![0,0,0,0,0,0,2,2]]

private def boxTriplePerm : Fin 4 → Equiv.Perm (Fin 8) | 0 | 1 => Equiv.swap 6 7 | _ => 1

private theorem boxTriple_det (t : Fin 4) :
    let T : Fin 3 → Graph (Fin 4) (Fin 4) := fun i ↦ boxSub (boxTripleIdx t i)
    |Matrix.det (Matrix.of fun k ↦ facetVec boxGraph (boxOFPTBasis T k))| = 16 := by
  intro T
  let rows : Fin 8 → Fin 9 :=
    ![0, 1, 2, 3, 4, boxTripleIdx t 0, boxTripleIdx t 1, boxTripleIdx t 2]
  refine abs_det_eq_of_intLU e44 _ (fun a b ↦ boxVec (rows a) b) (boxTripleL t) (boxTripleU t)
    (boxTriplePerm t) (fun i j ↦ ?_) (by fin_cases t <;> decide) (by fin_cases t <;> decide)
    (by fin_cases t <;> decide) 16 (by fin_cases t <;> decide)
  have hrow : boxOFPTBasis T i = boxSub (rows (e44 i)) := by
    rw [boxOFPTBasis_def]
    rcases i with i | i <;> fin_cases i <;> fin_cases t <;>
      simp [T, rows, e44, boxTripleIdx, boxSub, ofptOuterFamily_inl]
  rw [hrow, ← boxSub_facetVec (rows (e44 i)) j]

/-- **Erratum 3b (`CP_CR.tex:1464, 1939, 1947`, `eq:CFt`/`eq:cfg`/`eq:cfOFPT`), non-simple face
overcounting on `boxGraph`**: all four subgraphs `{boxP01, boxTNo2, boxTNo3, boxCo2}` are
connected subgraphs of `boxGraph` outside `ofptOuterFamily boxGraph`, all four distinct 3-tuples
`T₁..T₄` cut out the identical 5-vertex codimension-3 face (`finrank = 5 = 4 + 4 - 3`) and have
nonvanishing `8 × 8` determinants `|det| = 16`, yet the open simplicial cones of `T₁` and `T₂`
overlap (`W ∈ C₁ ∩ C₂`). -/
theorem erratum_box_nonsimple_overcounting :
    let T₁ : Fin 3 → Graph (Fin 4) (Fin 4) := ![boxP01, boxTNo2, boxTNo3]
    let T₂ : Fin 3 → Graph (Fin 4) (Fin 4) := ![boxP01, boxTNo2, boxCo2]
    let T₃ : Fin 3 → Graph (Fin 4) (Fin 4) := ![boxP01, boxTNo3, boxCo2]
    let T₄ : Fin 3 → Graph (Fin 4) (Fin 4) := ![boxTNo2, boxTNo3, boxCo2]
    let F_verts : Set (Fin 4 ⊕ Fin 4 → ℝ) :=
      {edgeEndVertex 0 0 1, edgeEndVertex 0 1 0, edgeEndVertex 1 2 1,
       edgeMidVertex 2 2 3, edgeEndVertex 3 3 0}
    (∀ H ∈ ({boxP01, boxTNo2, boxTNo3, boxCo2} : Set (Graph (Fin 4) (Fin 4))),
      H ≤ boxGraph ∧ H.Connected ∧ ∀ x, H ≠ ofptOuterFamily boxGraph x) ∧
    (boxP01 ≠ boxTNo2 ∧ boxP01 ≠ boxTNo3 ∧ boxP01 ≠ boxCo2 ∧
      boxTNo2 ≠ boxTNo3 ∧ boxTNo2 ≠ boxCo2 ∧ boxTNo3 ≠ boxCo2) ∧
    interFaceVertices boxGraph T₁ = F_verts ∧ interFaceVertices boxGraph T₂ = F_verts ∧
    interFaceVertices boxGraph T₃ = F_verts ∧ interFaceVertices boxGraph T₄ = F_verts ∧
    Module.finrank ℝ (Submodule.span ℝ F_verts) =
      Fintype.card (Fin 4) + Fintype.card (Fin 4) - 3 ∧
    |Matrix.det (Matrix.of fun k ↦ facetVec boxGraph (boxOFPTBasis T₁ k))| = 16 ∧
    |Matrix.det (Matrix.of fun k ↦ facetVec boxGraph (boxOFPTBasis T₂ k))| = 16 ∧
    |Matrix.det (Matrix.of fun k ↦ facetVec boxGraph (boxOFPTBasis T₃ k))| = 16 ∧
    |Matrix.det (Matrix.of fun k ↦ facetVec boxGraph (boxOFPTBasis T₄ k))| = 16 ∧
    (simplicialCone (fun k ↦ facetVec boxGraph (boxOFPTBasis T₁ k)) ∩
      simplicialCone (fun k ↦ facetVec boxGraph (boxOFPTBasis T₂ k))).Nonempty := by
  intro T₁ T₂ T₃ T₄ F_verts
  have hnot_ofpt (k : Fin 9) (hE0 : (0 : Fin 4) ∈ E(boxSub k)) (hE2 : (2 : Fin 4) ∉ E(boxSub k))
      (x : Unit ⊕ Fin 4) (h : boxSub k = ofptOuterFamily boxGraph x) : False := by
    rcases x with _ | s
    · rw [ofptOuterFamily_inl] at h; exact hE2 (h ▸ (boxGraph_edgeSet ▸ Set.mem_univ (2 : Fin 4)))
    · rw [ofptOuterFamily_inr] at h; have h0' := congrArg Graph.edgeSet h ▸ hE0; simp at h0'
  have hmem_4 : ∀ H ∈ ({boxP01, boxTNo2, boxTNo3, boxCo2} : Set (Graph (Fin 4) (Fin 4))),
      H ≤ boxGraph ∧ H.Connected ∧ ∀ x, H ≠ ofptOuterFamily boxGraph x := by
    rintro H (rfl | rfl | rfl | h)
    exacts [⟨boxSub_le 5, boxSub_connected 5,
        hnot_ofpt 5 (by simp [boxSub, boxP01_edgeSet]) (by simp [boxSub, boxP01_edgeSet])⟩,
      ⟨boxSub_le 6, boxSub_connected 6,
        hnot_ofpt 6 (by simp [boxSub, boxTNo2_edgeSet]) (by simp [boxSub, boxTNo2_edgeSet])⟩,
      ⟨boxSub_le 7, boxSub_connected 7,
        hnot_ofpt 7 (by simp [boxSub, boxTNo3_edgeSet]) (by simp [boxSub, boxTNo3_edgeSet])⟩,
      Set.mem_singleton_iff.1 h ▸ ⟨boxSub_le 8, boxSub_connected 8,
        hnot_ofpt 8 (by simp [boxSub, boxCo2_edgeSet]) (by simp [boxSub, boxCo2_edgeSet])⟩]
  have hinj (a b : Fin 9) (hab : a ≠ b) (h : boxSub a = boxSub b) : False := by
    have hv : boxVec a = boxVec b := by
      ext j; have h1 := congrFun (congrArg (facetVec boxGraph) h) (e44.symm j)
      rw [← boxSub_facetVec a, ← boxSub_facetVec b, Equiv.apply_symm_apply] at h1
      exact Int.cast_injective h1
    revert hv hab; fin_cases a <;> fin_cases b <;> decide
  have hdist : boxP01 ≠ boxTNo2 ∧ boxP01 ≠ boxTNo3 ∧ boxP01 ≠ boxCo2 ∧
      boxTNo2 ≠ boxTNo3 ∧ boxTNo2 ≠ boxCo2 ∧ boxTNo3 ≠ boxCo2 :=
    ⟨hinj 5 6 (by decide), hinj 5 7 (by decide), hinj 5 8 (by decide),
      hinj 6 7 (by decide), hinj 6 8 (by decide), hinj 7 8 (by decide)⟩
  have hrel : facetVec boxGraph boxP01 + facetVec boxGraph boxCo2 =
      facetVec boxGraph boxTNo2 + facetVec boxGraph boxTNo3 := by
    ext idx; simp only [Pi.add_apply]
    rw [show boxP01 = boxSub 5 from rfl, show boxCo2 = boxSub 8 from rfl,
      show boxTNo2 = boxSub 6 from rfl, show boxTNo3 = boxSub 7 from rfl,
      ← boxSub_facetVec 5, ← boxSub_facetVec 8, ← boxSub_facetVec 6, ← boxSub_facetVec 7]
    generalize e44 idx = j; norm_cast; fin_cases j <;> decide
  have hrel_E (z : Fin 4 ⊕ Fin 4 → ℝ) :
      subgraphEnergy boxGraph boxP01 z + subgraphEnergy boxGraph boxCo2 z =
        subgraphEnergy boxGraph boxTNo2 z + subgraphEnergy boxGraph boxTNo3 z := by
    simp only [subgraphEnergy_def, ← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hi := congrFun hrel idx; simp only [Pi.add_apply] at hi; rw [hi]
  have hF_all : interFaceVertices boxGraph ![boxP01, boxTNo2, boxTNo3, boxCo2] = F_verts := by
    have he (k : Fin 9) (m : Fin 12) : subgraphEnergy boxGraph (boxSub k) (boxVert m) = 0 ↔
        (∑ j : Fin 8, boxVec k j * boxVertVec m j) = 0 := by
      rw [subgraphEnergy_def, ← e44.symm.sum_comp]
      simp only [← boxSub_facetVec, boxVert_apply, Equiv.apply_symm_apply]; exact_mod_cast Iff.rfl
    have hdec : ∀ m : Fin 12, ((∑ j : Fin 8, boxVec 5 j * boxVertVec m j) = 0 ∧
        (∑ j : Fin 8, boxVec 6 j * boxVertVec m j) = 0 ∧
        (∑ j : Fin 8, boxVec 7 j * boxVertVec m j) = 0 ∧
        (∑ j : Fin 8, boxVec 8 j * boxVertVec m j) = 0) ↔
        m = 4 ∨ m = 5 ∨ m = 7 ∨ m = 2 ∨ m = 10 := by decide
    have h4 (P : Fin 4 → Prop) : (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
      ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
    ext z; simp only [mem_interFaceVertices_iff, polytopeVertices_boxGraph_eq_range,
      Set.mem_range, h4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      F_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨m, rfl⟩, h5, h6, h7, h8⟩
      rcases (hdec m).1 ⟨(he 5 m).1 h5, (he 6 m).1 h6, (he 7 m).1 h7, (he 8 m).1 h8⟩ with
        rfl | rfl | rfl | rfl | rfl <;> simp [boxVert]
    · have ok {m} (hm : m = 4 ∨ m = 5 ∨ m = 7 ∨ m = 2 ∨ m = 10) :
          (∃ m', boxVert m' = boxVert m) ∧ subgraphEnergy boxGraph (boxSub 5) (boxVert m) = 0 ∧
          subgraphEnergy boxGraph (boxSub 6) (boxVert m) = 0 ∧
          subgraphEnergy boxGraph (boxSub 7) (boxVert m) = 0 ∧
          subgraphEnergy boxGraph (boxSub 8) (boxVert m) = 0 :=
        ⟨⟨m, rfl⟩, (he 5 m).2 ((hdec m).2 hm).1, (he 6 m).2 ((hdec m).2 hm).2.1,
          (he 7 m).2 ((hdec m).2 hm).2.2.1, (he 8 m).2 ((hdec m).2 hm).2.2.2⟩
      rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [ok (.inl rfl), ok (.inr (.inl rfl)), ok (.inr (.inr (.inl rfl))),
        ok (.inr (.inr (.inr (.inl rfl)))), ok (.inr (.inr (.inr (.inr rfl))))]
  have hT (t : Fin 4) (T : Fin 3 → Graph (Fin 4) (Fin 4))
      (hT : T = fun i ↦ boxSub (boxTripleIdx t i)) : interFaceVertices boxGraph T = F_verts ∧
        |Matrix.det (Matrix.of fun k ↦ facetVec boxGraph (boxOFPTBasis T k))| = 16 := by
    subst hT; refine ⟨?_, boxTriple_det t⟩
    rw [← hF_all]; ext z; simp only [mem_interFaceVertices_iff]
    refine ⟨fun ⟨hzP, hz0⟩ ↦ ⟨hzP, fun i ↦ ?_⟩, fun ⟨hzP, hz0⟩ ↦ ⟨hzP, fun i ↦ ?_⟩⟩
    · have h0 := hz0 0; have h1 := hz0 1; have h2 := hz0 2; have hE := hrel_E z
      match t, i with
      | 0, 0 | 1, 0 | 2, 0 | 3, 1 => exact h0
      | 0, 1 | 1, 1 | 2, 2 | 3, 2 => exact h1
      | 0, 2 | 1, 3 | 2, 3 | 3, 3 => exact h2
      | 0, 3 | 1, 2 | 2, 1 | 3, 0 => dsimp [boxTripleIdx, boxSub] at h0 h1 h2 ⊢; linarith
    · match t, i with
      | 0, 0 | 1, 0 | 2, 0 => exact hz0 0
      | 0, 1 | 1, 1 | 3, 0 => exact hz0 1
      | 0, 2 | 2, 1 | 3, 1 => exact hz0 2
      | 1, 2 | 2, 2 | 3, 2 => exact hz0 3
  have hli5 : LinearIndependent ℝ ![boxVert 4, boxVert 5, boxVert 7, boxVert 2, boxVert 10] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hi0 := congrFun hc (Sum.inl 0); have hi1 := congrFun hc (Sum.inr 0)
    have hi2 := congrFun hc (Sum.inr 1); have hi3 := congrFun hc (Sum.inr 2)
    have hi4 := congrFun hc (Sum.inr 3)
    simp only [Fin.sum_univ_five, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
      boxVert_apply, boxVertVec, e44] at hi0 hi1 hi2 hi3 hi4
    norm_num at hi0 hi1 hi2 hi3 hi4; fin_cases j <;> dsimp <;> linarith
  have hrank5 : Module.finrank ℝ (Submodule.span ℝ F_verts) =
      Fintype.card (Fin 4) + Fintype.card (Fin 4) - 3 := by
    have hrange :
        F_verts = Set.range ![boxVert 4, boxVert 5, boxVert 7, boxVert 2, boxVert 10] := by
      ext z; simp only [F_verts, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      refine ⟨?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, boxVert]⟩
      rintro (rfl | rfl | rfl | rfl | h)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, h.symm⟩]
    rw [hrange, finrank_span_eq_card hli5, Fintype.card_fin, Fintype.card_fin]
  have hover : (simplicialCone (fun k ↦ facetVec boxGraph (boxOFPTBasis T₁ k)) ∩
      simplicialCone (fun k ↦ facetVec boxGraph (boxOFPTBasis T₂ k))).Nonempty := by
    let c₁ : Fin 4 ⊕ Fin 4 → ℝ := fun k ↦ if k = Sum.inr 2 then 2 else 1
    let c₂ : Fin 4 ⊕ Fin 4 → ℝ := fun k ↦ if k = Sum.inr 1 then 2 else 1
    refine ⟨∑ k, c₁ k • facetVec boxGraph (boxOFPTBasis T₁ k),
      mem_simplicialCone_iff.2 ⟨c₁, fun k ↦ by dsimp [c₁]; split_ifs <;> norm_num, rfl⟩,
      mem_simplicialCone_iff.2 ⟨c₂, fun k ↦ by dsimp [c₂]; split_ifs <;> norm_num, ?_⟩⟩
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [c₁, c₂, boxOFPTBasis_def, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Sum.inr.injEq, Fin.reduceEq, reduceCtorEq,
      ↓reduceIte, one_smul, T₁, T₂, two_smul]
    ext idx; have hr := congrFun hrel idx; simp only [Pi.add_apply] at hr ⊢; linarith
  have h0 := hT 0 T₁ (by funext i; fin_cases i <;> rfl)
  have h1 := hT 1 T₂ (by funext i; fin_cases i <;> rfl)
  have h2 := hT 2 T₃ (by funext i; fin_cases i <;> rfl)
  have h3 := hT 3 T₄ (by funext i; fin_cases i <;> rfl)
  exact ⟨hmem_4, hdist, h0.1, h1.1, h2.1, h3.1, hrank5, h0.2, h1.2, h2.2, h3.2, hover⟩

/-- **Erratum remark (`CP_CR.tex:3216`)**: `lineGraph3` has `connectedSubgraphCount = 6` and
`numeratorDegree = 1`, so its numerator covector in `ℝ^5` (`ℙ^4`) has `4` projective degrees of
freedom (`numeratorDOF lineGraph3 = 4`), rather than `3` prior to imposing outer-intersection
constraints. -/
theorem erratum_lineGraph3_numeratorDOF :
    connectedSubgraphCount lineGraph3 = 6 ∧ numeratorDegree lineGraph3 = 1 ∧
      numeratorDOF lineGraph3 = 4 ∧ numeratorDOF lineGraph3 ≠ 3 :=
  ⟨connectedSubgraphCount_lineGraph3, numeratorDegree_lineGraph3, numeratorDOF_lineGraph3,
    by rw [numeratorDOF_lineGraph3]; decide⟩

/-- Non-degenerate kinematic witness for the 1-loop triangle scattering amplitude theorems
(`x = ![1, 1, -2]`, `y = ![2, 2, 2]`), jointly satisfying total-energy conservation and all
positive channel-energy hypotheses. -/
theorem triangleGraph_scattering_witness :
    let x : Fin 3 → ℝ := ![1, 1, -2]
    let y : Fin 3 → ℝ := ![2, 2, 2]
    x 0 + x 1 + x 2 = 0 ∧ (∀ e : Fin 3, 0 < y e) ∧
      0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) ∧
      0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) ∧
      0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y) ∧
      0 < subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) ∧
      0 < subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) ∧
      0 < subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) := by
  intro x y
  have hp0 : subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) =
      x 0 + x 1 + y 1 + y 2 := by simpa using subgraphEnergy_triangle_pair 0 x y
  have hp1 : subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) =
      x 1 + x 2 + y 2 + y 0 := by simpa using subgraphEnergy_triangle_pair 1 x y
  have hp2 : subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) =
      x 2 + x 0 + y 0 + y 1 := by simpa using subgraphEnergy_triangle_pair 2 x y
  rw [subgraphEnergy_triangle_singleSite 0, subgraphEnergy_triangle_singleSite 1,
    subgraphEnergy_triangle_singleSite 2, hp0, hp1, hp2]
  refine ⟨by norm_num [x], fun e ↦ by fin_cases e <;> norm_num [y], ?_⟩
  norm_num [x, y]

end Erratum3bBoxOvercountingAndDOF

end Papers.arxiv_2112_09028

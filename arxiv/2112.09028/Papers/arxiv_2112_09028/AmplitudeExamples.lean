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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Papers.arxiv_2112_09028.Basic
public import Papers.arxiv_2112_09028.CausalPulling
public import Papers.arxiv_2112_09028.FaceIntersections
public import Papers.arxiv_2112_09028.OrderCones
public import Papers.arxiv_2112_09028.OuterTriangulations
import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2112_09028.CoveringEdgePulling
import Papers.arxiv_2112_09028.CoveringEdges

/-!
# Explicit Scattering Amplitude Representations (Appendix C)

This module formalizes the explicit scattering-amplitude examples in Appendix C
(`CP_CR.tex:3725-4120`) of Benincasa and Torres Bobadilla (`arXiv:2112.09028v2`):

1. **General $L$-loop 2-site banana graph (`bananaGraph L`)**: graph connectivity, exact
   scattering-facet classification and count (`L + 3 = n_e + 2` facets in `ℙ^{n_e}` for `1 ≤ L`,
   `eq:Ll2s`), connected subgraph count, exact enumeration of `causalChains (bananaGraph L)`,
   cut-energy evaluation, and explicit proofs of the causal representation (`eq:Ll2sCR`), the
   OFPT representation (`eq:Ll2sOFPT`), the linear-numerator rational form (`eq:Ll2s`), and the
   $1$-loop specialization (`eq:1l2sSG`).
2. **1-loop triangle graph (`triangleGraph`)**: subgraph-energy formulas on single-site, co-edge,
   and two-site subgraphs, full enumeration of all `3! = 6` acyclic orientations and causal
   chains, and exact proofs of all four signed-triangulation amplitude representations
   (`eq:1l3sSgCR`, `eq:1L3sSgOFPTf`, `eq:1l3sSgRaF`, `eq:1l3sSgRijF`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `CP_CR.tex:3730-3745`, `eq:1l2sSG` (1-loop 2-site OFPT and CR scattering amplitude)
- `CP_CR.tex:3747-3969`, `eq:Ll2s`, `eq:Ll2sOFPT`, `eq:Ll2sCR` ($L$-loop 2-site banana graph)
- `CP_CR.tex:3972-4119`, `eq:1L3sSgOFPTf`, `eq:1l3sSgRaF`, `eq:1l3sSgRijF`, `eq:1l3sSgCR`
  (1-loop triangle scattering amplitude representations)
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory

section BananaGraphAmplitudes

theorem bananaGraph_vertexSet (L : ℕ) : V(bananaGraph L) = Set.univ := by
  rw [bananaGraph_def, mkGraph_vertexSet]

theorem bananaGraph_edgeSet (L : ℕ) : E(bananaGraph L) = Set.univ := by
  rw [bananaGraph_def, mkGraph_edgeSet]

theorem bananaGraph_isLink (L : ℕ) (e : Fin (L + 1)) : (bananaGraph L).IsLink e 0 1 := by
  rw [bananaGraph_def, mkGraph_isLink]
  exact Or.inl ⟨rfl, rfl⟩

theorem bananaGraph_connected (L : ℕ) : (bananaGraph L).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, bananaGraph_vertexSet L ▸ trivial⟩, fun x y _ _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> first
    | exact Graph.Reachable.refl (bananaGraph_vertexSet L ▸ trivial)
    | exact (bananaGraph_isLink L 0).reachable
    | exact (bananaGraph_isLink L 0).symm.reachable

theorem bananaGraph_noIso (L : ℕ) : ∀ s : Fin 2, ∃ e : Fin (L + 1), (bananaGraph L).Inc e s :=
  exists_inc_of_connected_of_nonempty_edge
    (bananaGraph_connected L) (bananaGraph_vertexSet L) (bananaGraph_edgeSet L) ⟨0⟩

/-- Linear span dimension of `scatteringVertices (bananaGraph L)` is `L + 2`, so the scattering
facet lives in $\mathbb{P}^{n_e}$ (`n_e = L + 1`, `CP_CR.tex:3749`). -/
theorem finrank_span_scatteringVertices_bananaGraph (L : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ (scatteringVertices (bananaGraph L))) = L + 2 := by
  rw [scatteringVertices_eq_facetVertices]
  have h := finrank_span_facetVertices (bananaGraph_edgeSet L) (bananaGraph_noIso L)
    (le_rfl : bananaGraph L ≤ bananaGraph L) (bananaGraph_connected L)
  simp only [Fintype.card_fin] at h
  omega

private theorem eq_singleSiteSubgraphs_of_vertexSet_singleton {V E : Type*} {G H : Graph V E}
    [G.Loopless] (hHG : H ≤ G) {s : V} (hV : V(H) = {s}) :
    H = singleSiteSubgraphs G s := by
  have hle : singleSiteSubgraphs G s ≤ G := by
    rw [singleSiteSubgraphs_def, Graph.noEdge_le_iff]
    exact fun x hx ↦ hHG.vertexSet_mono (hV ▸ (Set.mem_singleton_iff.1 hx ▸ Set.mem_singleton _))
  have hE : E(H) = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    obtain ⟨u, v, hl⟩ := H.exists_isLink_of_mem_edgeSet he
    have hu : u = s := Set.mem_singleton_iff.1 (hV ▸ hl.left_mem)
    have hv : v = s := Set.mem_singleton_iff.1 (hV ▸ hl.right_mem)
    exact G.not_isLoopAt e s ((hu ▸ hv ▸ hl).mono hHG)
  rw [singleSiteSubgraphs_def] at hle ⊢
  exact (Graph.Compatible.of_le_le hHG hle).ext
    (hV.trans (Graph.vertexSet_noEdge _ _).symm) (hE.trans (Graph.edgeSet_noEdge _ _).symm)

private theorem coEdgeSubgraphs_bananaGraph_connected {L : ℕ} (hL : 1 ≤ L) (e : Fin (L + 1)) :
    (coEdgeSubgraphs (bananaGraph L) e).Connected := by
  rw [coEdgeSubgraphs_def, Graph.connected_iff_forall_reachable]
  have ⟨e', hne⟩ : ∃ e' : Fin (L + 1), e' ≠ e := by
    rcases eq_or_ne e 0 with rfl | h0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this⟩
    · exact ⟨0, h0.symm⟩
  have hl : ((bananaGraph L).deleteEdges {e}).IsLink e' 0 1 := by
    rw [Graph.deleteEdges_isLink]
    exact ⟨bananaGraph_isLink L e', hne⟩
  refine ⟨⟨0, by simp [bananaGraph_vertexSet]⟩, fun x y _ _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> first
    | exact Graph.Reachable.refl (by simp [bananaGraph_vertexSet])
    | exact hl.reachable
    | exact hl.symm.reachable

private theorem singleSite_ne_of_vertexSet_univ {V E : Type*} [Nontrivial V] (G H : Graph V E)
    (s : V) (hV : V(H) = Set.univ) : singleSiteSubgraphs G s ≠ H := by
  intro h
  have hVeq := congrArg Graph.vertexSet h
  rw [singleSiteSubgraphs_def, Graph.vertexSet_noEdge, hV] at hVeq
  obtain ⟨t, ht⟩ := exists_ne s
  exact ht (Set.mem_singleton_iff.1 (hVeq ▸ Set.mem_univ t))

private theorem singleSiteSubgraphs_bananaGraph_facet (L : ℕ) (s : Fin 2) :
    V(singleSiteSubgraphs (bananaGraph L) s) ≠ Set.univ ∧
    E((bananaGraph L).induce V(singleSiteSubgraphs (bananaGraph L) s)) =
      E(singleSiteSubgraphs (bananaGraph L) s) ∧
    ((bananaGraph L).deleteVerts V(singleSiteSubgraphs (bananaGraph L) s)).Connected := by
  refine ⟨fun htop ↦ ?_, ?_, ?_⟩
  · have hm : s + 1 ∈ V(singleSiteSubgraphs (bananaGraph L) s) := htop ▸ Set.mem_univ _
    rw [singleSiteSubgraphs_def, Graph.vertexSet_noEdge, Set.mem_singleton_iff] at hm
    fin_cases s <;> simp at hm
  · rw [singleSiteSubgraphs_def, Graph.vertexSet_noEdge, Graph.edgeSet_noEdge]
    ext e
    rw [Graph.edgeSet_induce]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and]
    rintro u v hl hu hv
    rw [hu, hv] at hl
    exact (bananaGraph_loopless L).not_isLoopAt e s hl
  · refine Graph.connected_of_vertexSet_eq_singleton (x := s + 1) ?_
    ext t
    simp only [Graph.vertexSet_deleteVerts, bananaGraph_vertexSet, singleSiteSubgraphs_def,
      Graph.vertexSet_noEdge, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    fin_cases s <;> fin_cases t <;> decide

/-- Characterization of the codimension-1 facets of $\mathcal{S}_{\text{bananaGraph } L}$:
exactly the `2` single-site subgraphs and (for `1 ≤ L`) the `L + 1` co-edge subgraphs
(`CP_CR.tex:3749`). -/
theorem bananaGraph_scattering_facet_subgraphs_iff (L : ℕ)
    {H : Graph (Fin 2) (Fin (L + 1))} (hHG : H ≤ bananaGraph L) (hHconn : H.Connected) :
    Module.finrank ℝ (Submodule.span ℝ
        (scatteringFaceVertices (bananaGraph L) (fun _ : Unit ↦ H))) + 2 =
        Fintype.card (Fin 2) + Fintype.card (Fin (L + 1)) ↔
      H = singleSiteSubgraphs (bananaGraph L) 0 ∨
      H = singleSiteSubgraphs (bananaGraph L) 1 ∨
      ∃ e : Fin (L + 1), H = coEdgeSubgraphs (bananaGraph L) e := by
  have hl : (bananaGraph L).Loopless := bananaGraph_loopless L
  rw [finrank_span_scatteringFaceVertices_singleton_eq (bananaGraph_connected L)
    (bananaGraph_vertexSet L) (bananaGraph_edgeSet L) ⟨0⟩ hHG hHconn]
  constructor
  · rintro (⟨hVH, hcard⟩ | ⟨hVH, _, _⟩)
    · obtain ⟨e, he⟩ := Set.ncard_eq_one.1 hcard
      refine Or.inr (Or.inr ⟨e, ?_⟩)
      have hsub : coEdgeSubgraphs (bananaGraph L) e ≤ bananaGraph L := by
        rw [coEdgeSubgraphs_def]; exact Graph.deleteEdges_le
      have hE_eq : E(H) = E(coEdgeSubgraphs (bananaGraph L) e) := by
        rw [bananaGraph_edgeSet] at he
        ext f
        rw [coEdgeSubgraphs_def, Graph.edgeSet_deleteEdges, bananaGraph_edgeSet]
        have hf : f ∈ (Set.univ \ E(H)) ↔ f ∈ ({e} : Set (Fin (L + 1))) := by rw [he]
        simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at hf ⊢
        tauto
      have hV_eq : V(H) = V(coEdgeSubgraphs (bananaGraph L) e) := by
        rw [hVH, coEdgeSubgraphs_def, Graph.vertexSet_deleteEdges, bananaGraph_vertexSet]
      exact (Graph.Compatible.of_le_le hHG hsub).ext hV_eq hE_eq
    · have h01 : V(H) = {0} ∨ V(H) = {1} := by
        by_cases h0 : (0 : Fin 2) ∈ V(H) <;> by_cases h1 : (1 : Fin 2) ∈ V(H)
        · exact absurd (Set.eq_univ_iff_forall.2 fun s ↦ by fin_cases s <;> assumption) hVH
        · left; ext s; fin_cases s <;> simp [h0, h1]
        · right; ext s; fin_cases s <;> simp [h0, h1]
        · obtain ⟨s, hs⟩ := hHconn.nonempty
          fin_cases s <;> contradiction
      rcases h01 with hV0 | hV1
      · exact Or.inl (eq_singleSiteSubgraphs_of_vertexSet_singleton hHG hV0)
      · exact Or.inr (Or.inl (eq_singleSiteSubgraphs_of_vertexSet_singleton hHG hV1))
  · rintro (rfl | rfl | ⟨e, rfl⟩)
    · obtain ⟨h1, h2, h3⟩ := singleSiteSubgraphs_bananaGraph_facet L 0
      refine Or.inr ⟨h1, ?_, h3⟩
      refine (Graph.Compatible.of_le_le hHG (Graph.induce_le (by
        rw [bananaGraph_vertexSet]; exact Set.subset_univ _))).ext rfl h2.symm
    · obtain ⟨h1, h2, h3⟩ := singleSiteSubgraphs_bananaGraph_facet L 1
      refine Or.inr ⟨h1, ?_, h3⟩
      refine (Graph.Compatible.of_le_le hHG (Graph.induce_le (by
        rw [bananaGraph_vertexSet]; exact Set.subset_univ _))).ext rfl h2.symm
    · refine Or.inl ⟨?_, ?_⟩
      · rw [coEdgeSubgraphs_def, Graph.vertexSet_deleteEdges, bananaGraph_vertexSet]
      · have hdiff : E(bananaGraph L) \ E(coEdgeSubgraphs (bananaGraph L) e) = {e} := by
          ext f; simp [coEdgeSubgraphs_def, bananaGraph_edgeSet]
        rw [hdiff, Set.ncard_singleton]

/-- Exact facet count of $\mathcal{S}_{\text{bananaGraph } L}$ for `1 ≤ L`: `L + 3 = n_e + 2`
facets (`CP_CR.tex:3749`). -/
theorem bananaGraph_scattering_facet_count {L : ℕ} (hL : 1 ≤ L) :
    {H : Graph (Fin 2) (Fin (L + 1)) |
      H ≤ bananaGraph L ∧ H.Connected ∧
      Module.finrank ℝ (Submodule.span ℝ
        (scatteringFaceVertices (bananaGraph L) (fun _ : Unit ↦ H))) + 2 =
        Fintype.card (Fin 2) + Fintype.card (Fin (L + 1))}.ncard = L + 3 := by
  let S := {H : Graph (Fin 2) (Fin (L + 1)) |
    H ≤ bananaGraph L ∧ H.Connected ∧
    Module.finrank ℝ (Submodule.span ℝ
      (scatteringFaceVertices (bananaGraph L) (fun _ : Unit ↦ H))) + 2 =
      Fintype.card (Fin 2) + Fintype.card (Fin (L + 1))}
  let f : Fin 2 ⊕ Fin (L + 1) → Graph (Fin 2) (Fin (L + 1)) :=
    Sum.elim (singleSiteSubgraphs (bananaGraph L)) (coEdgeSubgraphs (bananaGraph L))
  have hrange : S = Set.range f := by
    ext H
    refine ⟨fun ⟨hHG, hconn, hrank⟩ ↦ ?_, ?_⟩
    · rcases (bananaGraph_scattering_facet_subgraphs_iff L hHG hconn).1 hrank with
        rfl | rfl | ⟨e, rfl⟩
      exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inl 1, rfl⟩, ⟨Sum.inr e, rfl⟩]
    · rintro ⟨s | e, rfl⟩
      · have hle : singleSiteSubgraphs (bananaGraph L) s ≤ bananaGraph L := by
          rw [singleSiteSubgraphs_def, Graph.noEdge_le_iff, bananaGraph_vertexSet]
          exact Set.subset_univ _
        have hconn : (singleSiteSubgraphs (bananaGraph L) s).Connected := by
          rw [singleSiteSubgraphs_def]; exact Graph.connected_of_vertexSet_eq_singleton rfl
        refine ⟨hle, hconn, (bananaGraph_scattering_facet_subgraphs_iff L hle hconn).2 ?_⟩
        fin_cases s
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hle : coEdgeSubgraphs (bananaGraph L) e ≤ bananaGraph L := by
          rw [coEdgeSubgraphs_def]; exact Graph.deleteEdges_le
        have hconn := coEdgeSubgraphs_bananaGraph_connected hL e
        exact ⟨hle, hconn, (bananaGraph_scattering_facet_subgraphs_iff L hle hconn).2
          (Or.inr (Or.inr ⟨e, rfl⟩))⟩
  have hinj : Function.Injective f := by
    rintro (s₁ | e₁) (s₂ | e₂) heq
    · have hV := congrArg Graph.vertexSet heq
      simp only [f, Sum.elim_inl, singleSiteSubgraphs_def, Graph.vertexSet_noEdge] at hV
      exact congrArg Sum.inl (Set.singleton_eq_singleton_iff.1 hV)
    · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at heq
      exact absurd heq (singleSite_ne_of_vertexSet_univ (bananaGraph L) _ s₁ (by
        rw [coEdgeSubgraphs_def, Graph.vertexSet_deleteEdges, bananaGraph_vertexSet]))
    · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at heq
      exact absurd heq.symm (singleSite_ne_of_vertexSet_univ (bananaGraph L) _ s₂ (by
        rw [coEdgeSubgraphs_def, Graph.vertexSet_deleteEdges, bananaGraph_vertexSet]))
    · have hE := congrArg Graph.edgeSet heq
      simp only [f, Sum.elim_inr, coEdgeSubgraphs_def, Graph.edgeSet_deleteEdges,
        bananaGraph_edgeSet] at hE
      have he : e₁ ∉ (Set.univ \ {e₂} : Set (Fin (L + 1))) := by rw [← hE]; simp
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, not_not] at he
      exact congrArg Sum.inr he
  change S.ncard = L + 3
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Exact count of connected subgraphs of `bananaGraph L`: `2 ^ (L + 1) + 1` (the `2` single-site
subgraphs plus all `2 ^ (L + 1) - 1` nonempty spanning edge subsets). -/
theorem bananaGraph_connectedSubgraphCount (L : ℕ) :
    connectedSubgraphCount (bananaGraph L) = 2 ^ (L + 1) + 1 := by
  classical
  have hl : (bananaGraph L).Loopless := bananaGraph_loopless L
  let g : Fin 2 ⊕ {T : Finset (Fin (L + 1)) // T.Nonempty} → Graph (Fin 2) (Fin (L + 1)) :=
    fun
      | Sum.inl s => singleSiteSubgraphs (bananaGraph L) s
      | Sum.inr T => (bananaGraph L).deleteEdges (↑T.1)ᶜ
  have hset : {H : Graph (Fin 2) (Fin (L + 1)) | H ≤ bananaGraph L ∧ H.Connected} =
      Set.range g := by
    ext H
    refine ⟨fun ⟨hHG, hconn⟩ ↦ ?_, ?_⟩
    · by_cases h0 : (0 : Fin 2) ∈ V(H) <;> by_cases h1 : (1 : Fin 2) ∈ V(H)
      · have hV : V(H) = Set.univ := by ext s; fin_cases s <;> simp [h0, h1]
        let T : Finset (Fin (L + 1)) := Finset.univ.filter fun e ↦ e ∈ E(H)
        have hT_ne : T.Nonempty := by
          obtain ⟨w⟩ := (Graph.reachable_def.1 (hconn.reachable h0 h1)).2
          rcases w with _ | ⟨_, h, _⟩
          exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.edge_mem⟩⟩
        refine ⟨Sum.inr ⟨T, hT_ne⟩, (Graph.Compatible.of_le_le Graph.deleteEdges_le hHG).ext
          (by rw [Graph.vertexSet_deleteEdges, bananaGraph_vertexSet, hV]) (by
            ext e; rw [Graph.edgeSet_deleteEdges, bananaGraph_edgeSet]; simp [T])⟩
      · refine ⟨Sum.inl 0, (eq_singleSiteSubgraphs_of_vertexSet_singleton hHG ?_).symm⟩
        ext s; fin_cases s <;> simp [h0, h1]
      · refine ⟨Sum.inl 1, (eq_singleSiteSubgraphs_of_vertexSet_singleton hHG ?_).symm⟩
        ext s; fin_cases s <;> simp [h0, h1]
      · obtain ⟨s, hs⟩ := hconn.nonempty
        fin_cases s <;> contradiction
    · rintro ⟨s | ⟨T, ⟨e₀, he₀⟩⟩, rfl⟩
      · refine ⟨?_, ?_⟩
        · dsimp only [g]; rw [singleSiteSubgraphs_def, Graph.noEdge_le_iff, bananaGraph_vertexSet]
          exact Set.subset_univ _
        · dsimp only [g]; rw [singleSiteSubgraphs_def]
          exact Graph.connected_of_vertexSet_eq_singleton rfl
      · refine ⟨Graph.deleteEdges_le, ?_⟩
        have hl' : ((bananaGraph L).deleteEdges (↑T)ᶜ).IsLink e₀ 0 1 := by
          rw [Graph.deleteEdges_isLink]
          exact ⟨bananaGraph_isLink L e₀, by simp [he₀]⟩
        rw [Graph.connected_iff_forall_reachable]
        refine ⟨⟨0, by rw [Graph.vertexSet_deleteEdges, bananaGraph_vertexSet]; trivial⟩,
          fun x y _ _ ↦ ?_⟩
        fin_cases x <;> fin_cases y <;> first
          | exact Graph.Reachable.refl (by
              rw [Graph.vertexSet_deleteEdges, bananaGraph_vertexSet]; trivial)
          | exact hl'.reachable
          | exact hl'.symm.reachable
  have hinj : Function.Injective g := by
    rintro (s₁ | ⟨T₁, hT₁⟩) (s₂ | ⟨T₂, hT₂⟩) heq
    · have hV := congrArg Graph.vertexSet heq
      simp only [g, singleSiteSubgraphs_def, Graph.vertexSet_noEdge] at hV
      exact congrArg Sum.inl (Set.singleton_eq_singleton_iff.1 hV)
    · dsimp only [g] at heq
      exact absurd heq (singleSite_ne_of_vertexSet_univ (bananaGraph L) _ s₁ (by
        rw [Graph.vertexSet_deleteEdges, bananaGraph_vertexSet]))
    · dsimp only [g] at heq
      exact absurd heq.symm (singleSite_ne_of_vertexSet_univ (bananaGraph L) _ s₂ (by
        rw [Graph.vertexSet_deleteEdges, bananaGraph_vertexSet]))
    · have hE := congrArg Graph.edgeSet heq
      simp only [g, Graph.edgeSet_deleteEdges, bananaGraph_edgeSet] at hE
      refine congrArg Sum.inr (Subtype.ext (Finset.ext fun e ↦ ?_))
      have he : e ∈ (Set.univ \ (↑T₁)ᶜ : Set (Fin (L + 1))) ↔
          e ∈ (Set.univ \ (↑T₂)ᶜ : Set (Fin (L + 1))) := by rw [hE]
      simpa using he
  have hcard_T : Fintype.card {T : Finset (Fin (L + 1)) // T.Nonempty} = 2 ^ (L + 1) - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.nonempty_iff_ne_empty),
      Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin, Fintype.card_subtype_eq]
  have hpow : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
  rw [connectedSubgraphCount_def, hset, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, hcard_T]
  omega

private theorem lineGraph2_vertexSet : V(lineGraph2) = Set.univ := by
  rw [lineGraph2_def, mkGraph_vertexSet]

private theorem lineGraph2_connected : lineGraph2.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  have hl : lineGraph2.IsLink 0 0 1 := by
    rw [lineGraph2_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
  refine ⟨⟨0, lineGraph2_vertexSet ▸ trivial⟩, fun x y _ _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> first
    | exact Graph.Reachable.refl (lineGraph2_vertexSet ▸ trivial)
    | exact hl.reachable
    | exact hl.symm.reachable

private theorem siteSimpleGraph_lineGraph2_adj (u v : Fin 2) :
    (siteSimpleGraph lineGraph2).Adj u v ↔ u ≠ v := by
  rw [siteSimpleGraph_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, 0, ?_⟩⟩
  rw [lineGraph2_def, mkGraph_isLink]
  fin_cases u <;> fin_cases v <;> simp_all

private def lineGraph2AO01 : (siteSimpleGraph lineGraph2).AcyclicOrientation :=
  SimpleGraph.AcyclicOrientation.ofLinearOrder (siteSimpleGraph lineGraph2)

private def lineGraph2AO10 : (siteSimpleGraph lineGraph2).AcyclicOrientation :=
  lineGraph2AO01.reverse

private theorem lineGraph2AO01_adj (u v : Fin 2) :
    lineGraph2AO01.toDigraph.Adj u v ↔ u = 0 ∧ v = 1 := by
  rw [lineGraph2AO01, SimpleGraph.AcyclicOrientation.ofLinearOrder_adj_iff,
    siteSimpleGraph_lineGraph2_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem lineGraph2AO10_adj (u v : Fin 2) :
    lineGraph2AO10.toDigraph.Adj u v ↔ u = 1 ∧ v = 0 := by
  rw [lineGraph2AO10, SimpleGraph.AcyclicOrientation.reverse_toDigraph,
    Digraph.reverse_adj, lineGraph2AO01_adj]
  tauto

private theorem fin2_eq_or_eq_of_ne {a b : Fin 2} (hab : a ≠ b) (s : Fin 2) :
    s = a ∨ s = b := by
  fin_cases a <;> fin_cases b <;> fin_cases s <;> simp_all

private theorem lineGraph2AO_ext {ρ ρ₀ : (siteSimpleGraph lineGraph2).AcyclicOrientation}
    {a b : Fin 2} (hab : ρ.toDigraph.Adj a b)
    (h₀ : ∀ u v, ρ₀.toDigraph.Adj u v ↔ u = a ∧ v = b) : ρ = ρ₀ := by
  rw [← SimpleGraph.AcyclicOrientation.toDigraph_inj]
  ext u v
  rw [h₀]
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ hab⟩
  have hne := (siteSimpleGraph_lineGraph2_adj u v).1 (ρ.adj_of_toDigraph_adj h)
  rcases fin2_eq_or_eq_of_ne (ρ.ne_of_adj hab) u with rfl | rfl <;>
    rcases fin2_eq_or_eq_of_ne (ρ.ne_of_adj hab) v with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨rfl, rfl⟩
  · exact absurd h (ρ.not_adj_symm hab)
  · exact absurd rfl hne

private theorem lineGraph2_ao_cases (ρ : (siteSimpleGraph lineGraph2).AcyclicOrientation) :
    ρ = lineGraph2AO01 ∨ ρ = lineGraph2AO10 := by
  rcases ρ.adj_iff_or_rev.1 ((siteSimpleGraph_lineGraph2_adj 0 1).2 (by decide)) with h | h
  · exact Or.inl (lineGraph2AO_ext h lineGraph2AO01_adj)
  · exact Or.inr (lineGraph2AO_ext h lineGraph2AO10_adj)

private theorem sum_fin2_eq_add {α : Type*} [AddCommMonoid α] {a b : Fin 2} (hab : a ≠ b)
    (f : Fin 2 → α) : ∑ v : Fin 2, f v = f a + f b := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact Fin.sum_univ_two f
  · rw [Fin.sum_univ_two, add_comm]
  · exact absurd rfl hab

private theorem coneCausalChains_lineGraph2_eq {a b : Fin 2} (hab : a ≠ b)
    (ρ : (siteSimpleGraph lineGraph2).AcyclicOrientation) (hdir : ρ.toDigraph.Adj a b) :
    coneCausalChains (siteSimpleGraph lineGraph2) ρ = {fun _ ↦ ({a} : Set (Fin 2))} := by
  have hconnS : (siteSimpleGraph lineGraph2).Connected :=
    (connected_iff_siteSimpleGraph lineGraph2_vertexSet).1 lineGraph2_connected
  have hU_eq : ∀ U : Set (Fin 2), U.Nonempty → U ≠ Set.univ → IsSourceClosed ρ U → U = {a} := by
    intro U ⟨u, hu⟩ hprop hsc
    have hbU : b ∉ U := fun hb ↦
      hprop (Set.eq_univ_iff_forall.2 fun s ↦
        (fin2_eq_or_eq_of_ne hab s).elim (· ▸ (isSourceClosed_iff.1 hsc) hdir hb) (· ▸ hb))
    have hua : u = a := (fin2_eq_or_eq_of_ne hab u).resolve_right (fun hub ↦ hbU (hub ▸ hu))
    ext s
    exact ⟨fun hs ↦ (fin2_eq_or_eq_of_ne hab s).resolve_right (fun hsb ↦ hbU (hsb ▸ hs)),
      fun hs ↦ by rwa [Set.mem_singleton_iff.1 hs, ← hua]⟩
  have hsub : Subsingleton (Fin (Fintype.card (Fin 2) - 1)) :=
    ⟨fun i j ↦ Fin.ext (by have hi := i.isLt; have hj := j.isLt; simp at hi hj; omega)⟩
  let k0 : Fin (Fintype.card (Fin 2) - 1) := ⟨0, by simp⟩
  have hall : ∀ C ∈ coneCausalChains (siteSimpleGraph lineGraph2) ρ,
      C = fun _ : Fin (Fintype.card (Fin 2) - 1) ↦ ({a} : Set (Fin 2)) := by
    intro C hC
    have hp := (coneCausalChains_properties hconnS ρ hC).1 k0
    ext1 k; rw [Subsingleton.elim k k0]; exact hU_eq (C k0) hp.1 hp.2.1 hp.2.2.1
  let wt : Fin 2 → ℝ := fun s ↦ if s = a then 1 else -1
  have hwt0 : ∑ s : Fin 2, wt s = 0 := by rw [sum_fin2_eq_add hab]; simp [wt, hab.symm]
  have hwt_pos : ∀ U : Set (Fin 2), U.Nonempty → U ≠ Set.univ → IsSourceClosed ρ U →
      0 < ∑ s : Fin 2, U.indicator wt s := by
    intro U hne hprop hsc
    rw [hU_eq U hne hprop hsc, sum_fin2_eq_add hab]; simp [wt, hab.symm]
  have hint := (integrableOn_and_integral_orderCone
    (siteSimpleGraph lineGraph2) hconnS ρ b wt hwt0 hwt_pos).2
  have hRHS : ((coneCausalChains (siteSimpleGraph lineGraph2) ρ).map fun C ↦
      ∏ k : Fin (Fintype.card (Fin 2) - 1), (∑ v : Fin 2, (C k).indicator wt v)⁻¹).sum =
      ((coneCausalChains (siteSimpleGraph lineGraph2) ρ).card : ℝ) := by
    have hmap : ((coneCausalChains (siteSimpleGraph lineGraph2) ρ).map fun C ↦
        ∏ k : Fin (Fintype.card (Fin 2) - 1), (∑ v : Fin 2, (C k).indicator wt v)⁻¹) =
        (coneCausalChains (siteSimpleGraph lineGraph2) ρ).map fun _ ↦ (1 : ℝ) := by
      refine Multiset.map_congr rfl fun C hC ↦ ?_
      have hsum1 : ∑ v : Fin 2, ({a} : Set (Fin 2)).indicator wt v = 1 := by
        rw [sum_fin2_eq_add hab]; simp [wt, hab.symm]
      rw [hall C hC]; simp_rw [hsum1]; simp
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  let eqv0 : Fin 1 ≃ {s : Fin 2 // s ≠ b} :=
    { toFun := fun _ ↦ ⟨a, hab⟩, invFun := fun _ ↦ 0,
      left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext ((fin2_eq_or_eq_of_ne hab s).resolve_right hs).symm }
  let Φ : ℝ ≃ᵐ ({s : Fin 2 // s ≠ b} → ℝ) :=
    (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : {s : Fin 2 // s ≠ b} ↦ ℝ) eqv0)
  have hmp : MeasurePreserving Φ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : {s : Fin 2 // s ≠ b} ↦ ℝ) eqv0).comp
      (MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm
  have hΦ_apply (r : ℝ) : Φ r ⟨a, hab⟩ = r := by
    change (MeasurableEquiv.piCongrLeft (fun _ : {s : Fin 2 // s ≠ b} ↦ ℝ) eqv0)
      ((MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm r) (eqv0 0) = r
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; rfl
  have hpre : Φ ⁻¹' orderCone b ρ = Set.Ioi (0 : ℝ) := by
    ext r; simp only [Set.mem_preimage, mem_orderCone_iff, Set.mem_Ioi]
    refine ⟨fun hα ↦ ?_, fun hr u v huv ↦ ?_⟩
    · have hlt := hα a b hdir
      rwa [extendZero_self, extendZero_ne _ hab, hΦ_apply] at hlt
    · have hne := (siteSimpleGraph_lineGraph2_adj u v).1 (ρ.adj_of_toDigraph_adj huv)
      rcases fin2_eq_or_eq_of_ne hab u with rfl | rfl
      · have hvb : v = b := (fin2_eq_or_eq_of_ne hab v).resolve_left hne.symm
        rw [hvb, extendZero_self, extendZero_ne _ hab, hΦ_apply]; exact hr
      · exact absurd ((fin2_eq_or_eq_of_ne hab v).resolve_right hne.symm ▸ huv)
          (ρ.not_adj_symm hdir)
  have hLHS : (∫ α in orderCone b ρ, Real.exp (-(∑ v : Fin 2, wt v * extendZero b α v))) = 1 := by
    rw [← hmp.setIntegral_preimage_emb Φ.measurableEmbedding, hpre]
    have hfun : ∀ r : ℝ,
        Real.exp (-(∑ v : Fin 2, wt v * extendZero b (Φ r) v)) = Real.exp (-r) := fun r ↦ by
      congr 1
      rw [sum_fin2_eq_add hab, extendZero_self, mul_zero, add_zero, extendZero_ne _ hab, hΦ_apply]
      simp [wt]
    simp_rw [hfun]
    have hexp := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    simpa only [neg_one_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, div_one] using hexp
  rw [hLHS, hRHS] at hint
  have hcard : (coneCausalChains (siteSimpleGraph lineGraph2) ρ).card = 1 := by
    exact_mod_cast hint.symm
  obtain ⟨C₀, hC₀⟩ := Multiset.card_eq_one.1 hcard
  have hmem : C₀ ∈ coneCausalChains (siteSimpleGraph lineGraph2) ρ := by rw [hC₀]; simp
  rw [hC₀, hall C₀ hmem]

/-- Exact enumeration of `causalChains lineGraph2`: the two singleton chains `{0}` and `{1}`. -/
theorem causalChains_lineGraph2 :
    causalChains lineGraph2 =
      {(fun _ : Fin (Fintype.card (Fin 2) - 1) ↦ ({0} : Set (Fin 2))),
       (fun _ : Fin (Fintype.card (Fin 2) - 1) ↦ ({1} : Set (Fin 2)))} := by
  classical
  have hne : lineGraph2AO01 ≠ lineGraph2AO10 := fun h ↦ by
    have h01 := (lineGraph2AO01_adj 0 1).2 ⟨rfl, rfl⟩
    rw [h, lineGraph2AO10_adj] at h01
    exact absurd h01.1 (by decide)
  have huniv : (Finset.univ : Finset (siteSimpleGraph lineGraph2).AcyclicOrientation).val =
      lineGraph2AO01 ::ₘ {lineGraph2AO10} := by
    have hset : (Finset.univ : Finset (siteSimpleGraph lineGraph2).AcyclicOrientation) =
        ({lineGraph2AO01, lineGraph2AO10} :
          Finset (siteSimpleGraph lineGraph2).AcyclicOrientation) := by
      ext ρ; simp [lineGraph2_ao_cases]
    rw [hset, Finset.insert_val_of_notMem (by simp [hne])]; rfl
  rw [causalChains_def, simpleGraphCausalChains_def, huniv, Multiset.cons_bind,
    Multiset.singleton_bind,
    coneCausalChains_lineGraph2_eq (by decide) lineGraph2AO01
      ((lineGraph2AO01_adj 0 1).2 ⟨rfl, rfl⟩),
    coneCausalChains_lineGraph2_eq (by decide) lineGraph2AO10
      ((lineGraph2AO10_adj 1 0).2 ⟨rfl, rfl⟩)]
  simp

/-- Exact enumeration of `causalChains (bananaGraph L)` for all `L : ℕ` (`CP_CR.tex:3780-3782`). -/
theorem causalChains_bananaGraph (L : ℕ) :
    causalChains (bananaGraph L) =
      {(fun _ : Fin (Fintype.card (Fin 2) - 1) ↦ ({0} : Set (Fin 2))),
       (fun _ : Fin (Fintype.card (Fin 2) - 1) ↦ ({1} : Set (Fin 2)))} :=
  (causalChains_bananaGraph_eq_lineGraph2 L).trans causalChains_lineGraph2

private theorem cutEnergy_bananaGraph_singleton (L : ℕ) (s : Fin 2) (x : Fin 2 → ℝ)
    (y : Fin (L + 1) → ℝ) :
    cutEnergy (bananaGraph L) x y {s} = ∑ e : Fin (L + 1), y e + x s := by
  rw [cutEnergy_eq (bananaGraph_edgeSet L)]
  have hV : (∑ t : Fin 2, ({s} : Set (Fin 2)).indicator x t) = x s := by simp
  have hE : (∑ e : Fin (L + 1),
      {e : Fin (L + 1) | ∃ u v, (bananaGraph L).IsLink e u v ∧ u ∈ ({s} : Set (Fin 2)) ∧
        v ∉ ({s} : Set (Fin 2))}.indicator y e) = ∑ e : Fin (L + 1), y e := by
    refine Finset.sum_congr rfl fun e _ ↦ Set.indicator_of_mem ?_ y
    fin_cases s
    · exact ⟨0, 1, bananaGraph_isLink L e, rfl, by decide⟩
    · exact ⟨1, 0, (bananaGraph_isLink L e).symm, rfl, by decide⟩
  rw [hV, hE, add_comm]

/-- Cut energy of `{0}` on `bananaGraph L`: `∑ e, y e + x 0`. -/
theorem cutEnergy_bananaGraph_zero (L : ℕ) (x : Fin 2 → ℝ) (y : Fin (L + 1) → ℝ) :
    cutEnergy (bananaGraph L) x y {0} = ∑ e : Fin (L + 1), y e + x 0 :=
  cutEnergy_bananaGraph_singleton L 0 x y

/-- Cut energy of `{1}` on `bananaGraph L`: `∑ e, y e + x 1`. -/
theorem cutEnergy_bananaGraph_one (L : ℕ) (x : Fin 2 → ℝ) (y : Fin (L + 1) → ℝ) :
    cutEnergy (bananaGraph L) x y {1} = ∑ e : Fin (L + 1), y e + x 1 :=
  cutEnergy_bananaGraph_singleton L 1 x y

/-- **All-loop 2-site banana causal representation (`eq:Ll2sCR`, `CP_CR.tex:3773-3778`)**:
for every `L : ℕ`, on `x 0 + x 1 = 0` in the positive cut-energy region,
`scatteringCanonicalFunction (bananaGraph L) 0 x y` reduces to the two-term causal sum. -/
theorem bananaGraph_scattering_cr (L : ℕ) {x : Fin 2 → ℝ} {y : Fin (L + 1) → ℝ}
    (hx : x 0 + x 1 = 0) (hpos0 : 0 < ∑ e : Fin (L + 1), y e + x 0)
    (hpos1 : 0 < ∑ e : Fin (L + 1), y e - x 0) :
    scatteringCanonicalFunction (bananaGraph L) 0 x y =
      (∏ e : Fin (L + 1), (2 * y e)⁻¹) *
        ((∑ e : Fin (L + 1), y e - x 0)⁻¹ + (∑ e : Fin (L + 1), y e + x 0)⁻¹) := by
  have hxsum : ∑ s : Fin 2, x s = 0 := by rwa [Fin.sum_univ_two]
  have hcut_pos : ∀ U : Set (Fin 2), U.Nonempty → U ≠ Set.univ →
      ((bananaGraph L).induce U).Connected → ((bananaGraph L).induce (Set.univ \ U)).Connected →
      0 < cutEnergy (bananaGraph L) x y U := by
    intro U ⟨s₀, hs₀⟩ hprop _ _
    by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
    · exact absurd (Set.eq_univ_iff_forall.2 fun s ↦ by fin_cases s <;> assumption) hprop
    · have hU : U = {0} := by ext s; fin_cases s <;> simp [h0, h1]
      rwa [hU, cutEnergy_bananaGraph_zero]
    · have hU : U = {1} := by ext s; fin_cases s <;> simp [h0, h1]
      rw [hU, cutEnergy_bananaGraph_one, show x 1 = -x 0 by linarith, ← sub_eq_add_neg]
      exact hpos1
    · fin_cases s₀ <;> contradiction
  have hl : (bananaGraph L).Loopless := bananaGraph_loopless L
  rw [allLoop_causal_representation (bananaGraph_vertexSet L) (bananaGraph_edgeSet L)
      (bananaGraph_connected L) 0 hxsum hcut_pos,
    causalChains_bananaGraph L]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card (Fin (Fintype.card (Fin 2) - 1)) = 1 := by simp
  rw [hcard, pow_one, pow_one, cutEnergy_bananaGraph_zero, cutEnergy_bananaGraph_one,
    show x 1 = -x 0 by linarith, ← sub_eq_add_neg, add_comm ((∑ e, y e + x 0)⁻¹)]

/-- **All-loop 2-site banana OFPT representation (`eq:Ll2sOFPT`, `CP_CR.tex:3761-3763`)**. -/
theorem bananaGraph_scattering_ofpt (L : ℕ) {x : Fin 2 → ℝ} {y : Fin (L + 1) → ℝ}
    (hx : x 0 + x 1 = 0) (hy : ∀ e : Fin (L + 1), 0 < y e)
    (hpos0 : 0 < ∑ e : Fin (L + 1), y e + x 0)
    (hpos1 : 0 < ∑ e : Fin (L + 1), y e - x 0) :
    scatteringCanonicalFunction (bananaGraph L) 0 x y =
      ((∑ e : Fin (L + 1), y e) ^ 2 - x 0 ^ 2)⁻¹ *
        ∑ e : Fin (L + 1), ∏ e' ∈ Finset.univ.erase e, (2 * y e')⁻¹ := by
  rw [bananaGraph_scattering_cr L hx hpos0 hpos1]
  set S : ℝ := ∑ e : Fin (L + 1), y e
  have h1 : S - x 0 ≠ 0 := hpos1.ne'
  have h2 : S + x 0 ≠ 0 := hpos0.ne'
  have h3 : S ^ 2 - x 0 ^ 2 ≠ 0 := by nlinarith
  have hsum_inv : (S - x 0)⁻¹ + (S + x 0)⁻¹ = (2 * S) * (S ^ 2 - x 0 ^ 2)⁻¹ := by
    field_simp; ring
  have hprod_sum : (∏ e : Fin (L + 1), (2 * y e)⁻¹) * (2 * S) =
      ∑ e : Fin (L + 1), ∏ e' ∈ Finset.univ.erase e, (2 * y e')⁻¹ := by
    rw [show 2 * S = ∑ e : Fin (L + 1), 2 * y e by simp only [S, Finset.mul_sum], Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun e' ↦ (2 * y e')⁻¹) (Finset.mem_univ e),
      mul_assoc, mul_comm (∏ e' ∈ Finset.univ.erase e, (2 * y e')⁻¹) (2 * y e), ← mul_assoc,
      inv_mul_cancel₀ (by positivity [hy e] : 2 * y e ≠ 0), one_mul]
  rw [hsum_inv, ← mul_assoc, hprod_sum, mul_comm]

/-- **All-loop 2-site banana linear-numerator rational form (`eq:Ll2s`, `CP_CR.tex:3751-3755`)**:
degree-`1` numerator `2 * ∑ e, y e` over `L + 3 = n_e + 2` linear denominator factors. -/
theorem bananaGraph_scattering_rational (L : ℕ) {x : Fin 2 → ℝ} {y : Fin (L + 1) → ℝ}
    (hx : x 0 + x 1 = 0) (hpos0 : 0 < ∑ e : Fin (L + 1), y e + x 0)
    (hpos1 : 0 < ∑ e : Fin (L + 1), y e - x 0) :
    scatteringCanonicalFunction (bananaGraph L) 0 x y =
      (2 * ∑ e : Fin (L + 1), y e) /
        ((∏ e : Fin (L + 1), 2 * y e) * ((∑ e : Fin (L + 1), y e) ^ 2 - x 0 ^ 2)) := by
  rw [bananaGraph_scattering_cr L hx hpos0 hpos1]
  set S : ℝ := ∑ e : Fin (L + 1), y e
  have h1 : S - x 0 ≠ 0 := hpos1.ne'
  have h2 : S + x 0 ≠ 0 := hpos0.ne'
  have h3 : S ^ 2 - x 0 ^ 2 ≠ 0 := by nlinarith
  have hsum_inv : (S - x 0)⁻¹ + (S + x 0)⁻¹ = (2 * S) / (S ^ 2 - x 0 ^ 2) := by
    field_simp; ring
  rw [hsum_inv, Finset.prod_inv_distrib, inv_mul_eq_div, div_div, mul_comm (S ^ 2 - x 0 ^ 2)]

/-- **1-loop 2-site specialization (`eq:1l2sSG`, `CP_CR.tex:3736-3740`)**: both the OFPT and CR
representations for `bananaGraph 1`. -/
theorem bananaGraph1_scattering_eq {x y : Fin 2 → ℝ}
    (hx : x 0 + x 1 = 0) (hy : ∀ e : Fin 2, 0 < y e)
    (hpos0 : 0 < y 0 + y 1 + x 0) (hpos1 : 0 < y 0 + y 1 - x 0) :
    scatteringCanonicalFunction (bananaGraph 1) 0 x y =
      ((y 0 + y 1) ^ 2 - x 0 ^ 2)⁻¹ * ((2 * y 0)⁻¹ + (2 * y 1)⁻¹) ∧
    scatteringCanonicalFunction (bananaGraph 1) 0 x y =
      ((2 * y 0) * (2 * y 1))⁻¹ * ((y 0 + y 1 + x 0)⁻¹ + (y 0 + y 1 - x 0)⁻¹) := by
  have hS : (∑ e : Fin (1 + 1), y e) = y 0 + y 1 := Fin.sum_univ_two y
  have h0 : 0 < ∑ e : Fin (1 + 1), y e + x 0 := by rwa [hS]
  have h1 : 0 < ∑ e : Fin (1 + 1), y e - x 0 := by rwa [hS]
  refine ⟨?_, ?_⟩
  · have hofpt := bananaGraph_scattering_ofpt 1 hx hy h0 h1
    rw [hS] at hofpt
    have hsum : (∑ e : Fin (1 + 1), ∏ e' ∈ Finset.univ.erase e, (2 * y e')⁻¹) =
        (2 * y 0)⁻¹ + (2 * y 1)⁻¹ := by
      rw [Fin.sum_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
        show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton,
        Finset.prod_singleton, add_comm]
    rwa [hsum] at hofpt
  · have hcr := bananaGraph_scattering_cr 1 hx h0 h1
    rw [hS, Fin.prod_univ_two, ← mul_inv] at hcr
    rwa [add_comm ((y 0 + y 1 - x 0)⁻¹)] at hcr

end BananaGraphAmplitudes

section TriangleGraphAmplitudes

private theorem triangleGraph_vertexSet : V(triangleGraph) = Set.univ := by
  rw [triangleGraph_def, mkGraph_vertexSet]

private theorem triangleGraph_edgeSet : E(triangleGraph) = Set.univ := by
  rw [triangleGraph_def, mkGraph_edgeSet]

private theorem triangleGraph_isLink (e : Fin 3) : triangleGraph.IsLink e e (e + 1) := by
  rw [triangleGraph_def, mkGraph_isLink]
  fin_cases e <;> exact Or.inl ⟨rfl, rfl⟩

theorem triangleGraph_noIso : ∀ s : Fin 3, ∃ e : Fin 3, triangleGraph.Inc e s :=
  exists_inc_of_connected_of_nonempty_edge
    triangleGraph_connected triangleGraph_vertexSet triangleGraph_edgeSet ⟨0⟩

private theorem siteSimpleGraph_triangleGraph_adj (u v : Fin 3) :
    (siteSimpleGraph triangleGraph).Adj u v ↔ u ≠ v := by
  rw [siteSimpleGraph_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact ⟨0, triangleGraph_isLink 0⟩
  · exact ⟨2, (triangleGraph_isLink 2).symm⟩
  · exact ⟨0, (triangleGraph_isLink 0).symm⟩
  · exact absurd rfl huv
  · exact ⟨1, triangleGraph_isLink 1⟩
  · exact ⟨2, triangleGraph_isLink 2⟩
  · exact ⟨1, (triangleGraph_isLink 1).symm⟩
  · exact absurd rfl huv

private theorem sum_fin3_eq_add {α : Type*} [AddCommMonoid α] {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (f : Fin 3 → α) :
    ∑ v : Fin 3, f v = f a + f b + f c := by
  have hs : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | decide
  rw [← hs, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

private theorem fin3_eq_or_eq_or_eq {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (s : Fin 3) : s = a ∨ s = b ∨ s = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases s <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | simp

/-- Subgraph energy of single-site subgraphs of `triangleGraph`: `x s + y s + y (s + 2)`. -/
theorem subgraphEnergy_triangle_singleSite (s : Fin 3) (x y : Fin 3 → ℝ) :
    subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph s) (Sum.elim x y) =
      x s + y s + y (s + 2) := by
  classical
  rw [subgraphEnergy_def, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Sum.elim_inl, Sum.elim_inr, facetVec_inl, singleSiteSubgraphs_def,
    Graph.vertexSet_noEdge, Set.mem_singleton_iff]
  rw [facetVec_inr_of_isLink (triangleGraph_isLink 0) (by simp),
    facetVec_inr_of_isLink (triangleGraph_isLink 1) (by simp),
    facetVec_inr_of_isLink (triangleGraph_isLink 2) (by simp)]
  simp only [Graph.vertexSet_noEdge, Set.mem_singleton_iff]
  fin_cases s <;> simp <;> ring

/-- Subgraph energy of co-edge subgraphs of `triangleGraph`: `x 0 + x 1 + x 2 + 2 * y e`. -/
theorem subgraphEnergy_triangle_coEdge (e : Fin 3) (x y : Fin 3 → ℝ) :
    subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph e) (Sum.elim x y) =
      x 0 + x 1 + x 2 + 2 * y e := by
  classical
  rw [subgraphEnergy_def, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Sum.elim_inl, Sum.elim_inr, facetVec_inl, coEdgeSubgraphs_def,
    Graph.vertexSet_deleteEdges, triangleGraph_vertexSet, Set.mem_univ, ↓reduceIte, one_mul]
  have hfv : ∀ f : Fin 3, facetVec triangleGraph (triangleGraph.deleteEdges {e}) (Sum.inr f) =
      if f = e then 2 else 0 := fun f ↦ by
    by_cases hfe : f = e
    · subst hfe
      rw [facetVec_inr_of_isLink (triangleGraph_isLink f) (by simp)]
      simp [triangleGraph_vertexSet]; norm_num
    · rw [facetVec_inr_of_mem _ _ (by simp [triangleGraph_edgeSet, hfe]),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hfe)]
  rw [hfv 0, hfv 1, hfv 2]
  fin_cases e <;> simp

/-- Subgraph energy of two-site induced subgraphs `{e, e + 1}` of `triangleGraph`:
`x e + x (e + 1) + y (e + 1) + y (e + 2)`. -/
theorem subgraphEnergy_triangle_pair (e : Fin 3) (x y : Fin 3 → ℝ) :
    subgraphEnergy triangleGraph (triangleGraph.induce {e, e + 1}) (Sum.elim x y) =
      x e + x (e + 1) + y (e + 1) + y (e + 2) := by
  classical
  have hE : ∀ f : Fin 3, f ∈ E(triangleGraph.induce ({e, e + 1} : Set (Fin 3))) ↔ f = e := by
    intro f
    rw [Graph.edgeSet_induce, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, v, hl, hu, hv⟩ ↦ ?_, ?_⟩
    · simp only [triangleGraph_def, mkGraph_isLink, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hl hu hv
      fin_cases e <;> fin_cases f <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    · intro h
      rw [h]
      exact ⟨e, e + 1, triangleGraph_isLink e, by simp, by simp⟩
  rw [subgraphEnergy_def, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Sum.elim_inl, Sum.elim_inr, facetVec_inl, Graph.vertexSet_induce]
  have hfv : ∀ f : Fin 3, facetVec triangleGraph (triangleGraph.induce {e, e + 1}) (Sum.inr f) =
      if f = e then 0 else 1 := fun f ↦ by
    by_cases hfe : f = e
    · subst hfe; simp [facetVec_inr_of_mem _ _ ((hE f).2 rfl)]
    · rw [facetVec_inr_of_isLink (triangleGraph_isLink f) (by simp [hE, hfe]),
        Graph.vertexSet_induce, ite_eq_right_iff.mpr (fun h ↦ absurd h hfe)]
      fin_cases e <;> fin_cases f <;> simp_all
  rw [hfv 0, hfv 1, hfv 2]
  fin_cases e <;> simp <;> ring

private theorem cutEnergy_triangle_singleton (s : Fin 3) (x y : Fin 3 → ℝ) :
    cutEnergy triangleGraph x y {s} =
      subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph s) (Sum.elim x y) := by
  have : triangleGraph.Loopless := triangleGraph_loopless
  have hl : (triangleGraph.induce {s} : Graph (Fin 3) (Fin 3)) =
      singleSiteSubgraphs triangleGraph s :=
    eq_singleSiteSubgraphs_of_vertexSet_singleton
      (Graph.induce_le (triangleGraph_vertexSet ▸ Set.subset_univ _)) rfl
  rw [cutEnergy_def, hl]

private theorem cutEnergy_triangle_pair (e : Fin 3) (x y : Fin 3 → ℝ) :
    cutEnergy triangleGraph x y {e, e + 1} =
      subgraphEnergy triangleGraph (triangleGraph.induce {e, e + 1}) (Sum.elim x y) := by
  rw [cutEnergy_def]

private def sumPairEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (continuous_fst.prodMk (continuous_fst.add continuous_snd)).measurable
  measurable_invFun := (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).measurable

private theorem measurePreserving_sumPairEquiv : MeasurePreserving sumPairEquiv volume volume := by
  refine ⟨sumPairEquiv.measurable, Measure.ext fun S hS ↦ ?_⟩
  rw [MeasurableEquiv.map_apply, Measure.volume_eq_prod,
    Measure.prod_apply (sumPairEquiv.measurable hS), Measure.prod_apply hS]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  have hpre : (Prod.mk u) ⁻¹' (sumPairEquiv ⁻¹' S) =
      (fun v : ℝ ↦ v + u) ⁻¹' ((Prod.mk u) ⁻¹' S) := by
    ext v; simp [sumPairEquiv, add_comm]
  dsimp only
  rw [hpre, measure_preimage_add_right]

private abbrev triIdx0 : Fin (Fintype.card (Fin 3) - 1) := ⟨0, by decide⟩
private abbrev triIdx1 : Fin (Fintype.card (Fin 3) - 1) := ⟨1, by decide⟩

private def triChainPair (A B : Set (Fin 3)) : Fin (Fintype.card (Fin 3) - 1) → Set (Fin 3) :=
  fun k ↦ if k.1 = 0 then A else B

@[simp]
private theorem triChainPair_zero (A B : Set (Fin 3)) : triChainPair A B triIdx0 = A := rfl

@[simp]
private theorem triChainPair_one (A B : Set (Fin 3)) : triChainPair A B triIdx1 = B := rfl

private theorem triIdx_cases (k : Fin (Fintype.card (Fin 3) - 1)) :
    k = triIdx0 ∨ k = triIdx1 := by
  rcases k with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso; rw [Fintype.card_fin] at hn; omega

private theorem triIdx_univ :
    (Finset.univ : Finset (Fin (Fintype.card (Fin 3) - 1))) = {triIdx0, triIdx1} := by
  ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact triIdx_cases k

private theorem triIdx0_ne_triIdx1 : triIdx0 ≠ triIdx1 := by
  intro h; have := congrArg Fin.val h; norm_num at this

private theorem fin_tri_sum {α : Type*} [AddCommMonoid α]
    (f : Fin (Fintype.card (Fin 3) - 1) → α) :
    ∑ k : Fin (Fintype.card (Fin 3) - 1), f k = f triIdx0 + f triIdx1 := by
  rw [triIdx_univ, Finset.sum_pair triIdx0_ne_triIdx1]

private theorem fin_tri_prod {α : Type*} [CommMonoid α]
    (f : Fin (Fintype.card (Fin 3) - 1) → α) :
    ∏ k : Fin (Fintype.card (Fin 3) - 1), f k = f triIdx0 * f triIdx1 := by
  rw [triIdx_univ, Finset.prod_pair triIdx0_ne_triIdx1]

private theorem coneCausalChains_triangle_of_dir {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ρ : (siteSimpleGraph triangleGraph).AcyclicOrientation)
    (hdir_ab : ρ.toDigraph.Adj a b) (hdir_bc : ρ.toDigraph.Adj b c) :
    (coneCausalChains (siteSimpleGraph triangleGraph) ρ).card = 1 ∧
      ∀ C ∈ coneCausalChains (siteSimpleGraph triangleGraph) ρ,
        C = triChainPair {a} {a, b} ∨ C = triChainPair {a, b} {a} := by
  have hconnS : (siteSimpleGraph triangleGraph).Connected :=
    (connected_iff_siteSimpleGraph triangleGraph_vertexSet).1 triangleGraph_connected
  have hdir_ac : ρ.toDigraph.Adj a c :=
    (ρ.adj_iff_or_rev.1 ((siteSimpleGraph_triangleGraph_adj a c).2 hac)).resolve_right fun h ↦
      ρ.isAcyclic a ((Relation.TransGen.single hdir_ab).tail hdir_bc |>.tail h)
  have hU_cases : ∀ U : Set (Fin 3), U.Nonempty → U ≠ Set.univ → IsSourceClosed ρ U →
      U = {a} ∨ U = {a, b} := by
    intro U ⟨u, hu⟩ hprop hsc
    have hcU : c ∉ U := fun hc ↦ by
      have hb := (isSourceClosed_iff.1 hsc) hdir_bc hc
      have ha := (isSourceClosed_iff.1 hsc) hdir_ab hb
      exact hprop (Set.eq_univ_iff_forall.2 fun s ↦
        (fin3_eq_or_eq_or_eq hab hbc hac s).elim (· ▸ ha) fun h' ↦ h'.elim (· ▸ hb) (· ▸ hc))
    have haU : a ∈ U := by
      rcases fin3_eq_or_eq_or_eq hab hbc hac u with rfl | rfl | rfl
      · exact hu
      · exact (isSourceClosed_iff.1 hsc) hdir_ab hu
      · exact absurd hu hcU
    by_cases hbU : b ∈ U
    · right; ext s
      exact ⟨fun hs ↦ by
        rcases fin3_eq_or_eq_or_eq hab hbc hac s with rfl | rfl | rfl
        exacts [by simp, by simp, absurd hs hcU],
        fun hs ↦ hs.elim (· ▸ haU) (· ▸ hbU)⟩
    · left; ext s
      exact ⟨fun hs ↦ by
        rcases fin3_eq_or_eq_or_eq hab hbc hac s with rfl | rfl | rfl
        exacts [rfl, absurd hs hbU, absurd hs hcU],
        fun hs ↦ by rwa [Set.mem_singleton_iff.1 hs]⟩
  have hall : ∀ C ∈ coneCausalChains (siteSimpleGraph triangleGraph) ρ,
      C = triChainPair {a} {a, b} ∨ C = triChainPair {a, b} {a} := by
    intro C hC
    obtain ⟨hcuts, hlin⟩ := coneCausalChains_properties hconnS ρ hC
    have h0 := hU_cases (C triIdx0) (hcuts triIdx0).1 (hcuts triIdx0).2.1 (hcuts triIdx0).2.2.1
    have h1 := hU_cases (C triIdx1) (hcuts triIdx1).1 (hcuts triIdx1).2.1 (hcuts triIdx1).2.2.1
    have hne01 : C triIdx0 ≠ C triIdx1 := fun heq ↦ by
      let coeff : Fin (Fintype.card (Fin 3) - 1) → ℝ := fun k ↦ if k.1 = 0 then 1 else -1
      have hc0 := Fintype.linearIndependent_iff.1 (hlin c) coeff (by
        ext ⟨s, hs⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [fin_tri_sum]; simp [coeff, heq]) triIdx0
      simp [coeff] at hc0
    rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1'
    · exact absurd (h0'.trans h1'.symm) hne01
    · left; ext1 k; rcases triIdx_cases k with rfl | rfl <;> [exact h0'; exact h1']
    · right; ext1 k; rcases triIdx_cases k with rfl | rfl <;> [exact h0'; exact h1']
    · exact absurd (h0'.trans h1'.symm) hne01
  let wt : Fin 3 → ℝ := fun s ↦ if s = a then 1 else if s = c then -1 else 0
  have hwt0 : ∑ s : Fin 3, wt s = 0 := by
    rw [sum_fin3_eq_add hab hbc hac]; simp [wt, hab.symm, hbc, hac.symm]
  have hwt_a : ∑ s : Fin 3, ({a} : Set (Fin 3)).indicator wt s = 1 := by
    rw [sum_fin3_eq_add hab hbc hac]; simp [wt, hab.symm, hac.symm]
  have hwt_ab : ∑ s : Fin 3, ({a, b} : Set (Fin 3)).indicator wt s = 1 := by
    rw [sum_fin3_eq_add hab hbc hac]; simp [wt, hab.symm, hbc, hbc.symm, hac.symm]
  have hwt_pos : ∀ U : Set (Fin 3), U.Nonempty → U ≠ Set.univ → IsSourceClosed ρ U →
      0 < ∑ s : Fin 3, U.indicator wt s := fun U hne hprop hsc ↦ by
    rcases hU_cases U hne hprop hsc with rfl | rfl
    · rw [hwt_a]; exact zero_lt_one
    · rw [hwt_ab]; exact zero_lt_one
  have hint := (integrableOn_and_integral_orderCone
    (siteSimpleGraph triangleGraph) hconnS ρ c wt hwt0 hwt_pos).2
  have hRHS : ((coneCausalChains (siteSimpleGraph triangleGraph) ρ).map fun C ↦
      ∏ k : Fin (Fintype.card (Fin 3) - 1), (∑ v : Fin 3, (C k).indicator wt v)⁻¹).sum =
      ((coneCausalChains (siteSimpleGraph triangleGraph) ρ).card : ℝ) := by
    have hmap : ((coneCausalChains (siteSimpleGraph triangleGraph) ρ).map fun C ↦
        ∏ k : Fin (Fintype.card (Fin 3) - 1), (∑ v : Fin 3, (C k).indicator wt v)⁻¹) =
        (coneCausalChains (siteSimpleGraph triangleGraph) ρ).map fun _ ↦ (1 : ℝ) := by
      refine Multiset.map_congr rfl fun C hC ↦ ?_
      rw [fin_tri_prod]
      rcases hall C hC with rfl | rfl <;>
        simp only [triChainPair_zero, triChainPair_one, hwt_a, hwt_ab, inv_one, mul_one]
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  let eqv1 : Fin 2 ≃ {s : Fin 3 // s ≠ c} :=
    { toFun := ![⟨b, hbc⟩, ⟨a, hac⟩], invFun := fun s ↦ if s.1 = b then 0 else 1,
      left_inv := fun i ↦ by fin_cases i <;> simp [hab],
      right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by
        rcases fin3_eq_or_eq_or_eq hab hbc hac s with rfl | rfl | rfl
        exacts [by simp [hab], by simp, absurd rfl hs]) }
  let Φ : ℝ × ℝ ≃ᵐ ({s : Fin 3 // s ≠ c} → ℝ) := sumPairEquiv.trans
    (MeasurableEquiv.finTwoArrow.symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : {s : Fin 3 // s ≠ c} ↦ ℝ) eqv1))
  have hmp : MeasurePreserving Φ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : {s : Fin 3 // s ≠ c} ↦ ℝ) eqv1).comp
      ((MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.comp measurePreserving_sumPairEquiv)
  have hΦ_b (u v : ℝ) : Φ (u, v) ⟨b, hbc⟩ = u := by
    change (MeasurableEquiv.piCongrLeft (fun _ : {s : Fin 3 // s ≠ c} ↦ ℝ) eqv1)
      (MeasurableEquiv.finTwoArrow.symm (u, u + v)) (eqv1 0) = u
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; rfl
  have hΦ_a (u v : ℝ) : Φ (u, v) ⟨a, hac⟩ = u + v := by
    change (MeasurableEquiv.piCongrLeft (fun _ : {s : Fin 3 // s ≠ c} ↦ ℝ) eqv1)
      (MeasurableEquiv.finTwoArrow.symm (u, u + v)) (eqv1 1) = u + v
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; rfl
  have hpre : Φ ⁻¹' orderCone c ρ = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, mem_orderCone_iff, Set.mem_prod, Set.mem_Ioi]
    constructor
    · intro hα
      have h1 := hα a b hdir_ab; have h2 := hα b c hdir_bc
      rw [extendZero_ne _ hac, extendZero_ne _ hbc, hΦ_a, hΦ_b] at h1
      rw [extendZero_ne _ hbc, extendZero_self, hΦ_b] at h2
      exact ⟨h2, by linarith⟩
    · rintro ⟨hu, hv⟩ x y hxy
      have hne := (siteSimpleGraph_triangleGraph_adj x y).1 (ρ.adj_of_toDigraph_adj hxy)
      rcases fin3_eq_or_eq_or_eq hab hbc hac x with rfl | rfl | rfl <;>
        rcases fin3_eq_or_eq_or_eq hab hbc hac y with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [extendZero_ne _ hbc, extendZero_ne _ hac, hΦ_b, hΦ_a]; linarith
      · rw [extendZero_self, extendZero_ne _ hac, hΦ_a]; linarith
      · exact absurd hxy (ρ.not_adj_symm hdir_ab)
      · exact absurd rfl hne
      · rw [extendZero_self, extendZero_ne _ hbc, hΦ_b]; exact hu
      · exact absurd hxy (ρ.not_adj_symm hdir_ac)
      · exact absurd hxy (ρ.not_adj_symm hdir_bc)
      · exact absurd rfl hne
  have hLHS : (∫ α in orderCone c ρ, Real.exp (-(∑ v : Fin 3, wt v * extendZero c α v))) = 1 := by
    rw [← hmp.setIntegral_preimage_emb Φ.measurableEmbedding, hpre]
    have hfun : ∀ z : ℝ × ℝ, Real.exp (-(∑ v : Fin 3, wt v * extendZero c (Φ z) v)) =
        Real.exp (-z.1) * Real.exp (-z.2) := fun ⟨u, v⟩ ↦ by
      rw [sum_fin3_eq_add hab hbc hac, extendZero_ne _ hac, extendZero_ne _ hbc, extendZero_self,
        hΦ_a, hΦ_b]
      simp only [wt, ↓reduceIte, hab.symm, hbc, zero_mul, mul_zero, add_zero, one_mul,
        ← Real.exp_add]
      congr 1; ring
    simp_rw [hfun, Measure.volume_eq_prod]
    rw [MeasureTheory.setIntegral_prod_mul (fun u : ℝ ↦ Real.exp (-u))
      (fun v : ℝ ↦ Real.exp (-v)) (Set.Ioi 0) (Set.Ioi 0)]
    have hexp := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    simp only [neg_one_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, div_one] at hexp
    rw [hexp, mul_one]
  rw [hLHS, hRHS] at hint
  exact ⟨by exact_mod_cast hint.symm, hall⟩

private def triAO (σ : Equiv.Perm (Fin 3)) :
    (siteSimpleGraph triangleGraph).AcyclicOrientation :=
  SimpleGraph.AcyclicOrientation.ofEquivFin (siteSimpleGraph triangleGraph) σ.symm

private theorem triAO_adj_iff (σ : Equiv.Perm (Fin 3)) (u v : Fin 3) :
    (triAO σ).toDigraph.Adj u v ↔ u ≠ v ∧ σ.symm u < σ.symm v := by
  rw [triAO, SimpleGraph.AcyclicOrientation.ofEquivFin_adj_iff, siteSimpleGraph_triangleGraph_adj]

private noncomputable def triAOEquiv :
    Equiv.Perm (Fin 3) ≃ (siteSimpleGraph triangleGraph).AcyclicOrientation :=
  Equiv.ofBijective triAO ⟨fun σ₁ σ₂ heq ↦ by
    have h01 : (triAO σ₂).toDigraph.Adj (σ₁ 0) (σ₁ 1) := by
      rw [← heq, triAO_adj_iff]; exact ⟨σ₁.injective.ne (by decide), by simp⟩
    have h12 : (triAO σ₂).toDigraph.Adj (σ₁ 1) (σ₁ 2) := by
      rw [← heq, triAO_adj_iff]; exact ⟨σ₁.injective.ne (by decide), by simp⟩
    rw [triAO_adj_iff] at h01 h12
    have hlt : ∀ x y z : Fin 3, x < y → y < z → x = 0 ∧ y = 1 ∧ z = 2 := by decide
    obtain ⟨h0, h1, h2⟩ := hlt _ _ _ h01.2 h12.2
    exact Equiv.ext fun i ↦ by
      fin_cases i
      · exact σ₂.symm_apply_eq.1 h0
      · exact σ₂.symm_apply_eq.1 h1
      · exact σ₂.symm_apply_eq.1 h2, fun ρ ↦ by
    let τ : Equiv.Perm (Fin 3) :=
      (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ).symm.trans ρ.rankLabeling
    refine ⟨τ.symm, ?_⟩
    rw [← SimpleGraph.AcyclicOrientation.toDigraph_inj]
    ext u v; rw [triAO_adj_iff, Equiv.symm_symm]
    refine ⟨fun ⟨hne, hlt⟩ ↦ (ρ.adj_iff_or_rev.1
        ((siteSimpleGraph_triangleGraph_adj u v).2 hne)).resolve_right
        fun hvu ↦ absurd (hlt.trans (ρ.rankLabeling_lt_of_adj hvu)) (lt_irrefl _),
      fun huv ↦ ⟨ρ.ne_of_adj huv, ρ.rankLabeling_lt_of_adj huv⟩⟩⟩

private noncomputable def permFin3EquivPair :
    Equiv.Perm (Fin 3) ≃ {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
  Equiv.ofBijective (fun σ ↦ ⟨(σ 0, σ 1), σ.injective.ne (by decide)⟩)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun σ₁ σ₂ heq ↦ by
      have h0 : σ₁ 0 = σ₂ 0 := congrArg (fun p ↦ p.1.1) heq
      have h1 : σ₁ 1 = σ₂ 1 := congrArg (fun p ↦ p.1.2) heq
      have h2 : σ₁ 2 = σ₂ 2 := by
        obtain ⟨j, hj⟩ := σ₂.surjective (σ₁ 2)
        have hj0 : j ≠ 0 := fun h ↦
          (σ₁.injective.ne (by decide : (2 : Fin 3) ≠ 0)) (hj.symm.trans (h ▸ h0.symm))
        have hj1 : j ≠ 1 := fun h ↦
          (σ₁.injective.ne (by decide : (2 : Fin 3) ≠ 1)) (hj.symm.trans (h ▸ h1.symm))
        have hj2 : j = 2 := by fin_cases j <;> simp_all
        exact hj.symm.trans (hj2 ▸ rfl)
      exact Equiv.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2],
      by rw [Fintype.card_perm, Fintype.card_fin]; decide⟩)

private theorem coneCausalChains_triAO_spec (σ : Equiv.Perm (Fin 3)) :
    (coneCausalChains (siteSimpleGraph triangleGraph) (triAO σ)).card = 1 ∧
      ∀ C ∈ coneCausalChains (siteSimpleGraph triangleGraph) (triAO σ),
        C = triChainPair {σ 0} {σ 0, σ 1} ∨ C = triChainPair {σ 0, σ 1} {σ 0} :=
  coneCausalChains_triangle_of_dir (a := σ 0) (b := σ 1) (c := σ 2)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (triAO σ)
    ((triAO_adj_iff σ _ _).2 ⟨σ.injective.ne (by decide), by simp⟩)
    ((triAO_adj_iff σ _ _).2 ⟨σ.injective.ne (by decide), by simp⟩)

/-- Exact count of causal compatible-channel chains for `triangleGraph`: `3! = 6` chains
(`CP_CR.tex:3974, 4089-4100`). -/
theorem causalChains_triangleGraph_card : (causalChains triangleGraph).card = 6 := by
  rw [causalChains_def, simpleGraphCausalChains_def, Multiset.card_bind, Finset.sum_map_val]
  dsimp only [Function.comp_def]
  rw [← Fintype.sum_equiv triAOEquiv (fun _ ↦ (1 : ℕ)) _
    fun σ ↦ (coneCausalChains_triAO_spec σ).1.symm]
  simp [Fintype.card_perm]
  norm_num

/-- Exact enumeration of the 6 unordered compatible cut pairs `{C 0, C 1}` in
`causalChains triangleGraph` (`eq:1l3sSgGcCR`, `CP_CR.tex:4089-4100`). -/
theorem causalChains_triangleGraph_cuts :
    (causalChains triangleGraph).map
        (fun C ↦ ({C ⟨0, by decide⟩, C ⟨1, by decide⟩} : Finset (Set (Fin 3)))) =
      {({({0} : Set (Fin 3)), {0, 1}} : Finset (Set (Fin 3))),
       ({({0} : Set (Fin 3)), {0, 2}} : Finset (Set (Fin 3))),
       ({({1} : Set (Fin 3)), {1, 2}} : Finset (Set (Fin 3))),
       ({({1} : Set (Fin 3)), {1, 0}} : Finset (Set (Fin 3))),
       ({({2} : Set (Fin 3)), {2, 0}} : Finset (Set (Fin 3))),
       ({({2} : Set (Fin 3)), {2, 1}} : Finset (Set (Fin 3)))} := by
  classical
  let g (ρ : (siteSimpleGraph triangleGraph).AcyclicOrientation) :
      Multiset (Finset (Set (Fin 3))) :=
    (coneCausalChains (siteSimpleGraph triangleGraph) ρ).map
      (fun C ↦ ({C ⟨0, by decide⟩, C ⟨1, by decide⟩} : Finset (Set (Fin 3))))
  have hg_tri : ∀ σ : Equiv.Perm (Fin 3),
      g (triAO σ) = {({({σ 0} : Set (Fin 3)), {σ 0, σ 1}} : Finset (Set (Fin 3)))} := by
    intro σ
    obtain ⟨hcard, hall⟩ := coneCausalChains_triAO_spec σ
    obtain ⟨C₀, hC₀⟩ := Multiset.card_eq_one.1 hcard
    have hmem : C₀ ∈ coneCausalChains (siteSimpleGraph triangleGraph) (triAO σ) := by
      rw [hC₀]; exact Multiset.mem_singleton_self C₀
    dsimp only [g]; rw [hC₀, Multiset.map_singleton]
    rcases hall C₀ hmem with rfl | rfl
    · simp only [triChainPair_zero, triChainPair_one]
    · simp only [triChainPair_zero, triChainPair_one, Finset.pair_comm]
  have huniv_perm : (Finset.univ : Finset (siteSimpleGraph triangleGraph).AcyclicOrientation).val =
      (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map triAO := by
    rw [← Finset.map_univ_equiv triAOEquiv]; rfl
  have hperm_pair : (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map
      (fun σ ↦ (σ 0, σ 1)) = {(0, 1), (0, 2), (1, 2), (1, 0), (2, 0), (2, 1)} := by
    have huniv_pair : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩,
         ⟨(1, 0), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩} := by decide
    have hmap := congrArg (fun s : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2} ↦ s.val.map Subtype.val)
      huniv_pair
    rw [← Finset.map_univ_equiv permFin3EquivPair, Finset.map_val, Multiset.map_map] at hmap
    simpa [Function.comp_def, permFin3EquivPair, Finset.insert_val_of_notMem] using hmap
  rw [causalChains_def, simpleGraphCausalChains_def, Multiset.map_bind, huniv_perm,
    Multiset.bind_map]
  have hg_eq : (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.bind (fun σ ↦ g (triAO σ)) =
      ((Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map fun σ ↦ (σ 0, σ 1)).map
        (fun p : Fin 3 × Fin 3 ↦ ({({p.1} : Set (Fin 3)), {p.1, p.2}} : Finset (Set (Fin 3)))) := by
    induction (Finset.univ : Finset (Equiv.Perm (Fin 3))).val using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      rw [Multiset.cons_bind, hg_tri, Multiset.map_cons, Multiset.map_cons, ih]; rfl
  change (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.bind (fun σ ↦ g (triAO σ)) = _
  rw [hg_eq, hperm_pair]; simp

private theorem causalChains_triangleGraph_prod_sum (f : Set (Fin 3) → ℝ) :
    ((causalChains triangleGraph).map fun C ↦
      ∏ k : Fin (Fintype.card (Fin 3) - 1), f (C k)).sum =
      f {0, 1} * (f {0} + f {1}) + f {1, 2} * (f {1} + f {2}) +
        f {2, 0} * (f {2} + f {0}) := by
  have hcone : ∀ σ : Equiv.Perm (Fin 3),
      ((coneCausalChains (siteSimpleGraph triangleGraph) (triAO σ)).map fun C ↦
        ∏ k : Fin (Fintype.card (Fin 3) - 1), f (C k)).sum = f {σ 0} * f {σ 0, σ 1} := by
    intro σ
    obtain ⟨hcard, hall⟩ := coneCausalChains_triAO_spec σ
    obtain ⟨C₀, hC₀⟩ := Multiset.card_eq_one.1 hcard
    have hmem : C₀ ∈ coneCausalChains (siteSimpleGraph triangleGraph) (triAO σ) := by
      rw [hC₀]; exact Multiset.mem_singleton_self C₀
    rw [hC₀, Multiset.map_singleton, Multiset.sum_singleton, fin_tri_prod]
    rcases hall C₀ hmem with rfl | rfl <;>
      [simp only [triChainPair_zero, triChainPair_one];
       simp only [triChainPair_zero, triChainPair_one, mul_comm]]
  rw [causalChains_def, simpleGraphCausalChains_def, Multiset.map_bind, Multiset.sum_bind,
    Finset.sum_map_val,
    ← Fintype.sum_equiv triAOEquiv (fun σ ↦ f {σ 0} * f {σ 0, σ 1}) _ fun σ ↦ (hcone σ).symm,
    Fintype.sum_equiv permFin3EquivPair (fun σ : Equiv.Perm (Fin 3) ↦ f {σ 0} * f {σ 0, σ 1})
      (fun p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2} ↦ f {p.1.1} * f {p.1.1, p.1.2}) (fun _ ↦ rfl)]
  have huniv : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩,
       ⟨(1, 0), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩} := by decide
  change ∑ p ∈ (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2}),
      f {p.1.1} * f {p.1.1, p.1.2} = _
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Set.pair_comm 1 0, Set.pair_comm 0 2, Set.pair_comm 2 1]
  ring

/-- Causal representation (`eq:1l3sSgCR`, `CP_CR.tex:4104-4116`) of the 1-loop triangle scattering
amplitude. -/
noncomputable def triangleSgCR (x y : Fin 3 → ℝ) : ℝ :=
  let q (H : Graph (Fin 3) (Fin 3)) := subgraphEnergy triangleGraph H (Sum.elim x y)
  (q (coEdgeSubgraphs triangleGraph 0) * q (coEdgeSubgraphs triangleGraph 1) *
      q (coEdgeSubgraphs triangleGraph 2))⁻¹ *
    ((q (triangleGraph.induce {0, 1}))⁻¹ *
        ((q (singleSiteSubgraphs triangleGraph 0))⁻¹ +
         (q (singleSiteSubgraphs triangleGraph 1))⁻¹) +
     (q (triangleGraph.induce {1, 2}))⁻¹ *
        ((q (singleSiteSubgraphs triangleGraph 1))⁻¹ +
         (q (singleSiteSubgraphs triangleGraph 2))⁻¹) +
     (q (triangleGraph.induce {2, 0}))⁻¹ *
        ((q (singleSiteSubgraphs triangleGraph 2))⁻¹ +
         (q (singleSiteSubgraphs triangleGraph 0))⁻¹))

theorem triangleSgCR_def (x y : Fin 3 → ℝ) :
    triangleSgCR x y =
      (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y) *
        subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y) *
        subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph
              (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph
              (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph
              (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹)) := by
  unfold triangleSgCR; rfl

/-- OFPT representation (`eq:1L3sSgOFPTf`, `CP_CR.tex:3989-4000`) of the 1-loop triangle
scattering amplitude. -/
noncomputable def triangleSgOFPT (x y : Fin 3 → ℝ) : ℝ :=
  let q (H : Graph (Fin 3) (Fin 3)) := subgraphEnergy triangleGraph H (Sum.elim x y)
  (q (singleSiteSubgraphs triangleGraph 0) * q (singleSiteSubgraphs triangleGraph 1) *
      q (singleSiteSubgraphs triangleGraph 2))⁻¹ *
    ((q (coEdgeSubgraphs triangleGraph 0))⁻¹ *
        ((q (triangleGraph.induce {1, 2}))⁻¹ + (q (triangleGraph.induce {2, 0}))⁻¹) +
     (q (coEdgeSubgraphs triangleGraph 1))⁻¹ *
        ((q (triangleGraph.induce {2, 0}))⁻¹ + (q (triangleGraph.induce {0, 1}))⁻¹) +
     (q (coEdgeSubgraphs triangleGraph 2))⁻¹ *
        ((q (triangleGraph.induce {0, 1}))⁻¹ + (q (triangleGraph.induce {1, 2}))⁻¹))

theorem triangleSgOFPT_def (x y : Fin 3 → ℝ) :
    triangleSgOFPT x y =
      (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹)) := by
  unfold triangleSgOFPT; rfl

/-- Outer-triangulation representation (`eq:1l3sSgRaF`, `CP_CR.tex:4029-4041`) anchored at
`{coEdgeSubgraphs triangleGraph 0, triangleGraph.induce {0, 1},`
`singleSiteSubgraphs triangleGraph 2}` for the 1-loop triangle scattering amplitude. -/
noncomputable def triangleSgRa (x y : Fin 3 → ℝ) : ℝ :=
  let q (H : Graph (Fin 3) (Fin 3)) := subgraphEnergy triangleGraph H (Sum.elim x y)
  (q (coEdgeSubgraphs triangleGraph 0) * q (triangleGraph.induce {0, 1}) *
      q (singleSiteSubgraphs triangleGraph 2))⁻¹ *
    ((q (coEdgeSubgraphs triangleGraph 1))⁻¹ *
        ((q (triangleGraph.induce {2, 0}))⁻¹ + (q (singleSiteSubgraphs triangleGraph 1))⁻¹) +
     (q (coEdgeSubgraphs triangleGraph 2))⁻¹ *
        ((q (triangleGraph.induce {1, 2}))⁻¹ + (q (singleSiteSubgraphs triangleGraph 0))⁻¹) +
     (q (triangleGraph.induce {1, 2}) * q (singleSiteSubgraphs triangleGraph 1))⁻¹ +
     (q (triangleGraph.induce {2, 0}) * q (singleSiteSubgraphs triangleGraph 0))⁻¹)

theorem triangleSgRa_def (x y : Fin 3 → ℝ) :
    triangleSgRa x y =
      (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y) *
        subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) *
        subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) *
          subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ +
         (subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) *
          subgraphEnergy triangleGraph
            (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹) := by
  unfold triangleSgRa; rfl

/-- Outer-triangulation representation (`eq:1l3sSgRijF`, `CP_CR.tex:4070-4083`) anchored at the
three two-site cuts `{0, 1}`, `{1, 2}`, `{2, 0}` for the 1-loop triangle scattering amplitude. -/
noncomputable def triangleSgRij (x y : Fin 3 → ℝ) : ℝ :=
  let q (H : Graph (Fin 3) (Fin 3)) := subgraphEnergy triangleGraph H (Sum.elim x y)
  (q (triangleGraph.induce {0, 1}) * q (triangleGraph.induce {1, 2}) *
      q (triangleGraph.induce {2, 0}))⁻¹ *
    ((q (coEdgeSubgraphs triangleGraph 0))⁻¹ *
        ((q (singleSiteSubgraphs triangleGraph 0))⁻¹ +
         (q (singleSiteSubgraphs triangleGraph 1))⁻¹) +
     (q (coEdgeSubgraphs triangleGraph 1))⁻¹ *
        ((q (singleSiteSubgraphs triangleGraph 1))⁻¹ +
         (q (singleSiteSubgraphs triangleGraph 2))⁻¹) +
     (q (coEdgeSubgraphs triangleGraph 2))⁻¹ *
        ((q (singleSiteSubgraphs triangleGraph 2))⁻¹ +
         (q (singleSiteSubgraphs triangleGraph 0))⁻¹))

theorem triangleSgRij_def (x y : Fin 3 → ℝ) :
    triangleSgRij x y =
      (subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) *
        subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) *
        subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))⁻¹ *
        ((subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹) +
         (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ *
          ((subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))⁻¹ +
           (subgraphEnergy triangleGraph
              (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))⁻¹)) := by
  unfold triangleSgRij; rfl

/-- **1-loop triangle causal representation (`eq:1l3sSgCR`, `CP_CR.tex:4104-4116`)**. -/
theorem triangleGraph_scattering_cr {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 0)
    (hq1 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))
    (hq2 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))
    (hq3 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))
    (hq12 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))
    (hq23 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))
    (hq31 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y)) :
    scatteringCanonicalFunction triangleGraph 0 x y = triangleSgCR x y := by
  have hxsum : ∑ s : Fin 3, x s = 0 := by rwa [Fin.sum_univ_three]
  have hcut_pos : ∀ U : Set (Fin 3), U.Nonempty → U ≠ Set.univ →
      (triangleGraph.induce U).Connected → (triangleGraph.induce (Set.univ \ U)).Connected →
      0 < cutEnergy triangleGraph x y U := by
    intro U ⟨s, hs⟩ hprop _ _
    by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;>
      by_cases h2 : (2 : Fin 3) ∈ U
    · exact absurd (Set.eq_univ_iff_forall.2 fun t ↦ by fin_cases t <;> assumption) hprop
    · have hU : U = {0, 0 + 1} := by ext t; fin_cases t <;> simp [h0, h1, h2]
      rwa [hU, cutEnergy_triangle_pair]
    · have hU : U = {2, 2 + 1} := by ext t; fin_cases t <;> simp [h0, h1, h2]
      rwa [hU, cutEnergy_triangle_pair]
    · have hU : U = {0} := by ext t; fin_cases t <;> simp [h0, h1, h2]
      rwa [hU, cutEnergy_triangle_singleton]
    · have hU : U = {1, 1 + 1} := by ext t; fin_cases t <;> simp [h0, h1, h2]
      rwa [hU, cutEnergy_triangle_pair]
    · have hU : U = {1} := by ext t; fin_cases t <;> simp [h0, h1, h2]
      rwa [hU, cutEnergy_triangle_singleton]
    · have hU : U = {2} := by ext t; fin_cases t <;> simp [h0, h1, h2]
      rwa [hU, cutEnergy_triangle_singleton]
    · fin_cases s <;> contradiction
  have hl : triangleGraph.Loopless := triangleGraph_loopless
  have hp01 : cutEnergy triangleGraph x y {0, 1} =
      subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) :=
    cutEnergy_triangle_pair 0 x y
  have hp12 : cutEnergy triangleGraph x y {1, 2} =
      subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) :=
    cutEnergy_triangle_pair 1 x y
  have hp20 : cutEnergy triangleGraph x y {2, 0} =
      subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) :=
    cutEnergy_triangle_pair 2 x y
  rw [allLoop_causal_representation triangleGraph_vertexSet triangleGraph_edgeSet
      triangleGraph_connected 0 hxsum hcut_pos,
    causalChains_triangleGraph_prod_sum (fun U ↦ (cutEnergy triangleGraph x y U)⁻¹),
    cutEnergy_triangle_singleton 0, cutEnergy_triangle_singleton 1,
    cutEnergy_triangle_singleton 2, hp01, hp12, hp20,
    Fin.prod_univ_three, triangleSgCR_def,
    subgraphEnergy_triangle_coEdge 0, subgraphEnergy_triangle_coEdge 1,
    subgraphEnergy_triangle_coEdge 2]
  simp only [hx, zero_add, ← mul_inv]

/-- Explicit rational polynomial form of `eq:1l3sSgCR` (`CP_CR.tex:4104-4116`). -/
theorem triangleGraph_scattering_cr_explicit {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 0)
    (hq1 : 0 < x 0 + y 0 + y 2) (hq2 : 0 < x 1 + y 1 + y 0) (hq3 : 0 < x 2 + y 2 + y 1)
    (hq12 : 0 < x 0 + x 1 + y 1 + y 2) (hq23 : 0 < x 1 + x 2 + y 2 + y 0)
    (hq31 : 0 < x 2 + x 0 + y 0 + y 1) :
    scatteringCanonicalFunction triangleGraph 0 x y =
      ((2 * y 0) * (2 * y 1) * (2 * y 2))⁻¹ *
        ((x 0 + x 1 + y 1 + y 2)⁻¹ * ((x 0 + y 0 + y 2)⁻¹ + (x 1 + y 1 + y 0)⁻¹) +
         (x 1 + x 2 + y 2 + y 0)⁻¹ * ((x 1 + y 1 + y 0)⁻¹ + (x 2 + y 2 + y 1)⁻¹) +
         (x 2 + x 0 + y 0 + y 1)⁻¹ * ((x 2 + y 2 + y 1)⁻¹ + (x 0 + y 0 + y 2)⁻¹)) := by
  have hp0 : subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) =
      x 0 + x 1 + y 1 + y 2 := subgraphEnergy_triangle_pair 0 x y
  have hp1 : subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) =
      x 1 + x 2 + y 2 + y 0 := subgraphEnergy_triangle_pair 1 x y
  have hp2 : subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) =
      x 2 + x 0 + y 0 + y 1 := subgraphEnergy_triangle_pair 2 x y
  have h := triangleGraph_scattering_cr hx
    (by simpa [subgraphEnergy_triangle_singleSite] using hq1)
    (by simpa [subgraphEnergy_triangle_singleSite] using hq2)
    (by simpa [subgraphEnergy_triangle_singleSite] using hq3)
    (by rwa [hp0]) (by rwa [hp1]) (by rwa [hp2])
  rw [triangleSgCR_def, subgraphEnergy_triangle_coEdge 0, subgraphEnergy_triangle_coEdge 1,
    subgraphEnergy_triangle_coEdge 2, subgraphEnergy_triangle_singleSite 0,
    subgraphEnergy_triangle_singleSite 1, subgraphEnergy_triangle_singleSite 2,
    hp0, hp1, hp2] at h
  rw [show (0 + 2 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl] at h
  simp only [hx, zero_add] at h
  exact h

private theorem triangle_alg_context {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 0) (hy : ∀ e : Fin 3, 0 < y e)
    (hq1 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))
    (hq2 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))
    (hq3 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))
    (hq12 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))
    (hq23 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))
    (hq31 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))
    {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (halg : ∀ x0 x1 y0 y1 y2 : ℝ,
      x0 + y0 + y2 ≠ 0 → x1 + y1 + y0 ≠ 0 → -(x0 + x1) + y2 + y1 ≠ 0 →
      x0 + x1 + y1 + y2 ≠ 0 → x1 + -(x0 + x1) + y2 + y0 ≠ 0 →
      -(x0 + x1) + x0 + y0 + y1 ≠ 0 → y0 ≠ 0 → y1 ≠ 0 → y2 ≠ 0 →
      2 * y0 ≠ 0 → 2 * y1 ≠ 0 → 2 * y2 ≠ 0 →
      (2 * y0 * (2 * y1) * (2 * y2))⁻¹ *
        ((x0 + x1 + y1 + y2)⁻¹ * ((x0 + y0 + y2)⁻¹ + (x1 + y1 + y0)⁻¹) +
         (x1 + -(x0 + x1) + y2 + y0)⁻¹ * ((x1 + y1 + y0)⁻¹ + (-(x0 + x1) + y2 + y1)⁻¹) +
         (-(x0 + x1) + x0 + y0 + y1)⁻¹ * ((-(x0 + x1) + y2 + y1)⁻¹ + (x0 + y0 + y2)⁻¹)) =
      f (x0 + y0 + y2) (x1 + y1 + y0) (-(x0 + x1) + y2 + y1)
        (x0 + x1 + y1 + y2) (x1 + -(x0 + x1) + y2 + y0) (-(x0 + x1) + x0 + y0 + y1)
        (2 * y0) (2 * y1) (2 * y2)) :
    scatteringCanonicalFunction triangleGraph 0 x y =
      f (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))
        (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))
        (subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))
        (subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))
        (subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))
        (subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y))
        (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y))
        (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y))
        (subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y)) := by
  have hx2 : x 2 = -(x 0 + x 1) := by linarith
  have hs0 : subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y) =
      x 0 + y 0 + y 2 := by
    rw [subgraphEnergy_triangle_singleSite 0]; rfl
  have hs1 : subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y) =
      x 1 + y 1 + y 0 := by
    rw [subgraphEnergy_triangle_singleSite 1]; rfl
  have hs2 : subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y) =
      -(x 0 + x 1) + y 2 + y 1 := by
    rw [subgraphEnergy_triangle_singleSite 2, hx2]; rfl
  have hp0 : subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y) =
      x 0 + x 1 + y 1 + y 2 := subgraphEnergy_triangle_pair 0 x y
  have hp1 : subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) =
      x 1 + -(x 0 + x 1) + y 2 + y 0 := by
    have h : subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y) =
        x 1 + x 2 + y 2 + y 0 := subgraphEnergy_triangle_pair 1 x y
    rw [h, hx2]
  have hp2 : subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) =
      -(x 0 + x 1) + x 0 + y 0 + y 1 := by
    have h : subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y) =
        x 2 + x 0 + y 0 + y 1 := subgraphEnergy_triangle_pair 2 x y
    rw [h, hx2]
  have ha0 : subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 0) (Sum.elim x y) =
      2 * y 0 := by
    rw [subgraphEnergy_triangle_coEdge 0, hx, zero_add]
  have ha1 : subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 1) (Sum.elim x y) =
      2 * y 1 := by
    rw [subgraphEnergy_triangle_coEdge 1, hx, zero_add]
  have ha2 : subgraphEnergy triangleGraph (coEdgeSubgraphs triangleGraph 2) (Sum.elim x y) =
      2 * y 2 := by
    rw [subgraphEnergy_triangle_coEdge 2, hx, zero_add]
  have h1 : x 0 + y 0 + y 2 ≠ 0 := (hs0 ▸ hq1).ne'
  have h2 : x 1 + y 1 + y 0 ≠ 0 := (hs1 ▸ hq2).ne'
  have h3 : -(x 0 + x 1) + y 2 + y 1 ≠ 0 := (hs2 ▸ hq3).ne'
  have h12 : x 0 + x 1 + y 1 + y 2 ≠ 0 := (hp0 ▸ hq12).ne'
  have h23 : x 1 + -(x 0 + x 1) + y 2 + y 0 ≠ 0 := (hp1 ▸ hq23).ne'
  have h31 : -(x 0 + x 1) + x 0 + y 0 + y 1 ≠ 0 := (hp2 ▸ hq31).ne'
  rw [triangleGraph_scattering_cr hx hq1 hq2 hq3 hq12 hq23 hq31, triangleSgCR_def,
    hs0, hs1, hs2, hp0, hp1, hp2, ha0, ha1, ha2]
  exact halg (x 0) (x 1) (y 0) (y 1) (y 2)
    h1 h2 h3 h12 h23 h31 (hy 0).ne' (hy 1).ne' (hy 2).ne'
    (mul_ne_zero two_ne_zero (hy 0).ne') (mul_ne_zero two_ne_zero (hy 1).ne')
    (mul_ne_zero two_ne_zero (hy 2).ne')

/-- **1-loop triangle OFPT representation (`eq:1L3sSgOFPTf`, `CP_CR.tex:3989-4000`)**. -/
theorem triangleGraph_scattering_ofpt {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 0) (hy : ∀ e : Fin 3, 0 < y e)
    (hq1 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))
    (hq2 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))
    (hq3 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))
    (hq12 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))
    (hq23 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))
    (hq31 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y)) :
    scatteringCanonicalFunction triangleGraph 0 x y = triangleSgOFPT x y := by
  rw [triangleSgOFPT_def]
  exact triangle_alg_context hx hy hq1 hq2 hq3 hq12 hq23 hq31
    (f := fun q1 q2 q3 q12 q23 q31 qa qb qc ↦
      (q1 * q2 * q3)⁻¹ * (qa⁻¹ * (q23⁻¹ + q31⁻¹) + qb⁻¹ * (q31⁻¹ + q12⁻¹) +
        qc⁻¹ * (q12⁻¹ + q23⁻¹)))
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by field_simp; ring

/-- **1-loop triangle mixed representation (`eq:1l3sSgRaF`, `CP_CR.tex:4029-4041`)**
anchored at `{triGa, triG12, triG3}`. -/
theorem triangleGraph_scattering_ra {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 0) (hy : ∀ e : Fin 3, 0 < y e)
    (hq1 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))
    (hq2 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))
    (hq3 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))
    (hq12 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))
    (hq23 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))
    (hq31 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y)) :
    scatteringCanonicalFunction triangleGraph 0 x y = triangleSgRa x y := by
  rw [triangleSgRa_def]
  exact triangle_alg_context hx hy hq1 hq2 hq3 hq12 hq23 hq31
    (f := fun q1 q2 q3 q12 q23 q31 qa qb qc ↦
      (qa * q12 * q3)⁻¹ * (qb⁻¹ * (q31⁻¹ + q2⁻¹) + qc⁻¹ * (q23⁻¹ + q1⁻¹) +
        (q23 * q2)⁻¹ + (q31 * q1)⁻¹))
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by field_simp; ring

/-- **1-loop triangle two-site representation (`eq:1l3sSgRijF`, `CP_CR.tex:4070-4083`)**
anchored at the three two-site cuts `{0, 1}`, `{1, 2}`, `{2, 0}`. -/
theorem triangleGraph_scattering_rij {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 0) (hy : ∀ e : Fin 3, 0 < y e)
    (hq1 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 0) (Sum.elim x y))
    (hq2 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 1) (Sum.elim x y))
    (hq3 : 0 < subgraphEnergy triangleGraph (singleSiteSubgraphs triangleGraph 2) (Sum.elim x y))
    (hq12 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {0, 1}) (Sum.elim x y))
    (hq23 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {1, 2}) (Sum.elim x y))
    (hq31 : 0 < subgraphEnergy triangleGraph (triangleGraph.induce {2, 0}) (Sum.elim x y)) :
    scatteringCanonicalFunction triangleGraph 0 x y = triangleSgRij x y := by
  rw [triangleSgRij_def]
  exact triangle_alg_context hx hy hq1 hq2 hq3 hq12 hq23 hq31
    (f := fun q1 q2 q3 q12 q23 q31 qa qb qc ↦
      (q12 * q23 * q31)⁻¹ * (qa⁻¹ * (q1⁻¹ + q2⁻¹) + qb⁻¹ * (q2⁻¹ + q3⁻¹) +
        qc⁻¹ * (q3⁻¹ + q1⁻¹)))
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by field_simp; ring

end TriangleGraphAmplitudes

end Papers.arxiv_2112_09028

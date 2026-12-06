module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.TreeLayout

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Weak Topological Minors and Closure of Edge-Treewidth (Theorem 2)

This module develops the weak topological minor relation `WeakTopMinor` (`≤_wtp`) from Section 2
of Magne, Paul, Sharma, and Thilikos (`arXiv:2112.07524`):

1. **Isomorphism & subgraph invariance** for `etw`, `rootedEtw`, `vdeg`, `edeg`, `maxEdeg`, and
   `treewidth`.
2. **Structure of deg-`(2, 2)` contractions** (`WeakContractStep`): looplessness, exact degree
   transport, commutation with subgraph embeddings, and reflexivity/transitivity of `WeakTopMinor`.
3. **Theorem 2 (`etw_le_of_weakTopMinor`, `isWeakTopMinorClosed_etw_le`)**: edge-treewidth is
   closed under weak topological minors.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Isomorphism and Subgraph Invariance -/

section IsoAndSubgraph

variable {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}

/-- Subgraph embeddings are reflexive. -/
theorem isMultigraphSubgraph_refl (G : Multigraph V₁ E₁) : IsMultigraphSubgraph G G :=
  isMultigraphSubgraph_iff.mpr
    ⟨⟨id, id, fun _ ↦ by simp⟩, Function.injective_id, Function.injective_id⟩

/-- Subgraph embeddings are transitive. -/
theorem IsMultigraphSubgraph.trans {A : Multigraph V₁ E₁} {B : Multigraph V₂ E₂}
    {C : Multigraph V₃ E₃} (h1 : IsMultigraphSubgraph A B) (h2 : IsMultigraphSubgraph B C) :
    IsMultigraphSubgraph A C := by
  rcases isMultigraphSubgraph_iff.mp h1 with ⟨f, hfV, hfE⟩
  rcases isMultigraphSubgraph_iff.mp h2 with ⟨g, hgV, hgE⟩
  refine isMultigraphSubgraph_iff.mpr ⟨⟨g.toVertex ∘ f.toVertex, g.toEdge ∘ f.toEdge, ?_⟩,
    hgV.comp hfV, hgE.comp hfE⟩
  intro e
  rw [Function.comp_apply, g.map_ends, f.map_ends, Sym2.map_map]

/-- Every multigraph isomorphism is a subgraph embedding. -/
theorem isMultigraphSubgraph_of_iso {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂}
    (e : Multigraph.Iso G H) : IsMultigraphSubgraph G H :=
  isMultigraphSubgraph_iff.mpr
    ⟨⟨e.vertexEquiv, e.edgeEquiv, e.map_ends⟩, e.vertexEquiv.injective, e.edgeEquiv.injective⟩

/-- An isomorphism induces a `SimpleGraph.Iso` on `toSimpleGraph`. -/
def isoToSimpleGraph {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂}
    (e : Multigraph.Iso G H) : G.toSimpleGraph ≃g H.toSimpleGraph where
  toEquiv := e.vertexEquiv
  map_rel_iff' {u v} := by
    simp only [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
    constructor
    · rintro ⟨hne, f, hf⟩
      refine ⟨fun h ↦ hne (congrArg e.vertexEquiv h), e.edgeEquiv.symm f, ?_⟩
      have h1 := e.map_ends (e.edgeEquiv.symm f)
      rw [Equiv.apply_symm_apply] at h1
      have h2 : (G.ends (e.edgeEquiv.symm f)).map e.vertexEquiv =
          s(e.vertexEquiv u, e.vertexEquiv v) := h1.symm.trans hf
      exact Sym2.map.injective e.vertexEquiv.injective (by simpa [Sym2.map_mk] using h2)
    · rintro ⟨hne, f, hf⟩
      exact ⟨e.vertexEquiv.injective.ne hne, e.edgeEquiv f, by rw [e.map_ends f, hf]; rfl⟩

/-- Evaluation of `isoToSimpleGraph` on vertices. -/
theorem isoToSimpleGraph_apply {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂}
    (e : Multigraph.Iso G H) (v : V₁) : isoToSimpleGraph e v = e.vertexEquiv v := by rfl

/-- `vdeg` is preserved under multigraph isomorphism. -/
theorem iso_vdeg_eq {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂}
    (e : Multigraph.Iso G H) (v : V₁) : vdeg H (e.vertexEquiv v) = vdeg G v := by
  rw [vdeg_eq, vdeg_eq]
  let eS := isoToSimpleGraph e
  have himg : H.toSimpleGraph.neighborSet (e.vertexEquiv v) =
      eS '' G.toSimpleGraph.neighborSet v := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro hw
      refine ⟨eS.symm w, ?_, eS.apply_symm_apply w⟩
      have : H.toSimpleGraph.Adj (eS v) (eS (eS.symm w)) := by
        change H.toSimpleGraph.Adj (e.vertexEquiv v) (e.vertexEquiv (e.vertexEquiv.symm w))
        simpa using hw
      exact eS.map_rel_iff.mp this
    · rintro ⟨u, hu, rfl⟩
      exact eS.map_rel_iff.mpr hu
  rw [himg, Set.ncard_image_of_injective _ eS.injective]

/-- `edeg` is preserved under multigraph isomorphism. -/
theorem iso_edeg_eq {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂}
    (e : Multigraph.Iso G H) (v : V₁) : edeg H (e.vertexEquiv v) = edeg G v := by
  rw [edeg_eq, edeg_eq]
  have himg : {f : E₂ | H.Inc f (e.vertexEquiv v)} =
      e.edgeEquiv '' {f : E₁ | G.Inc f v} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_image, Multigraph.inc_iff]
    constructor
    · intro hf
      refine ⟨e.edgeEquiv.symm f, ?_, e.edgeEquiv.apply_symm_apply f⟩
      have h1 := e.map_ends (e.edgeEquiv.symm f)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1, Sym2.mem_map] at hf
      rcases hf with ⟨x, hx, hxv⟩
      exact e.vertexEquiv.injective hxv ▸ hx
    · rintro ⟨g, hg, rfl⟩
      rw [e.map_ends g, Sym2.mem_map]
      exact ⟨v, hg, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ e.edgeEquiv.injective]

/-- `maxEdeg` is preserved under multigraph isomorphism. -/
theorem iso_maxEdeg_eq [Finite V₁] [Finite V₂] {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂}
    (e : Multigraph.Iso G H) : maxEdeg H = maxEdeg G := by
  refine le_antisymm ?_ ?_
  · rw [maxEdeg_le_iff]
    intro w
    have hv := iso_edeg_eq e (e.vertexEquiv.symm w)
    rw [Equiv.apply_symm_apply] at hv
    rw [hv]
    exact edeg_le_maxEdeg G _
  · rw [maxEdeg_le_iff]
    intro v
    rw [← iso_edeg_eq e v]
    exact edeg_le_maxEdeg H _

/-- `treewidth` is preserved under multigraph isomorphism. -/
theorem iso_treewidth_eq [Finite V₁] [Finite V₂] {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂}
    (e : Multigraph.Iso G H) : H.toSimpleGraph.treewidth = G.toSimpleGraph.treewidth :=
  (isoToSimpleGraph e).treewidth_eq.symm

/-- `vdeg` is monotone under injective multigraph homomorphisms. -/
theorem hom_vdeg_le [Finite V₂] {H : Multigraph V₁ E₁} {G : Multigraph V₂ E₂}
    (f : Multigraph.Hom H G) (hfV : Function.Injective f.toVertex) (v : V₁) :
    vdeg H v ≤ vdeg G (f.toVertex v) := by
  rw [vdeg_eq, vdeg_eq]
  refine Set.ncard_le_ncard_of_injOn f.toVertex ?_ (hfV.injOn) (Set.toFinite _)
  intro u hu
  rw [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hu ⊢
  rcases hu with ⟨hne, e, he⟩
  refine ⟨hfV.ne hne, f.toEdge e, ?_⟩
  rw [f.map_ends e, he]; rfl

/-- `edeg` is monotone under edge-injective multigraph homomorphisms. -/
theorem hom_edeg_le [Finite E₂] {H : Multigraph V₁ E₁} {G : Multigraph V₂ E₂}
    (f : Multigraph.Hom H G) (hfE : Function.Injective f.toEdge) (v : V₁) :
    edeg H v ≤ edeg G (f.toVertex v) := by
  rw [edeg_eq, edeg_eq]
  refine Set.ncard_le_ncard_of_injOn f.toEdge ?_ (hfE.injOn) (Set.toFinite _)
  intro e he
  exact f.map_inc he

/-- `treewidth` is monotone under subgraph embeddings. -/
theorem IsMultigraphSubgraph.treewidth_le [Finite V₁] [Finite V₂]
    {H : Multigraph V₁ E₁} {G : Multigraph V₂ E₂}
    (h : IsMultigraphSubgraph H G) : H.toSimpleGraph.treewidth ≤ G.toSimpleGraph.treewidth := by
  rcases isMultigraphSubgraph_iff.mp h with ⟨f, hfV, _⟩
  have hmin : IsMinor H.toSimpleGraph G.toSimpleGraph := by
    refine IsMinor.of_injective_of_adj hfV fun u v hadj ↦ ?_
    rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hadj ⊢
    rcases hadj with ⟨hne, e, he⟩
    exact ⟨hfV.ne hne, f.toEdge e, by rw [f.map_ends e, he]; rfl⟩
  exact hmin.treewidth_le

/-- `etw` is monotone under subgraph embeddings (via Theorem 1 tree layouts). -/
theorem IsMultigraphSubgraph.etw_le [Finite V₁] [Finite E₁] [Finite V₂] [Finite E₂]
    {H : Multigraph V₁ E₁} {G : Multigraph V₂ E₂}
    (h : IsMultigraphSubgraph H G) : etw H ≤ etw G := by
  rcases isMultigraphSubgraph_iff.mp h with ⟨f, hfV, hfE⟩
  rw [etw_le_iff, hasEtwLe_iff_hasTreeLayoutEtwLe]
  rcases hasTreeLayoutEtwLe_iff.mp (hasTreeLayoutEtwLe_etw G) with ⟨m, T, r, τ, hTL, hlam⟩
  refine hasTreeLayoutEtwLe_iff.mpr ⟨m, T, r, τ ∘ f.toVertex, ⟨hTL.isTree,
    hTL.injective.comp hfV, fun u v hadj ↦ ?_⟩, fun u ↦ ?_⟩
  · rcases (H.adj_iff).mp hadj with ⟨hne, e, he⟩
    have hadjG : G.Adj (f.toVertex u) (f.toVertex v) :=
      (G.adj_iff).mpr ⟨hfV.ne hne, f.toEdge e, by rw [f.map_ends e, he]; rfl⟩
    exact hTL.adj_comparable hadjG
  · rw [lambdaE_eq]
    have hcard : (edgeCut H (treeSubtreeVerts T r (τ ∘ f.toVertex) u)).ncard ≤
        (edgeCut G (treeSubtreeVerts T r τ u)).ncard := by
      refine Set.ncard_le_ncard_of_injOn f.toEdge ?_ hfE.injOn (Set.toFinite _)
      intro e he
      rcases mem_edgeCut_iff.mp he with ⟨a, ha, b, hb, hlink⟩
      have ha' : IsTreeAncestor T r u ((τ ∘ f.toVertex) a) := mem_treeSubtreeVerts_iff.mp ha
      exact mem_edgeCut_iff.mpr ⟨f.toVertex a,
        mem_treeSubtreeVerts_iff.mpr (show IsTreeAncestor T r u (τ (f.toVertex a)) from ha'),
        f.toVertex b,
        fun hbf ↦ by
          have hbf' : IsTreeAncestor T r u (τ (f.toVertex b)) := mem_treeSubtreeVerts_iff.mp hbf
          exact hb (mem_treeSubtreeVerts_iff.mpr hbf'),
        f.map_isLink hlink⟩
    exact hcard.trans ((lambdaE_eq G T r τ u) ▸ hlam u)

/-- `etw` is invariant under multigraph isomorphism. -/
theorem iso_etw_eq [Finite V₁] [Finite E₁] [Finite V₂] [Finite E₂]
    {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂} (e : Multigraph.Iso G H) :
    etw H = etw G :=
  le_antisymm (isMultigraphSubgraph_of_iso e.symm).etw_le (isMultigraphSubgraph_of_iso e).etw_le

private theorem iso_rootedEtw_le [Finite V₁] [Finite E₁] [Finite V₂] [Finite E₂]
    {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂} (φ : Multigraph.Iso G₁ G₂) (x : V₁) :
    rootedEtw G₂ (φ.vertexEquiv x) ≤ rootedEtw G₁ x := by
  rw [rootedEtw_le_iff]
  rcases hasRootedEtwLe_iff.mp (hasRootedEtwLe_rootedEtw G₁ x) with ⟨n, hn, L, h0, hL⟩
  let L' : Fin n ≃ V₂ := L.trans φ.vertexEquiv
  refine hasRootedEtwLe_iff.mpr ⟨n, hn, L', by simp [L', h0], layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  have hcomp : layoutComp G₂ L' i = φ.vertexEquiv '' layoutComp G₁ L i := by
    ext w
    simp only [Set.mem_image, mem_layoutComp_iff, mem_layoutSuffix_iff]
    let eS := isoToSimpleGraph φ
    constructor
    · rintro ⟨hwS, hwR⟩
      have hsymm : L.symm (φ.vertexEquiv.symm w) = L'.symm w := rfl
      have hvS : i ≤ L.symm (φ.vertexEquiv.symm w) := by rw [hsymm]; exact hwS
      refine ⟨φ.vertexEquiv.symm w, ⟨hvS, ?_⟩, φ.vertexEquiv.apply_symm_apply w⟩
      obtain ⟨p⟩ := hwR
      let emb : G₂.toSimpleGraph.induce (layoutSuffix L' i) →g
          G₁.toSimpleGraph.induce (layoutSuffix L i) :=
        ⟨fun z ↦ ⟨φ.vertexEquiv.symm z.1,
          mem_layoutSuffix_iff.mpr (by
            have hz : i ≤ L'.symm z.1 := mem_layoutSuffix_iff.mp z.2
            exact hz)⟩,
         fun hab ↦ eS.symm.map_rel_iff.mpr hab⟩
      have hsrc : emb ⟨L' i, self_mem_layoutSuffix L' i⟩ = ⟨L i, self_mem_layoutSuffix L i⟩ := by
        apply Subtype.ext
        change φ.vertexEquiv.symm (φ.vertexEquiv (L i)) = L i
        exact φ.vertexEquiv.symm_apply_apply (L i)
      exact hsrc ▸ ⟨p.map emb⟩
    · rintro ⟨v, ⟨hvS, hvR⟩, rfl⟩
      have hwS : i ≤ L'.symm (φ.vertexEquiv v) := by simpa [L'] using hvS
      refine ⟨hwS, ?_⟩
      obtain ⟨p⟩ := hvR
      let emb : G₁.toSimpleGraph.induce (layoutSuffix L i) →g
          G₂.toSimpleGraph.induce (layoutSuffix L' i) :=
        ⟨fun z ↦ ⟨φ.vertexEquiv z.1, mem_layoutSuffix_iff.mpr
          (by simpa [L'] using (mem_layoutSuffix_iff.mp z.2 : i ≤ L.symm z.1))⟩,
         fun hab ↦ eS.map_rel_iff.mpr hab⟩
      exact ⟨p.map emb⟩
  have hcut : edgeCut G₂ (layoutComp G₂ L' i) = φ.edgeEquiv '' edgeCut G₁ (layoutComp G₁ L i) := by
    rw [hcomp]
    ext f
    simp only [Set.mem_image, mem_edgeCut_iff]
    constructor
    · rintro ⟨a', ⟨a, ha, rfl⟩, b', hb', hlink⟩
      refine ⟨φ.edgeEquiv.symm f, ⟨a, ha, φ.vertexEquiv.symm b',
        fun h ↦ hb' ⟨_, h, φ.vertexEquiv.apply_symm_apply b'⟩, ?_⟩,
        φ.edgeEquiv.apply_symm_apply f⟩
      have h1 := φ.map_ends (φ.edgeEquiv.symm f)
      rw [Equiv.apply_symm_apply, hlink.ends_eq] at h1
      apply (G₁.isLink_iff).mpr
      apply Sym2.map.injective φ.vertexEquiv.injective
      rw [← h1]
      change s(φ.vertexEquiv a, b') = (s(a, φ.vertexEquiv.symm b')).map φ.vertexEquiv
      simp
    · rintro ⟨g, ⟨a, ha, b, hb, hlink⟩, rfl⟩
      exact ⟨φ.vertexEquiv a, ⟨a, ha, rfl⟩, φ.vertexEquiv b,
        fun ⟨b', hb', heq⟩ ↦ hb (φ.vertexEquiv.injective heq ▸ hb'),
        (G₂.isLink_iff).mpr (by rw [φ.map_ends g, hlink.ends_eq]; rfl)⟩
  rw [hcut, Set.ncard_image_of_injective _ φ.edgeEquiv.injective, ← deltaEC_eq]
  exact (le_layoutCost (deltaEC G₁ L) i).trans hL

/-- `rootedEtw` is invariant under multigraph isomorphism. -/
theorem iso_rootedEtw_eq [Finite V₁] [Finite E₁] [Finite V₂] [Finite E₂]
    {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂} (e : Multigraph.Iso G H) (u : V₁) :
    rootedEtw H (e.vertexEquiv u) = rootedEtw G u := by
  refine le_antisymm (iso_rootedEtw_le e u) ?_
  have := iso_rootedEtw_le e.symm (e.vertexEquiv u)
  simpa using this

/-- If `H` embeds as a subgraph of `G` with the same finite numbers of vertices and edges, then
`H` and `G` are isomorphic. -/
theorem nonempty_iso_of_isMultigraphSubgraph_of_card_eq [Fintype V₁] [Fintype E₁]
    [Fintype V₂] [Fintype E₂] {H : Multigraph V₁ E₁} {G : Multigraph V₂ E₂}
    (h : IsMultigraphSubgraph H G) (hV : Fintype.card V₁ = Fintype.card V₂)
    (hE : Fintype.card E₁ = Fintype.card E₂) : Nonempty (Multigraph.Iso H G) := by
  rcases isMultigraphSubgraph_iff.mp h with ⟨f, hfV, hfE⟩
  have hbijV : Function.Bijective f.toVertex :=
    (Fintype.bijective_iff_injective_and_card f.toVertex).mpr ⟨hfV, hV⟩
  have hbijE : Function.Bijective f.toEdge :=
    (Fintype.bijective_iff_injective_and_card f.toEdge).mpr ⟨hfE, hE⟩
  exact ⟨⟨Equiv.ofBijective f.toVertex hbijV, Equiv.ofBijective f.toEdge hbijE, f.map_ends⟩⟩

/-- Every subgraph embedding on `FinMultigraph` satisfies `H.n ≤ G.n ∧ H.m ≤ G.m`. -/
theorem IsMultigraphSubgraph.le_counts {H G : FinMultigraph}
    (h : IsMultigraphSubgraph H.graph G.graph) : H.n ≤ G.n ∧ H.m ≤ G.m := by
  rcases isMultigraphSubgraph_iff.mp h with ⟨f, hfV, hfE⟩
  exact ⟨by simpa using Fintype.card_le_of_injective f.toVertex hfV,
         by simpa using Fintype.card_le_of_injective f.toEdge hfE⟩

end IsoAndSubgraph

/-! ### 2. Structure of Deg-`(2, 2)` Contractions and Transitivity of `≤_wtp` -/

section WeakContraction

/-- Exact local structure around a vertex `v` with `vdeg = edeg = 2` in a loopless finite
multigraph: `v` has exactly two distinct incident edges `e₀, e₁` going to two distinct neighbors
`u, w`. -/
lemma deg_two_two_structure {V E : Type*} [Finite V] [Finite E] {G : Multigraph V E}
    (hG : G.IsLoopless) {v u : V} {e₀ : E} (hlink : G.IsLink e₀ v u)
    (hvdeg : vdeg G v = 2) (hedeg : edeg G v = 2) :
    ∃ (e₁ : E) (w : V), e₁ ≠ e₀ ∧ w ≠ u ∧ w ≠ v ∧ G.IsLink e₁ v w ∧
      ∀ e : E, G.Inc e v → e = e₀ ∨ e = e₁ := by
  classical
  have huv : v ≠ u := hG.ne_of_isLink hlink
  have hu_mem : u ∈ G.toSimpleGraph.neighborSet v := by
    rw [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
    exact ⟨huv, e₀, hlink.ends_eq⟩
  have hne_other : ((G.toSimpleGraph.neighborSet v) \ {u}).Nonempty := by
    by_contra h
    have hempty : (G.toSimpleGraph.neighborSet v) \ {u} = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hsub : G.toSimpleGraph.neighborSet v ⊆ {u} := Set.sdiff_eq_empty.mp hempty
    have hle : (G.toSimpleGraph.neighborSet v).ncard ≤ 1 := by
      simpa [Set.ncard_singleton] using Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [vdeg_eq] at hvdeg; omega
  obtain ⟨w, hwN, hwu⟩ := hne_other
  rw [Set.mem_singleton_iff] at hwu
  rw [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hwN
  rcases hwN with ⟨hvw, e₁, he₁⟩
  have hlink₁ : G.IsLink e₁ v w := (G.isLink_iff).mpr he₁
  have hene : e₁ ≠ e₀ := by
    intro heq
    have : s(v, w) = s(v, u) := he₁.symm.trans (heq ▸ hlink.ends_eq)
    exact hwu (Sym2.congr_right.mp this)
  have hpair_sub : ({e₀, e₁} : Set E) ⊆ {e : E | G.Inc e v} := by
    intro e he
    rcases he with rfl | rfl
    · exact (G.inc_iff).mpr hlink.left_mem
    · exact (G.inc_iff).mpr hlink₁.left_mem
  have hpair_eq : ({e₀, e₁} : Set E) = {e : E | G.Inc e v} := by
    apply Set.eq_of_subset_of_ncard_le hpair_sub _ (Set.toFinite _)
    rw [Set.ncard_pair hene.symm, ← edeg_eq, hedeg]
  refine ⟨e₁, w, hene, hwu, hvw.symm, hlink₁, fun e he ↦ ?_⟩
  have he' : e ∈ ({e : E | G.Inc e v} : Set E) := he
  rw [← hpair_eq] at he'
  exact he'

/-- Exact degree & adjacency behavior of contracting a deg-`(2, 2)` edge `e₀ = {x, y}` in a
loopless finite multigraph `G`. -/
lemma contractEdge_deg22_info {G : FinMultigraph} {e₀ : Fin G.m} {x y : Fin G.n}
    (hlink : G.graph.IsLink e₀ x y)
    (hvx : vdeg G.graph x = 2) (hex : edeg G.graph x = 2)
    (hvy : vdeg G.graph y = 2) (hey : edeg G.graph y = 2) :
    ∃ (e_x e_y : Fin G.m) (w z : Fin G.n),
      e_x ≠ e₀ ∧ e_y ≠ e₀ ∧ e_x ≠ e_y ∧ x ≠ y ∧
      w ≠ x ∧ w ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      G.graph.IsLink e_x x w ∧ G.graph.IsLink e_y y z ∧
      (∀ e : Fin G.m, G.graph.Inc e x → e = e₀ ∨ e = e_x) ∧
      (∀ e : Fin G.m, G.graph.Inc e y → e = e₀ ∨ e = e_y) := by
  have hxy : x ≠ y := G.loopless.ne_of_isLink hlink
  obtain ⟨e_x, w, hex_ne, hwy, hwx, hlink_x, hinc_x⟩ :=
    deg_two_two_structure G.loopless hlink hvx hex
  obtain ⟨e_y, z, hey_ne, hzx, hzy, hlink_y, hinc_y⟩ :=
    deg_two_two_structure G.loopless hlink.symm hvy hey
  have hexy_ne : e_x ≠ e_y := by
    intro heq
    have : s(x, w) = s(y, z) := hlink_x.ends_eq.symm.trans (heq ▸ hlink_y.ends_eq)
    rcases Sym2.eq_iff.mp this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy h1
    · exact hzx h1.symm
  exact ⟨e_x, e_y, w, z, hex_ne, hey_ne, hexy_ne, hxy, hwx, hwy, hzx, hzy,
    hlink_x, hlink_y, hinc_x, hinc_y⟩

/-- Helper: contracting a deg-`(2, 2)` edge produces a loopless multigraph. -/
theorem contractEdge_isLoopless_of_deg22 {G : FinMultigraph} {e₀ : Fin G.m} {x y : Fin G.n}
    (hlink : G.graph.IsLink e₀ x y)
    (hvx : vdeg G.graph x = 2) (hex : edeg G.graph x = 2)
    (hvy : vdeg G.graph y = 2) (hey : edeg G.graph y = 2) :
    (G.graph.contractEdge e₀).IsLoopless := by
  obtain ⟨e_x, e_y, w, z, hex_ne, hey_ne, hexy_ne, hxy, hwx, hwy, hzx, hzy,
    hlink_x, hlink_y, hinc_x, hinc_y⟩ := contractEdge_deg22_info hlink hvx hex hvy hey
  rw [Multigraph.isLoopless_iff]
  intro ⟨e, he⟩ hdiag
  rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
  have hab_ne : a ≠ b := G.loopless.ne_of_isLink hab
  rw [Multigraph.contractEdge_ends, hab.ends_eq] at hdiag
  change (s(Quotient.mk (G.graph.contractSetoid e₀) a,
    Quotient.mk (G.graph.contractSetoid e₀) b)).IsDiag at hdiag
  rw [Sym2.mk_isDiag_iff, Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hdiag
  rcases hdiag with rfl | hpair
  · exact hab_ne rfl
  · have hax : G.graph.Inc e x := by
      rw [Multigraph.inc_iff, hab.ends_eq, ← hpair]; exact Sym2.mem_mk_left x y
    have hay : G.graph.Inc e y := by
      rw [Multigraph.inc_iff, hab.ends_eq, ← hpair]; exact Sym2.mem_mk_right x y
    rcases hinc_x e hax with he0 | hex_eq
    · exact he he0
    · subst hex_eq
      rcases hinc_y e hay with heq | heq
      · exact he heq
      · exact hexy_ne heq

/-- Helper: package a finite loopless multigraph on arbitrary finite `V, E` into a `FinMultigraph`
with an explicit isomorphism. -/
private noncomputable def toFinMultigraph {V E : Type*} [Finite V] [Finite E]
    (G : Multigraph V E) (hG : G.IsLoopless) :
    Σ' M : FinMultigraph, Multigraph.Iso G M.graph := by
  classical
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let eE : E ≃ Fin (Nat.card E) := Finite.equivFin E
  let G' : Multigraph (Fin (Nat.card V)) (Fin (Nat.card E)) :=
    ⟨fun e ↦ (G.ends (eE.symm e)).map eV⟩
  have hG' : G'.IsLoopless := by
    rw [Multigraph.isLoopless_iff]
    intro e hdiag
    rcases G.exists_isLink (eE.symm e) with ⟨a, b, hab⟩
    change ((G.ends (eE.symm e)).map eV).IsDiag at hdiag
    rw [hab.ends_eq] at hdiag
    change (s(eV a, eV b)).IsDiag at hdiag
    rw [Sym2.mk_isDiag_iff] at hdiag
    exact hG.ne_of_isLink hab (eV.injective hdiag)
  exact ⟨⟨Nat.card V, Nat.card E, G', hG'⟩,
    ⟨eV, eE, fun e ↦ by change (G.ends (eE.symm (eE e))).map eV = _; simp⟩⟩

/-- Key commutation lemma: a subgraph of a deg-`(2, 2)` contraction of `G` is obtained from a
subgraph of `G` by `0` or `1` deg-`(2, 2)` contraction (`WeakContractStar`). -/
private lemma subgraph_of_weakContractStep {G M H : FinMultigraph}
    (hstep : WeakContractStep G M) (hsub : IsMultigraphSubgraph H.graph M.graph) :
    WeakTopMinor H G := by
  classical
  rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoM⟩⟩
  obtain ⟨e_x, e_y, w, z, hex_ne, hey_ne, hexy_ne, hxy, hwx, hwy, hzx, hzy,
    hlink_x, hlink_y, hinc_x, hinc_y⟩ := contractEdge_deg22_info hlink hvx hex hvy hey
  -- Transport subgraph embedding `H ↪ M` to `H ↪ G.contractEdge e₀`.
  rcases isMultigraphSubgraph_iff.mp (hsub.trans (isMultigraphSubgraph_of_iso isoM.symm)) with
    ⟨f, hfV, hfE⟩
  let q : Fin G.n → Quotient (G.graph.contractSetoid e₀) := Quotient.mk _
  have hqx_eq : q x = q y :=
    (Multigraph.contractQuotient_mk_eq_iff G.graph e₀).mpr (Or.inr hlink.ends_eq)
  have hq_inj_off : ∀ a b : Fin G.n, a ≠ x → a ≠ y → q a = q b → a = b := by
    intro a b hax hay hqab
    rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hqab
    rcases hqab with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hax h1.symm).elim
      · exact (hay h2.symm).elim
  have hpre_off : ∀ c : Quotient (G.graph.contractSetoid e₀), c ≠ q x →
      ∃ a : Fin G.n, a ≠ x ∧ a ≠ y ∧ q a = c := by
    intro c hc
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    have hax : a ≠ x := fun h ↦ hc (h ▸ rfl)
    have hay : a ≠ y := fun h ↦ hc (h ▸ hqx_eq.symm)
    exact ⟨a, hax, hay, rfl⟩
  let ex_sub : {e : Fin G.m // e ≠ e₀} := ⟨e_x, hex_ne⟩
  let ey_sub : {e : Fin G.m // e ≠ e₀} := ⟨e_y, hey_ne⟩
  -- Helper: any edge `e ≠ e₀, e_x, e_y` is not incident to `x` or `y`.
  have hnot_inc_xy : ∀ e : Fin G.m, e ≠ e₀ → e ≠ e_x → e ≠ e_y →
      ¬ G.graph.Inc e x ∧ ¬ G.graph.Inc e y := by
    intro e h1 h2 h3
    exact ⟨fun hx ↦ (hinc_x e hx).elim h1 h2, fun hy ↦ (hinc_y e hy).elim h1 h3⟩
  -- Case split on whether BOTH `ex_sub` and `ey_sub` lie in `Set.range f.toEdge`.
  by_cases hboth : ex_sub ∈ Set.range f.toEdge ∧ ey_sub ∈ Set.range f.toEdge
  · -- Case B: both `e_x` and `e_y` are used by `H`! Split `q x` back into `{x, y}` joined by `e₀`!
    rcases hboth with ⟨⟨exH, hexH⟩, ⟨eyH, heyH⟩⟩
    -- Note `q x` MUST be in `Set.range f.toVertex` because `exH` maps to `e_x` which hits `q x`.
    have hqx_in : q x ∈ Set.range f.toVertex := by
      have h1 := f.map_ends exH
      rw [hexH, Multigraph.contractEdge_ends] at h1
      change (G.graph.ends e_x).map q = (H.graph.ends exH).map f.toVertex at h1
      have hmem : q x ∈ (H.graph.ends exH).map f.toVertex := by
        rw [← h1, hlink_x.ends_eq]; exact Sym2.mem_map.mpr ⟨x, Sym2.mem_mk_left x w, rfl⟩
      rcases Sym2.mem_map.mp hmem with ⟨vH, _, hvH⟩
      exact ⟨vH, hvH⟩
    rcases hqx_in with ⟨v₀, hv₀⟩
    -- Define the lifted subgraph `S` on `Option (Fin H.n)` (where `none` is `y`, `some v₀` is `x`,
    -- and `some v` (`v ≠ v₀`) lifts uniquely off `{x, y}`), with edges `Option (Fin H.m)`.
    let liftV : Option (Fin H.n) → Fin G.n := fun
      | none => y
      | some v =>
        if hv : v = v₀ then x
        else (hpre_off (f.toVertex v) (fun h ↦ hv (hfV (h.trans hv₀.symm)))).choose
    have hliftV_q : ∀ o : Option (Fin H.n), q (liftV o) = match o with
      | none => q x
      | some v => f.toVertex v := by
      intro o
      cases o with
      | none => exact hqx_eq.symm
      | some v =>
        dsimp only [liftV]
        split_ifs with hv
        · rw [hv, hv₀]
        · exact (hpre_off (f.toVertex v) (fun h ↦ hv (hfV (h.trans hv₀.symm)))).choose_spec.2.2
    have hliftV_inj : Function.Injective liftV := by
      intro o₁ o₂ h
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some v₂ =>
          dsimp only [liftV] at h
          split_ifs at h with hv2
          · exact (hxy h.symm).elim
          · have hne :=
              (hpre_off (f.toVertex v₂) (fun hq ↦ hv2 (hfV (hq.trans hv₀.symm)))).choose_spec.2.1
            exact (hne h.symm).elim
      | some v₁ =>
        cases o₂ with
        | none =>
          dsimp only [liftV] at h
          split_ifs at h with hv1
          · exact (hxy h).elim
          · have hne :=
              (hpre_off (f.toVertex v₁) (fun hq ↦ hv1 (hfV (hq.trans hv₀.symm)))).choose_spec.2.1
            exact (hne h).elim
        | some v₂ =>
          have hqeq : q (liftV (some v₁)) = q (liftV (some v₂)) := congrArg q h
          rw [hliftV_q (some v₁), hliftV_q (some v₂)] at hqeq
          exact congrArg some (hfV hqeq)
    let liftE : Option (Fin H.m) → Fin G.m := fun
      | none => e₀
      | some e => (f.toEdge e).1
    have hliftE_inj : Function.Injective liftE := by
      intro o₁ o₂ h
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some e₂ => exact ((f.toEdge e₂).2 h.symm).elim
      | some e₁ =>
        cases o₂ with
        | none => exact ((f.toEdge e₁).2 h).elim
        | some e₂ => exact congrArg some (hfE (Subtype.ext h))
    -- Construct `S` on `Option (Fin H.n)` and `Option (Fin H.m)` by pulling back `G.graph.ends`
    -- along `liftV` and `liftE`! First check endpoints of every `liftE o` lie in `range liftV`.
    have hlift_ends : ∀ o : Option (Fin H.m), ∃ a b : Option (Fin H.n),
        G.graph.ends (liftE o) = s(liftV a, liftV b) := by
      intro o
      cases o with
      | none => exact ⟨some v₀, none, by simp [liftE, liftV, hlink.ends_eq]⟩
      | some e =>
        rcases H.graph.exists_isLink e with ⟨a, b, hab⟩
        have hfe := f.map_ends e
        rw [Multigraph.contractEdge_ends, hab.ends_eq] at hfe
        change (G.graph.ends (f.toEdge e).1).map q = s(f.toVertex a, f.toVertex b) at hfe
        by_cases hey_e : e = eyH
        · -- `f.toEdge e = ey_sub`, so `G.graph.ends = s(y, z)` and one of `a, b` is `v₀`.
          have hgz : G.graph.ends (f.toEdge e).1 = s(y, z) := by
            rw [hey_e, heyH]; exact hlink_y.ends_eq
          rw [hgz] at hfe
          change s(q y, q z) = s(f.toVertex a, f.toVertex b) at hfe
          rw [← hqx_eq, ← hv₀] at hfe
          rcases Sym2.eq_iff.mp hfe with ⟨ha0, hzb⟩ | ⟨hb0, hza⟩
          · have hb_ne : b ≠ v₀ := fun hb0 ↦ by
              rw [hb0, hv₀] at hzb
              exact hzx (hq_inj_off z x hzx hzy hzb)
            have hlb : liftV (some b) = z := by
              have hq1 : q (liftV (some b)) = q z := (hliftV_q (some b)).trans hzb.symm
              exact hq_inj_off _ _ (by
                dsimp only [liftV]; simp only [hb_ne, ↓reduceDIte]
                exact (hpre_off (f.toVertex b)
                  (fun hq ↦ hb_ne (hfV (hq.trans hv₀.symm)))).choose_spec.1) (by
                dsimp only [liftV]; simp only [hb_ne, ↓reduceDIte]
                exact (hpre_off (f.toVertex b)
                  (fun hq ↦ hb_ne (hfV (hq.trans hv₀.symm)))).choose_spec.2.1) hq1
            exact ⟨none, some b, by
              rw [show liftE (some e) = e_y from by rw [hey_e]; exact congrArg Subtype.val heyH,
                hlink_y.ends_eq, hlb]⟩
          · have ha_ne : a ≠ v₀ := fun ha0 ↦ by
              rw [ha0, hv₀] at hza
              exact hzx (hq_inj_off z x hzx hzy hza)
            have hla : liftV (some a) = z := by
              have hq1 : q (liftV (some a)) = q z := (hliftV_q (some a)).trans hza.symm
              exact hq_inj_off _ _ (by
                dsimp only [liftV]; simp only [ha_ne, ↓reduceDIte]
                exact (hpre_off (f.toVertex a)
                  (fun hq ↦ ha_ne (hfV (hq.trans hv₀.symm)))).choose_spec.1) (by
                dsimp only [liftV]; simp only [ha_ne, ↓reduceDIte]
                exact (hpre_off (f.toVertex a)
                  (fun hq ↦ ha_ne (hfV (hq.trans hv₀.symm)))).choose_spec.2.1) hq1
            exact ⟨none, some a, by
              rw [show liftE (some e) = e_y from by rw [hey_e]; exact congrArg Subtype.val heyH,
                hlink_y.ends_eq, hla]⟩
        · -- `e ≠ eyH`, so `(f.toEdge e).1 ≠ e_y` and `≠ e₀`, hence NOT incident to `y`!
          have hne_ey : (f.toEdge e).1 ≠ e_y := fun h ↦
            hey_e (hfE (Subtype.ext (h.trans (congrArg Subtype.val heyH).symm)))
          have hnot_y : ¬ G.graph.Inc (f.toEdge e).1 y := fun hy ↦
            (hinc_y _ hy).elim (f.toEdge e).2 hne_ey
          rcases G.graph.exists_isLink (f.toEdge e).1 with ⟨p₁, p₂, hp⟩
          have hp1y : p₁ ≠ y := fun h ↦ hnot_y ((G.graph.inc_iff).mpr (h ▸ hp.left_mem))
          have hp2y : p₂ ≠ y := fun h ↦ hnot_y ((G.graph.inc_iff).mpr (h ▸ hp.right_mem))
          have hq_lift_eq : ∀ (uG : Fin G.n) (vH : Fin H.n), uG ≠ y → q uG = f.toVertex vH →
              liftV (some vH) = uG := by
            intro uG vH huy hqu
            by_cases hux : uG = x
            · rw [hux] at hqu ⊢
              have hv_eq : vH = v₀ := hfV (hqu.symm.trans hv₀.symm)
              simp [liftV, hv_eq]
            · have hq1 : q (liftV (some vH)) = q uG := by rw [hliftV_q (some vH), hqu]
              exact (hq_inj_off uG _ hux huy hq1.symm).symm
          rw [hp.ends_eq] at hfe
          change s(q p₁, q p₂) = s(f.toVertex a, f.toVertex b) at hfe
          rcases Sym2.eq_iff.mp hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨some a, some b, by
              rw [show liftE (some e) = (f.toEdge e).1 from rfl, hp.ends_eq,
                hq_lift_eq p₁ a hp1y h1, hq_lift_eq p₂ b hp2y h2]⟩
          · exact ⟨some b, some a, by
              rw [show liftE (some e) = (f.toEdge e).1 from rfl, hp.ends_eq,
                hq_lift_eq p₁ b hp1y h1, hq_lift_eq p₂ a hp2y h2]⟩
    choose eA eB heAB using hlift_ends
    let S0 : Multigraph (Option (Fin H.n)) (Option (Fin H.m)) := ⟨fun o ↦ s(eA o, eB o)⟩
    let hS0_sub : Multigraph.Hom S0 G.graph :=
      ⟨liftV, liftE, fun o ↦ by
        change G.graph.ends (liftE o) = (s(eA o, eB o)).map liftV
        exact heAB o⟩
    have hS0_loop : S0.IsLoopless := by
      rw [Multigraph.isLoopless_iff]
      intro o hdiag
      change (s(eA o, eB o)).IsDiag at hdiag
      rw [Sym2.mk_isDiag_iff] at hdiag
      have hGdiag : (G.graph.ends (liftE o)).IsDiag := by
        rw [heAB o, hdiag]; exact Sym2.mk_isDiag_iff.mpr rfl
      exact (Multigraph.isLoopless_iff _).mp G.loopless (liftE o) hGdiag
    -- Package `S0` as a `FinMultigraph` `S` with isomorphism `isoS : S0 ≃ S`.
    obtain ⟨S, isoS⟩ := toFinMultigraph S0 hS0_loop
    have hSG : IsMultigraphSubgraph S.graph G.graph :=
      (isMultigraphSubgraph_of_iso isoS.symm).trans
        (isMultigraphSubgraph_iff.mpr ⟨hS0_sub, hliftV_inj, hliftE_inj⟩)
    -- Verify `S0` has `vdeg = edeg = 2` at `some v₀` and `none`, and contracting `none` gives `H`!
    have hlink_S0 : S0.IsLink none (some v₀) none := by
      rw [Multigraph.isLink_iff]
      apply Sym2.map.injective hliftV_inj
      change s(liftV (eA none), liftV (eB none)) = s(liftV (some v₀), liftV none)
      rw [← heAB none]
      simp [liftE, liftV, hlink.ends_eq]
    have hS0_inc_x : ∀ o : Option (Fin H.m), S0.Inc o (some v₀) ↔ o = none ∨ o = some exH := by
      intro o
      rw [Multigraph.inc_iff]
      constructor
      · intro ho
        have hGx : G.graph.Inc (liftE o) x := by
          rw [Multigraph.inc_iff, heAB o]
          have : liftV (some v₀) ∈ (s(eA o, eB o)).map liftV :=
            Sym2.mem_map.mpr ⟨some v₀, ho, rfl⟩
          simpa [liftV] using this
        rcases hinc_x (liftE o) hGx with h0 | hx
        · left; exact hliftE_inj h0
        · right; exact hliftE_inj (hx.trans (congrArg Subtype.val hexH).symm)
      · rintro (rfl | rfl)
        · exact hlink_S0.left_mem
        · have hGx : x ∈ G.graph.ends (liftE (some exH)) := by
            rw [show liftE (some exH) = e_x from congrArg Subtype.val hexH]
            exact hlink_x.left_mem
          have hGx' : liftV (some v₀) ∈ (s(eA (some exH), eB (some exH))).map liftV := by
            change liftV (some v₀) ∈ s(liftV (eA (some exH)), liftV (eB (some exH)))
            rw [← heAB (some exH)]; simpa [liftV] using hGx
          rcases Sym2.mem_map.mp hGx' with ⟨u, hu, huv⟩
          have hu_eq : u = some v₀ := hliftV_inj huv
          change some v₀ ∈ s(eA (some exH), eB (some exH))
          exact hu_eq ▸ hu
    have hS0_inc_y : ∀ o : Option (Fin H.m), S0.Inc o none ↔ o = none ∨ o = some eyH := by
      intro o
      rw [Multigraph.inc_iff]
      constructor
      · intro ho
        have hGy : G.graph.Inc (liftE o) y := by
          rw [Multigraph.inc_iff, heAB o]
          have : liftV none ∈ (s(eA o, eB o)).map liftV := Sym2.mem_map.mpr ⟨none, ho, rfl⟩
          simpa [liftV] using this
        rcases hinc_y (liftE o) hGy with h0 | hy
        · left; exact hliftE_inj h0
        · right; exact hliftE_inj (hy.trans (congrArg Subtype.val heyH).symm)
      · rintro (rfl | rfl)
        · exact hlink_S0.right_mem
        · have hGy : y ∈ G.graph.ends (liftE (some eyH)) := by
            rw [show liftE (some eyH) = e_y from congrArg Subtype.val heyH]
            exact hlink_y.left_mem
          have hGy' : liftV none ∈ (s(eA (some eyH), eB (some eyH))).map liftV := by
            change liftV none ∈ s(liftV (eA (some eyH)), liftV (eB (some eyH)))
            rw [← heAB (some eyH)]; simpa [liftV] using hGy
          rcases Sym2.mem_map.mp hGy' with ⟨u, hu, huv⟩
          have hu_eq : u = none := hliftV_inj huv
          change none ∈ s(eA (some eyH), eB (some eyH))
          exact hu_eq ▸ hu
    have hedeg_x : edeg S0 (some v₀) = 2 := by
      have hset : {o : Option (Fin H.m) | S0.Inc o (some v₀)} = {none, some exH} := by
        ext o; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact hS0_inc_x o
      rw [edeg_eq, hset, Set.ncard_pair (by simp)]
    have hedeg_y : edeg S0 none = 2 := by
      have hset : {o : Option (Fin H.m) | S0.Inc o none} = {none, some eyH} := by
        ext o; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact hS0_inc_y o
      rw [edeg_eq, hset, Set.ncard_pair (by simp)]
    have hvdeg_x : vdeg S0 (some v₀) = 2 := by
      refine le_antisymm ((vdeg_le_edeg S0 (some v₀)).trans hedeg_x.le) ?_
      -- Neighbors `none` (via `none`) and the other endpoint of `some exH` (maps to `w ≠ y`).
      have hex_inc : S0.Inc (some exH) (some v₀) := (hS0_inc_x (some exH)).mpr (Or.inr rfl)
      rcases S0.inc_iff_exists_isLink.mp hex_inc with ⟨wS, hwS⟩
      have hwS_ne_y : wS ≠ none := by
        intro h
        have h1 : G.graph.ends e_x = s(x, y) := by
          have := hS0_sub.map_ends (some exH)
          rw [hwS.ends_eq, h] at this
          simpa [hS0_sub, liftE, liftV, congrArg Subtype.val hexH] using this
        have : s(x, w) = s(x, y) := hlink_x.ends_eq.symm.trans h1
        exact hwy (Sym2.congr_right.mp this)
      have hpair_sub :
          ({none, wS} : Set (Option (Fin H.n))) ⊆ S0.toSimpleGraph.neighborSet (some v₀) := by
        intro u hu
        rw [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        rcases hu with rfl | rfl
        · exact ⟨by simp, none, hlink_S0.ends_eq⟩
        · exact ⟨hS0_loop.ne_of_isLink hwS, some exH, hwS.ends_eq⟩
      rw [vdeg_eq, ← Set.ncard_pair hwS_ne_y.symm]
      exact Set.ncard_le_ncard hpair_sub (Set.toFinite _)
    have hvdeg_y : vdeg S0 none = 2 := by
      refine le_antisymm ((vdeg_le_edeg S0 none).trans hedeg_y.le) ?_
      have hey_inc : S0.Inc (some eyH) none := (hS0_inc_y (some eyH)).mpr (Or.inr rfl)
      rcases S0.inc_iff_exists_isLink.mp hey_inc with ⟨zS, hzS⟩
      have hzS_ne_x : zS ≠ some v₀ := by
        intro h
        have h1 : G.graph.ends e_y = s(y, x) := by
          have := hS0_sub.map_ends (some eyH)
          rw [hzS.ends_eq, h] at this
          simpa [hS0_sub, liftE, liftV, congrArg Subtype.val heyH] using this
        have : s(y, z) = s(y, x) := hlink_y.ends_eq.symm.trans h1
        exact hzx (Sym2.congr_right.mp this)
      have hpair_sub :
          ({some v₀, zS} : Set (Option (Fin H.n))) ⊆ S0.toSimpleGraph.neighborSet none := by
        intro u hu
        rw [SimpleGraph.mem_neighborSet, Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
        rcases hu with rfl | rfl
        · exact ⟨by simp, none, hlink_S0.symm.ends_eq⟩
        · exact ⟨hS0_loop.ne_of_isLink hzS, some eyH, hzS.ends_eq⟩
      rw [vdeg_eq, ← Set.ncard_pair hzS_ne_x.symm]
      exact Set.ncard_le_ncard hpair_sub (Set.toFinite _)
    -- Build explicit isomorphism `(S0.contractEdge none) ≃ H.graph`!
    let collapse : Option (Fin H.n) → Fin H.n := fun
      | none => v₀
      | some v => v
    have hcoll_rel : ∀ a b : Option (Fin H.n),
        (S0.contractSetoid none).r a b ↔ collapse a = collapse b := by
      intro a b
      rw [Multigraph.contractSetoid_rel, hlink_S0.ends_eq]
      cases a with
      | none =>
        cases b with
        | none => simp [collapse]
        | some v => simp [collapse, eq_comm]
      | some u =>
        cases b with
        | none => simp [collapse, eq_comm]
        | some v => simp [collapse]
    let vMap : Quotient (S0.contractSetoid none) → Fin H.n :=
      Quotient.lift collapse (fun _ _ h ↦ (hcoll_rel _ _).mp h)
    let vEquiv : Quotient (S0.contractSetoid none) ≃ Fin H.n :=
      ⟨vMap, fun v ↦ Quotient.mk _ (some v),
        fun c ↦ by
          obtain ⟨a, rfl⟩ := Quotient.exists_rep c
          exact Quotient.sound ((hcoll_rel _ _).mpr (by cases a <;> rfl)),
        fun v ↦ rfl⟩
    let eEquiv : {o : Option (Fin H.m) // o ≠ none} ≃ Fin H.m :=
      ⟨fun o ↦ Option.get o.1 (Option.isSome_iff_ne_none.mpr o.2),
       fun e ↦ ⟨some e, by simp⟩,
       fun ⟨o, ho⟩ ↦ by cases o with | none => exact (ho rfl).elim | some e => rfl,
       fun _ ↦ rfl⟩
    have hiso_S0H : Multigraph.Iso (S0.contractEdge none) H.graph := by
      refine ⟨vEquiv, eEquiv, fun ⟨o, ho⟩ ↦ ?_⟩
      cases o with
      | none => exact (ho rfl).elim
      | some e =>
        rw [Multigraph.contractEdge_ends]
        change H.graph.ends e = ((S0.ends (some e)).map (Quotient.mk _)).map vEquiv
        rw [Sym2.map_map]
        apply Sym2.map.injective hfV
        rw [Sym2.map_map]
        have hcomp_eq :
            f.toVertex ∘ (vEquiv ∘ Quotient.mk (S0.contractSetoid none)) = q ∘ liftV := by
          funext a
          cases a with
          | none =>
            change f.toVertex v₀ = q (liftV none)
            rw [hv₀, hliftV_q none]
          | some v =>
            change f.toVertex v = q (liftV (some v))
            exact (hliftV_q (some v)).symm
        rw [hcomp_eq, ← Sym2.map_map]
        have h1 : (S0.ends (some e)).map liftV = G.graph.ends (f.toEdge e).1 := (heAB (some e)).symm
        rw [h1]
        have h2 := (f.map_ends e).symm
        rw [Multigraph.contractEdge_ends] at h2
        exact h2
    -- Transport `S0.contractEdge none` along `isoS` to `S.graph.contractEdge _`.
    let qS : Quotient (S0.contractSetoid none) ≃
        Quotient (S.graph.contractSetoid (isoS.edgeEquiv none)) :=
      { toFun := Quotient.lift (fun a ↦ Quotient.mk _ (isoS.vertexEquiv a)) fun a b hab ↦ by
          apply Quotient.sound
          change (S0.contractSetoid none).r a b at hab
          change (S.graph.contractSetoid (isoS.edgeEquiv none)).r _ _
          rw [Multigraph.contractSetoid_rel] at hab ⊢
          rcases hab with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (by rw [isoS.map_ends none, h]; rfl)
        invFun := Quotient.lift (fun a ↦ Quotient.mk _ (isoS.vertexEquiv.symm a)) fun a b hab ↦ by
          apply Quotient.sound
          change (S.graph.contractSetoid (isoS.edgeEquiv none)).r a b at hab
          change (S0.contractSetoid none).r _ _
          rw [Multigraph.contractSetoid_rel] at hab ⊢
          rcases hab with rfl | h
          · exact Or.inl rfl
          · right
            apply Sym2.map.injective isoS.vertexEquiv.injective
            rw [← isoS.map_ends none, h]; simp
        left_inv := fun c ↦ by obtain ⟨a, rfl⟩ := Quotient.exists_rep c; simp
        right_inv := fun c ↦ by obtain ⟨a, rfl⟩ := Quotient.exists_rep c; simp }
    let eS : {o : Option (Fin H.m) // o ≠ none} ≃ {e : Fin S.m // e ≠ isoS.edgeEquiv none} :=
      { toFun := fun o ↦ ⟨isoS.edgeEquiv o.1, isoS.edgeEquiv.injective.ne o.2⟩
        invFun := fun e ↦ ⟨isoS.edgeEquiv.symm e.1, fun h ↦
          e.2 (isoS.edgeEquiv.symm.injective (h.trans (isoS.edgeEquiv.symm_apply_apply none).symm))⟩
        left_inv := fun o ↦ Subtype.ext (isoS.edgeEquiv.symm_apply_apply o.1)
        right_inv := fun e ↦ Subtype.ext (isoS.edgeEquiv.apply_symm_apply e.1) }
    have hiso_contract : Multigraph.Iso (S.graph.contractEdge (isoS.edgeEquiv none)) H.graph := by
      refine Multigraph.Iso.trans ?_ hiso_S0H
      refine ⟨qS.symm, eS.symm, fun ⟨e, he⟩ ↦ ?_⟩
      rw [Multigraph.contractEdge_ends, Multigraph.contractEdge_ends]
      change (S0.ends (isoS.edgeEquiv.symm e)).map (Quotient.mk _) =
        ((S.graph.ends e).map (Quotient.mk _)).map qS.symm
      rw [Sym2.map_map]
      have h1 : S.graph.ends e = (S0.ends (isoS.edgeEquiv.symm e)).map isoS.vertexEquiv := by
        simpa using isoS.map_ends (isoS.edgeEquiv.symm e)
      rw [h1, Sym2.map_map]
      congr 1; funext a; simp [qS]
    have hstepS : WeakContractStep S H :=
      weakContractStep_iff.mpr ⟨isoS.edgeEquiv none, isoS.vertexEquiv (some v₀),
        isoS.vertexEquiv none,
        (S.graph.isLink_iff).mpr (by rw [isoS.map_ends none, hlink_S0.ends_eq]; rfl),
        (iso_vdeg_eq isoS (some v₀)).trans hvdeg_x,
        (iso_edeg_eq isoS (some v₀)).trans hedeg_x,
        (iso_vdeg_eq isoS none).trans hvdeg_y,
        (iso_edeg_eq isoS none).trans hedeg_y,
        ⟨hiso_contract⟩⟩
    exact weakTopMinor_iff.mpr ⟨S, hSG, WeakContractStar.step hstepS
      (WeakContractStar.of_iso (Multigraph.Iso.refl H.graph))⟩
  · -- Case A/C: at least one of `ex_sub, ey_sub` is NOT in `Set.range f.toEdge`!
    -- Map `q x` to `y` if `ex_sub ∉ range f.toEdge`, or to `x` if `ey_sub ∉ range f.toEdge`!
    have hnot : ex_sub ∉ Set.range f.toEdge ∨ ey_sub ∉ Set.range f.toEdge :=
      not_and_or.mp hboth
    have hsubHG : IsMultigraphSubgraph H.graph G.graph := by
      rcases hnot with hnox | hnoy
      · -- Map `q x ↦ y`, every other `c ≠ q x` to its unique preimage off `{x, y}`!
        let liftV : Fin H.n → Fin G.n := fun v ↦
          if h : f.toVertex v = q x then y else (hpre_off (f.toVertex v) h).choose
        have hlift_q : ∀ v : Fin H.n, q (liftV v) = f.toVertex v := fun v ↦ by
          dsimp only [liftV]; split_ifs with h
          · exact hqx_eq.symm.trans h.symm
          · exact (hpre_off (f.toVertex v) h).choose_spec.2.2
        have hlift_inj : Function.Injective liftV := fun v₁ v₂ heq ↦
          hfV ((hlift_q v₁).symm.trans (congrArg q heq |>.trans (hlift_q v₂)))
        refine isMultigraphSubgraph_iff.mpr ⟨⟨liftV, fun e ↦ (f.toEdge e).1, fun e ↦ ?_⟩,
          hlift_inj, fun e₁ e₂ h ↦ hfE (Subtype.ext h)⟩
        have hne_ex : (f.toEdge e).1 ≠ e_x := fun h ↦ hnox ⟨e, Subtype.ext h⟩
        have hnot_x : ¬ G.graph.Inc (f.toEdge e).1 x := fun hx ↦
          (hinc_x _ hx).elim (f.toEdge e).2 hne_ex
        rcases G.graph.exists_isLink (f.toEdge e).1 with ⟨p₁, p₂, hp⟩
        rcases H.graph.exists_isLink e with ⟨a, b, hab⟩
        have hp1x : p₁ ≠ x := fun h ↦ hnot_x ((G.graph.inc_iff).mpr (h ▸ hp.left_mem))
        have hp2x : p₂ ≠ x := fun h ↦ hnot_x ((G.graph.inc_iff).mpr (h ▸ hp.right_mem))
        have hfe := f.map_ends e
        rw [Multigraph.contractEdge_ends, hp.ends_eq, hab.ends_eq] at hfe
        change s(q p₁, q p₂) = s(f.toVertex a, f.toVertex b) at hfe
        have hmatch : ∀ (uG : Fin G.n) (vH : Fin H.n), uG ≠ x → q uG = f.toVertex vH →
            liftV vH = uG := by
          intro uG vH hux hqu
          by_cases huy : uG = y
          · subst huy
            dsimp only [liftV]
            have hqeq : f.toVertex vH = q x := hqu.symm.trans hqx_eq.symm
            simp [hqeq]
          · have hqne : f.toVertex vH ≠ q x := fun h ↦ hux (hq_inj_off uG x hux huy (hqu.trans h))
            dsimp only [liftV]; simp only [hqne, ↓reduceDIte]
            exact (hq_inj_off uG _ hux huy (hqu.trans (hpre_off _ hqne).choose_spec.2.2.symm)).symm
        rw [hp.ends_eq, hab.ends_eq]
        change s(p₁, p₂) = s(liftV a, liftV b)
        rcases Sym2.eq_iff.mp hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hmatch p₁ a hp1x h1, hmatch p₂ b hp2x h2]
        · rw [hmatch p₁ b hp1x h1, hmatch p₂ a hp2x h2, Sym2.eq_swap]
      · -- Map `q x ↦ x`, every other `c ≠ q x` to its unique preimage off `{x, y}`!
        let liftV : Fin H.n → Fin G.n := fun v ↦
          if h : f.toVertex v = q x then x else (hpre_off (f.toVertex v) h).choose
        have hlift_q : ∀ v : Fin H.n, q (liftV v) = f.toVertex v := fun v ↦ by
          dsimp only [liftV]; split_ifs with h
          · exact h.symm
          · exact (hpre_off (f.toVertex v) h).choose_spec.2.2
        have hlift_inj : Function.Injective liftV := fun v₁ v₂ heq ↦
          hfV ((hlift_q v₁).symm.trans (congrArg q heq |>.trans (hlift_q v₂)))
        refine isMultigraphSubgraph_iff.mpr ⟨⟨liftV, fun e ↦ (f.toEdge e).1, fun e ↦ ?_⟩,
          hlift_inj, fun e₁ e₂ h ↦ hfE (Subtype.ext h)⟩
        have hne_ey : (f.toEdge e).1 ≠ e_y := fun h ↦ hnoy ⟨e, Subtype.ext h⟩
        have hnot_y : ¬ G.graph.Inc (f.toEdge e).1 y := fun hy ↦
          (hinc_y _ hy).elim (f.toEdge e).2 hne_ey
        rcases G.graph.exists_isLink (f.toEdge e).1 with ⟨p₁, p₂, hp⟩
        rcases H.graph.exists_isLink e with ⟨a, b, hab⟩
        have hp1y : p₁ ≠ y := fun h ↦ hnot_y ((G.graph.inc_iff).mpr (h ▸ hp.left_mem))
        have hp2y : p₂ ≠ y := fun h ↦ hnot_y ((G.graph.inc_iff).mpr (h ▸ hp.right_mem))
        have hfe := f.map_ends e
        rw [Multigraph.contractEdge_ends, hp.ends_eq, hab.ends_eq] at hfe
        change s(q p₁, q p₂) = s(f.toVertex a, f.toVertex b) at hfe
        have hmatch : ∀ (uG : Fin G.n) (vH : Fin H.n), uG ≠ y → q uG = f.toVertex vH →
            liftV vH = uG := by
          intro uG vH huy hqu
          by_cases hux : uG = x
          · rw [hux] at hqu ⊢
            dsimp only [liftV]
            have hqeq : f.toVertex vH = q x := hqu.symm
            simp [hqeq]
          · have hqne : f.toVertex vH ≠ q x := fun h ↦ hux (hq_inj_off uG x hux huy (hqu.trans h))
            dsimp only [liftV]; simp only [hqne, ↓reduceDIte]
            exact (hq_inj_off uG _ hux huy (hqu.trans (hpre_off _ hqne).choose_spec.2.2.symm)).symm
        rw [hp.ends_eq, hab.ends_eq]
        change s(p₁, p₂) = s(liftV a, liftV b)
        rcases Sym2.eq_iff.mp hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hmatch p₁ a hp1y h1, hmatch p₂ b hp2y h2]
        · rw [hmatch p₁ b hp1y h1, hmatch p₂ a hp2y h2, Sym2.eq_swap]
    exact weakTopMinor_iff.mpr ⟨H, hsubHG, WeakContractStar.of_iso (Multigraph.Iso.refl H.graph)⟩

/-- `WeakContractStar` is transitive. -/
theorem WeakContractStar.trans {A B C : FinMultigraph}
    (h1 : WeakContractStar A B) (h2 : WeakContractStar B C) : WeakContractStar A C := by
  induction h1 with
  | @of_iso A B e =>
    cases h2 with
    | of_iso e' => exact WeakContractStar.of_iso (e.trans e')
    | step hstep hrest =>
      rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoM⟩⟩
      let e₀' := e.edgeEquiv.symm e₀
      let x' := e.vertexEquiv.symm x
      let y' := e.vertexEquiv.symm y
      have hlink' : A.graph.IsLink e₀' x' y' := by
        rw [Multigraph.isLink_iff]
        apply Sym2.map.injective e.vertexEquiv.injective
        rw [← e.map_ends e₀']
        change B.graph.ends (e.edgeEquiv (e.edgeEquiv.symm e₀)) =
          s(e.vertexEquiv (e.vertexEquiv.symm x), e.vertexEquiv (e.vertexEquiv.symm y))
        simp [hlink.ends_eq]
      have hiso : Multigraph.Iso (A.graph.contractEdge e₀') (B.graph.contractEdge e₀) := by
        let qE : Quotient (A.graph.contractSetoid e₀') ≃ Quotient (B.graph.contractSetoid e₀) :=
          { toFun := Quotient.lift (fun a ↦ Quotient.mk _ (e.vertexEquiv a)) fun a b hab ↦ by
              apply Quotient.sound
              change (A.graph.contractSetoid e₀').r a b at hab
              change (B.graph.contractSetoid e₀).r _ _
              rw [Multigraph.contractSetoid_rel] at hab ⊢
              rcases hab with rfl | h
              · exact Or.inl rfl
              · right
                have h1 := congrArg (Sym2.map e.vertexEquiv) h
                rw [← e.map_ends e₀'] at h1
                simpa [e₀'] using h1
            invFun := Quotient.lift (fun a ↦ Quotient.mk _ (e.vertexEquiv.symm a)) fun a b hab ↦ by
              apply Quotient.sound
              change (B.graph.contractSetoid e₀).r a b at hab
              change (A.graph.contractSetoid e₀').r _ _
              rw [Multigraph.contractSetoid_rel] at hab ⊢
              rcases hab with rfl | h
              · exact Or.inl rfl
              · right; apply Sym2.map.injective e.vertexEquiv.injective
                rw [← e.map_ends e₀']
                simpa [e₀'] using h
            left_inv := fun c ↦ by obtain ⟨a, rfl⟩ := Quotient.exists_rep c; simp
            right_inv := fun c ↦ by obtain ⟨a, rfl⟩ := Quotient.exists_rep c; simp }
        let eE : {f : Fin A.m // f ≠ e₀'} ≃ {f : Fin B.m // f ≠ e₀} :=
          { toFun := fun f ↦ ⟨e.edgeEquiv f.1,
              fun h ↦ f.2 (e.edgeEquiv.injective (by simpa [e₀'] using h))⟩
            invFun := fun f ↦ ⟨e.edgeEquiv.symm f.1, fun h ↦ f.2 (e.edgeEquiv.symm.injective h)⟩
            left_inv := fun f ↦ Subtype.ext (e.edgeEquiv.symm_apply_apply f.1)
            right_inv := fun f ↦ Subtype.ext (e.edgeEquiv.apply_symm_apply f.1) }
        exact ⟨qE, eE, fun f ↦ by
          rw [Multigraph.contractEdge_ends, Multigraph.contractEdge_ends]
          change (B.graph.ends (e.edgeEquiv f.1)).map (Quotient.mk _) =
            ((A.graph.ends f.1).map (Quotient.mk _)).map qE
          rw [e.map_ends f.1, Sym2.map_map, Sym2.map_map]; rfl⟩
      have hstepA : WeakContractStep A _ :=
        weakContractStep_iff.mpr ⟨e₀', x', y', hlink',
          by
            have h := iso_vdeg_eq e x'
            rw [show e.vertexEquiv x' = x from e.vertexEquiv.apply_symm_apply x] at h
            exact h.symm.trans hvx,
          by
            have h := iso_edeg_eq e x'
            rw [show e.vertexEquiv x' = x from e.vertexEquiv.apply_symm_apply x] at h
            exact h.symm.trans hex,
          by
            have h := iso_vdeg_eq e y'
            rw [show e.vertexEquiv y' = y from e.vertexEquiv.apply_symm_apply y] at h
            exact h.symm.trans hvy,
          by
            have h := iso_edeg_eq e y'
            rw [show e.vertexEquiv y' = y from e.vertexEquiv.apply_symm_apply y] at h
            exact h.symm.trans hey,
          ⟨hiso.trans isoM⟩⟩
      exact WeakContractStar.step hstepA hrest
  | step hstep _ ih => exact WeakContractStar.step hstep (ih h2)

/-- Subgraph embeddings commute past arbitrary sequences of deg-`(2, 2)` contractions. -/
private lemma subgraph_of_weakContractStar {G M H : FinMultigraph}
    (hstar : WeakContractStar G M) (hsub : IsMultigraphSubgraph H.graph M.graph) :
    WeakTopMinor H G := by
  induction hstar generalizing H with
  | of_iso e =>
    exact weakTopMinor_iff.mpr ⟨H, hsub.trans (isMultigraphSubgraph_of_iso e.symm),
      WeakContractStar.of_iso (Multigraph.Iso.refl H.graph)⟩
  | step hstep _ ih =>
    rcases weakTopMinor_iff.mp (ih hsub) with ⟨S₁, hsub₁, hstar₁⟩
    rcases weakTopMinor_iff.mp (subgraph_of_weakContractStep hstep hsub₁) with ⟨S₂, hsub₂, hstar₂⟩
    exact weakTopMinor_iff.mpr ⟨S₂, hsub₂, hstar₂.trans hstar₁⟩

/-- `WeakTopMinor` is reflexive. -/
theorem WeakTopMinor.refl (G : FinMultigraph) : WeakTopMinor G G :=
  weakTopMinor_iff.mpr ⟨G, isMultigraphSubgraph_refl G.graph,
    WeakContractStar.of_iso (Multigraph.Iso.refl G.graph)⟩

/-- `WeakTopMinor` is transitive. -/
theorem WeakTopMinor.trans {A B C : FinMultigraph}
    (h1 : WeakTopMinor A B) (h2 : WeakTopMinor B C) : WeakTopMinor A C := by
  rcases weakTopMinor_iff.mp h1 with ⟨S₁, hsub₁, hstar₁⟩
  rcases weakTopMinor_iff.mp h2 with ⟨S₂, hsub₂, hstar₂⟩
  rcases weakTopMinor_iff.mp (subgraph_of_weakContractStar hstar₂ hsub₁) with ⟨S₃, hsub₃, hstar₃⟩
  exact weakTopMinor_iff.mpr ⟨S₃, hsub₃.trans hsub₂, hstar₃.trans hstar₁⟩

/-- Every subgraph embedding is a weak topological minor. -/
theorem WeakTopMinor.of_subgraph {H G : FinMultigraph}
    (h : IsMultigraphSubgraph H.graph G.graph) : WeakTopMinor H G :=
  weakTopMinor_iff.mpr ⟨H, h, WeakContractStar.of_iso (Multigraph.Iso.refl H.graph)⟩

/-- Every single deg-`(2, 2)` contraction is a weak topological minor. -/
theorem WeakTopMinor.of_contractStep {G H : FinMultigraph}
    (h : WeakContractStep G H) : WeakTopMinor H G :=
  weakTopMinor_iff.mpr ⟨G, isMultigraphSubgraph_refl G.graph,
    WeakContractStar.step h (WeakContractStar.of_iso (Multigraph.Iso.refl H.graph))⟩

/-- Isomorphic multigraphs are mutual weak topological minors. -/
theorem WeakTopMinor.of_iso {H G : FinMultigraph} (e : Multigraph.Iso H.graph G.graph) :
    WeakTopMinor H G :=
  WeakTopMinor.of_subgraph (isMultigraphSubgraph_of_iso e)

/-- Vertex and edge counts never increase under `WeakTopMinor`; proper weak topological minors
strictly decrease `n + m`. -/
theorem WeakTopMinor.counts_le {H G : FinMultigraph} (h : WeakTopMinor H G) :
    H.n ≤ G.n ∧ H.m ≤ G.m := by
  have hstar_le : ∀ {A B : FinMultigraph}, WeakContractStar A B → B.n ≤ A.n ∧ B.m ≤ A.m := by
    intro A B hstar
    induction hstar with
    | of_iso e =>
      exact ⟨le_of_eq (by simpa using Fintype.card_congr e.vertexEquiv.symm),
             le_of_eq (by simpa using Fintype.card_congr e.edgeEquiv.symm)⟩
    | @step A M B hstep _ ih =>
      rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, _, _, _, _, ⟨isoM⟩⟩
      have hxy : x ≠ y := A.loopless.ne_of_isLink hlink
      have hM_m : M.m + 1 = A.m := by
        have h1 := Fintype.card_congr isoM.edgeEquiv
        have h2 := A.graph.contractEdge_card_edges e₀
        simp only [Fintype.card_fin] at h1 h2
        omega
      have hM_n : M.n ≤ A.n := by
        have h1 : Nat.card (Quotient (A.graph.contractSetoid e₀)) = M.n := by
          simpa using Nat.card_congr isoM.vertexEquiv
        rw [← h1]
        have h2 := Nat.card_le_card_of_surjective
          (Quotient.mk (A.graph.contractSetoid e₀)) Quotient.exists_rep
        simpa using h2
      omega
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hstar⟩
  have h1 := hsub.le_counts
  have h2 := hstar_le hstar
  omega

/-- A proper weak topological minor strictly decreases `n + m`. -/
theorem WeakTopMinor.strict_counts_of_not_iso {H G : FinMultigraph} (h : WeakTopMinor H G)
    (hne : ¬ Nonempty (Multigraph.Iso H.graph G.graph)) : H.n + H.m < G.n + G.m := by
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hstar⟩
  cases hstar with
  | of_iso e =>
    have hc := hsub.le_counts
    have hSn : S.n = H.n := by simpa using Fintype.card_congr e.vertexEquiv
    have hSm : S.m = H.m := by simpa using Fintype.card_congr e.edgeEquiv
    by_contra hnot
    have hn_eq : S.n = G.n := by omega
    have hm_eq : S.m = G.m := by omega
    obtain ⟨isoSG⟩ := nonempty_iso_of_isMultigraphSubgraph_of_card_eq hsub
      (by simpa using hn_eq) (by simpa using hm_eq)
    exact hne ⟨e.symm.trans isoSG⟩
  | @step S M H hstep hrest =>
    rcases weakContractStep_iff.mp hstep with ⟨e₀, _, _, _, _, _, _, _, ⟨isoM⟩⟩
    have hM_m : M.m + 1 = S.m := by
      have h1 := Fintype.card_congr isoM.edgeEquiv
      have h2 := S.graph.contractEdge_card_edges e₀
      simp only [Fintype.card_fin] at h1 h2
      omega
    have hM_n : M.n ≤ S.n := by
      have h1 : Nat.card (Quotient (S.graph.contractSetoid e₀)) = M.n := by
        simpa using Nat.card_congr isoM.vertexEquiv
      rw [← h1]
      have h2 := Nat.card_le_card_of_surjective
        (Quotient.mk (S.graph.contractSetoid e₀)) Quotient.exists_rep
      simpa using h2
    have hHM := (weakTopMinor_iff.mpr ⟨M, isMultigraphSubgraph_refl M.graph, hrest⟩).counts_le
    have hSG := hsub.le_counts
    omega

end WeakContraction

/-! ### 3. Theorem 2: Edge-Treewidth Is Closed Under Weak Topological Minors -/

section Theorem2

/-- Single deg-`(2, 2)` contraction never increases edge-treewidth. -/
theorem etw_le_of_weakContractStep {G H : FinMultigraph} (h : WeakContractStep G H) :
    etw H.graph ≤ etw G.graph := by
  classical
  rcases weakContractStep_iff.mp h with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoH⟩⟩
  rw [iso_etw_eq isoH]
  rw [etw_le_iff, hasEtwLe_iff_hasTreeLayoutEtwLe]
  rcases hasTreeLayoutEtwLe_iff.mp (hasTreeLayoutEtwLe_etw G.graph) with ⟨m, T, r, τ, hTL, hlam⟩
  -- WLOG `τ x` is an ancestor of `τ y` (swap `x, y` if reversed).
  have hmain : ∀ (x y : Fin G.n), G.graph.IsLink e₀ x y →
      vdeg G.graph x = 2 → edeg G.graph x = 2 →
      vdeg G.graph y = 2 → edeg G.graph y = 2 →
      IsTreeAncestor T r (τ x) (τ y) →
      HasTreeLayoutEtwLe (G.graph.contractEdge e₀) (etw G.graph) := by
    intro x y hlink hvx hex hvy hey hanc_xy
    obtain ⟨e_x, e_y, w, z, hex_ne, hey_ne, hexy_ne, hxy, hwx, hwy, hzx, hzy,
      hlink_x, hlink_y, hinc_x, hinc_y⟩ := contractEdge_deg22_info hlink hvx hex hvy hey
    let q : Fin G.n → Quotient (G.graph.contractSetoid e₀) := Quotient.mk _
    -- Define `τ'` identifying `q y` with `q x` at tree node `τ x`.
    let τ' : Quotient (G.graph.contractSetoid e₀) → Fin m :=
      Quotient.lift (fun v ↦ if v = y then τ x else τ v) fun a b hab ↦ by
        change (G.graph.contractSetoid e₀).r a b at hab
        rw [Multigraph.contractSetoid_rel, hlink.ends_eq] at hab
        rcases hab with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hxy]
    have hτ'_q : ∀ v : Fin G.n, τ' (q v) = if v = y then τ x else τ v := fun _ ↦ rfl
    have hτ'_inj : Function.Injective τ' := by
      intro c₁ c₂ hceq
      obtain ⟨a, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨b, rfl⟩ := Quotient.exists_rep c₂
      change (if a = y then τ x else τ a) = (if b = y then τ x else τ b) at hceq
      by_cases ha : a = y <;> by_cases hb : b = y
      · rw [ha, hb]
      · simp only [ha, hb, ↓reduceIte] at hceq
        have hbx : b = x := hTL.injective hceq.symm
        rw [ha, hbx]
        exact Quotient.sound ((Multigraph.contractSetoid_rel G.graph e₀).mpr
          (Or.inr (by rw [hlink.ends_eq, Sym2.eq_swap])))
      · simp only [ha, hb, ↓reduceIte] at hceq
        have hax : a = x := hTL.injective hceq
        rw [hax, hb]
        exact Quotient.sound ((Multigraph.contractSetoid_rel G.graph e₀).mpr
          (Or.inr hlink.ends_eq))
      · simp only [ha, hb, ↓reduceIte] at hceq
        rw [hTL.injective hceq]
    refine hasTreeLayoutEtwLe_iff.mpr ⟨m, T, r, τ', ⟨hTL.isTree, hτ'_inj, ?_⟩, fun u ↦ ?_⟩
    · intro c₁ c₂ hadj
      rcases ((G.graph.contractEdge e₀).adj_iff).mp hadj with ⟨hne, ⟨e, he⟩, hlink_c⟩
      rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
      rw [Multigraph.contractEdge_ends, hab.ends_eq] at hlink_c
      change s(q a, q b) = s(c₁, c₂) at hlink_c
      -- Check comparability of `τ' (q a)` and `τ' (q b)`.
      suffices hcomp : IsTreeAncestor T r (τ' (q a)) (τ' (q b)) ∨
          IsTreeAncestor T r (τ' (q b)) (τ' (q a)) by
        rcases Sym2.eq_iff.mp hlink_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcomp
        · exact hcomp.symm
      by_cases hay : a = y
      · have hby : b ≠ y := by
          intro h; exact G.loopless.ne_of_isLink hab (hay.trans h.symm)
        simp only [hτ'_q, hay, hby, ↓reduceIte]
        have hadj_yb : G.graph.Adj y b :=
          (G.graph.adj_iff).mpr ⟨hby.symm, e, by rw [← hay]; exact hab.ends_eq⟩
        rcases hTL.adj_comparable hadj_yb with h_yb | h_by
        · exact Or.inl (isTreeAncestor_trans hTL.isTree hanc_xy h_yb)
        · exact isTreeAncestor_total_of_le hTL.isTree hanc_xy h_by
      · by_cases hby : b = y
        · simp only [hτ'_q, hay, hby, ↓reduceIte]
          have hadj_ay : G.graph.Adj a y :=
            (G.graph.adj_iff).mpr ⟨hay, e, by rw [← hby]; exact hab.ends_eq⟩
          rcases hTL.adj_comparable hadj_ay with h_ay | h_ya
          · exact isTreeAncestor_total_of_le hTL.isTree h_ay hanc_xy
          · exact Or.inr (isTreeAncestor_trans hTL.isTree hanc_xy h_ya)
        · simp only [hτ'_q, hay, hby, ↓reduceIte]
          exact hTL.adj_comparable
            ((G.graph.adj_iff).mpr ⟨G.loopless.ne_of_isLink hab, e, hab.ends_eq⟩)
    · -- Bound `lambdaE (G.graph.contractEdge e₀) T r τ' u ≤ lambdaE G.graph T r τ u`.
      rw [lambdaE_eq]
      let X' := treeSubtreeVerts T r τ' u
      let X := treeSubtreeVerts T r τ u
      have hmem_X' : ∀ v : Fin G.n, q v ∈ X' ↔ (if v = y then x ∈ X else v ∈ X) := by
        intro v
        rw [mem_treeSubtreeVerts_iff]
        change IsTreeAncestor T r u (if v = y then τ x else τ v) ↔ _
        split_ifs <;> exact mem_treeSubtreeVerts_iff.symm
      -- Map each cut edge `e` of `G.contractEdge e₀`: if `e.1 = e_y` and `e₀ ∈ edgeCut G X`,
      -- send it to `e₀`; otherwise send `e` to `e.1`.
      let φ : {e : Fin G.m // e ≠ e₀} → Fin G.m := fun e ↦
        if e.1 = e_y ∧ e₀ ∈ edgeCut G.graph X then e₀ else e.1
      have hcard : (edgeCut (G.graph.contractEdge e₀) X').ncard ≤ (edgeCut G.graph X).ncard := by
        refine Set.ncard_le_ncard_of_injOn φ ?_ ?_ (Set.toFinite _)
        · intro ⟨e, he⟩ hecut
          rcases mem_edgeCut_iff.mp hecut with ⟨c₁, hc₁, c₂, hc₂, hlink_c⟩
          rcases G.graph.exists_isLink e with ⟨a, b, hab⟩
          have heq_s : s(q a, q b) = s(c₁, c₂) := by
            have := hlink_c.ends_eq
            rw [Multigraph.contractEdge_ends, hab.ends_eq] at this
            exact this
          have hdiff : (q a ∈ X' ∧ q b ∉ X') ∨ (q b ∈ X' ∧ q a ∉ X') := by
            rcases Sym2.eq_iff.mp heq_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hc₁, hc₂⟩
            · exact Or.inr ⟨hc₁, hc₂⟩
          dsimp only [φ]
          by_cases hey_e : e = e_y
          · subst hey_e
            split_ifs with h0
            · exact h0.2
            · -- `e₀ ∉ edgeCut G X`, so `x ∈ X ↔ y ∈ X`; hence `e_y = {y, z} ∈ edgeCut G X`!
              have hxy_iff : x ∈ X ↔ y ∈ X := by
                constructor
                · intro hxX
                  by_contra hyX
                  exact h0 ⟨rfl, mem_edgeCut_iff.mpr ⟨x, hxX, y, hyX, hlink⟩⟩
                · intro hyX
                  by_contra hxX
                  exact h0 ⟨rfl, mem_edgeCut_iff.mpr ⟨y, hyX, x, hxX, hlink.symm⟩⟩
              have hpair : s(a, b) = s(y, z) := hab.ends_eq.symm.trans hlink_y.ends_eq
              have hdiff_yz : (q y ∈ X' ∧ q z ∉ X') ∨ (q z ∈ X' ∧ q y ∉ X') := by
                rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hdiff
                · exact hdiff.symm
              rw [hmem_X' y, hmem_X' z] at hdiff_yz
              simp only [↓reduceIte, hzy] at hdiff_yz
              rw [hxy_iff] at hdiff_yz
              rcases hdiff_yz with ⟨hyX, hzX⟩ | ⟨hzX, hyX⟩
              · exact mem_edgeCut_iff.mpr ⟨y, hyX, z, hzX, hlink_y⟩
              · exact mem_edgeCut_iff.mpr ⟨z, hzX, y, hyX, hlink_y.symm⟩
          · simp only [hey_e, false_and, ↓reduceIte]
            have hnot_y : ¬ G.graph.Inc e y := fun hy ↦ (hinc_y e hy).elim he hey_e
            have hay : a ≠ y := fun h ↦ hnot_y ((G.graph.inc_iff).mpr (h ▸ hab.left_mem))
            have hby : b ≠ y := fun h ↦ hnot_y ((G.graph.inc_iff).mpr (h ▸ hab.right_mem))
            rw [hmem_X' a, hmem_X' b] at hdiff
            simp only [hay, hby, ↓reduceIte] at hdiff
            rcases hdiff with ⟨haX, hbX⟩ | ⟨hbX, haX⟩
            · exact mem_edgeCut_iff.mpr ⟨a, haX, b, hbX, hab⟩
            · exact mem_edgeCut_iff.mpr ⟨b, hbX, a, haX, hab.symm⟩
        · intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq
          dsimp only [φ] at heq
          split_ifs at heq with h1 h2
          · exact Subtype.ext (h1.1.trans h2.1.symm)
          · exact (he₂ heq.symm).elim
          · exact (he₁ heq).elim
          · exact Subtype.ext heq
      exact hcard.trans ((lambdaE_eq G.graph T r τ u) ▸ hlam u)
  have hadj : G.graph.Adj x y :=
    (G.graph.adj_iff).mpr ⟨G.loopless.ne_of_isLink hlink, e₀, hlink.ends_eq⟩
  rcases hTL.adj_comparable hadj with h_xy | h_yx
  · exact hmain x y hlink hvx hex hvy hey h_xy
  · exact hmain y x hlink.symm hvy hey hvx hex h_yx

/-- **Theorem 2** (`arXiv:2112.07524`, Section 2): edge-treewidth is monotone under weak
topological minors (`H ≤_wtp G → etw(H) ≤ etw(G)`). -/
theorem etw_le_of_weakTopMinor {H G : FinMultigraph} (h : WeakTopMinor H G) :
    etw H.graph ≤ etw G.graph := by
  have hstar : ∀ {A B : FinMultigraph}, WeakContractStar A B → etw B.graph ≤ etw A.graph := by
    intro A B hs
    induction hs with
    | of_iso e => exact le_of_eq (iso_etw_eq e)
    | step hstep _ ih => exact ih.trans (etw_le_of_weakContractStep hstep)
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hs⟩
  exact (hstar hs).trans hsub.etw_le

/-- **Theorem 2 (class closure form)**: for every `k : ℕ`, `{G | etw G ≤ k}` is closed under weak
topological minors. -/
theorem isWeakTopMinorClosed_etw_le (k : ℕ) :
    IsWeakTopMinorClosed {G : FinMultigraph | etw G.graph ≤ k} :=
  isWeakTopMinorClosed_iff.mpr fun _ _ h hG ↦ (etw_le_of_weakTopMinor h).trans hG

end Theorem2

end Papers.arxiv_2112_07524

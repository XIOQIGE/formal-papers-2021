module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iztok Banič, Andrej Taranenko, "Span of a
   Graph: Keeping the Safety Distance", arXiv:2111.08980, https://arxiv.org/abs/2111.08980, DOI:
   https://doi.org/10.46298/dmtcs.9859. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Basic
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Preliminaries and Span Definitions for Graphs (`arXiv:2111.08980`)

This module formalizes Section 2 (preliminaries: subgraphs, vertex-deletion difference, connected
components, weak homomorphisms, surjective and edge-surjective weak homomorphisms, image graph
$f(G)$, restrictions, product projections, homomorphism distance $m_G(f,g)$, diameter and radius
upper bounds, and $\varepsilon_H(Z)$) and the definitions of Section 3 (strong, direct, and
Cartesian vertex and edge spans, aligned and opposite weak homomorphisms, and edge-spanning
product subgraphs) from Banič and Taranenko, *Span of a Graph: Keeping the Safety Distance*
(`arXiv:2111.08980`, DMTCS 25:1, 2023).

All vertex-span notions reuse the canonical `PaperLib` carriers
`SimpleGraph.AdjOrEq`, `SimpleGraph.pairDistMin`, `SimpleGraph.Subgraph.SpansBothFactors`,
`SimpleGraph.Subgraph.projDistMin`, `SimpleGraph.strongVertexSpan`,
`SimpleGraph.directVertexSpan`, and `SimpleGraph.cartesianVertexSpan`.

## Main declarations

- **Subgraphs and components**: `subgraphDiff`, `IsComponentSubgraph`,
  `isComponentSubgraph_iff_exists_connectedComponent`.
- **Weak homomorphisms and image graphs**: `IsWeakHom`, `IsEdgeSurjective`,
  `weakHomImage`, `IsWeakHom.restrict`, `IsWeakHom.edist_weakHomImage_le`,
  `IsWeakHom.dist_weakHomImage_le`, `IsWeakHom.connected_weakHomImage`,
  `fst_boxProd_isWeakHom`, `snd_boxProd_isWeakHom`, `fst_tensorProd_isWeakHom`,
  `snd_tensorProd_isWeakHom`, `fst_strongProd_isWeakHom`, `snd_strongProd_isWeakHom`.
- **Homomorphism distances and bounds**: `ehomDistMin`, `homDistMin`,
  `ehomDistMin_le_ediam`, `ehomDistMin_eq_top_of_isEmpty`, `homDistMin_le_diam`,
  `homDistMin_le_toNat_radius`, `coe_homDistMin_le_radius`.
- **Movement rules and span variants**: `IsAlignedWeakHom`, `IsOppositeWeakHom`,
  `Subgraph.EdgeSpansBothFactors`, `traversalEdgeSpanSet`, `traversalEdgeSpan`,
  `strongEdgeSpan`, `strongVertexSpanPath`, `directEdgeSpan`, `directVertexSpanPath`,
  `cartesianEdgeSpan`, `cartesianVertexSpanPath`.

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980`):
- Section 2 (`sec:preliminary`): lines 136–215, including `lem:connectedWH` (L159–168),
  product projections observation (L179–181), `def:m` (L184–190), `obs:diameter` (L191–197),
  `mLessRad` (L199–207), `def:epsilon` (L209–214).
- Section 3 (`dva`) definitions: `def:strongSpans` (L226–242), aligned weak homomorphisms
  (L389–394), `def:directSpans` (L395–411), opposite weak homomorphisms (L454–459),
  `def:cartesianSpans` (L461–476).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_08980

open SimpleGraph

/-! ### 1. Subgraph Difference and Components -/

section SubgraphComponents

variable {V : Type*} (H : SimpleGraph V)

/-- Graph difference `H - G` obtained from `H` by removing the vertices of `G` and all incident
edges, represented canonically as the induced subgraph on `G.vertsᶜ`. -/
def subgraphDiff (G : H.Subgraph) : H.Subgraph :=
  (⊤ : H.Subgraph).induce G.vertsᶜ

theorem subgraphDiff_def (G : H.Subgraph) :
    subgraphDiff H G = (⊤ : H.Subgraph).induce G.vertsᶜ := (rfl)

@[simp, grind =]
theorem subgraphDiff_verts (G : H.Subgraph) :
    (subgraphDiff H G).verts = G.vertsᶜ := (rfl)

@[simp, grind =]
theorem subgraphDiff_adj (G : H.Subgraph) {u v : V} :
    (subgraphDiff H G).Adj u v ↔ u ∉ G.verts ∧ v ∉ G.verts ∧ H.Adj u v := by
  simp [subgraphDiff, Subgraph.induce_adj]

/-- A subgraph `K` of `H` is a *component* of `H` if `K` is connected and every connected
subgraph `G` of `H` intersecting `K` satisfies `G ≤ K`. -/
def IsComponentSubgraph (K : H.Subgraph) : Prop :=
  K.Connected ∧ ∀ G : H.Subgraph, G.Connected → (G.verts ∩ K.verts).Nonempty → G ≤ K

theorem isComponentSubgraph_def (K : H.Subgraph) :
    IsComponentSubgraph H K =
      (K.Connected ∧ ∀ G : H.Subgraph, G.Connected → (G.verts ∩ K.verts).Nonempty → G ≤ K) :=
  (rfl)

@[simp, grind =]
theorem isComponentSubgraph_iff {K : H.Subgraph} :
    IsComponentSubgraph H K ↔
      K.Connected ∧ ∀ G : H.Subgraph, G.Connected → (G.verts ∩ K.verts).Nonempty → G ≤ K :=
  Iff.rfl

/-- Component subgraphs of `H` coincide with the maximal connected subgraphs `C.toSubgraph`
indexed by `H.ConnectedComponent`. -/
theorem isComponentSubgraph_iff_exists_connectedComponent {K : H.Subgraph} :
    IsComponentSubgraph H K ↔ ∃ C : H.ConnectedComponent, C.toSubgraph = K := by
  rw [isComponentSubgraph_iff, ← ConnectedComponent.maximal_subgraph_connected_iff]
  constructor
  · rintro ⟨hK, hmax⟩
    refine ⟨hK, fun G hG hle ↦ ?_⟩
    obtain ⟨v, hv⟩ := hK.nonempty
    exact hmax G hG ⟨v, hle.1 hv, hv⟩
  · rintro ⟨hK, hmax⟩
    refine ⟨hK, fun G hG ⟨v, hvG, hvK⟩ ↦ ?_⟩
    obtain ⟨C, hCK⟩ := (ConnectedComponent.maximal_subgraph_connected_iff K).mp ⟨hK, hmax⟩
    subst hCK
    have hsub : G ≤ (H.connectedComponentMk v).toSubgraph := by
      refine ⟨fun u hu ↦ ?_, fun u w huw ↦ ?_⟩
      · exact ConnectedComponent.sound
          ((hG.coe ⟨u, hu⟩ ⟨v, hvG⟩).map G.hom)
      · exact ⟨ConnectedComponent.sound ((hG.coe ⟨u, huw.fst_mem⟩ ⟨v, hvG⟩).map G.hom),
          ConnectedComponent.sound ((hG.coe ⟨w, huw.snd_mem⟩ ⟨v, hvG⟩).map G.hom),
          G.adj_sub huw⟩
    have hCeq : C = H.connectedComponentMk v := by
      have hvC : v ∈ C.supp := hvK
      rw [ConnectedComponent.mem_supp_iff] at hvC
      exact hvC.symm
    exact hCeq ▸ hsub

end SubgraphComponents

/-! ### 2. Weak Homomorphisms, Edge Surjectivity, and Image Graphs -/

section WeakHom

variable {W V U : Type*} {G : SimpleGraph W} {H : SimpleGraph V} {K : SimpleGraph U}

/-- A *weak homomorphism* from `G` to `H` maps adjacent vertices of `G` either to adjacent
vertices of `H` or to the same vertex (`H.AdjOrEq`). -/
def IsWeakHom (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) : Prop :=
  ∀ ⦃u v : W⦄, G.Adj u v → H.AdjOrEq (f u) (f v)

theorem isWeakHom_def (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) :
    IsWeakHom G H f = ∀ ⦃u v : W⦄, G.Adj u v → H.AdjOrEq (f u) (f v) := (rfl)

@[simp, grind =]
theorem isWeakHom_iff {f : W → V} :
    IsWeakHom G H f ↔ ∀ ⦃u v : W⦄, G.Adj u v → H.Adj (f u) (f v) ∨ f u = f v := by
  simp [IsWeakHom, adjOrEq_iff]

/-- The identity map is a weak homomorphism. -/
theorem isWeakHom_id (G : SimpleGraph W) : IsWeakHom G G id :=
  isWeakHom_iff.mpr fun _ _ huv ↦ Or.inl huv

/-- Constant maps are weak homomorphisms. -/
theorem isWeakHom_const (G : SimpleGraph W) (H : SimpleGraph V) (v : V) :
    IsWeakHom G H (fun _ ↦ v) :=
  isWeakHom_iff.mpr fun _ _ _ ↦ Or.inr rfl

/-- Composition of weak homomorphisms is a weak homomorphism. -/
theorem IsWeakHom.comp {g : V → U} {f : W → V}
    (hg : IsWeakHom H K g) (hf : IsWeakHom G H f) : IsWeakHom G K (g ∘ f) := by
  rw [isWeakHom_iff] at hg hf ⊢
  intro u v huv
  rcases hf huv with hadj | heq
  · exact hg hadj
  · exact Or.inr (congrArg g heq)

/-- Every graph homomorphism is a weak homomorphism. -/
theorem hom_isWeakHom (f : G →g H) : IsWeakHom G H f :=
  isWeakHom_iff.mpr fun _ _ huv ↦ Or.inl (f.map_rel huv)

/-- Restricting a weak homomorphism to a subgraph `S` yields a weak homomorphism on `S.coe`. -/
theorem IsWeakHom.restrict {f : W → V} (hf : IsWeakHom G H f) (S : G.Subgraph) :
    IsWeakHom S.coe H (fun u : S.verts ↦ f u.1) :=
  isWeakHom_iff.mpr fun _ _ huv ↦ isWeakHom_iff.mp hf (S.adj_sub huv)

/-- Pushing a weak homomorphism across graph isomorphisms preserves `IsWeakHom`. -/
theorem IsWeakHom.congr {W' V' : Type*} {G' : SimpleGraph W'} {H' : SimpleGraph V'}
    {f : W → V} (hf : IsWeakHom G H f) (eG : G' ≃g G) (eH : H ≃g H') :
    IsWeakHom G' H' (eH ∘ f ∘ eG) := by
  rw [isWeakHom_iff] at hf ⊢
  intro u v huv
  rcases hf (eG.map_rel_iff.mpr huv) with hadj | heq
  · exact Or.inl (eH.map_rel_iff.mpr hadj)
  · exact Or.inr (congrArg eH heq)

/-- A map `f : W → V` is *edge surjective* from `G` to `H` if it is vertex-surjective and every
edge `uv` of `H` is hit by some edge `xy` of `G` (`f x = u` and `f y = v`). -/
def IsEdgeSurjective (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) : Prop :=
  Function.Surjective f ∧ ∀ ⦃u v : V⦄, H.Adj u v → ∃ x y : W, G.Adj x y ∧ f x = u ∧ f y = v

theorem isEdgeSurjective_def (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) :
    IsEdgeSurjective G H f =
      (Function.Surjective f ∧
        ∀ ⦃u v : V⦄, H.Adj u v → ∃ x y : W, G.Adj x y ∧ f x = u ∧ f y = v) := (rfl)

@[simp, grind =]
theorem isEdgeSurjective_iff {f : W → V} :
    IsEdgeSurjective G H f ↔
      Function.Surjective f ∧
        ∀ ⦃u v : V⦄, H.Adj u v → ∃ x y : W, G.Adj x y ∧ f x = u ∧ f y = v := Iff.rfl

/-- Every edge-surjective map is surjective on vertices. -/
theorem IsEdgeSurjective.surjective {f : W → V} (hf : IsEdgeSurjective G H f) :
    Function.Surjective f := (isEdgeSurjective_iff.mp hf).1

/-- Undirected `Sym2`-edge characterization of edge surjectivity. -/
theorem isEdgeSurjective_iff_sym2 {f : W → V} :
    IsEdgeSurjective G H f ↔
      Function.Surjective f ∧
        ∀ e ∈ H.edgeSet, ∃ x y : W, G.Adj x y ∧ s(f x, f y) = e := by
  rw [isEdgeSurjective_iff]
  refine and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h u v huv ↦ ?_⟩
  · induction e using Sym2.ind with | h u v =>
    obtain ⟨x, y, hxy, hx, hy⟩ := h (H.mem_edgeSet.mp he)
    exact ⟨x, y, hxy, by rw [hx, hy]⟩
  · obtain ⟨x, y, hxy, heq⟩ := h s(u, v) (H.mem_edgeSet.mpr huv)
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨x, y, hxy, hx, hy⟩
    · exact ⟨y, x, hxy.symm, hy, hx⟩

/-- Composing an edge-surjective map `f` from `G` to `H` with an edge-surjective map `h` from
`K` to `G` yields an edge-surjective map from `K` to `H`. -/
theorem IsEdgeSurjective.comp_of_surjective_edges {f : W → V} {h : U → W}
    (hf : IsEdgeSurjective G H f) (hh : IsEdgeSurjective K G h) :
    IsEdgeSurjective K H (f ∘ h) := by
  rw [isEdgeSurjective_iff] at hf hh ⊢
  refine ⟨hf.1.comp hh.1, fun u v huv ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl, rfl⟩ := hf.2 huv
  obtain ⟨a, b, hab, rfl, rfl⟩ := hh.2 hxy
  exact ⟨a, b, hab, rfl, rfl⟩

/-- Pushing an edge-surjective map across graph isomorphisms preserves `IsEdgeSurjective`. -/
theorem IsEdgeSurjective.congr {W' V' : Type*} {G' : SimpleGraph W'} {H' : SimpleGraph V'}
    {f : W → V} (hf : IsEdgeSurjective G H f) (eG : G ≃g G') (eH : H ≃g H') :
    IsEdgeSurjective G' H' (eH ∘ f ∘ eG.symm) := by
  rw [isEdgeSurjective_iff] at hf ⊢
  refine ⟨eH.surjective.comp (hf.1.comp eG.symm.surjective), fun u' v' huv' ↦ ?_⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := hf.2 (eH.symm.map_rel_iff.mpr huv')
  refine ⟨eG x, eG y, eG.map_rel_iff.mpr hxy, ?_, ?_⟩
  · simp [hx]
  · simp [hy]

/-- The image subgraph `f(G)` of `H` under a weak homomorphism `f : G → H`. -/
def weakHomImage (G : SimpleGraph W) {H : SimpleGraph V} (f : W → V)
    (hf : IsWeakHom G H f) : H.Subgraph where
  verts := Set.range f
  Adj a b := a ≠ b ∧ ∃ x y : W, G.Adj x y ∧ f x = a ∧ f y = b
  adj_sub := fun ⟨hab, x, y, hxy, hx, hy⟩ ↦ by
    rcases isWeakHom_iff.mp hf hxy with hadj | heq
    · rwa [← hx, ← hy]
    · exact absurd (hx.symm.trans (heq.trans hy)) hab
  edge_vert := fun ⟨_, x, _, _, hx, _⟩ ↦ ⟨x, hx⟩
  symm.symm _ _ := fun ⟨hne, x, y, hxy, hx, hy⟩ ↦ ⟨hne.symm, y, x, hxy.symm, hy, hx⟩

theorem weakHomImage_def (G : SimpleGraph W) {H : SimpleGraph V} (f : W → V)
    (hf : IsWeakHom G H f) :
    weakHomImage G f hf =
      { verts := Set.range f
        Adj := fun a b ↦ a ≠ b ∧ ∃ x y : W, G.Adj x y ∧ f x = a ∧ f y = b
        adj_sub := fun ⟨hab, x, y, hxy, hx, hy⟩ ↦ by
          rcases isWeakHom_iff.mp hf hxy with hadj | heq
          · rwa [← hx, ← hy]
          · exact absurd (hx.symm.trans (heq.trans hy)) hab
        edge_vert := fun ⟨_, x, _, _, hx, _⟩ ↦ ⟨x, hx⟩
        symm.symm := fun _ _ ⟨hne, x, y, hxy, hx, hy⟩ ↦
          ⟨hne.symm, y, x, hxy.symm, hy, hx⟩ } := (rfl)

@[simp, grind =]
theorem weakHomImage_verts (G : SimpleGraph W) {H : SimpleGraph V} (f : W → V)
    (hf : IsWeakHom G H f) : (weakHomImage G f hf).verts = Set.range f := (rfl)

@[simp, grind =]
theorem weakHomImage_adj (G : SimpleGraph W) {H : SimpleGraph V} (f : W → V)
    (hf : IsWeakHom G H f) {a b : V} :
    (weakHomImage G f hf).Adj a b ↔
      a ≠ b ∧ ∃ x y : W, G.Adj x y ∧ f x = a ∧ f y = b := (Iff.rfl)

/-- `f(G) = H` (i.e. `weakHomImage G f hf = ⊤`) if and only if `f` is edge surjective. -/
theorem weakHomImage_eq_top_iff_isEdgeSurjective {f : W → V} (hf : IsWeakHom G H f) :
    weakHomImage G f hf = ⊤ ↔ IsEdgeSurjective G H f := by
  rw [isEdgeSurjective_iff]
  constructor
  · intro htop
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · have hv : v ∈ (weakHomImage G f hf).verts := by rw [htop]; trivial
      simpa using hv
    · have hadj : (weakHomImage G f hf).Adj u v := by rw [htop]; exact huv
      exact ((weakHomImage_adj G f hf).mp hadj).2
  · intro hsurj
    ext a b
    · simp only [weakHomImage_verts, Subgraph.verts_top, Set.mem_range, Set.mem_univ, iff_true]
      exact hsurj.1 a
    · simp only [weakHomImage_adj, Subgraph.top_adj]
      refine ⟨fun ⟨_, x, y, hxy, hx, hy⟩ ↦ ?_, fun hab ↦ ⟨H.ne_of_adj hab, hsurj.2 hab⟩⟩
      rcases isWeakHom_iff.mp hf hxy with hadj | heq
      · rwa [← hx, ← hy]
      · exact absurd (hx.symm.trans (heq.trans hy)) (H.ne_of_adj (by
          rcases isWeakHom_iff.mp hf hxy with h | _ <;> [exact absurd heq (H.ne_of_adj h);
            exact absurd (hx.symm.trans (heq.trans hy)) (by
              intro _; contradiction)]))

/-- **Lemma 2.1 (`lem:connectedWH`, distance bound)**: a weak homomorphism `f : G → H` does
not increase extended graph distances into `f(G)`. -/
theorem IsWeakHom.edist_weakHomImage_le {f : W → V} (hf : IsWeakHom G H f) (u v : W) :
    (weakHomImage G f hf).coe.edist
      ⟨f u, (weakHomImage_verts G f hf).symm ▸ ⟨u, rfl⟩⟩
      ⟨f v, (weakHomImage_verts G f hf).symm ▸ ⟨v, rfl⟩⟩ ≤ G.edist u v := by
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp [SimpleGraph.edist_self]
  | @cons a b c hab p' ih =>
    have hstep : (weakHomImage G f hf).coe.edist
        ⟨f a, (weakHomImage_verts G f hf).symm ▸ ⟨a, rfl⟩⟩
        ⟨f b, (weakHomImage_verts G f hf).symm ▸ ⟨b, rfl⟩⟩ ≤ 1 := by
      by_cases heq : f a = f b
      · have hpt :
            (⟨f a, (weakHomImage_verts G f hf).symm ▸ ⟨a, rfl⟩⟩ :
              (weakHomImage G f hf).verts) =
            ⟨f b, (weakHomImage_verts G f hf).symm ▸ ⟨b, rfl⟩⟩ := Subtype.ext heq
        rw [hpt, SimpleGraph.edist_self]; exact zero_le_one
      · have hadj : (weakHomImage G f hf).coe.Adj
            ⟨f a, (weakHomImage_verts G f hf).symm ▸ ⟨a, rfl⟩⟩
            ⟨f b, (weakHomImage_verts G f hf).symm ▸ ⟨b, rfl⟩⟩ :=
          (weakHomImage_adj G f hf).mpr ⟨heq, a, b, hab, rfl, rfl⟩
        exact hadj.toWalk.edist_le
    calc (weakHomImage G f hf).coe.edist
          ⟨f a, (weakHomImage_verts G f hf).symm ▸ ⟨a, rfl⟩⟩
          ⟨f c, (weakHomImage_verts G f hf).symm ▸ ⟨c, rfl⟩⟩
        ≤ (weakHomImage G f hf).coe.edist
            ⟨f a, (weakHomImage_verts G f hf).symm ▸ ⟨a, rfl⟩⟩
            ⟨f b, (weakHomImage_verts G f hf).symm ▸ ⟨b, rfl⟩⟩ +
          (weakHomImage G f hf).coe.edist
            ⟨f b, (weakHomImage_verts G f hf).symm ▸ ⟨b, rfl⟩⟩
            ⟨f c, (weakHomImage_verts G f hf).symm ▸ ⟨c, rfl⟩⟩ :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (p'.length : ℕ∞) := add_le_add hstep ih
      _ = ((Walk.cons hab p').length : ℕ∞) := by simp [add_comm]

/-- **Lemma 2.1 (`lem:connectedWH`, `ℕ`-distance bound)**: when `u` and `v` are reachable in
`G`, `d_{f(G)}(f u, f v) ≤ d_G(u, v)`. -/
theorem IsWeakHom.dist_weakHomImage_le {f : W → V} (hf : IsWeakHom G H f)
    {u v : W} (hr : G.Reachable u v) :
    (weakHomImage G f hf).coe.dist
      ⟨f u, (weakHomImage_verts G f hf).symm ▸ ⟨u, rfl⟩⟩
      ⟨f v, (weakHomImage_verts G f hf).symm ▸ ⟨v, rfl⟩⟩ ≤ G.dist u v :=
  ENat.toNat_le_toNat (hf.edist_weakHomImage_le u v) (edist_ne_top_iff_reachable.mpr hr)

/-- **Lemma 2.1 (`lem:connectedWH`)**: if `G` is connected and `f : G → H` is a weak
homomorphism, then `f(G)` is a connected subgraph of `H`. -/
theorem IsWeakHom.connected_weakHomImage {f : W → V} (hf : IsWeakHom G H f)
    (hG : G.Connected) : (weakHomImage G f hf).Connected := by
  obtain ⟨u₀⟩ := hG.nonempty
  have : Nonempty (weakHomImage G f hf).verts :=
    ⟨⟨f u₀, (weakHomImage_verts G f hf).symm ▸ ⟨u₀, rfl⟩⟩⟩
  refine ⟨⟨?_⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨u, rfl⟩ := (weakHomImage_verts G f hf) ▸ ha
  obtain ⟨v, rfl⟩ := (weakHomImage_verts G f hf) ▸ hb
  rw [← edist_ne_top_iff_reachable]
  exact ne_top_of_le_ne_top (edist_ne_top_iff_reachable.mpr (hG u v)) (hf.edist_weakHomImage_le u v)

/-- First projection from the Cartesian product `G □ H` is a weak homomorphism. -/
theorem fst_boxProd_isWeakHom (G : SimpleGraph W) (H : SimpleGraph V) :
    IsWeakHom (G □ H) G Prod.fst := by
  rw [isWeakHom_iff]
  intro p q hpq
  rcases boxProd_adj.mp hpq with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- Second projection from the Cartesian product `G □ H` is a weak homomorphism. -/
theorem snd_boxProd_isWeakHom (G : SimpleGraph W) (H : SimpleGraph V) :
    IsWeakHom (G □ H) H Prod.snd := by
  rw [isWeakHom_iff]
  intro p q hpq
  rcases boxProd_adj.mp hpq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr h2
  · exact Or.inl h1

/-- First projection from the direct product `G.tensorProd H` is a weak homomorphism. -/
theorem fst_tensorProd_isWeakHom (G : SimpleGraph W) (H : SimpleGraph V) :
    IsWeakHom (G.tensorProd H) G Prod.fst :=
  isWeakHom_iff.mpr fun _ _ hpq ↦ Or.inl (tensorProd_adj.mp hpq).1

/-- Second projection from the direct product `G.tensorProd H` is a weak homomorphism. -/
theorem snd_tensorProd_isWeakHom (G : SimpleGraph W) (H : SimpleGraph V) :
    IsWeakHom (G.tensorProd H) H Prod.snd :=
  isWeakHom_iff.mpr fun _ _ hpq ↦ Or.inl (tensorProd_adj.mp hpq).2

/-- First projection from the strong product `G ⊠ H` is a weak homomorphism. -/
theorem fst_strongProd_isWeakHom (G : SimpleGraph W) (H : SimpleGraph V) :
    IsWeakHom (G ⊠ H) G Prod.fst :=
  fun _ _ hpq ↦ (strongProd_adj.mp hpq).2.1.symm

/-- Second projection from the strong product `G ⊠ H` is a weak homomorphism. -/
theorem snd_strongProd_isWeakHom (G : SimpleGraph W) (H : SimpleGraph V) :
    IsWeakHom (G ⊠ H) H Prod.snd :=
  fun _ _ hpq ↦ (strongProd_adj.mp hpq).2.2.symm

end WeakHom

/-! ### 3. Homomorphism Distance `m_G(f, g)` and Diameter / Radius Bounds -/

section HomDistance

variable {W V : Type*} {G : SimpleGraph W} {H : SimpleGraph V}

/-- Extended-natural (`ℕ∞`) distance `m_G(f, g) = inf { d_H(f u, g u) | u ∈ V(G) }`, returning
`⊤` when `W` is empty or all pairs lie in different components of `H`. -/
noncomputable def ehomDistMin (H : SimpleGraph V) (f g : W → V) : ℕ∞ :=
  ⨅ u : W, H.edist (f u) (g u)

theorem ehomDistMin_def (H : SimpleGraph V) (f g : W → V) :
    ehomDistMin H f g = ⨅ u : W, H.edist (f u) (g u) := (rfl)

/-- Natural-number distance `m_G(f, g) = min { d_H(f u, g u) | u ∈ V(G) }` (`def:m`), coinciding
with `SimpleGraph.pairDistMin` from `PaperLib.Combinatorics.VertexSpan.Basic`. -/
noncomputable def homDistMin (H : SimpleGraph V) (f g : W → V) : ℕ :=
  H.pairDistMin f g

theorem homDistMin_def (H : SimpleGraph V) (f g : W → V) :
    homDistMin H f g = H.pairDistMin f g := (rfl)

/-- When `W` is empty (a disconnected graph in the convention of `obs:diameter`), `ehomDistMin`
equals `⊤` (`∞`). -/
theorem ehomDistMin_eq_top_of_isEmpty [IsEmpty W] (H : SimpleGraph V) (f g : W → V) :
    ehomDistMin H f g = ⊤ := by
  rw [ehomDistMin_def]
  exact iInf_of_empty _

/-- **Observation 2.4 (`obs:diameter`, `ℕ∞` form)**: if `G` is connected (hence nonempty), then
`ehomDistMin H f g ≤ H.ediam` for any `f, g : W → V`. -/
theorem ehomDistMin_le_ediam {f g : W → V} (hG : G.Connected) :
    ehomDistMin H f g ≤ H.ediam := by
  rw [ehomDistMin_def]
  obtain ⟨u₀⟩ := hG.nonempty
  exact (iInf_le (fun u : W ↦ H.edist (f u) (g u)) u₀).trans H.edist_le_ediam

/-- **Observation 2.4 (`obs:diameter`, `ℕ` form)**: for finite connected `H` and connected `G`,
`m_G(f, g) ≤ diam(H)`. -/
theorem homDistMin_le_diam [Finite V] {f g : W → V}
    (hG : G.Connected) (hH : H.Connected) :
    homDistMin H f g ≤ H.diam := by
  rw [homDistMin_def]
  obtain ⟨u₀⟩ := hG.nonempty
  exact (H.pairDistMin_le f g u₀).trans (dist_le_diam hH.ediam_ne_top)

/-- **Lemma 2.5 (`mLessRad`, `ℕ∞` form)**: if `f : W → V` is surjective and `H` is connected,
then `(m_G(f, g) : ℕ∞) ≤ rad(H)`. -/
theorem coe_homDistMin_le_radius {f g : W → V} (hH : H.Connected) (hfs : Function.Surjective f) :
    (homDistMin H f g : ℕ∞) ≤ H.radius := by
  rw [homDistMin_def]
  have : Nonempty V := hH.nonempty
  obtain ⟨u, hu⟩ := H.exists_eccent_eq_radius
  obtain ⟨v, hv⟩ := hfs u
  have h1 : (H.pairDistMin f g : ℕ∞) ≤ (H.dist (f v) (g v) : ℕ∞) :=
    Nat.cast_le.mpr (H.pairDistMin_le f g v)
  have h2 : (H.dist (f v) (g v) : ℕ∞) = H.edist u (g v) := by
    rw [hv]; exact (hH u (g v)).coe_dist_eq_edist
  exact h1.trans (h2 ▸ hu ▸ H.edist_le_eccent)

/-- **Lemma 2.5 (`mLessRad`, `ℕ` form)**: for finite connected `H` and any surjective map
`f : W → V`, `m_G(f, g) ≤ rad(H)`. -/
theorem homDistMin_le_toNat_radius [Finite V] {f g : W → V}
    (hH : H.Connected) (hfs : Function.Surjective f) :
    homDistMin H f g ≤ H.radius.toNat := by
  have hr : H.radius ≠ ⊤ := hH.radius_ne_top
  rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hr]
  exact coe_homDistMin_le_radius hH hfs

end HomDistance

/-! ### 4. Aligned / Opposite Weak Homomorphisms, Edge-Spanning Subgraphs, and Spans -/

section SpanDefs

variable {W V : Type*} {G : SimpleGraph W} {H : SimpleGraph V}

/-- Two weak homomorphisms `f, g : G → H` are *aligned* if for every edge `uv` of `G`,
`f u` and `f v` are adjacent in `H` if and only if `g u` and `g v` are adjacent in `H`. -/
def IsAlignedWeakHom (G : SimpleGraph W) (H : SimpleGraph V) (f g : W → V) : Prop :=
  IsWeakHom G H f ∧ IsWeakHom G H g ∧
    ∀ ⦃u v : W⦄, G.Adj u v → (H.Adj (f u) (f v) ↔ H.Adj (g u) (g v))

theorem isAlignedWeakHom_def (G : SimpleGraph W) (H : SimpleGraph V) (f g : W → V) :
    IsAlignedWeakHom G H f g =
      (IsWeakHom G H f ∧ IsWeakHom G H g ∧
        ∀ ⦃u v : W⦄, G.Adj u v → (H.Adj (f u) (f v) ↔ H.Adj (g u) (g v))) := (rfl)

@[simp, grind =]
theorem isAlignedWeakHom_iff {f g : W → V} :
    IsAlignedWeakHom G H f g ↔
      IsWeakHom G H f ∧ IsWeakHom G H g ∧
        ∀ ⦃u v : W⦄, G.Adj u v → (H.Adj (f u) (f v) ↔ H.Adj (g u) (g v)) := (Iff.rfl)

/-- `f, g` are aligned weak homomorphisms iff `(f, g)` maps every edge of `G` to a reflexive
edge `(H.tensorProd H).AdjOrEq` in the direct product `H.tensorProd H`. -/
theorem isAlignedWeakHom_iff_adjOrEq_tensorProd {f g : W → V} :
    IsAlignedWeakHom G H f g ↔
      ∀ ⦃u v : W⦄, G.Adj u v → (H.tensorProd H).AdjOrEq (f u, g u) (f v, g v) := by
  rw [isAlignedWeakHom_iff]
  constructor
  · rintro ⟨hf, hg, hal⟩ u v huv
    rcases (isWeakHom_iff.mp hf) huv with hfa | hfeq
    · exact Or.inl (tensorProd_adj.mpr ⟨hfa, (hal huv).mp hfa⟩)
    · have hgne : ¬ H.Adj (g u) (g v) := fun hga ↦
        H.ne_of_adj ((hal huv).mpr hga) hfeq
      rcases (isWeakHom_iff.mp hg) huv with hga | hgeq
      · exact absurd hga hgne
      · exact Or.inr (Prod.ext hfeq hgeq)
  · intro h
    refine ⟨isWeakHom_iff.mpr fun u v huv ↦ ?_, isWeakHom_iff.mpr fun u v huv ↦ ?_,
      fun u v huv ↦ ?_⟩
    · rcases h huv with hadj | heq
      · exact Or.inl (tensorProd_adj.mp hadj).1
      · exact Or.inr (congrArg Prod.fst heq)
    · rcases h huv with hadj | heq
      · exact Or.inl (tensorProd_adj.mp hadj).2
      · exact Or.inr (congrArg Prod.snd heq)
    · rcases h huv with hadj | heq
      · have h1 := (tensorProd_adj.mp hadj).1
        have h2 := (tensorProd_adj.mp hadj).2
        exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · have h1 : f u = f v := congrArg Prod.fst heq
        have h2 : g u = g v := congrArg Prod.snd heq
        simp [h1, h2]

/-- Two weak homomorphisms `f, g : G → H` are *opposite* if for every edge `uv` of `G`,
`f u` and `f v` are adjacent in `H` if and only if `g u = g v`. -/
def IsOppositeWeakHom (G : SimpleGraph W) (H : SimpleGraph V) (f g : W → V) : Prop :=
  IsWeakHom G H f ∧ IsWeakHom G H g ∧ ∀ ⦃u v : W⦄, G.Adj u v → (H.Adj (f u) (f v) ↔ g u = g v)

theorem isOppositeWeakHom_def (G : SimpleGraph W) (H : SimpleGraph V) (f g : W → V) :
    IsOppositeWeakHom G H f g =
      (IsWeakHom G H f ∧ IsWeakHom G H g ∧
        ∀ ⦃u v : W⦄, G.Adj u v → (H.Adj (f u) (f v) ↔ g u = g v)) := (rfl)

@[simp, grind =]
theorem isOppositeWeakHom_iff {f g : W → V} :
    IsOppositeWeakHom G H f g ↔
      IsWeakHom G H f ∧ IsWeakHom G H g ∧
        ∀ ⦃u v : W⦄, G.Adj u v → (H.Adj (f u) (f v) ↔ g u = g v) := (Iff.rfl)

/-- `f, g` are opposite weak homomorphisms iff `(f, g)` maps every edge of `G` strictly to an
edge of the Cartesian product `H □ H`. -/
theorem isOppositeWeakHom_iff_adj_boxProd {f g : W → V} :
    IsOppositeWeakHom G H f g ↔
      ∀ ⦃u v : W⦄, G.Adj u v → (H □ H).Adj (f u, g u) (f v, g v) := by
  rw [isOppositeWeakHom_iff]
  constructor
  · rintro ⟨hf, hg, hopp⟩ u v huv
    rcases (isWeakHom_iff.mp hf) huv with hfa | hfeq
    · exact Or.inl ⟨hfa, (hopp huv).mp hfa⟩
    · have hgne : g u ≠ g v := fun hgeq ↦
        H.ne_of_adj ((hopp huv).mpr hgeq) hfeq
      rcases (isWeakHom_iff.mp hg) huv with hga | hgeq
      · exact Or.inr ⟨hga, hfeq⟩
      · exact absurd hgeq hgne
  · intro h
    refine ⟨isWeakHom_iff.mpr fun u v huv ↦ ?_, isWeakHom_iff.mpr fun u v huv ↦ ?_,
      fun u v huv ↦ ?_⟩
    · rcases boxProd_adj.mp (h huv) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · rcases boxProd_adj.mp (h huv) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1
    · rcases boxProd_adj.mp (h huv) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · constructor
        · intro hfa; exact absurd h2 (H.ne_of_adj hfa)
        · intro hgeq; exact absurd hgeq (H.ne_of_adj h1)

/-- A subgraph `Z` of `P : SimpleGraph (V × V)` *edge-spans both factors* relative to `H` if it
spans both vertex projections (`Z.SpansBothFactors`) and every edge of `H` is hit by an edge of
`Z` under both coordinate projections. -/
def Subgraph.EdgeSpansBothFactors {P : SimpleGraph (V × V)} (Z : P.Subgraph)
    (H : SimpleGraph V) : Prop :=
  Z.SpansBothFactors ∧
    (∀ ⦃u v : V⦄, H.Adj u v → ∃ p q : V × V, Z.Adj p q ∧ p.1 = u ∧ q.1 = v) ∧
    (∀ ⦃u v : V⦄, H.Adj u v → ∃ p q : V × V, Z.Adj p q ∧ p.2 = u ∧ q.2 = v)

theorem Subgraph.edgeSpansBothFactors_def {P : SimpleGraph (V × V)} (Z : P.Subgraph)
    (H : SimpleGraph V) :
    Subgraph.EdgeSpansBothFactors Z H =
      (Z.SpansBothFactors ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃ p q : V × V, Z.Adj p q ∧ p.1 = u ∧ q.1 = v) ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃ p q : V × V, Z.Adj p q ∧ p.2 = u ∧ q.2 = v)) := (rfl)

@[simp, grind =]
theorem Subgraph.edgeSpansBothFactors_iff {P : SimpleGraph (V × V)} {Z : P.Subgraph}
    {H : SimpleGraph V} :
    Subgraph.EdgeSpansBothFactors Z H ↔
      Z.SpansBothFactors ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃ p q : V × V, Z.Adj p q ∧ p.1 = u ∧ q.1 = v) ∧
        (∀ ⦃u v : V⦄, H.Adj u v → ∃ p q : V × V, Z.Adj p q ∧ p.2 = u ∧ q.2 = v) := (Iff.rfl)

/-- Every edge-spanning subgraph of `P` also vertex-spans both factors. -/
theorem Subgraph.EdgeSpansBothFactors.spansBothFactors {P : SimpleGraph (V × V)}
    {Z : P.Subgraph} {H : SimpleGraph V} (h : Subgraph.EdgeSpansBothFactors Z H) :
    Z.SpansBothFactors := (Subgraph.edgeSpansBothFactors_iff.mp h).1

/-- Equivalence between `Subgraph.EdgeSpansBothFactors Z H` and edge surjectivity of the two
coordinate restrictions `p₁|_Z` and `p₂|_Z`. -/
theorem Subgraph.edgeSpansBothFactors_iff_isEdgeSurjective {P : SimpleGraph (V × V)}
    {Z : P.Subgraph} {H : SimpleGraph V} :
    Subgraph.EdgeSpansBothFactors Z H ↔
      IsEdgeSurjective Z.coe H (fun p ↦ p.1.1) ∧
        IsEdgeSurjective Z.coe H (fun p ↦ p.1.2) := by
  rw [Subgraph.edgeSpansBothFactors_iff, Subgraph.spansBothFactors_iff,
    isEdgeSurjective_iff, isEdgeSurjective_iff]
  constructor
  · rintro ⟨hspan, h1, h2⟩
    refine ⟨⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩⟩
    · obtain ⟨w, hw⟩ := (hspan v).1; exact ⟨⟨(v, w), hw⟩, rfl⟩
    · obtain ⟨p, q, hpq, rfl, rfl⟩ := h1 huv
      exact ⟨⟨p, hpq.fst_mem⟩, ⟨q, hpq.snd_mem⟩, hpq, rfl, rfl⟩
    · obtain ⟨u, hu⟩ := (hspan v).2; exact ⟨⟨(u, v), hu⟩, rfl⟩
    · obtain ⟨p, q, hpq, rfl, rfl⟩ := h2 huv
      exact ⟨⟨p, hpq.fst_mem⟩, ⟨q, hpq.snd_mem⟩, hpq, rfl, rfl⟩
  · rintro ⟨⟨hf1, he1⟩, ⟨hf2, he2⟩⟩
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · obtain ⟨⟨⟨a, b⟩, hab⟩, ha⟩ := hf1 v
      obtain ⟨⟨⟨c, d⟩, hcd⟩, hd⟩ := hf2 v
      exact ⟨⟨b, by subst ha; exact hab⟩, ⟨c, by subst hd; exact hcd⟩⟩
    · obtain ⟨p, q, hpq, hp, hq⟩ := he1 huv
      exact ⟨p.1, q.1, hpq, hp, hq⟩
    · obtain ⟨p, q, hpq, hp, hq⟩ := he2 huv
      exact ⟨p.1, q.1, hpq, hp, hq⟩

/-- Set of achievable minimum `H`-distances over connected edge-spanning subgraphs of `P`. -/
noncomputable def traversalEdgeSpanSet (H : SimpleGraph V) (P : SimpleGraph (V × V)) : Set ℕ :=
  (fun Z : P.Subgraph ↦ Z.projDistMin H) ''
    {Z : P.Subgraph | Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H}

theorem traversalEdgeSpanSet_def (H : SimpleGraph V) (P : SimpleGraph (V × V)) :
    traversalEdgeSpanSet H P =
      (fun Z : P.Subgraph ↦ Z.projDistMin H) ''
        {Z : P.Subgraph | Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H} := (rfl)

/-- Generic edge span of `H` relative to `P : SimpleGraph (V × V)`. -/
noncomputable def traversalEdgeSpan (H : SimpleGraph V) (P : SimpleGraph (V × V)) : ℕ :=
  sSup (traversalEdgeSpanSet H P)

theorem traversalEdgeSpan_def (H : SimpleGraph V) (P : SimpleGraph (V × V)) :
    traversalEdgeSpan H P = sSup (traversalEdgeSpanSet H P) := (rfl)

/-- Strong edge span $\sigma_E^{\boxtimes}(H)$ (`def:strongSpans`): supremum of `m_P(f, g)` over
all finite nonempty paths `P` and edge-surjective weak homomorphisms `f, g : P → H`. -/
noncomputable def strongEdgeSpan (H : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
    IsWeakHom (pathGraph (n + 1)) H f ∧ IsWeakHom (pathGraph (n + 1)) H g ∧
    IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
    H.pairDistMin f g = d}

theorem strongEdgeSpan_def (H : SimpleGraph V) :
    strongEdgeSpan H =
      sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsWeakHom (pathGraph (n + 1)) H f ∧ IsWeakHom (pathGraph (n + 1)) H g ∧
        IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
        H.pairDistMin f g = d} := (rfl)

/-- Strong vertex span $\sigma_V^{\boxtimes}(H)$ as defined via paths in `def:strongSpans`. -/
noncomputable def strongVertexSpanPath (H : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
    IsWeakHom (pathGraph (n + 1)) H f ∧ IsWeakHom (pathGraph (n + 1)) H g ∧
    Function.Surjective f ∧ Function.Surjective g ∧
    H.pairDistMin f g = d}

theorem strongVertexSpanPath_def (H : SimpleGraph V) :
    strongVertexSpanPath H =
      sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsWeakHom (pathGraph (n + 1)) H f ∧ IsWeakHom (pathGraph (n + 1)) H g ∧
        Function.Surjective f ∧ Function.Surjective g ∧
        H.pairDistMin f g = d} := (rfl)

/-- Direct edge span $\sigma_E^{\times}(H)$ (`def:directSpans`). -/
noncomputable def directEdgeSpan (H : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
    IsAlignedWeakHom (pathGraph (n + 1)) H f g ∧
    IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
    H.pairDistMin f g = d}

theorem directEdgeSpan_def (H : SimpleGraph V) :
    directEdgeSpan H =
      sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsAlignedWeakHom (pathGraph (n + 1)) H f g ∧
        IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
        H.pairDistMin f g = d} := (rfl)

/-- Direct vertex span $\sigma_V^{\times}(H)$ as defined via paths in `def:directSpans`. -/
noncomputable def directVertexSpanPath (H : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
    IsAlignedWeakHom (pathGraph (n + 1)) H f g ∧
    Function.Surjective f ∧ Function.Surjective g ∧
    H.pairDistMin f g = d}

theorem directVertexSpanPath_def (H : SimpleGraph V) :
    directVertexSpanPath H =
      sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsAlignedWeakHom (pathGraph (n + 1)) H f g ∧
        Function.Surjective f ∧ Function.Surjective g ∧
        H.pairDistMin f g = d} := (rfl)

/-- Cartesian edge span $\sigma_E^{\square}(H)$ (`def:cartesianSpans`). -/
noncomputable def cartesianEdgeSpan (H : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
    IsOppositeWeakHom (pathGraph (n + 1)) H f g ∧
    IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
    H.pairDistMin f g = d}

theorem cartesianEdgeSpan_def (H : SimpleGraph V) :
    cartesianEdgeSpan H =
      sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsOppositeWeakHom (pathGraph (n + 1)) H f g ∧
        IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
        H.pairDistMin f g = d} := (rfl)

/-- Cartesian vertex span $\sigma_V^{\square}(H)$ as defined via paths in `def:cartesianSpans`. -/
noncomputable def cartesianVertexSpanPath (H : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
    IsOppositeWeakHom (pathGraph (n + 1)) H f g ∧
    Function.Surjective f ∧ Function.Surjective g ∧
    H.pairDistMin f g = d}

theorem cartesianVertexSpanPath_def (H : SimpleGraph V) :
    cartesianVertexSpanPath H =
      sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsOppositeWeakHom (pathGraph (n + 1)) H f g ∧
        Function.Surjective f ∧ Function.Surjective g ∧
        H.pairDistMin f g = d} := (rfl)

end SpanDefs

end Papers.arxiv_2111_08980

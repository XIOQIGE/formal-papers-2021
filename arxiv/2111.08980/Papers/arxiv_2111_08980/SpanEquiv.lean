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

public import Papers.arxiv_2111_08980.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Span Equivalences and Product Subgraph Characterizations (`arXiv:2111.08980`)

This module formalizes Section 3 (`dva`) of Banič and Taranenko, *Span of a Graph: Keeping the
Safety Distance* (`arXiv:2111.08980`, DMTCS 25:1, 2023), together with the tree equality remarks
of Section 4 (`L647`, `L677`, `L713`):

1. Path-to-connected-graph equivalences for all six span variants (`prop:strongSpans`,
   `obs:pathtoconnDirect`, `obs:pathtoconnCart`), showing that paths in the definitions may be
   replaced by arbitrary connected graphs.
2. Product-subgraph characterizations (`thm:s-vertexSpanOnStrongProduct`,
   `thm:s-edgeSpanOnStrongProduct`, `thm:ev-spanOnDirectProduct`,
   `thm:s-spanOnCartesianProduct`), identifying `strongVertexSpanPath`, `directVertexSpanPath`, and
   `cartesianVertexSpanPath` with the canonical `PaperLib` spans `SimpleGraph.strongVertexSpan`,
   `SimpleGraph.directVertexSpan`, and `SimpleGraph.cartesianVertexSpan`, and identifying
   `strongEdgeSpan`, `directEdgeSpan`, and `cartesianEdgeSpan` with `traversalEdgeSpan` over
   `H ⊠ H`, `H.tensorProd H`, and `H □ H`.
3. Nonemptiness, edge-vs-vertex and radius upper bounds (`obs:1`, `obs:2`, `obs:3`), monotonicity,
   isomorphism invariance, existence of attaining connected subgraphs, and equality of edge and
   vertex spans on trees.

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980`):
- `obs:1` (L244–258), `prop:strongSpans` (L262–290),
  `thm:s-vertexSpanOnStrongProduct` (L294–337), `thm:s-edgeSpanOnStrongProduct` (L339–382).
- `obs:2` (L413–418), `obs:pathtoconnDirect` (L420–429), `thm:ev-spanOnDirectProduct` (L434–443).
- `obs:3` (L477–482), `obs:pathtoconnCart` (L484–493), `thm:s-spanOnCartesianProduct` (L497–506).
- Tree remarks (`L647`, `L677`, `L713`): edge and vertex spans agree for every tree.

## Formalization Notes

None (theorem `thm:s-spanOnCartesianProduct` at `dmtcs-final.tex:504` prints `\ceSpan{G}` for
`\ceSpan{H}`; here it is stated cleanly for `H`).
-/

public section

namespace Papers.arxiv_2111_08980

open SimpleGraph

/-! ### 1. General Edge-Span Engine (`traversalEdgeSpan`) -/

section EdgeSpanEngine

private lemma exists_walk_covering_list {α : Type*} {C : SimpleGraph α} (hC : C.Connected)
    (u₀ : α) (L : List α) : ∃ (v : α) (w : C.Walk u₀ v), ∀ x ∈ L, x ∈ w.support := by
  induction L with
  | nil => exact ⟨u₀, .nil, by simp⟩
  | cons a L' ih =>
    obtain ⟨v, w, hw⟩ := ih
    obtain ⟨p⟩ := hC v a
    refine ⟨a, w.append p, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Walk.end_mem_support (w.append p)
    · rw [Walk.support_append]
      exact List.mem_append_left _ (hw x hx')

private lemma exists_walk_covering_adj_pairs {α : Type*} {C : SimpleGraph α}
    (hC : C.Connected) (u₀ : α) (L : List (α × α)) (hL : ∀ p ∈ L, C.Adj p.1 p.2) :
    ∃ (v : α) (w : C.Walk u₀ v),
      ∀ p ∈ L, ∃ k : ℕ, k < w.length ∧ w.getVert k = p.1 ∧ w.getVert (k + 1) = p.2 := by
  induction L with
  | nil => exact ⟨u₀, .nil, by simp⟩
  | cons p L' ih =>
    have hp : C.Adj p.1 p.2 := hL p List.mem_cons_self
    obtain ⟨v, w, hw⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    obtain ⟨r⟩ := hC v p.1
    let step : C.Walk p.1 p.2 := Walk.cons hp .nil
    let w' : C.Walk u₀ p.2 := (w.append r).append step
    refine ⟨p.2, w', fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine ⟨(w.append r).length, ?_, ?_, ?_⟩
      · simp [w', step]
      · simp only [w', Walk.getVert_append', le_refl, ↓reduceIte, Walk.getVert_length]
      · simp [w', step, Walk.getVert_append']
    · obtain ⟨k, hk, hk1, hk2⟩ := hw q hq'
      have hk_len : k ≤ w.length := hk.le
      have hk1_len : k + 1 ≤ w.length := hk
      have hkr : k ≤ (w.append r).length := by simp [Walk.length_append]; omega
      have hk1r : k + 1 ≤ (w.append r).length := by simp [Walk.length_append]; omega
      refine ⟨k, ?_, ?_, ?_⟩
      · simp [w', step, Walk.length_append]; omega
      · simp only [w', Walk.getVert_append', hkr, ↓reduceIte, hk_len, hk1]
      · simp only [w', Walk.getVert_append', hk1r, ↓reduceIte, hk1_len, hk2]

private lemma adj_of_adjOrEq_of_ne {V : Type*} {P : SimpleGraph V} {x y : V}
    (h : P.AdjOrEq x y) (hne : x ≠ y) : P.Adj x y := by
  rcases adjOrEq_iff.mp h with hadj | heq
  · exact hadj
  · exact absurd heq hne

private lemma subgraph_map_connected {α β : Type*} {P₁ : SimpleGraph α} {P₂ : SimpleGraph β}
    (f : P₁ →g P₂) {H : P₁.Subgraph} (hH : H.Connected) : (H.map f).Connected := by
  obtain ⟨p₀, hp₀⟩ := hH.nonempty
  have : Nonempty (H.map f).verts := ⟨⟨f p₀, p₀, hp₀, rfl⟩⟩
  let φ : H.coe →g (H.map f).coe :=
    ⟨fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩, fun hadj ↦ ⟨_, _, hadj, rfl, rfl⟩⟩
  refine ⟨⟨?_⟩⟩
  rintro ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩
  exact (hH.coe ⟨p, hp⟩ ⟨q, hq⟩).map φ

private lemma boxProd_top_connected {V : Type*} {H : SimpleGraph V} (hH : H.Connected) :
    (⊤ : (H □ H).Subgraph).Connected := by
  obtain ⟨v₀⟩ := hH.nonempty
  have : Nonempty (⊤ : (H □ H).Subgraph).verts := ⟨⟨(v₀, v₀), trivial⟩⟩
  let φ : H □ H →g (⊤ : (H □ H).Subgraph).coe := ⟨fun p ↦ ⟨p, trivial⟩, fun h ↦ h⟩
  refine ⟨⟨?_⟩⟩
  rintro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩
  obtain ⟨w₁⟩ := hH a₁ a₂
  obtain ⟨w₂⟩ := hH b₁ b₂
  exact Reachable.map φ ⟨(w₁.boxProdLeft H b₁).append (w₂.boxProdRight H a₂)⟩

private lemma projDistMin_le_toNat_radius_of_ne_top {V : Type*} {H : SimpleGraph V}
    (hH : H.Connected) (hr : H.radius ≠ ⊤) {P : SimpleGraph (V × V)} {Z : P.Subgraph}
    (hspan : Z.SpansBothFactors) : Z.projDistMin H ≤ H.radius.toNat := by
  have : Nonempty V := hH.nonempty
  obtain ⟨c, hc⟩ := H.exists_eccent_eq_radius
  obtain ⟨w, hw⟩ := (Subgraph.spansBothFactors_iff.mp hspan c).1
  have hdist : H.dist c w ≤ H.radius.toNat := by
    rw [← ENat.natCast_le_natCast, (hH c w).coe_dist_eq_edist, ENat.natCast_toNat hr]
    exact hc ▸ H.edist_le_eccent
  exact (Z.projDistMin_le H hw).trans hdist

private lemma traversalSpanSet_bddAbove_of_ne_top {V : Type*} {H : SimpleGraph V}
    (hH : H.Connected) (hr : H.radius ≠ ⊤) (P : SimpleGraph (V × V)) :
    BddAbove (H.traversalSpanSet P) :=
  ⟨H.radius.toNat, by
    rintro _ ⟨Z, ⟨_, hspan⟩, rfl⟩
    exact projDistMin_le_toNat_radius_of_ne_top hH hr hspan⟩

variable {W V : Type*} {K : SimpleGraph W} {H : SimpleGraph V}

/-- If `(f, g)` is a traversal pair from `K` to `P` and both `f` and `g` are edge surjective onto
`H`, then `traversalSubgraph P K f g` edge-spans both factors relative to `H`. -/
theorem IsTraversalPair.edgeSpansBothFactors_traversalSubgraph
    {P : SimpleGraph (V × V)} {f g : W → V}
    (h : IsTraversalPair P K f g)
    (hf : IsEdgeSurjective K H f) (hg : IsEdgeSurjective K H g) :
    Subgraph.EdgeSpansBothFactors (traversalSubgraph P K f g) H := by
  refine Subgraph.edgeSpansBothFactors_iff.mpr
    ⟨IsTraversalPair.spansBothFactors_traversalSubgraph h, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨x, y, hxy, rfl, rfl⟩ := (isEdgeSurjective_iff.mp hf).2 huv
    have hne : (f x, g x) ≠ (f y, g y) := fun heq ↦ H.ne_of_adj huv (congrArg Prod.fst heq)
    exact ⟨(f x, g x), (f y, g y),
      ⟨adj_of_adjOrEq_of_ne (IsTraversalPair.map_adj h hxy) hne, x, y, hxy, rfl, rfl⟩, rfl, rfl⟩
  · obtain ⟨x, y, hxy, rfl, rfl⟩ := (isEdgeSurjective_iff.mp hg).2 huv
    have hne : (f x, g x) ≠ (f y, g y) := fun heq ↦ H.ne_of_adj huv (congrArg Prod.snd heq)
    exact ⟨(f x, g x), (f y, g y),
      ⟨adj_of_adjOrEq_of_ne (IsTraversalPair.map_adj h hxy) hne, x, y, hxy, rfl, rfl⟩, rfl, rfl⟩

/-- Every edge-surjective traversal pair `(f, g)` contributes `H.pairDistMin f g` to
`traversalEdgeSpanSet H P`. -/
theorem IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet (H : SimpleGraph V)
    {P : SimpleGraph (V × V)} {f g : W → V}
    (h : IsTraversalPair P K f g)
    (hf : IsEdgeSurjective K H f) (hg : IsEdgeSurjective K H g) :
    H.pairDistMin f g ∈ traversalEdgeSpanSet H P := by
  rw [traversalEdgeSpanSet_def]
  exact ⟨traversalSubgraph P K f g,
    ⟨IsTraversalPair.connected_traversalSubgraph h,
      IsTraversalPair.edgeSpansBothFactors_traversalSubgraph h hf hg⟩,
    projDistMin_traversalSubgraph_eq H P K f g⟩

/-- Every finite connected edge-spanning subgraph `Z` of `P` arises from a strict edge-surjective
traversal pair on `pathGraph (n + 1)` with the exact same minimum `H`-distance. -/
theorem Subgraph.Connected.exists_strict_edgeSurjective_path [Finite V]
    {P : SimpleGraph (V × V)} {Z : P.Subgraph}
    (hZ : Z.Connected) (hspan : Subgraph.EdgeSpansBothFactors Z H) :
    ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsStrictTraversalPair P (pathGraph (n + 1)) f g ∧
      IsEdgeSurjective (pathGraph (n + 1)) H f ∧
      IsEdgeSurjective (pathGraph (n + 1)) H g ∧
      H.pairDistMin f g = Z.projDistMin H := by
  classical
  have : Fintype Z.verts := Fintype.ofFinite Z.verts
  obtain ⟨p₀, hp₀⟩ := hZ.nonempty
  obtain ⟨q₁, w₁, hw₁⟩ :=
    exists_walk_covering_list hZ.coe ⟨p₀, hp₀⟩ (Finset.univ : Finset Z.verts).toList
  let L_e : List (Z.verts × Z.verts) :=
    (Finset.univ.filter fun e : Z.verts × Z.verts ↦ Z.coe.Adj e.1 e.2).toList
  obtain ⟨q₂, w₂, hw₂⟩ :=
    exists_walk_covering_adj_pairs hZ.coe q₁ L_e fun e he ↦ by
      simpa [L_e] using he
  let w : Z.coe.Walk ⟨p₀, hp₀⟩ q₂ := w₁.append w₂
  let f : Fin (w.length + 1) → V := fun i ↦ (w.getVert i.1).1.1
  let g : Fin (w.length + 1) → V := fun i ↦ (w.getVert i.1).1.2
  have hrange : Set.range (fun i : Fin (w.length + 1) ↦ (f i, g i)) = Z.verts := by
    ext p
    simp only [Set.mem_range, f, g, Prod.mk.eta]
    refine ⟨by rintro ⟨i, rfl⟩; exact (w.getVert i.1).2, fun hp ↦ ?_⟩
    have hmem : (⟨p, hp⟩ : Z.verts) ∈ w.support := by
      rw [Walk.support_append]
      exact List.mem_append_left _ (hw₁ ⟨p, hp⟩ (by simp))
    obtain ⟨k, hget, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, congrArg Subtype.val hget⟩
  have hverts : Z.SpansBothFactors := Subgraph.EdgeSpansBothFactors.spansBothFactors hspan
  have hadj_cover : ∀ ⦃a b : Z.verts⦄, Z.coe.Adj a b →
      ∃ k : ℕ, k < w.length ∧ w.getVert k = a ∧ w.getVert (k + 1) = b := by
    intro a b hab
    have hmem : (a, b) ∈ L_e :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    obtain ⟨k, hk, hk1, hk2⟩ := hw₂ (a, b) hmem
    refine ⟨w₁.length + k, ?_, ?_, ?_⟩
    · simp [w, Walk.length_append]; omega
    · simp only [w, Walk.getVert_append]
      have hnot : ¬ w₁.length + k < w₁.length := by omega
      simp [hnot, hk1]
    · simp only [w, Walk.getVert_append]
      have hnot : ¬ w₁.length + k + 1 < w₁.length := by omega
      have hsub : w₁.length + k + 1 - w₁.length = k + 1 := by omega
      simp [hnot, hsub, hk2]
  have hf_surj : Function.Surjective f := fun v ↦ by
    obtain ⟨u, hu⟩ := (Subgraph.spansBothFactors_iff.mp hverts v).1
    rw [← hrange] at hu
    obtain ⟨i, hi⟩ := hu
    exact ⟨i, congrArg Prod.fst hi⟩
  have hg_surj : Function.Surjective g := fun v ↦ by
    obtain ⟨u, hu⟩ := (Subgraph.spansBothFactors_iff.mp hverts v).2
    rw [← hrange] at hu
    obtain ⟨i, hi⟩ := hu
    exact ⟨i, congrArg Prod.snd hi⟩
  have hstrict : IsStrictTraversalPair P (pathGraph (w.length + 1)) f g := by
    refine isStrictTraversalPair_iff.mpr
      ⟨connected_pathGraph_add_one w.length, hf_surj, hg_surj, fun i j hij ↦ ?_⟩
    rcases pathGraph_adj.mp hij with h1 | h2
    · have hadj := w.adj_getVert_succ (by omega : i.1 < w.length)
      rw [h1] at hadj
      exact Z.adj_sub hadj
    · have hadj := w.adj_getVert_succ (by omega : j.1 < w.length)
      rw [h2] at hadj
      exact (Z.adj_sub hadj).symm
  have hf_esurj : IsEdgeSurjective (pathGraph (w.length + 1)) H f := by
    refine isEdgeSurjective_iff.mpr ⟨hf_surj, fun u v huv ↦ ?_⟩
    obtain ⟨p, q, hpq, rfl, rfl⟩ := (Subgraph.edgeSpansBothFactors_iff.mp hspan).2.1 huv
    obtain ⟨k, hk, hk1, hk2⟩ :=
      hadj_cover (a := ⟨p, hpq.fst_mem⟩) (b := ⟨q, hpq.snd_mem⟩) hpq
    refine ⟨⟨k, Nat.lt_succ_of_le hk.le⟩, ⟨k + 1, Nat.succ_lt_succ hk⟩,
      pathGraph_adj.mpr (Or.inl rfl), ?_, ?_⟩
    · simp [f, hk1]
    · simp [f, hk2]
  have hg_esurj : IsEdgeSurjective (pathGraph (w.length + 1)) H g := by
    refine isEdgeSurjective_iff.mpr ⟨hg_surj, fun u v huv ↦ ?_⟩
    obtain ⟨p, q, hpq, rfl, rfl⟩ := (Subgraph.edgeSpansBothFactors_iff.mp hspan).2.2 huv
    obtain ⟨k, hk, hk1, hk2⟩ :=
      hadj_cover (a := ⟨p, hpq.fst_mem⟩) (b := ⟨q, hpq.snd_mem⟩) hpq
    refine ⟨⟨k, Nat.lt_succ_of_le hk.le⟩, ⟨k + 1, Nat.succ_lt_succ hk⟩,
      pathGraph_adj.mpr (Or.inl rfl), ?_, ?_⟩
    · simp [g, hk1]
    · simp [g, hk2]
  have hdist : H.pairDistMin f g = Z.projDistMin H := by
    have hset : (Set.range fun i : Fin (w.length + 1) ↦ H.dist (f i) (g i)) =
        (fun p : V × V ↦ H.dist p.1 p.2) '' Z.verts :=
      (Set.range_comp (fun p : V × V ↦ H.dist p.1 p.2)
        (fun i : Fin (w.length + 1) ↦ (f i, g i))).trans (congrArg _ hrange)
    rw [pairDistMin_def, Subgraph.projDistMin_def, hset]
  exact ⟨w.length, f, g, hstrict, hf_esurj, hg_esurj, hdist⟩

/-- Connected-domain characterization of `traversalEdgeSpanSet H P`. -/
theorem traversalEdgeSpanSet_eq_traversalPairDistSet.{u} {V : Type u} (H : SimpleGraph V)
    (P : SimpleGraph (V × V)) :
    traversalEdgeSpanSet H P =
      {d : ℕ | ∃ (W : Type u) (K : SimpleGraph W) (f g : W → V),
        IsTraversalPair P K f g ∧
        IsEdgeSurjective K H f ∧ IsEdgeSurjective K H g ∧
        H.pairDistMin f g = d} := by
  ext d
  refine ⟨?_, fun ⟨W, K, f, g, hp, hf, hg, hd⟩ ↦
    hd ▸ IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet H hp hf hg⟩
  rw [traversalEdgeSpanSet_def]
  rintro ⟨Z, ⟨hZ, hspan⟩, rfl⟩
  obtain ⟨hf1, hf2⟩ := Subgraph.edgeSpansBothFactors_iff_isEdgeSurjective.mp hspan
  refine ⟨Z.verts, Z.coe, fun p ↦ p.1.1, fun p ↦ p.1.2,
    isTraversalPair_iff.mpr ⟨hZ.coe, hf1.surjective, hf2.surjective,
      fun _ _ hxy ↦ Or.inl (Z.adj_sub hxy)⟩,
    hf1, hf2, ?_⟩
  dsimp only
  rw [pairDistMin_def, Subgraph.projDistMin_def]
  congr 1
  ext n
  simp

/-- On a finite vertex type `V`, `traversalEdgeSpanSet H P` coincides with the set of minimum
`H`-distances realized by strict edge-surjective path traversals on `pathGraph (n + 1)`. -/
theorem traversalEdgeSpanSet_eq_strictPathDistSet [Finite V] (H : SimpleGraph V)
    (P : SimpleGraph (V × V)) :
    traversalEdgeSpanSet H P =
      {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsStrictTraversalPair P (pathGraph (n + 1)) f g ∧
        IsEdgeSurjective (pathGraph (n + 1)) H f ∧
        IsEdgeSurjective (pathGraph (n + 1)) H g ∧
        H.pairDistMin f g = d} := by
  ext d
  refine ⟨?_, ?_⟩
  · rw [traversalEdgeSpanSet_def]
    rintro ⟨Z, ⟨hZ, hspan⟩, rfl⟩
    exact Subgraph.Connected.exists_strict_edgeSurjective_path hZ hspan
  · rintro ⟨n, f, g, hp, hf, hg, rfl⟩
    exact IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet H
      (IsStrictTraversalPair.isTraversalPair hp) hf hg

/-- Every edge-span set is a subset of the corresponding vertex-span set. -/
theorem traversalEdgeSpanSet_subset_traversalSpanSet (H : SimpleGraph V)
    (P : SimpleGraph (V × V)) :
    traversalEdgeSpanSet H P ⊆ H.traversalSpanSet P := by
  rw [traversalEdgeSpanSet_def]
  rintro _ ⟨Z, ⟨hZ, hspan⟩, rfl⟩
  exact ⟨Z, ⟨hZ, Subgraph.EdgeSpansBothFactors.spansBothFactors hspan⟩, rfl⟩

/-- If `H` is finite and connected, `traversalEdgeSpanSet H P` is bounded above by
`H.radius.toNat`. -/
theorem traversalEdgeSpanSet_bddAbove [Finite V] (hH : H.Connected) (P : SimpleGraph (V × V)) :
    BddAbove (traversalEdgeSpanSet H P) :=
  (H.traversalSpanSet_bddAbove hH P).mono (traversalEdgeSpanSet_subset_traversalSpanSet H P)

/-- For a finite connected graph `H`, `traversalEdgeSpan H P ≤ H.traversalVertexSpan P`. -/
theorem traversalEdgeSpan_le_traversalVertexSpan [Finite V] (hH : H.Connected)
    (P : SimpleGraph (V × V)) :
    traversalEdgeSpan H P ≤ H.traversalVertexSpan P := by
  rw [traversalEdgeSpan_def, traversalVertexSpan_def]
  exact csSup_le' fun _ hd ↦
    le_csSup (H.traversalSpanSet_bddAbove hH P)
      (traversalEdgeSpanSet_subset_traversalSpanSet H P hd)

/-- Extended-natural (`ℕ∞`) radius upper bound for `traversalEdgeSpan`. -/
theorem coe_traversalEdgeSpan_le_radius (hH : H.Connected) (P : SimpleGraph (V × V)) :
    (traversalEdgeSpan H P : ℕ∞) ≤ H.radius := by
  by_cases hr : H.radius = ⊤
  · simp [hr]
  · rw [traversalEdgeSpan_def, traversalEdgeSpanSet_def, ← ENat.natCast_toNat hr, Nat.cast_le]
    refine csSup_le' ?_
    rintro d ⟨Z, ⟨_, hspan⟩, rfl⟩
    exact projDistMin_le_toNat_radius_of_ne_top hH hr
      (Subgraph.EdgeSpansBothFactors.spansBothFactors hspan)

/-- Natural-number radius upper bound for `traversalEdgeSpan` on a finite connected graph. -/
theorem traversalEdgeSpan_le_toNat_radius [Finite V] (hH : H.Connected)
    (P : SimpleGraph (V × V)) :
    traversalEdgeSpan H P ≤ H.radius.toNat := by
  rw [traversalEdgeSpan_def, traversalEdgeSpanSet_def]
  refine csSup_le' ?_
  rintro d ⟨Z, ⟨_, hspan⟩, rfl⟩
  exact projDistMin_le_toNat_radius_of_ne_top hH hH.radius_ne_top
    (Subgraph.EdgeSpansBothFactors.spansBothFactors hspan)

/-- Subgraph lower bound for `traversalEdgeSpan`. -/
theorem le_traversalEdgeSpan_of_subgraph [Finite V] (hH : H.Connected)
    {P : SimpleGraph (V × V)} {Z : P.Subgraph}
    (hZ : Z.Connected) (hspan : Subgraph.EdgeSpansBothFactors Z H) :
    Z.projDistMin H ≤ traversalEdgeSpan H P := by
  rw [traversalEdgeSpan_def]
  refine le_csSup (traversalEdgeSpanSet_bddAbove hH P) ?_
  rw [traversalEdgeSpanSet_def]
  exact ⟨Z, ⟨hZ, hspan⟩, rfl⟩

/-- Upper-bound characterization of `traversalEdgeSpan` over connected edge-spanning subgraphs. -/
theorem traversalEdgeSpan_le_iff_forall_subgraph [Finite V] (hH : H.Connected)
    {P : SimpleGraph (V × V)} {d : ℕ} :
    traversalEdgeSpan H P ≤ d ↔
      ∀ Z : P.Subgraph, Z.Connected → Subgraph.EdgeSpansBothFactors Z H → Z.projDistMin H ≤ d := by
  refine ⟨fun h Z hZ hspan ↦ (le_traversalEdgeSpan_of_subgraph hH hZ hspan).trans h, fun h ↦ ?_⟩
  rw [traversalEdgeSpan_def, traversalEdgeSpanSet_def]
  refine csSup_le' ?_
  rintro x ⟨Z, ⟨hZ, hspan⟩, rfl⟩
  exact h Z hZ hspan

/-- Monotonicity of `traversalEdgeSpan` in the product graph `P` for finite connected `H`. -/
theorem traversalEdgeSpan_mono [Finite V] (hH : H.Connected)
    {P₁ P₂ : SimpleGraph (V × V)} (hle : P₁ ≤ P₂) :
    traversalEdgeSpan H P₁ ≤ traversalEdgeSpan H P₂ := by
  rw [traversalEdgeSpan_def, traversalEdgeSpanSet_def]
  refine csSup_le' ?_
  rintro _ ⟨Z, ⟨hZ, hspan⟩, rfl⟩
  have hZ' : (Z.map (Hom.ofLE hle)).Connected := subgraph_map_connected (Hom.ofLE hle) hZ
  have hspan' : Subgraph.EdgeSpansBothFactors (Z.map (Hom.ofLE hle)) H := by
    rw [Subgraph.edgeSpansBothFactors_iff, Subgraph.spansBothFactors_iff] at hspan ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro v
      obtain ⟨⟨w, hw⟩, ⟨u, hu⟩⟩ := hspan.1 v
      exact ⟨⟨w, (v, w), hw, rfl⟩, ⟨u, (u, v), hu, rfl⟩⟩
    · intro u v huv
      obtain ⟨p, q, hpq, hp, hq⟩ := hspan.2.1 huv
      exact ⟨p, q, ⟨p, q, hpq, rfl, rfl⟩, hp, hq⟩
    · intro u v huv
      obtain ⟨p, q, hpq, hp, hq⟩ := hspan.2.2 huv
      exact ⟨p, q, ⟨p, q, hpq, rfl, rfl⟩, hp, hq⟩
  have hproj : Z.projDistMin H = (Z.map (Hom.ofLE hle)).projDistMin H := by
    simp [Subgraph.projDistMin_def, Subgraph.map_verts]
  dsimp only
  rw [hproj]
  exact le_traversalEdgeSpan_of_subgraph hH hZ' hspan'

private lemma traversalEdgeSpanSet_nonempty_of_diag (hH : H.Connected)
    {P : SimpleGraph (V × V)} (hdiag : ∀ ⦃u v : V⦄, H.Adj u v → P.Adj (u, u) (v, v)) :
    (traversalEdgeSpanSet H P).Nonempty := by
  have hp : IsTraversalPair P H id id :=
    isTraversalPair_iff.mpr
      ⟨hH, Function.surjective_id, Function.surjective_id, fun _ _ huv ↦ Or.inl (hdiag huv)⟩
  have he : IsEdgeSurjective H H id :=
    isEdgeSurjective_iff.mpr ⟨Function.surjective_id, fun u v huv ↦ ⟨u, v, huv, rfl, rfl⟩⟩
  exact ⟨H.pairDistMin id id, IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet H hp he he⟩

private lemma traversalEdgeSpanSet_boxProd_nonempty (hH : H.Connected) :
    (traversalEdgeSpanSet H (H □ H)).Nonempty := by
  rw [traversalEdgeSpanSet_def]
  refine ⟨(⊤ : (H □ H).Subgraph).projDistMin H, ⊤, ⟨boxProd_top_connected hH, ?_⟩, rfl⟩
  rw [Subgraph.edgeSpansBothFactors_iff, Subgraph.spansBothFactors_iff]
  refine ⟨fun v ↦ ⟨⟨v, trivial⟩, ⟨v, trivial⟩⟩, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · exact ⟨(u, u), (v, u), boxProd_adj_left.mpr huv, rfl, rfl⟩
  · exact ⟨(u, u), (u, v), boxProd_adj_right.mpr huv, rfl, rfl⟩

private lemma traversalEdgeSpan_eq_zero_of_subsingleton [Subsingleton V] (H : SimpleGraph V)
    (P : SimpleGraph (V × V)) : traversalEdgeSpan H P = 0 := by
  rw [traversalEdgeSpan_def, traversalEdgeSpanSet_def]
  apply Nat.eq_zero_of_le_zero
  refine csSup_le' ?_
  rintro _ ⟨Z, ⟨hZ, _⟩, rfl⟩
  obtain ⟨p, hp⟩ := hZ.nonempty
  exact (Z.projDistMin_le H hp).trans (by simp [Subsingleton.elim p.1 p.2])

private lemma traversalEdgeSpanSet_subset_of_iso {V' : Type*} {H' : SimpleGraph V'}
    {P : SimpleGraph (V × V)} {P' : SimpleGraph (V' × V')}
    (e : H ≃g H') (eP : P ≃g P') (hmap : ∀ p : V × V, eP p = (e p.1, e p.2)) :
    traversalEdgeSpanSet H P ⊆ traversalEdgeSpanSet H' P' := by
  rw [traversalEdgeSpanSet_def, traversalEdgeSpanSet_def]
  rintro _ ⟨Z, ⟨hZ, hspan⟩, rfl⟩
  refine ⟨Z.map eP.toHom, ⟨subgraph_map_connected eP.toHom hZ, ?_⟩, ?_⟩
  · rw [Subgraph.edgeSpansBothFactors_iff, Subgraph.spansBothFactors_iff] at hspan ⊢
    refine ⟨fun v' ↦ ?_, fun u' v' huv' ↦ ?_, fun u' v' huv' ↦ ?_⟩
    · obtain ⟨⟨w, hw⟩, ⟨u, hu⟩⟩ := hspan.1 (e.symm v')
      exact ⟨⟨e w, (e.symm v', w), hw, by change eP _ = _; simp [hmap]⟩,
        ⟨e u, (u, e.symm v'), hu, by change eP _ = _; simp [hmap]⟩⟩
    · obtain ⟨p, q, hpq, hp, hq⟩ := hspan.2.1 (e.symm.map_rel_iff.mpr huv')
      refine ⟨eP p, eP q, ⟨p, q, hpq, rfl, rfl⟩, ?_, ?_⟩
      · simp [hmap, hp]
      · simp [hmap, hq]
    · obtain ⟨p, q, hpq, hp, hq⟩ := hspan.2.2 (e.symm.map_rel_iff.mpr huv')
      refine ⟨eP p, eP q, ⟨p, q, hpq, rfl, rfl⟩, ?_, ?_⟩
      · simp [hmap, hp]
      · simp [hmap, hq]
  · simp only [Subgraph.projDistMin_def, Subgraph.map_verts]
    congr 1; ext d
    simp only [Set.mem_image]
    refine ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp,
        by change H.dist p.1 p.2 = H'.dist (eP p).1 (eP p).2; rw [hmap p, e.dist_eq]⟩,
      by rintro ⟨p, hp, rfl⟩; exact ⟨eP.toHom p, ⟨p, hp, rfl⟩,
        by change H'.dist (eP p).1 (eP p).2 = H.dist p.1 p.2; rw [hmap p, e.dist_eq]⟩⟩

private lemma traversalEdgeSpan_congr {V' : Type*} {H' : SimpleGraph V'}
    {P : SimpleGraph (V × V)} {P' : SimpleGraph (V' × V')}
    (e : H ≃g H') (eP : P ≃g P') (hmap : ∀ p : V × V, eP p = (e p.1, e p.2)) :
    traversalEdgeSpan H P = traversalEdgeSpan H' P' := by
  have hmap_symm : ∀ q : V' × V', eP.symm q = (e.symm q.1, e.symm q.2) := fun q ↦ by
    apply eP.injective; rw [eP.apply_symm_apply, hmap]; simp
  rw [traversalEdgeSpan_def, traversalEdgeSpan_def,
    Set.Subset.antisymm (traversalEdgeSpanSet_subset_of_iso e eP hmap)
      (traversalEdgeSpanSet_subset_of_iso e.symm eP.symm hmap_symm)]

end EdgeSpanEngine

/-! ### 2. Strong Span Equivalences (`obs:1`, `prop:strongSpans`, Product Theorems) -/

section StrongSpan

variable {W V : Type*} {K : SimpleGraph W} {H : SimpleGraph V}

private lemma strongEdgeSpan_set_eq [Finite V] (H : SimpleGraph V) :
    {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsWeakHom (pathGraph (n + 1)) H f ∧ IsWeakHom (pathGraph (n + 1)) H g ∧
      IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
      H.pairDistMin f g = d} =
    traversalEdgeSpanSet H (H ⊠ H) := by
  rw [traversalEdgeSpanSet_eq_strictPathDistSet H (H ⊠ H)]
  ext d
  constructor
  · rintro ⟨n, f, g, hf, hg, hfe, hge, rfl⟩
    have hp : IsTraversalPair (H ⊠ H) (pathGraph (n + 1)) f g :=
      isTraversalPair_iff.mpr
        ⟨connected_pathGraph_add_one n, hfe.surjective, hge.surjective, fun _ _ huv ↦
          strongProd_adjOrEq_iff.mpr ⟨isWeakHom_iff.mp hf huv, isWeakHom_iff.mp hg huv⟩⟩
    obtain ⟨m, f', g', hstrict, hfe', hge', hdist⟩ :=
      Subgraph.Connected.exists_strict_edgeSurjective_path
        (IsTraversalPair.connected_traversalSubgraph hp)
        (IsTraversalPair.edgeSpansBothFactors_traversalSubgraph hp hfe hge)
    exact ⟨m, f', g', hstrict, hfe', hge',
      hdist.trans (projDistMin_traversalSubgraph_eq H (H ⊠ H) (pathGraph (n + 1)) f g)⟩
  · rintro ⟨n, f, g, hstrict, hfe, hge, rfl⟩
    refine ⟨n, f, g, isWeakHom_iff.mpr fun _ _ huv ↦ ?_, isWeakHom_iff.mpr fun _ _ huv ↦ ?_,
      hfe, hge, rfl⟩
    · exact (strongProd_adjOrEq_iff.mp
        (IsTraversalPair.map_adj (IsStrictTraversalPair.isTraversalPair hstrict) huv)).1
    · exact (strongProd_adjOrEq_iff.mp
        (IsTraversalPair.map_adj (IsStrictTraversalPair.isTraversalPair hstrict) huv)).2

private lemma strongVertexSpanPath_set_eq [Finite V] (H : SimpleGraph V) :
    {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsWeakHom (pathGraph (n + 1)) H f ∧ IsWeakHom (pathGraph (n + 1)) H g ∧
      Function.Surjective f ∧ Function.Surjective g ∧
      H.pairDistMin f g = d} =
    H.traversalSpanSet (H ⊠ H) := by
  rw [traversalSpanSet_eq_strictPathDistSet H (H ⊠ H)]
  ext d
  constructor
  · rintro ⟨n, f, g, hf, hg, hfs, hgs, rfl⟩
    have hp : IsTraversalPair (H ⊠ H) (pathGraph (n + 1)) f g :=
      isTraversalPair_iff.mpr ⟨connected_pathGraph_add_one n, hfs, hgs, fun _ _ huv ↦
        strongProd_adjOrEq_iff.mpr ⟨isWeakHom_iff.mp hf huv, isWeakHom_iff.mp hg huv⟩⟩
    obtain ⟨l, f', g', hstrict, hdist⟩ :=
      (IsTraversalPair.connected_traversalSubgraph hp).exists_isStrictTraversalPair
        (IsTraversalPair.spansBothFactors_traversalSubgraph hp)
    exact ⟨l, f', g', hstrict,
      hdist.trans (projDistMin_traversalSubgraph_eq H (H ⊠ H) (pathGraph (n + 1)) f g)⟩
  · rintro ⟨l, f, g, hstrict, rfl⟩
    have hs := isStrictTraversalPair_iff.mp hstrict
    have hne0 : l ≠ 0 := fun hl0 ↦ by
      subst hl0
      exact not_isEmpty_iff.mpr hs.1.nonempty inferInstance
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    subst hn
    refine ⟨n, f, g, isWeakHom_iff.mpr fun _ _ huv ↦ ?_, isWeakHom_iff.mpr fun _ _ huv ↦ ?_,
      hs.2.1, hs.2.2.1, rfl⟩
    · exact (strongProd_adjOrEq_iff.mp
        (IsTraversalPair.map_adj (IsStrictTraversalPair.isTraversalPair hstrict) huv)).1
    · exact (strongProd_adjOrEq_iff.mp
        (IsTraversalPair.map_adj (IsStrictTraversalPair.isTraversalPair hstrict) huv)).2

/-- **Theorem 3.3 (`thm:s-edgeSpanOnStrongProduct`)**: `strongEdgeSpan H` equals
`traversalEdgeSpan H (H ⊠ H)`. -/
theorem strongEdgeSpan_eq_traversalEdgeSpan [Finite V] (H : SimpleGraph V) :
    strongEdgeSpan H = traversalEdgeSpan H (H ⊠ H) := by
  rw [strongEdgeSpan_def, traversalEdgeSpan_def, strongEdgeSpan_set_eq]

/-- Explicit subgraph supremum form of `thm:s-edgeSpanOnStrongProduct`. -/
theorem strongEdgeSpan_eq_sSup_subgraph [Finite V] (H : SimpleGraph V) :
    strongEdgeSpan H =
      sSup ((fun Z : (H ⊠ H).Subgraph ↦ Z.projDistMin H) ''
        {Z : (H ⊠ H).Subgraph | Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H}) := by
  rw [strongEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def, traversalEdgeSpanSet_def]

/-- **Theorem 3.2 (`thm:s-vertexSpanOnStrongProduct`)**: `strongVertexSpanPath H` coincides with
the canonical `PaperLib` invariant `H.strongVertexSpan`. -/
theorem strongVertexSpanPath_eq_strongVertexSpan [Finite V] (H : SimpleGraph V) :
    strongVertexSpanPath H = H.strongVertexSpan := by
  rw [strongVertexSpanPath_def, strongVertexSpan_def, traversalVertexSpan_def,
    strongVertexSpanPath_set_eq]

/-- Explicit subgraph supremum form of `thm:s-vertexSpanOnStrongProduct`. -/
theorem strongVertexSpanPath_eq_sSup_subgraph [Finite V] (H : SimpleGraph V) :
    strongVertexSpanPath H =
      sSup ((fun Z : (H ⊠ H).Subgraph ↦ Z.projDistMin H) ''
        {Z : (H ⊠ H).Subgraph | Z.Connected ∧ Z.SpansBothFactors}) :=
  (strongVertexSpanPath_eq_strongVertexSpan H).trans (strongVertexSpan_eq_sSup_subgraph H)

/-- **Observation 3.1 (`obs:1`, nonemptiness)**: the path edge-span set for `H ⊠ H` is nonempty. -/
theorem strongEdgeSpanSet_nonempty [Finite V] (hH : H.Connected) :
    {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsWeakHom (pathGraph (n + 1)) H f ∧ IsWeakHom (pathGraph (n + 1)) H g ∧
      IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
      H.pairDistMin f g = d}.Nonempty := by
  rw [strongEdgeSpan_set_eq]
  exact traversalEdgeSpanSet_nonempty_of_diag hH fun _ _ huv ↦
    tensorProd_le_strongProd H H (tensorProd_adj.mpr ⟨huv, huv⟩)

/-- **Observation 3.1 (`obs:1`, nonemptiness)**: the path vertex-span set for `H ⊠ H` is
nonempty. -/
theorem strongVertexSpanPathSet_nonempty [Finite V] (hH : H.Connected) :
    {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsWeakHom (pathGraph (n + 1)) H f ∧ IsWeakHom (pathGraph (n + 1)) H g ∧
      Function.Surjective f ∧ Function.Surjective g ∧
      H.pairDistMin f g = d}.Nonempty := by
  obtain ⟨d, n, f, g, hf, hg, hfe, hge, rfl⟩ := strongEdgeSpanSet_nonempty hH
  exact ⟨_, n, f, g, hf, hg, hfe.surjective, hge.surjective, rfl⟩

/-- **Observation 3.1 (`obs:1`)**: `strongEdgeSpan H ≤ H.strongVertexSpan`. -/
theorem strongEdgeSpan_le_strongVertexSpan [Finite V] (hH : H.Connected) :
    strongEdgeSpan H ≤ H.strongVertexSpan := by
  rw [strongEdgeSpan_eq_traversalEdgeSpan, strongVertexSpan_def]
  exact traversalEdgeSpan_le_traversalVertexSpan hH (H ⊠ H)

/-- **Observation 3.1 (`obs:1`)**: `strongEdgeSpan H ≤ strongVertexSpanPath H`. -/
theorem strongEdgeSpan_le_strongVertexSpanPath [Finite V] (hH : H.Connected) :
    strongEdgeSpan H ≤ strongVertexSpanPath H := by
  rw [strongVertexSpanPath_eq_strongVertexSpan]
  exact strongEdgeSpan_le_strongVertexSpan hH

/-- **Observation 3.1 (`obs:1`, radius bound)**: `strongEdgeSpan H ≤ H.radius.toNat`. -/
theorem strongEdgeSpan_le_toNat_radius [Finite V] (hH : H.Connected) :
    strongEdgeSpan H ≤ H.radius.toNat :=
  (strongEdgeSpan_le_strongVertexSpan hH).trans hH.strongVertexSpan_le_toNat_radius

/-- **Observation 3.1 (`obs:1`, `ℕ∞` radius bound)**: `(strongEdgeSpan H : ℕ∞) ≤ H.radius`. -/
theorem coe_strongEdgeSpan_le_radius [Finite V] (hH : H.Connected) :
    (strongEdgeSpan H : ℕ∞) ≤ H.radius := by
  rw [strongEdgeSpan_eq_traversalEdgeSpan]
  exact coe_traversalEdgeSpan_le_radius hH (H ⊠ H)

/-- **Proposition 3.2 (`prop:strongSpans`, vertex variant)**: paths may be replaced by any
connected graph `K` with surjective weak homomorphisms. -/
theorem strongVertexSpanPath_eq_sSup_connected.{u} {V : Type u} [Finite V] (H : SimpleGraph V) :
    strongVertexSpanPath H =
      sSup {d : ℕ | ∃ (W : Type u) (K : SimpleGraph W) (f g : W → V),
        K.Connected ∧ IsWeakHom K H f ∧ IsWeakHom K H g ∧
        Function.Surjective f ∧ Function.Surjective g ∧
        H.pairDistMin f g = d} := by
  rw [strongVertexSpanPath_eq_strongVertexSpan, strongVertexSpan_def, traversalVertexSpan_def,
    traversalSpanSet_eq_traversalPairDistSet]
  congr 1; ext d; constructor
  · rintro ⟨W, K, f, g, hp, rfl⟩
    rw [isTraversalPair_iff] at hp
    exact ⟨W, K, f, g, hp.1,
      isWeakHom_iff.mpr fun _ _ huv ↦ (strongProd_adjOrEq_iff.mp (hp.2.2.2 huv)).1,
      isWeakHom_iff.mpr fun _ _ huv ↦ (strongProd_adjOrEq_iff.mp (hp.2.2.2 huv)).2,
      hp.2.1, hp.2.2.1, rfl⟩
  · rintro ⟨W, K, f, g, hK, hf, hg, hfs, hgs, rfl⟩
    exact ⟨W, K, f, g, isTraversalPair_iff.mpr ⟨hK, hfs, hgs, fun _ _ huv ↦
      strongProd_adjOrEq_iff.mpr ⟨isWeakHom_iff.mp hf huv, isWeakHom_iff.mp hg huv⟩⟩, rfl⟩

/-- **Proposition 3.2 (`prop:strongSpans`, edge variant)**: paths may be replaced by any connected
graph `K` with edge-surjective weak homomorphisms. -/
theorem strongEdgeSpan_eq_sSup_connected.{u} {V : Type u} [Finite V] (H : SimpleGraph V) :
    strongEdgeSpan H =
      sSup {d : ℕ | ∃ (W : Type u) (K : SimpleGraph W) (f g : W → V),
        K.Connected ∧ IsWeakHom K H f ∧ IsWeakHom K H g ∧
        IsEdgeSurjective K H f ∧ IsEdgeSurjective K H g ∧
        H.pairDistMin f g = d} := by
  rw [strongEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def,
    traversalEdgeSpanSet_eq_traversalPairDistSet]
  congr 1; ext d; constructor
  · rintro ⟨W, K, f, g, hp, hfe, hge, rfl⟩
    rw [isTraversalPair_iff] at hp
    exact ⟨W, K, f, g, hp.1,
      isWeakHom_iff.mpr fun _ _ huv ↦ (strongProd_adjOrEq_iff.mp (hp.2.2.2 huv)).1,
      isWeakHom_iff.mpr fun _ _ huv ↦ (strongProd_adjOrEq_iff.mp (hp.2.2.2 huv)).2,
      hfe, hge, rfl⟩
  · rintro ⟨W, K, f, g, hK, hf, hg, hfe, hge, rfl⟩
    exact ⟨W, K, f, g, isTraversalPair_iff.mpr ⟨hK, hfe.surjective, hge.surjective,
      fun _ _ huv ↦ strongProd_adjOrEq_iff.mpr
        ⟨isWeakHom_iff.mp hf huv, isWeakHom_iff.mp hg huv⟩⟩, hfe, hge, rfl⟩

/-- Lower bound on `H.strongVertexSpan` from any connected domain `K` (universe-polymorphic in
`W`). -/
theorem le_strongVertexSpan_of_connected [Finite V] (hH : H.Connected)
    (hK : K.Connected) {f g : W → V}
    (hf : IsWeakHom K H f) (hg : IsWeakHom K H g)
    (hfs : Function.Surjective f) (hgs : Function.Surjective g) :
    H.pairDistMin f g ≤ H.strongVertexSpan := by
  have hp : IsTraversalPair (H ⊠ H) K f g :=
    isTraversalPair_iff.mpr ⟨hK, hfs, hgs, fun _ _ huv ↦
      strongProd_adjOrEq_iff.mpr ⟨isWeakHom_iff.mp hf huv, isWeakHom_iff.mp hg huv⟩⟩
  exact le_csSup (H.traversalSpanSet_bddAbove hH (H ⊠ H))
    (IsTraversalPair.pairDistMin_mem_traversalSpanSet H hp)

/-- Lower bound on `strongEdgeSpan H` from any connected domain `K` (universe-polymorphic in
`W`). -/
theorem le_strongEdgeSpan_of_connected [Finite V] (hH : H.Connected)
    (hK : K.Connected) {f g : W → V}
    (hf : IsWeakHom K H f) (hg : IsWeakHom K H g)
    (hfe : IsEdgeSurjective K H f) (hge : IsEdgeSurjective K H g) :
    H.pairDistMin f g ≤ strongEdgeSpan H := by
  rw [strongEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def]
  have hp : IsTraversalPair (H ⊠ H) K f g :=
    isTraversalPair_iff.mpr ⟨hK, hfe.surjective, hge.surjective, fun _ _ huv ↦
      strongProd_adjOrEq_iff.mpr ⟨isWeakHom_iff.mp hf huv, isWeakHom_iff.mp hg huv⟩⟩
  exact le_csSup (traversalEdgeSpanSet_bddAbove hH (H ⊠ H))
    (IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet H hp hfe hge)

end StrongSpan

/-! ### 3. Direct Span Equivalences (`obs:2`, `obs:pathtoconnDirect`, Product Theorem) -/

section DirectSpan

variable {W V : Type*} {K : SimpleGraph W} {H : SimpleGraph V}

private lemma directEdgeSpan_set_eq [Finite V] (H : SimpleGraph V) :
    {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsAlignedWeakHom (pathGraph (n + 1)) H f g ∧
      IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
      H.pairDistMin f g = d} =
    traversalEdgeSpanSet H (H.tensorProd H) := by
  rw [traversalEdgeSpanSet_eq_strictPathDistSet H (H.tensorProd H)]
  ext d
  constructor
  · rintro ⟨n, f, g, hal, hfe, hge, rfl⟩
    have hp : IsTraversalPair (H.tensorProd H) (pathGraph (n + 1)) f g :=
      isTraversalPair_iff.mpr ⟨connected_pathGraph_add_one n, hfe.surjective, hge.surjective,
        isAlignedWeakHom_iff_adjOrEq_tensorProd.mp hal⟩
    obtain ⟨m, f', g', hstrict, hfe', hge', hdist⟩ :=
      Subgraph.Connected.exists_strict_edgeSurjective_path
        (IsTraversalPair.connected_traversalSubgraph hp)
        (IsTraversalPair.edgeSpansBothFactors_traversalSubgraph hp hfe hge)
    exact ⟨m, f', g', hstrict, hfe', hge',
      hdist.trans (projDistMin_traversalSubgraph_eq H (H.tensorProd H) (pathGraph (n + 1)) f g)⟩
  · rintro ⟨n, f, g, hstrict, hfe, hge, rfl⟩
    exact ⟨n, f, g, isAlignedWeakHom_iff_adjOrEq_tensorProd.mpr
      fun _ _ huv ↦ IsTraversalPair.map_adj (IsStrictTraversalPair.isTraversalPair hstrict) huv,
      hfe, hge, rfl⟩

private lemma directVertexSpanPath_set_eq [Finite V] (H : SimpleGraph V) :
    {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsAlignedWeakHom (pathGraph (n + 1)) H f g ∧
      Function.Surjective f ∧ Function.Surjective g ∧
      H.pairDistMin f g = d} =
    H.traversalSpanSet (H.tensorProd H) := by
  rw [traversalSpanSet_eq_strictPathDistSet H (H.tensorProd H)]
  ext d
  constructor
  · rintro ⟨n, f, g, hal, hfs, hgs, rfl⟩
    have hp : IsTraversalPair (H.tensorProd H) (pathGraph (n + 1)) f g :=
      isTraversalPair_iff.mpr ⟨connected_pathGraph_add_one n, hfs, hgs,
        isAlignedWeakHom_iff_adjOrEq_tensorProd.mp hal⟩
    obtain ⟨l, f', g', hstrict, hdist⟩ :=
      (IsTraversalPair.connected_traversalSubgraph hp).exists_isStrictTraversalPair
        (IsTraversalPair.spansBothFactors_traversalSubgraph hp)
    exact ⟨l, f', g', hstrict,
      hdist.trans (projDistMin_traversalSubgraph_eq H (H.tensorProd H) (pathGraph (n + 1)) f g)⟩
  · rintro ⟨l, f, g, hstrict, rfl⟩
    have hs := isStrictTraversalPair_iff.mp hstrict
    have hne0 : l ≠ 0 := fun hl0 ↦ by
      subst hl0
      exact not_isEmpty_iff.mpr hs.1.nonempty inferInstance
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    subst hn
    exact ⟨n, f, g, isAlignedWeakHom_iff_adjOrEq_tensorProd.mpr
      fun _ _ huv ↦ IsTraversalPair.map_adj (IsStrictTraversalPair.isTraversalPair hstrict) huv,
      hs.2.1, hs.2.2.1, rfl⟩

/-- **Theorem 3.7 (`thm:ev-spanOnDirectProduct`, edge form)**: `directEdgeSpan H` equals
`traversalEdgeSpan H (H.tensorProd H)`. -/
theorem directEdgeSpan_eq_traversalEdgeSpan [Finite V] (H : SimpleGraph V) :
    directEdgeSpan H = traversalEdgeSpan H (H.tensorProd H) := by
  rw [directEdgeSpan_def, traversalEdgeSpan_def, directEdgeSpan_set_eq]

/-- Explicit subgraph supremum form of `thm:ev-spanOnDirectProduct` (edge variant). -/
theorem directEdgeSpan_eq_sSup_subgraph [Finite V] (H : SimpleGraph V) :
    directEdgeSpan H =
      sSup ((fun Z : (H.tensorProd H).Subgraph ↦ Z.projDistMin H) ''
        {Z : (H.tensorProd H).Subgraph |
          Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H}) := by
  rw [directEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def, traversalEdgeSpanSet_def]

/-- **Theorem 3.7 (`thm:ev-spanOnDirectProduct`, vertex form)**: `directVertexSpanPath H` equals
the canonical `PaperLib` invariant `H.directVertexSpan`. -/
theorem directVertexSpanPath_eq_directVertexSpan [Finite V] (H : SimpleGraph V) :
    directVertexSpanPath H = H.directVertexSpan := by
  rw [directVertexSpanPath_def, directVertexSpan_def, traversalVertexSpan_def,
    directVertexSpanPath_set_eq]

/-- Explicit subgraph supremum form of `thm:ev-spanOnDirectProduct` (vertex variant). -/
theorem directVertexSpanPath_eq_sSup_subgraph [Finite V] (H : SimpleGraph V) :
    directVertexSpanPath H =
      sSup ((fun Z : (H.tensorProd H).Subgraph ↦ Z.projDistMin H) ''
        {Z : (H.tensorProd H).Subgraph | Z.Connected ∧ Z.SpansBothFactors}) :=
  (directVertexSpanPath_eq_directVertexSpan H).trans (directVertexSpan_eq_sSup_subgraph H)

/-- **Observation 3.5 (`obs:2`)**: `directEdgeSpan H ≤ H.directVertexSpan`. -/
theorem directEdgeSpan_le_directVertexSpan [Finite V] (hH : H.Connected) :
    directEdgeSpan H ≤ H.directVertexSpan := by
  rw [directEdgeSpan_eq_traversalEdgeSpan, directVertexSpan_def]
  exact traversalEdgeSpan_le_traversalVertexSpan hH (H.tensorProd H)

/-- **Observation 3.5 (`obs:2`)**: `directEdgeSpan H ≤ directVertexSpanPath H`. -/
theorem directEdgeSpan_le_directVertexSpanPath [Finite V] (hH : H.Connected) :
    directEdgeSpan H ≤ directVertexSpanPath H := by
  rw [directVertexSpanPath_eq_directVertexSpan]
  exact directEdgeSpan_le_directVertexSpan hH

/-- **Observation 3.5 (`obs:2`, radius bound)**: `directEdgeSpan H ≤ H.radius.toNat`. -/
theorem directEdgeSpan_le_toNat_radius [Finite V] (hH : H.Connected) :
    directEdgeSpan H ≤ H.radius.toNat :=
  (directEdgeSpan_le_directVertexSpan hH).trans hH.directVertexSpan_le_toNat_radius

/-- **Observation 3.5 (`obs:2`, `ℕ∞` radius bound)**: `(directEdgeSpan H : ℕ∞) ≤ H.radius`. -/
theorem coe_directEdgeSpan_le_radius [Finite V] (hH : H.Connected) :
    (directEdgeSpan H : ℕ∞) ≤ H.radius := by
  rw [directEdgeSpan_eq_traversalEdgeSpan]
  exact coe_traversalEdgeSpan_le_radius hH (H.tensorProd H)

/-- **Observation 3.6 (`obs:pathtoconnDirect`, vertex variant)**: paths may be replaced by any
connected graph `K` with surjective aligned weak homomorphisms. -/
theorem directVertexSpanPath_eq_sSup_connected.{u} {V : Type u} [Finite V] (H : SimpleGraph V) :
    directVertexSpanPath H =
      sSup {d : ℕ | ∃ (W : Type u) (K : SimpleGraph W) (f g : W → V),
        K.Connected ∧ IsAlignedWeakHom K H f g ∧
        Function.Surjective f ∧ Function.Surjective g ∧
        H.pairDistMin f g = d} := by
  rw [directVertexSpanPath_eq_directVertexSpan, directVertexSpan_def, traversalVertexSpan_def,
    traversalSpanSet_eq_traversalPairDistSet]
  congr 1; ext d; constructor
  · rintro ⟨W, K, f, g, hp, rfl⟩
    rw [isTraversalPair_iff] at hp
    exact ⟨W, K, f, g, hp.1, isAlignedWeakHom_iff_adjOrEq_tensorProd.mpr hp.2.2.2,
      hp.2.1, hp.2.2.1, rfl⟩
  · rintro ⟨W, K, f, g, hK, hal, hfs, hgs, rfl⟩
    exact ⟨W, K, f, g, isTraversalPair_iff.mpr
      ⟨hK, hfs, hgs, isAlignedWeakHom_iff_adjOrEq_tensorProd.mp hal⟩, rfl⟩

/-- **Observation 3.6 (`obs:pathtoconnDirect`, edge variant)**: paths may be replaced by any
connected graph `K` with edge-surjective aligned weak homomorphisms. -/
theorem directEdgeSpan_eq_sSup_connected.{u} {V : Type u} [Finite V] (H : SimpleGraph V) :
    directEdgeSpan H =
      sSup {d : ℕ | ∃ (W : Type u) (K : SimpleGraph W) (f g : W → V),
        K.Connected ∧ IsAlignedWeakHom K H f g ∧
        IsEdgeSurjective K H f ∧ IsEdgeSurjective K H g ∧
        H.pairDistMin f g = d} := by
  rw [directEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def,
    traversalEdgeSpanSet_eq_traversalPairDistSet]
  congr 1; ext d; constructor
  · rintro ⟨W, K, f, g, hp, hfe, hge, rfl⟩
    rw [isTraversalPair_iff] at hp
    exact ⟨W, K, f, g, hp.1, isAlignedWeakHom_iff_adjOrEq_tensorProd.mpr hp.2.2.2,
      hfe, hge, rfl⟩
  · rintro ⟨W, K, f, g, hK, hal, hfe, hge, rfl⟩
    exact ⟨W, K, f, g, isTraversalPair_iff.mpr
      ⟨hK, hfe.surjective, hge.surjective,
        isAlignedWeakHom_iff_adjOrEq_tensorProd.mp hal⟩, hfe, hge, rfl⟩

/-- Lower bound on `H.directVertexSpan` from any connected domain `K`. -/
theorem le_directVertexSpan_of_connected [Finite V] (hH : H.Connected)
    (hK : K.Connected) {f g : W → V}
    (hal : IsAlignedWeakHom K H f g)
    (hfs : Function.Surjective f) (hgs : Function.Surjective g) :
    H.pairDistMin f g ≤ H.directVertexSpan := by
  have hp : IsTraversalPair (H.tensorProd H) K f g :=
    isTraversalPair_iff.mpr ⟨hK, hfs, hgs, isAlignedWeakHom_iff_adjOrEq_tensorProd.mp hal⟩
  exact le_csSup (H.traversalSpanSet_bddAbove hH (H.tensorProd H))
    (IsTraversalPair.pairDistMin_mem_traversalSpanSet H hp)

/-- Lower bound on `directEdgeSpan H` from any connected domain `K`. -/
theorem le_directEdgeSpan_of_connected [Finite V] (hH : H.Connected)
    (hK : K.Connected) {f g : W → V}
    (hal : IsAlignedWeakHom K H f g)
    (hfe : IsEdgeSurjective K H f) (hge : IsEdgeSurjective K H g) :
    H.pairDistMin f g ≤ directEdgeSpan H := by
  rw [directEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def]
  have hp : IsTraversalPair (H.tensorProd H) K f g :=
    isTraversalPair_iff.mpr
      ⟨hK, hfe.surjective, hge.surjective, isAlignedWeakHom_iff_adjOrEq_tensorProd.mp hal⟩
  exact le_csSup (traversalEdgeSpanSet_bddAbove hH (H.tensorProd H))
    (IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet H hp hfe hge)

end DirectSpan

/-! ### 4. Cartesian Span Equivalences (`obs:3`, `obs:pathtoconnCart`, Product Theorem) -/

section CartesianSpan

variable {W V : Type*} {K : SimpleGraph W} {H : SimpleGraph V}

private lemma cartesianEdgeSpan_set_eq [Finite V] (H : SimpleGraph V) :
    {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsOppositeWeakHom (pathGraph (n + 1)) H f g ∧
      IsEdgeSurjective (pathGraph (n + 1)) H f ∧ IsEdgeSurjective (pathGraph (n + 1)) H g ∧
      H.pairDistMin f g = d} =
    traversalEdgeSpanSet H (H □ H) := by
  rw [traversalEdgeSpanSet_eq_strictPathDistSet H (H □ H)]
  ext d
  constructor
  · rintro ⟨n, f, g, hopp, hfe, hge, rfl⟩
    exact ⟨n, f, g, isStrictTraversalPair_iff.mpr
      ⟨connected_pathGraph_add_one n, hfe.surjective, hge.surjective,
        isOppositeWeakHom_iff_adj_boxProd.mp hopp⟩, hfe, hge, rfl⟩
  · rintro ⟨n, f, g, hstrict, hfe, hge, rfl⟩
    exact ⟨n, f, g, isOppositeWeakHom_iff_adj_boxProd.mpr
      fun _ _ huv ↦ (isStrictTraversalPair_iff.mp hstrict).2.2.2 huv, hfe, hge, rfl⟩

private lemma cartesianVertexSpanPath_set_eq [Finite V] (H : SimpleGraph V) :
    {d : ℕ | ∃ (n : ℕ) (f g : Fin (n + 1) → V),
      IsOppositeWeakHom (pathGraph (n + 1)) H f g ∧
      Function.Surjective f ∧ Function.Surjective g ∧
      H.pairDistMin f g = d} =
    H.traversalSpanSet (H □ H) := by
  rw [traversalSpanSet_eq_strictPathDistSet H (H □ H)]
  ext d
  constructor
  · rintro ⟨n, f, g, hopp, hfs, hgs, rfl⟩
    exact ⟨n + 1, f, g, isStrictTraversalPair_iff.mpr
      ⟨connected_pathGraph_add_one n, hfs, hgs,
        isOppositeWeakHom_iff_adj_boxProd.mp hopp⟩, rfl⟩
  · rintro ⟨l, f, g, hstrict, rfl⟩
    have hs := isStrictTraversalPair_iff.mp hstrict
    have hne0 : l ≠ 0 := fun hl0 ↦ by
      subst hl0
      exact not_isEmpty_iff.mpr hs.1.nonempty inferInstance
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    subst hn
    exact ⟨n, f, g, isOppositeWeakHom_iff_adj_boxProd.mpr fun _ _ huv ↦ hs.2.2.2 huv,
      hs.2.1, hs.2.2.1, rfl⟩

/-- **Theorem 3.12 (`thm:s-spanOnCartesianProduct`, edge form)**: `cartesianEdgeSpan H` equals
`traversalEdgeSpan H (H □ H)`. -/
theorem cartesianEdgeSpan_eq_traversalEdgeSpan [Finite V] (H : SimpleGraph V) :
    cartesianEdgeSpan H = traversalEdgeSpan H (H □ H) := by
  rw [cartesianEdgeSpan_def, traversalEdgeSpan_def, cartesianEdgeSpan_set_eq]

/-- Explicit subgraph supremum form of `thm:s-spanOnCartesianProduct` (edge variant). -/
theorem cartesianEdgeSpan_eq_sSup_subgraph [Finite V] (H : SimpleGraph V) :
    cartesianEdgeSpan H =
      sSup ((fun Z : (H □ H).Subgraph ↦ Z.projDistMin H) ''
        {Z : (H □ H).Subgraph | Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H}) := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def, traversalEdgeSpanSet_def]

/-- **Theorem 3.12 (`thm:s-spanOnCartesianProduct`, vertex form)**: `cartesianVertexSpanPath H`
equals the canonical `PaperLib` invariant `H.cartesianVertexSpan`. -/
theorem cartesianVertexSpanPath_eq_cartesianVertexSpan [Finite V] (H : SimpleGraph V) :
    cartesianVertexSpanPath H = H.cartesianVertexSpan := by
  rw [cartesianVertexSpanPath_def, cartesianVertexSpan_def, traversalVertexSpan_def,
    cartesianVertexSpanPath_set_eq]

/-- Explicit subgraph supremum form of `thm:s-spanOnCartesianProduct` (vertex variant). -/
theorem cartesianVertexSpanPath_eq_sSup_subgraph [Finite V] (H : SimpleGraph V) :
    cartesianVertexSpanPath H =
      sSup ((fun Z : (H □ H).Subgraph ↦ Z.projDistMin H) ''
        {Z : (H □ H).Subgraph | Z.Connected ∧ Z.SpansBothFactors}) :=
  (cartesianVertexSpanPath_eq_cartesianVertexSpan H).trans (cartesianVertexSpan_eq_sSup_subgraph H)

/-- **Observation 3.10 (`obs:3`)**: `cartesianEdgeSpan H ≤ H.cartesianVertexSpan`. -/
theorem cartesianEdgeSpan_le_cartesianVertexSpan [Finite V] (hH : H.Connected) :
    cartesianEdgeSpan H ≤ H.cartesianVertexSpan := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan, cartesianVertexSpan_def]
  exact traversalEdgeSpan_le_traversalVertexSpan hH (H □ H)

/-- **Observation 3.10 (`obs:3`)**: `cartesianEdgeSpan H ≤ cartesianVertexSpanPath H`. -/
theorem cartesianEdgeSpan_le_cartesianVertexSpanPath [Finite V] (hH : H.Connected) :
    cartesianEdgeSpan H ≤ cartesianVertexSpanPath H := by
  rw [cartesianVertexSpanPath_eq_cartesianVertexSpan]
  exact cartesianEdgeSpan_le_cartesianVertexSpan hH

/-- **Observation 3.10 (`obs:3`, radius bound)**: `cartesianEdgeSpan H ≤ H.radius.toNat`. -/
theorem cartesianEdgeSpan_le_toNat_radius [Finite V] (hH : H.Connected) :
    cartesianEdgeSpan H ≤ H.radius.toNat :=
  (cartesianEdgeSpan_le_cartesianVertexSpan hH).trans hH.cartesianVertexSpan_le_toNat_radius

/-- **Observation 3.10 (`obs:3`, `ℕ∞` radius bound)**: `(cartesianEdgeSpan H : ℕ∞) ≤ H.radius`. -/
theorem coe_cartesianEdgeSpan_le_radius [Finite V] (hH : H.Connected) :
    (cartesianEdgeSpan H : ℕ∞) ≤ H.radius := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan]
  exact coe_traversalEdgeSpan_le_radius hH (H □ H)

/-- **Observation 3.11 (`obs:pathtoconnCart`, vertex variant)**: paths may be replaced by any
connected graph `K` with surjective opposite weak homomorphisms. -/
theorem cartesianVertexSpanPath_eq_sSup_connected.{u} {V : Type u} [Finite V] (H : SimpleGraph V) :
    cartesianVertexSpanPath H =
      sSup {d : ℕ | ∃ (W : Type u) (K : SimpleGraph W) (f g : W → V),
        K.Connected ∧ IsOppositeWeakHom K H f g ∧
        Function.Surjective f ∧ Function.Surjective g ∧
        H.pairDistMin f g = d} := by
  rw [cartesianVertexSpanPath_eq_cartesianVertexSpan, cartesianVertexSpan_def,
    traversalVertexSpan_def, traversalSpanSet_eq_traversalPairDistSet]
  congr 1; ext d; constructor
  · rintro ⟨W, K, f, g, hp, rfl⟩
    obtain ⟨m, f'', g'', hs, hd'⟩ :=
      (IsTraversalPair.connected_traversalSubgraph hp).exists_isStrictTraversalPair
        (IsTraversalPair.spansBothFactors_traversalSubgraph hp)
    have hs' := isStrictTraversalPair_iff.mp hs
    obtain ⟨m₀⟩ := hs'.1.nonempty
    have : Nonempty (ULift (Fin m)) := ⟨ULift.up m₀⟩
    refine ⟨ULift (Fin m), (pathGraph m).comap ULift.down, f'' ∘ ULift.down, g'' ∘ ULift.down,
      ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x y ↦ ?_⟩
      obtain ⟨w⟩ := hs'.1 x.down y.down
      exact ⟨w.map ⟨ULift.up, fun h ↦ h⟩⟩
    · exact isOppositeWeakHom_iff_adj_boxProd.mpr fun _ _ huv ↦ hs'.2.2.2 huv
    · exact hs'.2.1.comp ULift.down_surjective
    · exact hs'.2.2.1.comp ULift.down_surjective
    · have hrg : H.pairDistMin (f'' ∘ ULift.down) (g'' ∘ ULift.down) = H.pairDistMin f'' g'' := by
        rw [pairDistMin_def, pairDistMin_def]
        congr 1
        exact ULift.down_surjective.range_comp (fun w ↦ H.dist (f'' w) (g'' w))
      exact hrg.trans (hd'.trans (projDistMin_traversalSubgraph_eq H (H □ H) K f g))
  · rintro ⟨W, K, f, g, hK, hopp, hfs, hgs, rfl⟩
    exact ⟨W, K, f, g, isTraversalPair_iff.mpr ⟨hK, hfs, hgs, fun _ _ huv ↦
      Or.inl (isOppositeWeakHom_iff_adj_boxProd.mp hopp huv)⟩, rfl⟩

/-- **Observation 3.11 (`obs:pathtoconnCart`, edge variant)**: paths may be replaced by any
connected graph `K` with edge-surjective opposite weak homomorphisms. -/
theorem cartesianEdgeSpan_eq_sSup_connected.{u} {V : Type u} [Finite V] (H : SimpleGraph V) :
    cartesianEdgeSpan H =
      sSup {d : ℕ | ∃ (W : Type u) (K : SimpleGraph W) (f g : W → V),
        K.Connected ∧ IsOppositeWeakHom K H f g ∧
        IsEdgeSurjective K H f ∧ IsEdgeSurjective K H g ∧
        H.pairDistMin f g = d} := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def,
    traversalEdgeSpanSet_eq_traversalPairDistSet]
  congr 1; ext d; constructor
  · rintro ⟨W, K, f, g, hp, hfe, hge, rfl⟩
    obtain ⟨n, f', g', hstrict, hfe', hge', hdist⟩ :=
      Subgraph.Connected.exists_strict_edgeSurjective_path
        (IsTraversalPair.connected_traversalSubgraph hp)
        (IsTraversalPair.edgeSpansBothFactors_traversalSubgraph hp hfe hge)
    have hs' := isStrictTraversalPair_iff.mp hstrict
    have : Nonempty (ULift (Fin (n + 1))) := ⟨ULift.up 0⟩
    refine ⟨ULift (Fin (n + 1)), (pathGraph (n + 1)).comap ULift.down,
      f' ∘ ULift.down, g' ∘ ULift.down, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun x y ↦ ?_⟩
      obtain ⟨w⟩ := (connected_pathGraph_add_one n) x.down y.down
      exact ⟨w.map ⟨ULift.up, fun h ↦ h⟩⟩
    · exact isOppositeWeakHom_iff_adj_boxProd.mpr fun _ _ huv ↦ hs'.2.2.2 huv
    · exact hfe'.comp_of_surjective_edges (isEdgeSurjective_iff.mpr
        ⟨ULift.down_surjective, fun u v huv ↦ ⟨ULift.up u, ULift.up v, huv, rfl, rfl⟩⟩)
    · exact hge'.comp_of_surjective_edges (isEdgeSurjective_iff.mpr
        ⟨ULift.down_surjective, fun u v huv ↦ ⟨ULift.up u, ULift.up v, huv, rfl, rfl⟩⟩)
    · have hrg : H.pairDistMin (f' ∘ ULift.down) (g' ∘ ULift.down) = H.pairDistMin f' g' := by
        rw [pairDistMin_def, pairDistMin_def]
        congr 1
        exact ULift.down_surjective.range_comp (fun w ↦ H.dist (f' w) (g' w))
      exact hrg.trans (hdist.trans (projDistMin_traversalSubgraph_eq H (H □ H) K f g))
  · rintro ⟨W, K, f, g, hK, hopp, hfe, hge, rfl⟩
    exact ⟨W, K, f, g, isTraversalPair_iff.mpr ⟨hK, hfe.surjective, hge.surjective,
      fun _ _ huv ↦ Or.inl (isOppositeWeakHom_iff_adj_boxProd.mp hopp huv)⟩, hfe, hge, rfl⟩

/-- Lower bound on `H.cartesianVertexSpan` from any connected domain `K`. -/
theorem le_cartesianVertexSpan_of_connected [Finite V] (hH : H.Connected)
    (hK : K.Connected) {f g : W → V}
    (hopp : IsOppositeWeakHom K H f g)
    (hfs : Function.Surjective f) (hgs : Function.Surjective g) :
    H.pairDistMin f g ≤ H.cartesianVertexSpan := by
  have hp : IsTraversalPair (H □ H) K f g :=
    isTraversalPair_iff.mpr ⟨hK, hfs, hgs, fun _ _ huv ↦
      Or.inl (isOppositeWeakHom_iff_adj_boxProd.mp hopp huv)⟩
  exact le_csSup (H.traversalSpanSet_bddAbove hH (H □ H))
    (IsTraversalPair.pairDistMin_mem_traversalSpanSet H hp)

/-- Lower bound on `cartesianEdgeSpan H` from any connected domain `K`. -/
theorem le_cartesianEdgeSpan_of_connected [Finite V] (hH : H.Connected)
    (hK : K.Connected) {f g : W → V}
    (hopp : IsOppositeWeakHom K H f g)
    (hfe : IsEdgeSurjective K H f) (hge : IsEdgeSurjective K H g) :
    H.pairDistMin f g ≤ cartesianEdgeSpan H := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def]
  have hp : IsTraversalPair (H □ H) K f g :=
    isTraversalPair_iff.mpr ⟨hK, hfe.surjective, hge.surjective, fun _ _ huv ↦
      Or.inl (isOppositeWeakHom_iff_adj_boxProd.mp hopp huv)⟩
  exact le_csSup (traversalEdgeSpanSet_bddAbove hH (H □ H))
    (IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet H hp hfe hge)

end CartesianSpan

/-! ### 5. Structural Bounds, Attaining Subgraphs, Isomorphism Invariance, and Trees -/

section StructuralProperties

variable {V V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'}

/-- Direct edge span is bounded above by strong edge span. -/
theorem directEdgeSpan_le_strongEdgeSpan [Finite V] (hH : H.Connected) :
    directEdgeSpan H ≤ strongEdgeSpan H := by
  rw [directEdgeSpan_eq_traversalEdgeSpan, strongEdgeSpan_eq_traversalEdgeSpan]
  exact traversalEdgeSpan_mono hH (tensorProd_le_strongProd H H)

/-- Cartesian edge span is bounded above by strong edge span. -/
theorem cartesianEdgeSpan_le_strongEdgeSpan [Finite V] (hH : H.Connected) :
    cartesianEdgeSpan H ≤ strongEdgeSpan H := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan, strongEdgeSpan_eq_traversalEdgeSpan]
  exact traversalEdgeSpan_mono hH (boxProd_le_strongProd H H)

/-- Strong edge span is invariant under graph isomorphism. -/
theorem Iso.strongEdgeSpan_eq [Finite V] [Finite V'] (e : H ≃g H') :
    strongEdgeSpan H = strongEdgeSpan H' := by
  rw [strongEdgeSpan_eq_traversalEdgeSpan, strongEdgeSpan_eq_traversalEdgeSpan]
  exact traversalEdgeSpan_congr e (e.strongProdCongr e) fun _ ↦ rfl

/-- Direct edge span is invariant under graph isomorphism. -/
theorem Iso.directEdgeSpan_eq [Finite V] [Finite V'] (e : H ≃g H') :
    directEdgeSpan H = directEdgeSpan H' := by
  rw [directEdgeSpan_eq_traversalEdgeSpan, directEdgeSpan_eq_traversalEdgeSpan]
  exact traversalEdgeSpan_congr e (e.tensorProdCongr e) fun _ ↦ rfl

/-- Cartesian edge span is invariant under graph isomorphism. -/
theorem Iso.cartesianEdgeSpan_eq [Finite V] [Finite V'] (e : H ≃g H') :
    cartesianEdgeSpan H = cartesianEdgeSpan H' := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan, cartesianEdgeSpan_eq_traversalEdgeSpan]
  exact traversalEdgeSpan_congr e (e.boxProdCongr e) fun _ ↦ rfl

/-- Strong edge span vanishes on subsingleton vertex types. -/
theorem strongEdgeSpan_eq_zero_of_subsingleton [Finite V] [Subsingleton V] (H : SimpleGraph V) :
    strongEdgeSpan H = 0 := by
  rw [strongEdgeSpan_eq_traversalEdgeSpan]
  exact traversalEdgeSpan_eq_zero_of_subsingleton H (H ⊠ H)

/-- Direct edge span vanishes on subsingleton vertex types. -/
theorem directEdgeSpan_eq_zero_of_subsingleton [Finite V] [Subsingleton V] (H : SimpleGraph V) :
    directEdgeSpan H = 0 := by
  rw [directEdgeSpan_eq_traversalEdgeSpan]
  exact traversalEdgeSpan_eq_zero_of_subsingleton H (H.tensorProd H)

/-- Cartesian edge span vanishes on subsingleton vertex types. -/
theorem cartesianEdgeSpan_eq_zero_of_subsingleton [Finite V] [Subsingleton V] (H : SimpleGraph V) :
    cartesianEdgeSpan H = 0 := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan]
  exact traversalEdgeSpan_eq_zero_of_subsingleton H (H □ H)

/-- Every finite connected graph attains its strong edge span on a connected edge-spanning subgraph
of `H ⊠ H`. -/
theorem exists_connected_edgeSpanning_subgraph_strongProd_eq [Finite V] (hH : H.Connected) :
    ∃ Z : (H ⊠ H).Subgraph, Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H ∧
      Z.projDistMin H = strongEdgeSpan H := by
  rw [strongEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def]
  have hne := traversalEdgeSpanSet_nonempty_of_diag hH fun _ _ huv ↦
    tensorProd_le_strongProd H H (tensorProd_adj.mpr ⟨huv, huv⟩)
  have hmem := Nat.sSup_mem hne (traversalEdgeSpanSet_bddAbove hH (H ⊠ H))
  rw [traversalEdgeSpanSet_def] at hmem ⊢
  obtain ⟨Z, ⟨h1, h2⟩, h3⟩ := hmem
  exact ⟨Z, h1, h2, h3⟩

/-- Every finite connected graph attains its direct edge span on a connected edge-spanning subgraph
of `H.tensorProd H`. -/
theorem exists_connected_edgeSpanning_subgraph_tensorProd_eq [Finite V] (hH : H.Connected) :
    ∃ Z : (H.tensorProd H).Subgraph, Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H ∧
      Z.projDistMin H = directEdgeSpan H := by
  rw [directEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def]
  have hne := traversalEdgeSpanSet_nonempty_of_diag hH fun _ _ huv ↦ tensorProd_adj.mpr ⟨huv, huv⟩
  have hmem := Nat.sSup_mem hne (traversalEdgeSpanSet_bddAbove hH (H.tensorProd H))
  rw [traversalEdgeSpanSet_def] at hmem ⊢
  obtain ⟨Z, ⟨h1, h2⟩, h3⟩ := hmem
  exact ⟨Z, h1, h2, h3⟩

/-- Every finite connected graph attains its Cartesian edge span on a connected edge-spanning
subgraph of `H □ H`. -/
theorem exists_connected_edgeSpanning_subgraph_boxProd_eq [Finite V] (hH : H.Connected) :
    ∃ Z : (H □ H).Subgraph, Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H ∧
      Z.projDistMin H = cartesianEdgeSpan H := by
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def]
  have hmem := Nat.sSup_mem (traversalEdgeSpanSet_boxProd_nonempty hH)
    (traversalEdgeSpanSet_bddAbove hH (H □ H))
  rw [traversalEdgeSpanSet_def] at hmem ⊢
  obtain ⟨Z, ⟨h1, h2⟩, h3⟩ := hmem
  exact ⟨Z, h1, h2, h3⟩

/-- Characterization of `d ≤ H.strongVertexSpan` via a connected spanning subgraph of `H ⊠ H`. -/
theorem le_strongVertexSpan_iff_exists_subgraph [Finite V] (hH : H.Connected) (d : ℕ) :
    d ≤ H.strongVertexSpan ↔
      ∃ Z : (H ⊠ H).Subgraph, Z.Connected ∧ Z.SpansBothFactors ∧ d ≤ Z.projDistMin H := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · obtain ⟨Z, h1, h2, h3⟩ := exists_connected_subgraph_strongProd_eq hH
    exact ⟨Z, h1, h2, h3 ▸ hd⟩
  · rintro ⟨Z, h1, h2, hd⟩
    exact hd.trans (le_traversalVertexSpan_of_subgraph hH h1 h2)

/-- Characterization of `d ≤ H.directVertexSpan` via a connected spanning subgraph of
`H.tensorProd H`. -/
theorem le_directVertexSpan_iff_exists_subgraph [Finite V] (hH : H.Connected) (d : ℕ) :
    d ≤ H.directVertexSpan ↔
      ∃ Z : (H.tensorProd H).Subgraph, Z.Connected ∧ Z.SpansBothFactors ∧ d ≤ Z.projDistMin H := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · obtain ⟨Z, h1, h2, h3⟩ := exists_connected_subgraph_tensorProd_eq hH
    exact ⟨Z, h1, h2, h3 ▸ hd⟩
  · rintro ⟨Z, h1, h2, hd⟩
    exact hd.trans (le_traversalVertexSpan_of_subgraph hH h1 h2)

/-- Characterization of `d ≤ H.cartesianVertexSpan` via a connected spanning subgraph of
`H □ H`. -/
theorem le_cartesianVertexSpan_iff_exists_subgraph [Finite V] (hH : H.Connected) (d : ℕ) :
    d ≤ H.cartesianVertexSpan ↔
      ∃ Z : (H □ H).Subgraph, Z.Connected ∧ Z.SpansBothFactors ∧ d ≤ Z.projDistMin H := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · obtain ⟨Z, h1, h2, h3⟩ := exists_connected_subgraph_boxProd_eq hH
    exact ⟨Z, h1, h2, h3 ▸ hd⟩
  · rintro ⟨Z, h1, h2, hd⟩
    exact hd.trans (le_traversalVertexSpan_of_subgraph hH h1 h2)

/-- Characterization of `d ≤ strongEdgeSpan H` via a connected edge-spanning subgraph of
`H ⊠ H`. -/
theorem le_strongEdgeSpan_iff_exists_subgraph [Finite V] (hH : H.Connected) (d : ℕ) :
    d ≤ strongEdgeSpan H ↔
      ∃ Z : (H ⊠ H).Subgraph, Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H ∧
        d ≤ Z.projDistMin H := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · obtain ⟨Z, h1, h2, h3⟩ := exists_connected_edgeSpanning_subgraph_strongProd_eq hH
    exact ⟨Z, h1, h2, h3 ▸ hd⟩
  · rintro ⟨Z, h1, h2, hd⟩
    rw [strongEdgeSpan_eq_traversalEdgeSpan]
    exact hd.trans (le_traversalEdgeSpan_of_subgraph hH h1 h2)

/-- Characterization of `d ≤ directEdgeSpan H` via a connected edge-spanning subgraph of
`H.tensorProd H`. -/
theorem le_directEdgeSpan_iff_exists_subgraph [Finite V] (hH : H.Connected) (d : ℕ) :
    d ≤ directEdgeSpan H ↔
      ∃ Z : (H.tensorProd H).Subgraph, Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H ∧
        d ≤ Z.projDistMin H := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · obtain ⟨Z, h1, h2, h3⟩ := exists_connected_edgeSpanning_subgraph_tensorProd_eq hH
    exact ⟨Z, h1, h2, h3 ▸ hd⟩
  · rintro ⟨Z, h1, h2, hd⟩
    rw [directEdgeSpan_eq_traversalEdgeSpan]
    exact hd.trans (le_traversalEdgeSpan_of_subgraph hH h1 h2)

/-- Characterization of `d ≤ cartesianEdgeSpan H` via a connected edge-spanning subgraph of
`H □ H`. -/
theorem le_cartesianEdgeSpan_iff_exists_subgraph [Finite V] (hH : H.Connected) (d : ℕ) :
    d ≤ cartesianEdgeSpan H ↔
      ∃ Z : (H □ H).Subgraph, Z.Connected ∧ Subgraph.EdgeSpansBothFactors Z H ∧
        d ≤ Z.projDistMin H := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · obtain ⟨Z, h1, h2, h3⟩ := exists_connected_edgeSpanning_subgraph_boxProd_eq hH
    exact ⟨Z, h1, h2, h3 ▸ hd⟩
  · rintro ⟨Z, h1, h2, hd⟩
    rw [cartesianEdgeSpan_eq_traversalEdgeSpan]
    exact hd.trans (le_traversalEdgeSpan_of_subgraph hH h1 h2)

private lemma walk_crosses_bridge {W : Type*} {K : SimpleGraph W} {f : W → V}
    (hf : IsWeakHom K H f) (hH : H.Preconnected) {u v : V} (hb : H.IsBridge s(u, v))
    {x y : W} (w : K.Walk x y)
    (hx : f x ∈ H.bridgeReachSet u v) (hy : f y ∈ H.bridgeReachSet v u) :
    ∃ a b : W, K.Adj a b ∧ f a = u ∧ f b = v := by
  induction w with
  | nil =>
    exact absurd hy (Set.disjoint_left.mp hb.disjoint_bridgeReachSet hx)
  | @cons a b c hab w' ih =>
    by_cases hfb : f b ∈ H.bridgeReachSet u v
    · exact ih hfb hy
    · have hfb' : f b ∈ H.bridgeReachSet v u :=
        (hH.mem_bridgeReachSet_swap_iff_notMem hb (f b)).mpr hfb
      obtain ⟨rfl, rfl⟩ :=
        hb.eq_of_mem_bridgeReachSet_of_adj_or_eq hx hfb' (isWeakHom_iff.mp hf hab)
      exact ⟨a, b, hab, rfl, rfl⟩

/-- Every surjective weak homomorphism from a connected graph `K` onto a tree `T` is edge
surjective (`dmtcs-final.tex` L647, L677, L713). -/
theorem IsWeakHom.isEdgeSurjective_of_isTree {W : Type*} {K : SimpleGraph W} {T : SimpleGraph V}
    (hT : T.IsTree) (hK : K.Connected) {f : W → V}
    (hf : IsWeakHom K T f) (hfs : Function.Surjective f) :
    IsEdgeSurjective K T f := by
  refine isEdgeSurjective_iff.mpr ⟨hfs, fun u v huv ↦ ?_⟩
  have hb : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  obtain ⟨x, hx⟩ := hfs u
  obtain ⟨y, hy⟩ := hfs v
  obtain ⟨w⟩ := hK x y
  exact walk_crosses_bridge hf hT.connected.preconnected hb w
    (hx ▸ T.self_mem_bridgeReachSet u v) (hy ▸ T.self_mem_bridgeReachSet v u)

/-- For every finite tree `T`, strong edge span equals strong vertex span (L647). -/
theorem strongEdgeSpan_eq_strongVertexSpan_of_isTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : strongEdgeSpan T = T.strongVertexSpan := by
  refine le_antisymm (strongEdgeSpan_le_strongVertexSpan hT.connected) ?_
  rw [strongEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def,
    ← strongVertexSpanPath_eq_strongVertexSpan, strongVertexSpanPath_def]
  refine csSup_le' ?_
  rintro _ ⟨n, f, g, hf, hg, hfs, hgs, rfl⟩
  have hfe : IsEdgeSurjective (pathGraph (n + 1)) T f :=
    hf.isEdgeSurjective_of_isTree hT (connected_pathGraph_add_one n) hfs
  have hge : IsEdgeSurjective (pathGraph (n + 1)) T g :=
    hg.isEdgeSurjective_of_isTree hT (connected_pathGraph_add_one n) hgs
  have hp : IsTraversalPair (T ⊠ T) (pathGraph (n + 1)) f g :=
    isTraversalPair_iff.mpr ⟨connected_pathGraph_add_one n, hfs, hgs, fun _ _ huv ↦
      strongProd_adjOrEq_iff.mpr ⟨isWeakHom_iff.mp hf huv, isWeakHom_iff.mp hg huv⟩⟩
  exact le_csSup (traversalEdgeSpanSet_bddAbove hT.connected (T ⊠ T))
    (IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet T hp hfe hge)

/-- For every finite tree `T`, direct edge span equals direct vertex span (L677). -/
theorem directEdgeSpan_eq_directVertexSpan_of_isTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : directEdgeSpan T = T.directVertexSpan := by
  refine le_antisymm (directEdgeSpan_le_directVertexSpan hT.connected) ?_
  rw [directEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def,
    ← directVertexSpanPath_eq_directVertexSpan, directVertexSpanPath_def]
  refine csSup_le' ?_
  rintro _ ⟨n, f, g, hal, hfs, hgs, rfl⟩
  have hal' := isAlignedWeakHom_iff.mp hal
  have hfe : IsEdgeSurjective (pathGraph (n + 1)) T f :=
    hal'.1.isEdgeSurjective_of_isTree hT (connected_pathGraph_add_one n) hfs
  have hge : IsEdgeSurjective (pathGraph (n + 1)) T g :=
    hal'.2.1.isEdgeSurjective_of_isTree hT (connected_pathGraph_add_one n) hgs
  have hp : IsTraversalPair (T.tensorProd T) (pathGraph (n + 1)) f g :=
    isTraversalPair_iff.mpr ⟨connected_pathGraph_add_one n, hfs, hgs,
      isAlignedWeakHom_iff_adjOrEq_tensorProd.mp hal⟩
  exact le_csSup (traversalEdgeSpanSet_bddAbove hT.connected (T.tensorProd T))
    (IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet T hp hfe hge)

/-- For every finite tree `T`, Cartesian edge span equals Cartesian vertex span (L713). -/
theorem cartesianEdgeSpan_eq_cartesianVertexSpan_of_isTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : cartesianEdgeSpan T = T.cartesianVertexSpan := by
  refine le_antisymm (cartesianEdgeSpan_le_cartesianVertexSpan hT.connected) ?_
  rw [cartesianEdgeSpan_eq_traversalEdgeSpan, traversalEdgeSpan_def,
    ← cartesianVertexSpanPath_eq_cartesianVertexSpan, cartesianVertexSpanPath_def]
  refine csSup_le' ?_
  rintro _ ⟨n, f, g, hopp, hfs, hgs, rfl⟩
  have hopp' := isOppositeWeakHom_iff.mp hopp
  have hfe : IsEdgeSurjective (pathGraph (n + 1)) T f :=
    hopp'.1.isEdgeSurjective_of_isTree hT (connected_pathGraph_add_one n) hfs
  have hge : IsEdgeSurjective (pathGraph (n + 1)) T g :=
    hopp'.2.1.isEdgeSurjective_of_isTree hT (connected_pathGraph_add_one n) hgs
  have hp : IsTraversalPair (T □ T) (pathGraph (n + 1)) f g :=
    isTraversalPair_iff.mpr ⟨connected_pathGraph_add_one n, hfs, hgs,
      fun _ _ huv ↦ Or.inl (isOppositeWeakHom_iff_adj_boxProd.mp hopp huv)⟩
  exact le_csSup (traversalEdgeSpanSet_bddAbove hT.connected (T □ T))
    (IsTraversalPair.pairDistMin_mem_traversalEdgeSpanSet T hp hfe hge)

end StructuralProperties

end Papers.arxiv_2111_08980

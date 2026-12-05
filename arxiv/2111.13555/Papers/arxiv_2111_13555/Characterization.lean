module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oksana Firman and Joachim Spoerhase, "Hypergraph Representation via Axis-Aligned Point-Subspace
Cover", arXiv:2111.13555 (v4), https://arxiv.org/abs/2111.13555 (DOI: 10.46298/dmtcs.11676).
Original paper copyright (c) 2021 Oksana Firman and Joachim Spoerhase, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2111_13555.Defs

import Mathlib.Tactic.FinCases

/-!
# Structural Characterization of Axis-Aligned Point-Subspace Hypergraphs

Formalization of the vertex-cut characterization, separability hierarchy, and richness and
proper-subclass theorems for `(d, ℓ)`-hypergraphs and point-line `(k, 1)`-hypergraphs from Oksana
Firman and Joachim Spoerhase, *Hypergraph Representation via Axis-Aligned Point-Subspace Cover*
(`arXiv:2111.13555v4`, `dmtcs-poin-line-covering.tex`, Abstract, Sections 1–3).

## Main declarations

- **Linearity and vertex-to-edge separability**: `not_areLineEdgesSeparable_of_two_common_vertices`,
  `PartiteHypergraph.IsLineEdgeSeparable.isLinear`,
  `PartiteHypergraph.IsVertexSeparable.isEdgeSeparable`,
  `PartiteHypergraph.IsLineVertexSeparable.isLineEdgeSeparable`, `fig2Hypergraph`,
  `exists_isLineEdgeSeparable_and_not_isLineVertexSeparable`.
- **Auxiliary graphs and cut reachability**: `PartiteHypergraph.auxGraph_reachable_of_mem_edge`,
  `PartiteHypergraph.auxGraph_reachable_of_isEdgePath_disjoint`,
  `PartiteHypergraph.auxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne`,
  `PartiteHypergraph.auxGraph_reachable_iff_exists_isEdgePath_disjoint`,
  `PartiteHypergraph.auxGraph_reachable_iff_exists_isVertexPath_disjoint`,
  `PartiteHypergraph.lineAuxGraph_reachable_of_mem_edge`,
  `PartiteHypergraph.lineAuxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne`,
  `PartiteHypergraph.lineAuxGraph_reachable_iff_exists_isVertexPath_disjoint`.
- **Isomorphism invariance and geometric construction**:
  `PartiteHypergraph.PartiteIso.isVertexSeparable_iff`,
  `PartiteHypergraph.PartiteIso.isLineVertexSeparable_iff`,
  `pointSubspaceHypergraph_isVertexSeparable`, `pointLineHypergraph_isLineVertexSeparable`,
  `repPoint`, `repPoint_apply_eq_iff`, `repPoint_injective`, `repPointSet`,
  `isLabeledRepresentable_iff`, `isLabeledRepresentable_iff_finite_noIsolated_isVertexSeparable`,
  `isRepresentable_iff`, `isLineRepresentable_iff`,
  `isLineRepresentable_iff_finite_noIsolated_isLineVertexSeparable`.
- **Richness and proper-subclass theorems**: `coordSubsetSubOneEquiv`,
  `isVertexSeparable_relabel_coordSubsetSubOneEquiv`, `isRepresentable_sub_one`,
  `isLineRepresentable_two`, `twoEdgeNearTwin`, `exists_not_isRepresentable_of_lt_sub_one`,
  `exists_not_isLineRepresentable_of_three_le`.

## Source correspondence

- Abstract, Sec. 1, Sec. 3: `isRepresentable_sub_one`,
  `exists_not_isRepresentable_of_lt_sub_one`.
- Sec. 1: `isLineRepresentable_two`, `exists_not_isLineRepresentable_of_three_le`.
- Sec. 2, intersection remark: `not_areLineEdgesSeparable_of_two_common_vertices`,
  `PartiteHypergraph.IsLineEdgeSeparable.isLinear`.
- Sec. 2, `\label{lem:v-e_sep}`:
  `PartiteHypergraph.IsLineVertexSeparable.isLineEdgeSeparable`.
- Sec. 2, `\label{fig:separable}` & Sec. 3: `fig2Hypergraph`,
  `exists_isLineEdgeSeparable_and_not_isLineVertexSeparable`.
- Sec. 2, `\label{thm:main}`: `isLineRepresentable_iff`,
  `isLineRepresentable_iff_finite_noIsolated_isLineVertexSeparable`,
  `pointLineHypergraph_isLineVertexSeparable`,
  `PartiteHypergraph.lineAuxGraph_reachable_of_mem_edge`,
  `PartiteHypergraph.lineAuxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne`,
  `PartiteHypergraph.lineAuxGraph_reachable_iff_exists_isVertexPath_disjoint`.
- Sec. 3, `\label{lem:v-e_sep-general}`:
  `PartiteHypergraph.IsVertexSeparable.isEdgeSeparable`.
- Sec. 3, main theorem: `pointSubspaceHypergraph_isVertexSeparable`, `repPoint`,
  `repPoint_injective`, `repPointSet`, `isLabeledRepresentable_iff`,
  `isLabeledRepresentable_iff_finite_noIsolated_isVertexSeparable`, `isRepresentable_iff`.
-/

@[expose] public section

open scoped Hypergraph

namespace Papers.arxiv_2111_13555

section PathHelpers

variable {V : Type*}

private theorem isVertexPath_concat {H : Hypergraph V} {s u t : V} {L : List V}
    (h : IsVertexPath H s u L) (hadj : H.Adj u t) : IsVertexPath H s t (L ++ [t]) := by
  simpa using (h.reverse.cons hadj.symm).reverse

private theorem color_eq_of_isVertexPath_disjoint {α : Type*} {H : Hypergraph V} {S : Set V}
    {c : V → α} (hc : ∀ e ∈ E(H), ∀ x ∈ e, ∀ y ∈ e, x ∉ S → y ∉ S → c x = c y)
    {s t : V} {L : List V} (hL : IsVertexPath H s t L) (hdisj : ∀ w ∈ L, w ∉ S) : c s = c t := by
  induction L generalizing s with
  | nil => exact absurd rfl hL.1
  | cons a l ih =>
    obtain ⟨_, hhead, hlast, -, htV, hchain⟩ := hL; have has : a = s := hhead
    cases l with
    | nil => have hat : a = t := hlast; rw [← has, ← hat]
    | cons b l' =>
      obtain ⟨e, he, hae, hbe⟩ := (List.isChain_cons_cons.mp hchain).1
      have hab := hc e he a hae b hbe (hdisj a List.mem_cons_self)
        (hdisj b (List.mem_cons_of_mem a List.mem_cons_self))
      exact (has ▸ hab).trans (ih ⟨List.cons_ne_nil b l', rfl, hlast,
        H.mem_vertexSet_of_mem_edgeSet he hbe, htV, (List.isChain_cons_cons.mp hchain).2⟩
        fun w hw ↦ hdisj w (List.mem_cons_of_mem a hw))

private theorem isVertexPath_map_iso {V₁ V₂ : Type*} {G : Hypergraph V₁} {H : Hypergraph V₂}
    (φ : G.Iso H) {s t : V₁} {L : List V₁} (hL : IsVertexPath G s t L) :
    ∃ (hs : s ∈ V(G)) (ht : t ∈ V(G)) (L' : List V₂),
      IsVertexPath H (φ.toEquiv ⟨s, hs⟩ : V₂) (φ.toEquiv ⟨t, ht⟩ : V₂) L' ∧
      ∀ w' ∈ L', ∃ w ∈ L, ∃ hw : w ∈ V(G), (φ.toEquiv ⟨w, hw⟩ : V₂) = w' := by
  induction L generalizing s with
  | nil => exact absurd rfl hL.1
  | cons a l ih =>
    obtain ⟨_, hhead, hlast, hsV, htV, hchain⟩ := hL; have has : a = s := hhead; subst has
    cases l with
    | nil =>
      have hat : a = t := hlast; subst hat
      exact ⟨hsV, hsV, [(φ.toEquiv ⟨a, hsV⟩ : V₂)],
        IsVertexPath.single (φ.toEquiv ⟨a, hsV⟩).2, fun w' hw' ↦
          ⟨a, List.mem_cons_self, hsV, (List.mem_singleton.mp hw').symm⟩⟩
    | cons b l' =>
      obtain ⟨e, he, hae, hbe⟩ := (List.isChain_cons_cons.mp hchain).1
      have hbV := G.mem_vertexSet_of_mem_edgeSet he hbe
      obtain ⟨_, _, L', hL', hmem⟩ := ih ⟨List.cons_ne_nil b l', rfl, hlast, hbV, htV,
        (List.isChain_cons_cons.mp hchain).2⟩
      refine ⟨hsV, htV, (φ.toEquiv ⟨a, hsV⟩ : V₂) :: L',
        hL'.cons ((φ.adj_iff (u := ⟨a, hsV⟩) (v := ⟨b, hbV⟩)).mpr ⟨e, he, hae, hbe⟩),
        fun w' hw' ↦ (List.mem_cons.mp hw').elim (fun h ↦ ⟨a, List.mem_cons_self, hsV, h.symm⟩)
          fun h ↦ let ⟨w, hwl, hwV, hwEq⟩ := hmem w' h; ⟨w, List.mem_cons_of_mem a hwl, hwV, hwEq⟩⟩

private theorem notMem_coordCut_of_mem_part {d ℓ : ℕ} {H : PartiteHypergraph (CoordSubset d ℓ) V}
    {I : CoordSubset d ℓ} {i : Fin d} (hi : i ∉ I.1) {v : V} (hv : v ∈ H.part I) :
    v ∉ H.coordCut i := by
  rw [PartiteHypergraph.mem_coordCut_iff]; rintro ⟨I', hiI', hvI'⟩
  exact hi ((by_contra fun hneI ↦ Set.disjoint_left.mp (H.pairwiseDisjoint hneI) hvI' hv :
    I' = I) ▸ hiI')
end PathHelpers

section SeparabilityAndLinearity
/-- In a `Fin k`-partite hypergraph, any two hyperedges sharing two distinct vertices are not
line-separable. -/
theorem not_areLineEdgesSeparable_of_two_common_vertices {k : ℕ} {V : Type*}
    {H : PartiteHypergraph (Fin k) V} {e e' : Set V}
    (he : e ∈ E(H.toHypergraph)) (he' : e' ∈ E(H.toHypergraph))
    {v₁ v₂ : V} (hv₁e : v₁ ∈ e) (hv₁e' : v₁ ∈ e')
    (hv₂e : v₂ ∈ e) (hv₂e' : v₂ ∈ e') (hne : v₁ ≠ v₂) : ¬ H.AreLineEdgesSeparable e e' := by
  rw [PartiteHypergraph.areLineEdgesSeparable_def]; rintro ⟨j, hj⟩
  by_cases hv₁j : v₁ ∈ H.part j
  · have hv₂j : v₂ ∉ H.part j := fun h ↦
      hne ((H.edgeVert_eq_of_mem he hv₁e hv₁j).symm.trans (H.edgeVert_eq_of_mem he hv₂e h))
    obtain ⟨w, hw, hwj⟩ := hj [v₂] ⟨he, he', v₂, hv₂e, v₂, hv₂e',
      IsVertexPath.single (H.toHypergraph.mem_vertexSet_of_mem_edgeSet he hv₂e)⟩
    exact hv₂j ((List.mem_singleton.mp hw) ▸ hwj)
  · obtain ⟨w, hw, hwj⟩ := hj [v₁] ⟨he, he', v₁, hv₁e, v₁, hv₁e',
      IsVertexPath.single (H.toHypergraph.mem_vertexSet_of_mem_edgeSet he hv₁e)⟩
    exact hv₁j ((List.mem_singleton.mp hw) ▸ hwj)

/-- Every line edge-separable `Fin k`-partite hypergraph is linear (distinct hyperedges share at
most one vertex). -/
theorem PartiteHypergraph.IsLineEdgeSeparable.isLinear {k : ℕ} {V : Type*}
    {H : PartiteHypergraph (Fin k) V} (h : H.IsLineEdgeSeparable) : H.toHypergraph.IsLinear := by
  rw [Hypergraph.isLinear_def]; intro e he e' he' hne v₁ hv₁ v₂ hv₂; by_contra hvne
  exact not_areLineEdgesSeparable_of_two_common_vertices he he' hv₁.1 hv₁.2 hv₂.1 hv₂.2 hvne
    ((PartiteHypergraph.isLineEdgeSeparable_def H).mp h e he e' he' hne)

/-- For any `d, ℓ : ℕ`, vertex separability implies edge separability in a
`CoordSubset d ℓ`-partite hypergraph. -/
theorem PartiteHypergraph.IsVertexSeparable.isEdgeSeparable {d ℓ : ℕ} {V : Type*}
    {H : PartiteHypergraph (CoordSubset d ℓ) V} (h : H.IsVertexSeparable) : H.IsEdgeSeparable := by
  rw [PartiteHypergraph.isEdgeSeparable_def]; intro e he e' he' hne
  have hexI : ∃ I : CoordSubset d ℓ, H.edgeVert he I ≠ H.edgeVert he' I := by
    by_contra hall; push Not at hall; apply hne
    rw [H.edge_eq_range_edgeVert he, H.edge_eq_range_edgeVert he']
    exact congrArg Set.range (funext hall)
  obtain ⟨I, hI⟩ := hexI
  obtain ⟨j, hjI, hsep⟩ :=
    (PartiteHypergraph.isVertexSeparable_def H).mp h I (H.edgeVert he I) (H.edgeVert he' I)
      (H.edgeVert_mem_part he I) (H.edgeVert_mem_part he' I) hI
  refine (PartiteHypergraph.areEdgesSeparable_def H e e').mpr ⟨j, fun L hL ↦ ?_⟩
  obtain ⟨_, _, u, hue, u', hu'e', hp⟩ := (isEdgePath_def H.toHypergraph e e' L).mp hL
  obtain ⟨w, hwL', hwCut⟩ := hsep _ ((isVertexPath_concat hp
    ⟨e', he', hu'e', H.edgeVert_mem_edge he' I⟩).cons ⟨e, he, H.edgeVert_mem_edge he I, hue⟩)
  rcases List.mem_cons.mp hwL' with rfl | hw'
  · exact absurd hwCut (notMem_coordCut_of_mem_part hjI (H.edgeVert_mem_part he I))
  · rcases List.mem_append.mp hw' with hwL | hwEnd
    · exact ⟨w, hwL, hwCut⟩
    · exact absurd ((List.mem_singleton.mp hwEnd) ▸ hwCut)
        (notMem_coordCut_of_mem_part hjI (H.edgeVert_mem_part he' I))

/-- For any `k : ℕ`, line vertex separability implies line edge separability in a `Fin k`-partite
hypergraph. -/
theorem PartiteHypergraph.IsLineVertexSeparable.isLineEdgeSeparable {k : ℕ} {V : Type*}
    {H : PartiteHypergraph (Fin k) V} (h : H.IsLineVertexSeparable) : H.IsLineEdgeSeparable :=
  (H.isLineEdgeSeparable_iff_isEdgeSeparable_relabel).mpr
    ((H.isLineVertexSeparable_iff_isVertexSeparable_relabel.mp h).isEdgeSeparable)

/-! ### Converse Counterexample: Edge-Separable but Not Vertex-Separable -/

/-- Vertex-incidence table for the 8 hyperedges of `fig2Hypergraph` across the 3 parts. -/
def fig2EdgeVert : Fin 8 → Fin 3 → Fin 16
  | 0, 0 => 0  | 0, 1 => 6 | 0, 2 => 10
  | 1, 0 => 1  | 1, 1 => 7 | 1, 2 => 10
  | 2, 0 => 2  | 2, 1 => 7 | 2, 2 => 11
  | 3, 0 => 3  | 3, 1 => 8 | 3, 2 => 11
  | 4, 0 => 4  | 4, 1 => 8 | 4, 2 => 12
  | 5, 0 => 4  | 5, 1 => 9 | 5, 2 => 13
  | 6, 0 => 5  | 6, 1 => 9 | 6, 2 => 14
  | 7, 0 => 5  | 7, 1 => 6 | 7, 2 => 15

/-- Part assignment on `Fin 16` for `fig2Hypergraph`: `{0..5}`, `{6..9}`, and `{10..15}`. -/
def fig2PartIdx (x : Fin 16) : Fin 3 := if x.val < 6 then 0 else if x.val < 10 then 1 else 2

private lemma fig2PartIdx_edgeVert (m : Fin 8) (i : Fin 3) :
    fig2PartIdx (fig2EdgeVert m i) = i := by fin_cases m <;> fin_cases i <;> decide

/-- An explicit `3`-partite `3`-uniform hypergraph on `16` vertices with `8` hyperedges in a cycle
that is line edge-separable yet not line vertex-separable (`6` and `8` in part `1` cannot be
separated by removing part `0` or part `2`). -/
def fig2Hypergraph : PartiteHypergraph (Fin 3) (Fin 16) where
  toHypergraph :=
    { vertexSet := Set.univ
      edgeSet := Set.range (fun m : Fin 8 ↦ Set.range (fig2EdgeVert m))
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  part i := {x : Fin 16 | fig2PartIdx x = i}
  pairwiseDisjoint _ _ hij := Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)
  iUnion_part := by ext x; simp
  edge_unique_mem := by
    rintro _ ⟨m, rfl⟩ i
    refine ⟨fig2EdgeVert m i, ⟨⟨i, rfl⟩, fig2PartIdx_edgeVert m i⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hji⟩
    have hj : j = i := (fig2PartIdx_edgeVert m j).symm.trans hji; subst hj; rfl

@[simp] theorem mem_fig2Hypergraph_vertexSet (x : Fin 16) :
    x ∈ V(fig2Hypergraph.toHypergraph) := trivial
@[simp] theorem mem_fig2Hypergraph_part_iff {i : Fin 3} {x : Fin 16} :
    x ∈ fig2Hypergraph.part i ↔ fig2PartIdx x = i := Iff.rfl
@[simp] theorem mem_fig2Hypergraph_edgeSet_iff {e : Set (Fin 16)} :
    e ∈ E(fig2Hypergraph.toHypergraph) ↔ ∃ m : Fin 8, Set.range (fig2EdgeVert m) = e := Iff.rfl

private def fig2VertWitness : Fin 16 → Fin 8 × Fin 3
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (3, 0) | 4 => (4, 0) | 5 => (6, 0)
  | 6 => (0, 1) | 7 => (1, 1) | 8 => (3, 1) | 9 => (5, 1) | 10 => (0, 2) | 11 => (2, 2)
  | 12 => (4, 2) | 13 => (5, 2) | 14 => (6, 2) | _ => (7, 2)

private lemma fig2VertWitness_spec :
    ∀ x : Fin 16, fig2EdgeVert (fig2VertWitness x).1 (fig2VertWitness x).2 = x := by decide
private theorem fig2Hypergraph_noIsolated : HasNoIsolatedVertices fig2Hypergraph.toHypergraph := by
  rw [hasNoIsolatedVertices_def]; intro x _
  exact ⟨Set.range (fig2EdgeVert (fig2VertWitness x).1),
    mem_fig2Hypergraph_edgeSet_iff.mpr ⟨_, rfl⟩, ⟨(fig2VertWitness x).2, fig2VertWitness_spec x⟩⟩

private def fig2Col0 (x : Fin 16) : Bool := x == 9 || x == 13 || x == 14
private def fig2Col1 (x : Fin 16) : Fin 4 :=
  if x == 0 || x == 1 || x == 10 then 0
  else if x == 2 || x == 3 || x == 11 then 1
  else if x == 4 || x == 12 || x == 13 then 2 else 3
private def fig2Col2 (x : Fin 16) : Bool := x == 1 || x == 2 || x == 7

private lemma fig2_sep_of_col {α : Type*} (j : Fin 3) (c : Fin 16 → α)
    (hinv : ∀ m : Fin 8, ∀ a b : Fin 3, a ≠ j → b ≠ j →
      c (fig2EdgeVert m a) = c (fig2EdgeVert m b))
    {m₁ m₂ : Fin 8} (hdiff : ∀ a b : Fin 3, a ≠ j → b ≠ j →
      c (fig2EdgeVert m₁ a) ≠ c (fig2EdgeVert m₂ b)) :
    fig2Hypergraph.AreLineEdgesSeparable
      (Set.range (fig2EdgeVert m₁)) (Set.range (fig2EdgeVert m₂)) := by
  have hc : ∀ e ∈ E(fig2Hypergraph.toHypergraph), ∀ x ∈ e, ∀ y ∈ e,
      x ∉ fig2Hypergraph.part j → y ∉ fig2Hypergraph.part j → c x = c y := by
    rintro _ ⟨m, rfl⟩ _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hxj hyj
    exact hinv m a b
      (fun h' ↦ hxj (mem_fig2Hypergraph_part_iff.mpr (h' ▸ fig2PartIdx_edgeVert m a)))
      (fun h' ↦ hyj (mem_fig2Hypergraph_part_iff.mpr (h' ▸ fig2PartIdx_edgeVert m b)))
  refine (PartiteHypergraph.areLineEdgesSeparable_def _ _ _).mpr ⟨j, fun L hL ↦ ?_⟩
  by_contra hnone; push Not at hnone
  obtain ⟨_, _, _, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hp⟩ := (isEdgePath_def _ _ _ _).mp hL
  exact hdiff a b
    (fun h ↦ hnone _ (hp.2.1 ▸ List.head_mem hp.1)
      (mem_fig2Hypergraph_part_iff.mpr (h ▸ fig2PartIdx_edgeVert m₁ a)))
    (fun h ↦ hnone _ (hp.2.2.1 ▸ List.getLast_mem hp.1)
      (mem_fig2Hypergraph_part_iff.mpr (h ▸ fig2PartIdx_edgeVert m₂ b)))
    (color_eq_of_isVertexPath_disjoint hc hp hnone)

private lemma fig2Col0_inv : ∀ m : Fin 8, ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
    fig2Col0 (fig2EdgeVert m a) = fig2Col0 (fig2EdgeVert m b) := by decide
private lemma fig2Col1_inv : ∀ m : Fin 8, ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 →
    fig2Col1 (fig2EdgeVert m a) = fig2Col1 (fig2EdgeVert m b) := by decide
private lemma fig2Col2_inv : ∀ m : Fin 8, ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 →
    fig2Col2 (fig2EdgeVert m a) = fig2Col2 (fig2EdgeVert m b) := by decide
private lemma fig2Col1_diff : ∀ m₁ m₂ : Fin 8, m₁.val / 2 ≠ m₂.val / 2 →
    ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 →
      fig2Col1 (fig2EdgeVert m₁ a) ≠ fig2Col1 (fig2EdgeVert m₂ b) := by decide
private lemma fig2Col2_diff : ∀ m₁ m₂ : Fin 8, m₁ ≠ m₂ → m₁.val / 2 = m₂.val / 2 →
    m₁.val < 4 → ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 →
      fig2Col2 (fig2EdgeVert m₁ a) ≠ fig2Col2 (fig2EdgeVert m₂ b) := by decide
private lemma fig2Col0_diff : ∀ m₁ m₂ : Fin 8, m₁ ≠ m₂ → m₁.val / 2 = m₂.val / 2 →
    ¬ m₁.val < 4 → ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
      fig2Col0 (fig2EdgeVert m₁ a) ≠ fig2Col0 (fig2EdgeVert m₂ b) := by decide

private theorem fig2Hypergraph_isLineEdgeSeparable : fig2Hypergraph.IsLineEdgeSeparable := by
  rw [PartiteHypergraph.isLineEdgeSeparable_def]; intro e₁ he₁ e₂ he₂ hne
  obtain ⟨m₁, rfl⟩ := mem_fig2Hypergraph_edgeSet_iff.mp he₁
  obtain ⟨m₂, rfl⟩ := mem_fig2Hypergraph_edgeSet_iff.mp he₂
  have hmne : m₁ ≠ m₂ := fun h ↦ hne (congrArg (fun m ↦ Set.range (fig2EdgeVert m)) h)
  by_cases hdiv : m₁.val / 2 ≠ m₂.val / 2
  · exact fig2_sep_of_col 1 fig2Col1 fig2Col1_inv (fig2Col1_diff m₁ m₂ hdiv)
  · push Not at hdiv
    by_cases hlt : m₁.val < 4
    · exact fig2_sep_of_col 2 fig2Col2 fig2Col2_inv (fig2Col2_diff m₁ m₂ hmne hdiv hlt)
    · exact fig2_sep_of_col 0 fig2Col0 fig2Col0_inv (fig2Col0_diff m₁ m₂ hmne hdiv hlt)
private lemma fig2_adj (m : Fin 8) (a b : Fin 3) :
    fig2Hypergraph.toHypergraph.Adj (fig2EdgeVert m a) (fig2EdgeVert m b) :=
  ⟨Set.range (fig2EdgeVert m), mem_fig2Hypergraph_edgeSet_iff.mpr ⟨m, rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
private theorem fig2Hypergraph_not_isLineVertexSeparable :
    ¬ fig2Hypergraph.IsLineVertexSeparable := by
  intro hsep
  have h6 : (6 : Fin 16) ∈ fig2Hypergraph.part 1 := mem_fig2Hypergraph_part_iff.mpr (by decide)
  have h8 : (8 : Fin 16) ∈ fig2Hypergraph.part 1 := mem_fig2Hypergraph_part_iff.mpr (by decide)
  obtain ⟨j, hj1, hj⟩ :=
    (PartiteHypergraph.isLineVertexSeparable_def _).mp hsep 1 6 8 h6 h8 (by decide)
  fin_cases j
  · obtain ⟨w, hwL, hw0⟩ := hj [6, 10, 7, 11, 8]
      ⟨List.cons_ne_nil _ _, rfl, rfl, mem_fig2Hypergraph_vertexSet 6,
        mem_fig2Hypergraph_vertexSet 8,
        List.IsChain.cons_cons (fig2_adj 0 1 2) (List.IsChain.cons_cons (fig2_adj 1 2 1)
          (List.IsChain.cons_cons (fig2_adj 2 1 2) (List.IsChain.cons_cons (fig2_adj 3 2 1)
            (List.IsChain.singleton 8))))⟩
    rw [mem_fig2Hypergraph_part_iff] at hw0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwL
    rcases hwL with rfl | rfl | rfl | rfl | rfl <;> exact absurd hw0 (by decide)
  · exact hj1 rfl
  · obtain ⟨w, hwL, hw2⟩ := hj [6, 5, 9, 4, 8]
      ⟨List.cons_ne_nil _ _, rfl, rfl, mem_fig2Hypergraph_vertexSet 6,
        mem_fig2Hypergraph_vertexSet 8,
        List.IsChain.cons_cons (fig2_adj 7 1 0) (List.IsChain.cons_cons (fig2_adj 6 0 1)
          (List.IsChain.cons_cons (fig2_adj 5 1 0) (List.IsChain.cons_cons (fig2_adj 4 0 1)
            (List.IsChain.singleton 8))))⟩
    rw [mem_fig2Hypergraph_part_iff] at hw2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwL
    rcases hwL with rfl | rfl | rfl | rfl | rfl <;> exact absurd hw2 (by decide)

/-- Edge separability does not imply vertex separability: there exists a finite `3`-partite
`3`-uniform hypergraph without isolated vertices that is line edge-separable yet not line
vertex-separable. -/
theorem exists_isLineEdgeSeparable_and_not_isLineVertexSeparable :
    ∃ (V : Type) (_ : Fintype V) (H : PartiteHypergraph (Fin 3) V),
      HasNoIsolatedVertices H.toHypergraph ∧ H.IsLineEdgeSeparable ∧ ¬ H.IsLineVertexSeparable :=
  ⟨Fin 16, inferInstance, fig2Hypergraph, fig2Hypergraph_noIsolated,
    fig2Hypergraph_isLineEdgeSeparable, fig2Hypergraph_not_isLineVertexSeparable⟩

end SeparabilityAndLinearity

section AuxGraphReachability
variable {d ℓ k : ℕ} {V : Type*}

/-- Any two hyperedges sharing a vertex `v ∈ H.part I` are reachable from one another in
`H.auxGraph i` whenever `i ∉ I.1`. -/
theorem PartiteHypergraph.auxGraph_reachable_of_mem_edge
    {H : PartiteHypergraph (CoordSubset d ℓ) V} {I : CoordSubset d ℓ} {i : Fin d} (hi : i ∉ I.1)
    {v : V} (hv : v ∈ H.part I) {e e' : E(H.toHypergraph)} (he : v ∈ e.1) (he' : v ∈ e'.1) :
    (H.auxGraph i).Reachable e e' := by
  by_cases hEq : e = e'
  · exact hEq ▸ SimpleGraph.Reachable.refl e
  · exact SimpleGraph.Adj.reachable
      (PartiteHypergraph.auxGraph_adj.mpr ⟨hEq, I, hi, v, hv, he, he'⟩)
private lemma auxGraph_reachable_of_isVertexPath_disjoint
    {H : PartiteHypergraph (CoordSubset d ℓ) V} {i : Fin d} {e e' : E(H.toHypergraph)}
    {s t : V} {L : List V} (hs : s ∈ e.1) (ht : t ∈ e'.1) (hL : IsVertexPath H.toHypergraph s t L)
    (hdisj : ∀ w ∈ L, w ∉ H.coordCut i) : (H.auxGraph i).Reachable e e' := by
  induction L generalizing s e with
  | nil => exact absurd rfl hL.1
  | cons a l ih =>
    obtain ⟨_, hhead, hlast, hsV, htV, hchain⟩ := hL; have has : a = s := hhead; subst has
    have hiA : i ∉ (H.partOf hsV).1 :=
      fun hi ↦ hdisj a List.mem_cons_self ((H.mem_coordCut_iff_partOf hsV).mpr hi)
    cases l with
    | nil =>
      have hat : a = t := hlast; subst hat
      exact H.auxGraph_reachable_of_mem_edge hiA (H.partOf_mem hsV) hs ht
    | cons b l' =>
      obtain ⟨f, hf, haf, hbf⟩ := (List.isChain_cons_cons.mp hchain).1
      have hbl : IsVertexPath H.toHypergraph b t (b :: l') := ⟨List.cons_ne_nil b l', rfl, hlast,
        H.toHypergraph.mem_vertexSet_of_mem_edgeSet hf hbf, htV,
        (List.isChain_cons_cons.mp hchain).2⟩
      exact (H.auxGraph_reachable_of_mem_edge hiA (H.partOf_mem hsV) hs haf).trans
        (ih (e := ⟨f, hf⟩) hbf hbl fun w hw ↦ hdisj w (List.mem_cons_of_mem a hw))
/-- If there is an `e`--`e'` edge path avoiding `H.coordCut i`, then `e` and `e'` are reachable in
`H.auxGraph i`. -/
theorem PartiteHypergraph.auxGraph_reachable_of_isEdgePath_disjoint
    {H : PartiteHypergraph (CoordSubset d ℓ) V} {i : Fin d} {e e' : E(H.toHypergraph)}
    {L : List V} (hL : IsEdgePath H.toHypergraph e.1 e'.1 L)
    (hdisj : ∀ w ∈ L, w ∉ H.coordCut i) : (H.auxGraph i).Reachable e e' := by
  obtain ⟨_, _, s, hs, t, ht, hp⟩ := (isEdgePath_def H.toHypergraph e.1 e'.1 L).mp hL
  exact auxGraph_reachable_of_isVertexPath_disjoint hs ht hp hdisj
private lemma exists_isEdgePath_disjoint_of_auxGraph_walk_pos
    {H : PartiteHypergraph (CoordSubset d ℓ) V} {i : Fin d} {e e' : E(H.toHypergraph)}
    (p : (H.auxGraph i).Walk e e') (hp : 1 ≤ p.length) :
    ∃ L, IsEdgePath H.toHypergraph e.1 e'.1 L ∧ ∀ w ∈ L, w ∉ H.coordCut i := by
  induction p with
  | nil => simp at hp
  | @cons a b c hadj q ih =>
    obtain ⟨_, I, hiI, v, hvI, hva, hvb⟩ := PartiteHypergraph.auxGraph_adj.mp hadj
    have hvNotCut := notMem_coordCut_of_mem_part hiI hvI
    cases q with
    | nil =>
      exact ⟨[v], ⟨a.2, b.2, v, hva, v, hvb,
        IsVertexPath.single (H.toHypergraph.mem_vertexSet_of_mem_edgeSet a.2 hva)⟩,
        fun w hw ↦ (List.mem_singleton.mp hw) ▸ hvNotCut⟩
    | cons _ _ =>
      obtain ⟨L, hL, hdisj⟩ := ih (by simp)
      obtain ⟨_, _, u, hub, u', hu'c, hpath⟩ := (isEdgePath_def H.toHypergraph b.1 c.1 L).mp hL
      exact ⟨v :: L, ⟨a.2, c.2, v, hva, u', hu'c, hpath.cons ⟨b.1, b.2, hvb, hub⟩⟩, fun w hw ↦
        (List.mem_cons.mp hw).elim (fun h ↦ h ▸ hvNotCut) fun h ↦ hdisj w h⟩
/-- Distinct hyperedges `e ≠ e'` are reachable in `H.auxGraph i` if and only if there exists an
`e`--`e'` edge path avoiding `H.coordCut i`. -/
theorem PartiteHypergraph.auxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne
    {H : PartiteHypergraph (CoordSubset d ℓ) V} {i : Fin d} {e e' : E(H.toHypergraph)}
    (hne : e ≠ e') : (H.auxGraph i).Reachable e e' ↔
      ∃ L, IsEdgePath H.toHypergraph e.1 e'.1 L ∧ ∀ w ∈ L, w ∉ H.coordCut i := by
  refine ⟨fun ⟨p⟩ ↦ ?_,
    fun ⟨L, hL, hdisj⟩ ↦ H.auxGraph_reachable_of_isEdgePath_disjoint hL hdisj⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj q => exact exists_isEdgePath_disjoint_of_auxGraph_walk_pos (.cons hadj q) (by simp)
/-- When `ℓ < d`, hyperedges `e` and `e'` are reachable in `H.auxGraph i` if and only if there
exists an `e`--`e'` edge path avoiding `H.coordCut i`. -/
theorem PartiteHypergraph.auxGraph_reachable_iff_exists_isEdgePath_disjoint (hℓ : ℓ < d)
    {H : PartiteHypergraph (CoordSubset d ℓ) V} {i : Fin d} {e e' : E(H.toHypergraph)} :
    (H.auxGraph i).Reachable e e' ↔
      ∃ L, IsEdgePath H.toHypergraph e.1 e'.1 L ∧ ∀ w ∈ L, w ∉ H.coordCut i := by
  by_cases hEq : e = e'
  · subst hEq; refine ⟨fun _ ↦ ?_, fun _ ↦ SimpleGraph.Reachable.refl e⟩
    have hcard : ℓ ≤ (Finset.univ.erase i : Finset (Fin d)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨I₀, hI₀sub, hI₀card⟩ := Finset.exists_subset_card_eq hcard
    let I : CoordSubset d ℓ := ⟨I₀, hI₀card⟩
    have hiI : i ∉ I.1 := fun hi ↦ (Finset.mem_erase.mp (hI₀sub hi)).1 rfl
    exact ⟨[H.edgeVert e.2 I], ⟨e.2, e.2, H.edgeVert e.2 I, H.edgeVert_mem_edge e.2 I,
      H.edgeVert e.2 I, H.edgeVert_mem_edge e.2 I,
      IsVertexPath.single (H.edgeVert_mem_vertexSet e.2 I)⟩,
      fun w hw ↦ (List.mem_singleton.mp hw) ▸ notMem_coordCut_of_mem_part hiI
        (H.edgeVert_mem_part e.2 I)⟩
  · exact H.auxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne hEq
/-- Given `v ∈ e ∩ H.part I` and `v' ∈ e' ∩ H.part I` with `i ∉ I.1`, `e` and `e'` are reachable
in `H.auxGraph i` if and only if there is a `v`--`v'` vertex path avoiding `H.coordCut i`. -/
theorem PartiteHypergraph.auxGraph_reachable_iff_exists_isVertexPath_disjoint
    {H : PartiteHypergraph (CoordSubset d ℓ) V} {I : CoordSubset d ℓ} {i : Fin d} (hi : i ∉ I.1)
    {v v' : V} (hv : v ∈ H.part I) (hv' : v' ∈ H.part I) {e e' : E(H.toHypergraph)}
    (hve : v ∈ e.1) (hv'e' : v' ∈ e'.1) : (H.auxGraph i).Reachable e e' ↔
      ∃ L, IsVertexPath H.toHypergraph v v' L ∧ ∀ w ∈ L, w ∉ H.coordCut i := by
  have hvNotCut := notMem_coordCut_of_mem_part hi hv
  have hv'NotCut := notMem_coordCut_of_mem_part hi hv'
  refine ⟨fun hreach ↦ ?_,
    fun ⟨_, hp, hdisj⟩ ↦ auxGraph_reachable_of_isVertexPath_disjoint hve hv'e' hp hdisj⟩
  by_cases hEq : e = e'
  · subst hEq
    have hvv' := (H.edgeVert_eq_of_mem e.2 hve hv).symm.trans (H.edgeVert_eq_of_mem e.2 hv'e' hv')
    subst hvv'
    exact ⟨[v], IsVertexPath.single (H.part_subset_vertexSet I hv),
      fun w hw ↦ (List.mem_singleton.mp hw) ▸ hvNotCut⟩
  · obtain ⟨L, hL, hdisj⟩ :=
      (H.auxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne hEq).mp hreach
    obtain ⟨_, _, u, hue, u', hu'e', hp⟩ := (isEdgePath_def H.toHypergraph e.1 e'.1 L).mp hL
    refine ⟨v :: (L ++ [v']),
      (isVertexPath_concat hp ⟨e'.1, e'.2, hu'e', hv'e'⟩).cons ⟨e.1, e.2, hve, hue⟩, fun w hw ↦ ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hvNotCut
    · rcases List.mem_append.mp hw' with hwL | hwEnd
      · exact hdisj w hwL
      · rw [List.mem_singleton] at hwEnd; exact hwEnd ▸ hv'NotCut
/-- Any two hyperedges sharing a vertex `v ∈ H.part j` are reachable in `H.lineAuxGraph i` whenever
`j ≠ i`. -/
theorem PartiteHypergraph.lineAuxGraph_reachable_of_mem_edge
    {H : PartiteHypergraph (Fin k) V} {i j : Fin k} (hji : j ≠ i) {v : V} (hv : v ∈ H.part j)
    {e e' : E(H.toHypergraph)} (he : v ∈ e.1) (he' : v ∈ e'.1) :
    (H.lineAuxGraph i).Reachable e e' := by
  rw [H.lineAuxGraph_eq_auxGraph_relabel i]
  exact (H.relabel (coordSubsetOneEquiv k)).auxGraph_reachable_of_mem_edge
    (I := coordSubsetOneEquiv k j) (by simp [hji.symm]) (by simpa using hv) he he'
/-- Distinct hyperedges `e ≠ e'` are reachable in `H.lineAuxGraph i` if and only if there exists
an `e`--`e'` edge path avoiding `H.part i`. -/
theorem PartiteHypergraph.lineAuxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne
    {H : PartiteHypergraph (Fin k) V} {i : Fin k} {e e' : E(H.toHypergraph)} (hne : e ≠ e') :
    (H.lineAuxGraph i).Reachable e e' ↔
      ∃ L, IsEdgePath H.toHypergraph e.1 e'.1 L ∧ ∀ w ∈ L, w ∉ H.part i := by
  rw [H.lineAuxGraph_eq_auxGraph_relabel i]
  have h := PartiteHypergraph.auxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne
    (H := H.relabel (coordSubsetOneEquiv k)) (i := i) hne
  simpa using h
/-- Given `v ∈ e ∩ H.part j` and `v' ∈ e' ∩ H.part j` with `j ≠ i`, `e` and `e'` are reachable in
`H.lineAuxGraph i` if and only if there is a `v`--`v'` vertex path avoiding `H.part i`. -/
theorem PartiteHypergraph.lineAuxGraph_reachable_iff_exists_isVertexPath_disjoint
    {H : PartiteHypergraph (Fin k) V} {i j : Fin k} (hji : j ≠ i) {v v' : V}
    (hv : v ∈ H.part j) (hv' : v' ∈ H.part j) {e e' : E(H.toHypergraph)}
    (hve : v ∈ e.1) (hv'e' : v' ∈ e'.1) : (H.lineAuxGraph i).Reachable e e' ↔
      ∃ L, IsVertexPath H.toHypergraph v v' L ∧ ∀ w ∈ L, w ∉ H.part i := by
  rw [H.lineAuxGraph_eq_auxGraph_relabel i]
  have h := PartiteHypergraph.auxGraph_reachable_iff_exists_isVertexPath_disjoint
    (H := H.relabel (coordSubsetOneEquiv k)) (I := coordSubsetOneEquiv k j) (i := i)
    (by simp [hji.symm]) (by simpa using hv) (by simpa using hv') (e := e) (e' := e') hve hv'e'
  simpa using h
end AuxGraphReachability

section Characterization
variable {d ℓ k : ℕ} {V V₁ V₂ : Type*}
private theorem isVertexSeparable_of_partiteIso
    {H₁ : PartiteHypergraph (CoordSubset d ℓ) V₁} {H₂ : PartiteHypergraph (CoordSubset d ℓ) V₂}
    (φ : H₁.PartiteIso H₂) (h₂ : H₂.IsVertexSeparable) : H₁.IsVertexSeparable := by
  rw [PartiteHypergraph.isVertexSeparable_def] at h₂ ⊢; intro I v v' hv hv' hne
  have hvV := H₁.part_subset_vertexSet I hv; have hv'V := H₁.part_subset_vertexSet I hv'
  have hmapne : (φ.toIso.toEquiv ⟨v, hvV⟩ : V₂) ≠ (φ.toIso.toEquiv ⟨v', hv'V⟩ : V₂) :=
    fun h ↦ hne (congrArg Subtype.val (φ.toIso.toEquiv.injective (Subtype.ext h)))
  obtain ⟨j, hjI, hsep⟩ := h₂ I _ _ ((φ.mem_part_iff I ⟨v, hvV⟩).mp hv)
    ((φ.mem_part_iff I ⟨v', hv'V⟩).mp hv') hmapne
  refine (PartiteHypergraph.areVerticesSeparable_def H₁ I v v').mpr ⟨j, hjI, fun L hL ↦ ?_⟩
  obtain ⟨_, _, L', hL', hmem⟩ := isVertexPath_map_iso φ.toIso hL
  obtain ⟨w', hw'L', hw'Cut⟩ := hsep L' hL'; obtain ⟨w, hwL, hwV, rfl⟩ := hmem w' hw'L'
  obtain ⟨J, hjJ, hw'J⟩ := PartiteHypergraph.mem_coordCut_iff.mp hw'Cut
  exact ⟨w, hwL, PartiteHypergraph.mem_coordCut_iff.mpr
    ⟨J, hjJ, (φ.mem_part_iff J ⟨w, hwV⟩).mpr hw'J⟩⟩
/-- Vertex separability is invariant under part-preserving isomorphism. -/
theorem PartiteHypergraph.PartiteIso.isVertexSeparable_iff
    {H₁ : PartiteHypergraph (CoordSubset d ℓ) V₁} {H₂ : PartiteHypergraph (CoordSubset d ℓ) V₂}
    (φ : H₁.PartiteIso H₂) : H₁.IsVertexSeparable ↔ H₂.IsVertexSeparable :=
  ⟨isVertexSeparable_of_partiteIso φ.symm, isVertexSeparable_of_partiteIso φ⟩
/-- Line vertex separability is invariant under part-preserving isomorphism. -/
theorem PartiteHypergraph.PartiteIso.isLineVertexSeparable_iff
    {H₁ : PartiteHypergraph (Fin k) V₁} {H₂ : PartiteHypergraph (Fin k) V₂}
    (φ : H₁.PartiteIso H₂) : H₁.IsLineVertexSeparable ↔ H₂.IsLineVertexSeparable := by
  rw [H₁.isLineVertexSeparable_iff_isVertexSeparable_relabel,
    H₂.isLineVertexSeparable_iff_isVertexSeparable_relabel]
  exact (φ.relabel (coordSubsetOneEquiv k)).isVertexSeparable_iff
private theorem hasNoIsolatedVertices_of_iso {G : Hypergraph V₁} {H : Hypergraph V₂}
    (φ : G.Iso H) (hH : HasNoIsolatedVertices H) : HasNoIsolatedVertices G := by
  rw [hasNoIsolatedVertices_def] at hH ⊢; intro v hv
  obtain ⟨f, hf, hfv⟩ := hH (φ.toEquiv ⟨v, hv⟩ : V₂) (φ.toEquiv ⟨v, hv⟩).2
  exact ⟨φ.symm.mapSet f, φ.symm_mapSet_mem_edgeSet hf,
    φ.symm.mem_mapSet_iff.mpr ⟨hv, by simpa using hfv⟩⟩
private theorem finite_vertexSet_of_iso {G : Hypergraph V₁} {H : Hypergraph V₂}
    (φ : G.Iso H) (hH : V(H).Finite) : V(G).Finite :=
  Set.finite_coe_iff.mp (@Finite.of_equiv _ _ hH.to_subtype φ.toEquiv.symm)
private lemma pointSubspaceHypergraph_coord_eq_of_isVertexPath_disjoint
    {P : Finset (Fin d → ℝ)} {j : Fin d} {c : ℝ}
    {S S' : AffineSubspace ℝ (Fin d → ℝ)} {L : List (AffineSubspace ℝ (Fin d → ℝ))}
    (hL : IsVertexPath (pointSubspaceHypergraph d ℓ P).toHypergraph S S' L)
    (hdisj : ∀ W ∈ L, W ∉ (pointSubspaceHypergraph d ℓ P).coordCut j)
    (hSc : ∀ x ∈ S, x j = c) : ∀ x ∈ S', x j = c := by
  induction L generalizing S with
  | nil => exact absurd rfl hL.1
  | cons A l ih =>
    obtain ⟨_, hhead, hlast, -, htV, hchain⟩ := hL; have hAS : A = S := hhead; subst hAS
    cases l with
    | nil => have hAS' : A = S' := hlast; exact hAS' ▸ hSc
    | cons B l' =>
      obtain ⟨e, he, hAe, hBe⟩ := (List.isChain_cons_cons.mp hchain).1
      obtain ⟨r, hrP, rfl⟩ := pointSubspaceHypergraph_mem_edgeSet_iff.mp he
      obtain ⟨J₁, hJ₁⟩ := mem_pointSubspaceEdge_iff.mp hAe
      obtain ⟨J₂, hJ₂⟩ := mem_pointSubspaceEdge_iff.mp hBe
      have hrj : r j = c := hSc r (hJ₁ ▸ self_mem_axisAlignedSubspace J₁.1 r)
      have hjJ₂ : j ∉ J₂.1 := fun hj ↦
        hdisj B (List.mem_cons_of_mem A List.mem_cons_self)
          (PartiteHypergraph.mem_coordCut_iff.mpr
            ⟨J₂, hj, pointSubspaceHypergraph_mem_part_iff.mpr ⟨r, hrP, hJ₂.symm⟩⟩)
      have hBc : ∀ x ∈ B, x j = c := fun x hx ↦ by
        rw [← hJ₂, mem_axisAlignedSubspace_iff] at hx; rw [hx j hjJ₂, hrj]
      exact ih ⟨List.cons_ne_nil B l', rfl, hlast,
        (pointSubspaceHypergraph d ℓ P).toHypergraph.mem_vertexSet_of_mem_edgeSet he hBe, htV,
        (List.isChain_cons_cons.mp hchain).2⟩
        (fun W hW ↦ hdisj W (List.mem_cons_of_mem A hW)) hBc

/-- Every axis-aligned point-subspace hypergraph `pointSubspaceHypergraph d ℓ P` is
vertex-separable. -/
theorem pointSubspaceHypergraph_isVertexSeparable (d ℓ : ℕ) (P : Finset (Fin d → ℝ)) :
    (pointSubspaceHypergraph d ℓ P).IsVertexSeparable := by
  rw [PartiteHypergraph.isVertexSeparable_def]; intro I S S' hS hS' hne
  obtain ⟨p, -, rfl⟩ := pointSubspaceHypergraph_mem_part_iff.mp hS
  obtain ⟨p', -, rfl⟩ := pointSubspaceHypergraph_mem_part_iff.mp hS'
  have hnotAll : ¬ ∀ j ∉ I.1, p j = p' j := fun hall ↦ hne (axisAlignedSubspace_eq_of_eq_on hall)
  push Not at hnotAll; obtain ⟨j, hjI, hpj⟩ := hnotAll
  refine (PartiteHypergraph.areVerticesSeparable_def _ I _ _).mpr ⟨j, hjI, fun L hL ↦ ?_⟩
  by_contra hnone; push Not at hnone
  have hS'c := pointSubspaceHypergraph_coord_eq_of_isVertexPath_disjoint hL hnone
    (fun x hx ↦ (mem_axisAlignedSubspace_iff.mp hx) j hjI)
  exact hpj (hS'c p' (self_mem_axisAlignedSubspace I.1 p')).symm

/-- Every axis-parallel point-line hypergraph `pointLineHypergraph k P` is line
vertex-separable. -/
theorem pointLineHypergraph_isLineVertexSeparable (k : ℕ) (P : Finset (Fin k → ℝ)) :
    (pointLineHypergraph k P).IsLineVertexSeparable := by
  rw [PartiteHypergraph.isLineVertexSeparable_iff_isVertexSeparable_relabel,
    pointLineHypergraph_def, PartiteHypergraph.relabel_relabel, Equiv.symm_trans_self,
    PartiteHypergraph.relabel_refl]
  exact pointSubspaceHypergraph_isVertexSeparable k 1 P

/-! ### Connected-Component Construction of a Geometric Representation -/

/-- Positive-integer numbering of the connected components of `H.auxGraph i` when `E(H)` is
finite. -/
noncomputable def auxCompIndex (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) (i : Fin d) : (H.auxGraph i).ConnectedComponent → ℕ :=
  have hfin : Finite (H.auxGraph i).ConnectedComponent :=
    @Finite.of_surjective _ _ hE.to_subtype (H.auxGraph i).connectedComponentMk Quot.exists_rep
  fun c ↦ ((@Finite.exists_equiv_fin _ hfin).choose_spec.some c).val + 1

private theorem auxCompIndex_injective (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) (i : Fin d) : Function.Injective (auxCompIndex H hE i) := by
  let hfin : Finite (H.auxGraph i).ConnectedComponent :=
    @Finite.of_surjective _ _ hE.to_subtype (H.auxGraph i).connectedComponentMk Quot.exists_rep
  intro a b hab
  exact (@Finite.exists_equiv_fin _ hfin).choose_spec.some.injective (Fin.ext (Nat.succ.inj hab))
/-- The point `p^e ∈ ℝ^d` assigned to a hyperedge `e` by numbering the connected components of
each auxiliary graph `H.auxGraph i` (`i : Fin d`) with positive integers. -/
noncomputable def repPoint (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) (e : E(H.toHypergraph)) : Fin d → ℝ :=
  fun i ↦ (auxCompIndex H hE i ((H.auxGraph i).connectedComponentMk e) : ℝ)
lemma repPoint_def (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) (e : E(H.toHypergraph)) (i : Fin d) :
    repPoint H hE e i = (auxCompIndex H hE i ((H.auxGraph i).connectedComponentMk e) : ℝ) := rfl
/-- Two hyperedges receive the same `i`-th coordinate under `repPoint` if and only if they lie in
the same connected component of `H.auxGraph i`. -/
theorem repPoint_apply_eq_iff (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) (e e' : E(H.toHypergraph)) (i : Fin d) :
    repPoint H hE e i = repPoint H hE e' i ↔ (H.auxGraph i).Reachable e e' := by
  rw [repPoint_def, repPoint_def, Nat.cast_inj, (auxCompIndex_injective H hE i).eq_iff,
    SimpleGraph.ConnectedComponent.eq]
/-- When `H` is vertex-separable, distinct hyperedges receive distinct points under `repPoint`. -/
theorem repPoint_injective {H : PartiteHypergraph (CoordSubset d ℓ) V}
    (hE : E(H.toHypergraph).Finite) (hsep : H.IsVertexSeparable) :
    Function.Injective (repPoint H hE) := by
  intro e e' heq; by_contra hne
  have hEdgeSep := hsep.isEdgeSeparable e.1 e.2 e'.1 e'.2 (Subtype.coe_ne_coe.mpr hne)
  obtain ⟨i, hi⟩ := (PartiteHypergraph.areEdgesSeparable_def H e.1 e'.1).mp hEdgeSep
  have hreach := (repPoint_apply_eq_iff H hE e e' i).mp (congrFun heq i)
  obtain ⟨L, hL, hdisj⟩ :=
    (H.auxGraph_reachable_iff_exists_isEdgePath_disjoint_of_ne hne).mp hreach
  obtain ⟨w, hwL, hwCut⟩ := hi L hL; exact hdisj w hwL hwCut
/-- The finite point set `{repPoint H hE e | e ∈ E(H)}` in `ℝ^d` representing `H`. -/
noncomputable def repPointSet (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) : Finset (Fin d → ℝ) :=
  (@Set.finite_range _ _ (repPoint H hE) hE.to_subtype).toFinset
@[simp] theorem mem_repPointSet_iff {H : PartiteHypergraph (CoordSubset d ℓ) V}
    {hE : E(H.toHypergraph).Finite} {p : Fin d → ℝ} :
    p ∈ repPointSet H hE ↔ ∃ e : E(H.toHypergraph), repPoint H hE e = p :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range
private noncomputable def repSubspace (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (v : V(H.toHypergraph)) : AffineSubspace ℝ (Fin d → ℝ) :=
  axisAlignedSubspace (H.partOf v.2).1
    (repPoint H hE ⟨(hnoIso v.1 v.2).choose, (hnoIso v.1 v.2).choose_spec.1⟩)
private lemma repSubspace_eq_of_mem_edge (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (v : V(H.toHypergraph)) {e : E(H.toHypergraph)} (hve : v.1 ∈ e.1) :
    repSubspace H hE hnoIso v = axisAlignedSubspace (H.partOf v.2).1 (repPoint H hE e) :=
  axisAlignedSubspace_eq_of_eq_on fun j hj ↦ (repPoint_apply_eq_iff H hE _ e j).mpr
    (H.auxGraph_reachable_of_mem_edge hj (H.partOf_mem v.2) (hnoIso v.1 v.2).choose_spec.2 hve)
private lemma repSubspace_mem_part (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hE : E(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (v : V(H.toHypergraph)) {I : CoordSubset d ℓ} (hvI : v.1 ∈ H.part I) :
    repSubspace H hE hnoIso v ∈ (pointSubspaceHypergraph d ℓ (repPointSet H hE)).part I := by
  refine pointSubspaceHypergraph_mem_part_iff.mpr
    ⟨repPoint H hE ⟨(hnoIso v.1 v.2).choose, (hnoIso v.1 v.2).choose_spec.1⟩,
      mem_repPointSet_iff.mpr ⟨_, rfl⟩, ?_⟩
  rw [repSubspace, H.partOf_eq_of_mem_part v.2 hvI]
private lemma repSubspace_injective {H : PartiteHypergraph (CoordSubset d ℓ) V}
    (hE : E(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (hsep : H.IsVertexSeparable) : Function.Injective (repSubspace H hE hnoIso) := by
  intro v v' heq; by_contra hne
  obtain ⟨hI, hcoords⟩ := axisAlignedSubspace_eq_iff.mp heq
  have hIeq : H.partOf v.2 = H.partOf v'.2 := Subtype.ext hI
  let I := H.partOf v.2; have hvI : v.1 ∈ H.part I := H.partOf_mem v.2
  have hv'I : v'.1 ∈ H.part I := by rw [show I = H.partOf v'.2 from hIeq]; exact H.partOf_mem v'.2
  obtain ⟨j, hjI, hsepj⟩ := (PartiteHypergraph.isVertexSeparable_def H).mp hsep I v.1 v'.1
    hvI hv'I (Subtype.coe_ne_coe.mpr hne)
  let e : E(H.toHypergraph) := ⟨(hnoIso v.1 v.2).choose, (hnoIso v.1 v.2).choose_spec.1⟩
  let e' : E(H.toHypergraph) := ⟨(hnoIso v'.1 v'.2).choose, (hnoIso v'.1 v'.2).choose_spec.1⟩
  have hreach := (repPoint_apply_eq_iff H hE e e' j).mp (hcoords j hjI)
  obtain ⟨L, hL, hdisj⟩ :=
    (H.auxGraph_reachable_iff_exists_isVertexPath_disjoint hjI hvI hv'I
      (hnoIso v.1 v.2).choose_spec.2 (hnoIso v'.1 v'.2).choose_spec.2).mp hreach
  obtain ⟨w, hwL, hwCut⟩ := hsepj L hL; exact hdisj w hwL hwCut
private noncomputable def repPartiteIso {H : PartiteHypergraph (CoordSubset d ℓ) V}
    (hE : E(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (hsep : H.IsVertexSeparable) :
    H.PartiteIso (pointSubspaceHypergraph d ℓ (repPointSet H hE)) := by
  let Gp := pointSubspaceHypergraph d ℓ (repPointSet H hE)
  let f : V(H.toHypergraph) → V(Gp.toHypergraph) := fun v ↦
    ⟨repSubspace H hE hnoIso v, Gp.part_subset_vertexSet (H.partOf v.2)
      (repSubspace_mem_part H hE hnoIso v (H.partOf_mem v.2))⟩
  have hfbij : Function.Bijective f := by
    refine ⟨fun v v' h ↦ repSubspace_injective hE hnoIso hsep (congrArg Subtype.val h), fun S ↦ ?_⟩
    obtain ⟨I, p, hp, hS⟩ := pointSubspaceHypergraph_mem_vertexSet_iff.mp S.2
    obtain ⟨e, rfl⟩ := mem_repPointSet_iff.mp hp
    let v : V(H.toHypergraph) := ⟨H.edgeVert e.2 I, H.edgeVert_mem_vertexSet e.2 I⟩
    refine ⟨v, Subtype.ext ?_⟩
    rw [show (f v : AffineSubspace ℝ (Fin d → ℝ)) = repSubspace H hE hnoIso v from rfl,
      repSubspace_eq_of_mem_edge H hE hnoIso v (H.edgeVert_mem_edge e.2 I),
      H.partOf_eq_of_mem_part v.2 (H.edgeVert_mem_part e.2 I), hS]
  let eqV : V(H.toHypergraph) ≃ V(Gp.toHypergraph) := Equiv.ofBijective f hfbij
  have hmapEdge : ∀ e : E(H.toHypergraph),
      Hypergraph.mapSet eqV e.1 = pointSubspaceEdge d ℓ (repPoint H hE e) := by
    intro e; ext S; rw [Hypergraph.mem_mapSet_iff, mem_pointSubspaceEdge_iff]; constructor
    · rintro ⟨v, hve, rfl⟩
      exact ⟨H.partOf v.2, (repSubspace_eq_of_mem_edge H hE hnoIso v hve).symm⟩
    · rintro ⟨I, rfl⟩
      let v : V(H.toHypergraph) := ⟨H.edgeVert e.2 I, H.edgeVert_mem_vertexSet e.2 I⟩
      refine ⟨v, H.edgeVert_mem_edge e.2 I, ?_⟩
      change repSubspace H hE hnoIso v = axisAlignedSubspace I.1 (repPoint H hE e)
      rw [repSubspace_eq_of_mem_edge H hE hnoIso v (H.edgeVert_mem_edge e.2 I),
        H.partOf_eq_of_mem_part v.2 (H.edgeVert_mem_part e.2 I)]
  let iso : H.toHypergraph.Iso Gp.toHypergraph := Hypergraph.Iso.ofBijectiveEdges eqV
    (fun e he ↦ by
      rw [hmapEdge ⟨e, he⟩]; exact pointSubspaceHypergraph_mem_edgeSet_iff.mpr
        ⟨repPoint H hE ⟨e, he⟩, mem_repPointSet_iff.mpr ⟨⟨e, he⟩, rfl⟩, rfl⟩)
    (fun S hS ↦ by
      obtain ⟨p, hp, rfl⟩ := pointSubspaceHypergraph_mem_edgeSet_iff.mp hS
      obtain ⟨e, rfl⟩ := mem_repPointSet_iff.mp hp
      rw [← hmapEdge e,
        Hypergraph.mapSet_symm_mapSet eqV (H.toHypergraph.subset_vertexSet_of_mem_edgeSet e.2)]
      exact e.2)
  refine ⟨iso, fun I v ↦ ⟨fun hvI ↦ repSubspace_mem_part H hE hnoIso v hvI, fun hmap ↦ ?_⟩⟩
  have hmem0 := repSubspace_mem_part H hE hnoIso v (H.partOf_mem v.2)
  have hIeq : H.partOf v.2 = I :=
    by_contra fun hneI ↦ Set.disjoint_left.mp (Gp.pairwiseDisjoint hneI) hmem0 hmap
  exact hIeq ▸ H.partOf_mem v.2
/-- Unconditional characterization of labeled `(d, ℓ)`-representability: a
`CoordSubset d ℓ`-partite hypergraph `H` is labeled `(d, ℓ)`-representable if and only if its
vertex set is finite, it has no isolated vertices, and it is vertex-separable. -/
theorem isLabeledRepresentable_iff_finite_noIsolated_isVertexSeparable
    (H : PartiteHypergraph (CoordSubset d ℓ) V) : IsLabeledRepresentable d ℓ H ↔
      V(H.toHypergraph).Finite ∧ HasNoIsolatedVertices H.toHypergraph ∧ H.IsVertexSeparable := by
  rw [isLabeledRepresentable_def]; constructor
  · rintro ⟨P, ⟨φ⟩⟩
    exact ⟨finite_vertexSet_of_iso φ.toIso (pointSubspaceHypergraph_finite_vertexSet d ℓ P),
      hasNoIsolatedVertices_of_iso φ.toIso (pointSubspaceHypergraph_noIsolatedVertices d ℓ P),
      φ.isVertexSeparable_iff.mpr (pointSubspaceHypergraph_isVertexSeparable d ℓ P)⟩
  · rintro ⟨hfin, hnoIso, hsep⟩
    have hE := H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin
    exact ⟨repPointSet H hE, ⟨repPartiteIso hE hnoIso hsep⟩⟩

/-- Main characterization for fixed part labeling: a finite `CoordSubset d ℓ`-partite hypergraph
without isolated vertices is labeled `(d, ℓ)`-representable if and only if it is
vertex-separable. -/
theorem isLabeledRepresentable_iff (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph) :
    IsLabeledRepresentable d ℓ H ↔ H.IsVertexSeparable := by
  rw [isLabeledRepresentable_iff_finite_noIsolated_isVertexSeparable]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hfin, hnoIso, h⟩⟩
/-- Unlabeled characterization: a finite `ι`-partite hypergraph without isolated vertices is
`(d, ℓ)`-representable if and only if some part relabeling `e : ι ≃ CoordSubset d ℓ` makes
`H.relabel e` vertex-separable. -/
theorem isRepresentable_iff {ι : Type*} (H : PartiteHypergraph ι V)
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph) :
    IsRepresentable d ℓ H ↔ ∃ e : ι ≃ CoordSubset d ℓ, (H.relabel e).IsVertexSeparable := by
  rw [isRepresentable_def]; exact exists_congr fun e ↦ isLabeledRepresentable_iff _ hfin hnoIso
/-- Unconditional characterization of axis-parallel point-line representability: a `Fin k`-partite
hypergraph `H` is line-representable if and only if `V(H)` is finite, `H` has no isolated vertices,
and `H` is line vertex-separable. -/
theorem isLineRepresentable_iff_finite_noIsolated_isLineVertexSeparable
    (H : PartiteHypergraph (Fin k) V) : IsLineRepresentable k H ↔
      V(H.toHypergraph).Finite ∧ HasNoIsolatedVertices H.toHypergraph ∧
        H.IsLineVertexSeparable := by
  rw [isLineRepresentable_iff_isLabeledRepresentable_relabel,
    isLabeledRepresentable_iff_finite_noIsolated_isVertexSeparable,
    PartiteHypergraph.relabel_toHypergraph,
    H.isLineVertexSeparable_iff_isVertexSeparable_relabel]
/-- Main point-line characterization: a finite `Fin k`-partite hypergraph without isolated vertices
is line-representable if and only if it is line vertex-separable. -/
theorem isLineRepresentable_iff (H : PartiteHypergraph (Fin k) V)
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph) :
    IsLineRepresentable k H ↔ H.IsLineVertexSeparable := by
  rw [isLineRepresentable_iff_finite_noIsolated_isLineVertexSeparable]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hfin, hnoIso, h⟩⟩
end Characterization

section RichnessAndProperSubclass

variable {V : Type*}

/-- Canonical bijection `Fin k ≃ CoordSubset k (k - 1)` for `1 ≤ k`, sending `i` to
`Finset.univ.erase i`. -/
noncomputable def coordSubsetSubOneEquiv {k : ℕ} (hk : 1 ≤ k) :
    Fin k ≃ CoordSubset k (k - 1) where
  toFun i := ⟨Finset.univ.erase i, by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]⟩
  invFun I := (Finset.card_eq_one.mp (show I.1ᶜ.card = 1 by
    rw [Finset.card_compl, Fintype.card_fin, I.2]; omega)).choose
  left_inv i := by
    have hcomp : (Finset.univ.erase i : Finset (Fin k))ᶜ = {i} := by ext j; simp [eq_comm]
    have h1 : (Finset.univ.erase i : Finset (Fin k))ᶜ.card = 1 := by
      rw [hcomp, Finset.card_singleton]
    exact (Finset.singleton_injective
      (hcomp.symm.trans (Finset.card_eq_one.mp h1).choose_spec)).symm
  right_inv I := by
    apply Subtype.ext
    have h1 : I.1ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
    let x := (Finset.card_eq_one.mp h1).choose
    have hspec : I.1ᶜ = {x} := (Finset.card_eq_one.mp h1).choose_spec
    ext j
    have hj : j ∉ I.1 ↔ j = x := by rw [← Finset.mem_compl, hspec, Finset.mem_singleton]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ by_contra fun hmem ↦ h (hj.mp hmem), fun hmem hEq ↦ hj.mpr hEq hmem⟩
@[simp] theorem coordSubsetSubOneEquiv_apply {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (coordSubsetSubOneEquiv hk i).1 = Finset.univ.erase i := rfl
/-- Relabeling any `Fin k`-partite hypergraph (`1 ≤ k`) along `coordSubsetSubOneEquiv hk` yields a
vertex-separable `CoordSubset k (k - 1)`-partite hypergraph. -/
theorem isVertexSeparable_relabel_coordSubsetSubOneEquiv {k : ℕ} (hk : 1 ≤ k)
    (H : PartiteHypergraph (Fin k) V) :
    (H.relabel (coordSubsetSubOneEquiv hk)).IsVertexSeparable := by
  let e := coordSubsetSubOneEquiv hk
  rw [PartiteHypergraph.isVertexSeparable_def]; intro I v v' hv hv' hne
  let i := e.symm I
  have hIval : I.1 = Finset.univ.erase i := (congrArg Subtype.val (e.apply_symm_apply I)).symm
  have hiI : i ∉ I.1 := by rw [hIval]; simp
  refine (PartiteHypergraph.areVerticesSeparable_def _ I v v').mpr ⟨i, hiI, fun L hL ↦ ?_⟩
  by_contra hnone; push Not at hnone
  have hall : ∀ w ∈ L, w ∈ H.part i := by
    intro w hwL
    have hwV : w ∈ V((H.relabel e).toHypergraph) := hL.mem_vertexSet w hwL
    have hiNot : i ∉ ((H.relabel e).partOf hwV).1 :=
      fun hi ↦ hnone w hwL (((H.relabel e).mem_coordCut_iff_partOf hwV).mpr hi)
    have hEqPart : (H.relabel e).partOf hwV = I := by
      have h1 : ((H.relabel e).partOf hwV).1 =
          Finset.univ.erase (e.symm ((H.relabel e).partOf hwV)) :=
        (congrArg Subtype.val (e.apply_symm_apply ((H.relabel e).partOf hwV))).symm
      rw [h1, Finset.mem_erase, not_and_or, not_not] at hiNot
      exact hiNot.elim (fun hiEq ↦ e.symm.injective hiEq.symm)
        (fun hiUniv ↦ absurd (Finset.mem_univ i) hiUniv)
    have hmem := (H.relabel e).partOf_mem hwV
    rwa [hEqPart, PartiteHypergraph.relabel_part] at hmem
  have hconst : ∀ {s t : V} {M : List V},
      IsVertexPath H.toHypergraph s t M → (∀ w ∈ M, w ∈ H.part i) → s = t := by
    intro s t M hM hMi
    induction M generalizing s with
    | nil => exact absurd rfl hM.1
    | cons a l ih =>
      obtain ⟨_, hhead, hlast, -, htV, hchain⟩ := hM; have has : a = s := hhead
      cases l with
      | nil => have hat : a = t := hlast; rw [← has, ← hat]
      | cons b l' =>
        obtain ⟨edge, hedge, hae, hbe⟩ := (List.isChain_cons_cons.mp hchain).1
        have hab := (H.edgeVert_eq_of_mem hedge hae (hMi a List.mem_cons_self)).symm.trans
          (H.edgeVert_eq_of_mem hedge hbe (hMi b (List.mem_cons_of_mem a List.mem_cons_self)))
        rw [← has, hab]
        exact ih ⟨List.cons_ne_nil b l', rfl, hlast,
          H.toHypergraph.mem_vertexSet_of_mem_edgeSet hedge hbe, htV,
          (List.isChain_cons_cons.mp hchain).2⟩ fun w hw ↦ hMi w (List.mem_cons_of_mem a hw)
  exact hne (hconst hL hall)
/-- Every finite `Fin k`-partite hypergraph (`1 ≤ k`) without isolated vertices is
`(k, k - 1)`-representable. -/
theorem isRepresentable_sub_one {k : ℕ} (hk : 1 ≤ k) (H : PartiteHypergraph (Fin k) V)
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph) :
    IsRepresentable k (k - 1) H :=
  (isRepresentable_iff H hfin hnoIso).mpr
    ⟨coordSubsetSubOneEquiv hk, isVertexSeparable_relabel_coordSubsetSubOneEquiv hk H⟩
/-- Every finite bipartite graph (`Fin 2`-partite hypergraph) without isolated vertices is
line-representable in `ℝ²`. -/
theorem isLineRepresentable_two (H : PartiteHypergraph (Fin 2) V)
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph) :
    IsLineRepresentable 2 H :=
  (isLineRepresentable_iff_isRepresentable H).mpr (isRepresentable_sub_one (by omega) H hfin hnoIso)

/-! ### Proper-Subclass Construction for `1 ≤ ℓ < d - 1` -/

/-- First hyperedge `{some I | I}` of `twoEdgeNearTwin`. -/
def twinEdge1 (d ℓ : ℕ) : Set (Option (CoordSubset d ℓ)) := Set.range Option.some
/-- Second hyperedge of `twoEdgeNearTwin`, replacing `some I₀` with `none`. -/
def twinEdge2 {d ℓ : ℕ} (I₀ : CoordSubset d ℓ) : Set (Option (CoordSubset d ℓ)) :=
  Set.range (fun I : CoordSubset d ℓ ↦ if I = I₀ then none else some I)
/-- A two-edge `CoordSubset d ℓ`-partite hypergraph on `Option (CoordSubset d ℓ)` whose two
hyperedges agree on every part except `I₀`, where they contain `some I₀` and `none` respectively. -/
def twoEdgeNearTwin {d ℓ : ℕ} (I₀ : CoordSubset d ℓ) :
    PartiteHypergraph (CoordSubset d ℓ) (Option (CoordSubset d ℓ)) where
  toHypergraph :=
    { vertexSet := Set.univ
      edgeSet := {twinEdge1 d ℓ, twinEdge2 I₀}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  part I := if I = I₀ then {some I₀, none} else {some I}
  pairwiseDisjoint I J hne := by
    rw [Function.onFun, Set.disjoint_left]; intro x hxI hxJ
    by_cases hI : I = I₀ <;> by_cases hJ : J = I₀ <;> simp_all
  iUnion_part := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases x with
    | none => exact ⟨I₀, by simp⟩
    | some I => refine ⟨I, ?_⟩; by_cases hI : I = I₀ <;> simp [hI]
  edge_unique_mem := by
    rintro e (rfl | rfl) I
    · refine ⟨some I, ⟨⟨I, rfl⟩, by by_cases hI : I = I₀ <;> simp [hI]⟩, ?_⟩
      rintro _ ⟨⟨J, rfl⟩, hJ⟩; by_cases hI : I = I₀ <;> simp_all
    · refine ⟨if I = I₀ then none else some I,
        ⟨⟨I, rfl⟩, by by_cases hI : I = I₀ <;> simp [hI]⟩, ?_⟩
      rintro _ ⟨⟨J, rfl⟩, hJ⟩; by_cases hI : I = I₀ <;> by_cases hJ0 : J = I₀ <;> simp_all
@[simp] theorem mem_twoEdgeNearTwin_vertexSet {d ℓ : ℕ} (I₀ : CoordSubset d ℓ)
    (x : Option (CoordSubset d ℓ)) : x ∈ V((twoEdgeNearTwin I₀).toHypergraph) := trivial
@[simp] theorem mem_twoEdgeNearTwin_edgeSet_iff {d ℓ : ℕ} {I₀ : CoordSubset d ℓ}
    {e : Set (Option (CoordSubset d ℓ))} :
    e ∈ E((twoEdgeNearTwin I₀).toHypergraph) ↔ e = twinEdge1 d ℓ ∨ e = twinEdge2 I₀ := Iff.rfl
@[simp] theorem mem_twoEdgeNearTwin_part_iff {d ℓ : ℕ} {I₀ I : CoordSubset d ℓ}
    {x : Option (CoordSubset d ℓ)} : x ∈ (twoEdgeNearTwin I₀).part I ↔
      x ∈ (if I = I₀ then ({some I₀, none} : Set _) else {some I}) := Iff.rfl
private theorem twoEdgeNearTwin_noIsolated {d ℓ : ℕ} (I₀ : CoordSubset d ℓ) :
    HasNoIsolatedVertices (twoEdgeNearTwin I₀).toHypergraph := by
  rw [hasNoIsolatedVertices_def]; intro x _
  cases x with
  | none => exact ⟨twinEdge2 I₀, mem_twoEdgeNearTwin_edgeSet_iff.mpr (Or.inr rfl), ⟨I₀, by simp⟩⟩
  | some I => exact ⟨twinEdge1 d ℓ, mem_twoEdgeNearTwin_edgeSet_iff.mpr (Or.inl rfl), ⟨I, rfl⟩⟩
private theorem twoEdgeNearTwin_not_isRepresentable {d ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ + 1 < d)
    (I₀ : CoordSubset d ℓ) : ¬ IsRepresentable d ℓ (twoEdgeNearTwin I₀) := by
  have hfin : V((twoEdgeNearTwin I₀).toHypergraph).Finite :=
    Set.toFinite V((twoEdgeNearTwin I₀).toHypergraph)
  rw [isRepresentable_iff (twoEdgeNearTwin I₀) hfin (twoEdgeNearTwin_noIsolated I₀)]
  rintro ⟨σ, hsep⟩; let J := σ I₀
  have hsomeJ : some I₀ ∈ ((twoEdgeNearTwin I₀).relabel σ).part J := by simp [J]
  have hnoneJ : none ∈ ((twoEdgeNearTwin I₀).relabel σ).part J := by simp [J]
  obtain ⟨j, hjJ, hsepj⟩ :=
    (PartiteHypergraph.isVertexSeparable_def _).mp hsep J (some I₀) none hsomeJ hnoneJ (by simp)
  obtain ⟨a, haJ⟩ := Finset.card_pos.mp (show 0 < J.1.card by rw [J.2]; omega)
  have hdiffNe : (Finset.univ.erase j \ J.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, J.2]
      at hle; omega
  obtain ⟨b, hb⟩ := hdiffNe; obtain ⟨hbErase, hbJ⟩ := Finset.mem_sdiff.mp hb
  have hKcard : (insert b (J.1.erase a)).card = ℓ := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hbJ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem haJ, J.2]; omega
  let K : CoordSubset d ℓ := ⟨insert b (J.1.erase a), hKcard⟩
  have hKJ : K ≠ J :=
    fun h ↦ hbJ (congrArg Subtype.val h ▸ Finset.mem_insert_self b (J.1.erase a))
  have hjK : j ∉ K.1 := fun hj ↦ (Finset.mem_insert.mp hj).elim
    (fun h ↦ (Finset.mem_erase.mp hbErase).1 h.symm) fun h ↦ hjJ (Finset.mem_of_mem_erase h)
  let I₁ := σ.symm K
  have hI₁ne : I₁ ≠ I₀ := fun h ↦ hKJ (by simpa [I₁, J] using congrArg σ h)
  have hadj1 : (twoEdgeNearTwin I₀).toHypergraph.Adj (some I₀) (some I₁) :=
    ⟨twinEdge1 d ℓ, mem_twoEdgeNearTwin_edgeSet_iff.mpr (Or.inl rfl), ⟨I₀, rfl⟩, ⟨I₁, rfl⟩⟩
  have hadj2 : (twoEdgeNearTwin I₀).toHypergraph.Adj (some I₁) none :=
    ⟨twinEdge2 I₀, mem_twoEdgeNearTwin_edgeSet_iff.mpr (Or.inr rfl),
      ⟨I₁, by simp [hI₁ne]⟩, ⟨I₀, by simp⟩⟩
  obtain ⟨w, hwL, hwCut⟩ := hsepj [some I₀, some I₁, none]
    ⟨List.cons_ne_nil _ _, rfl, rfl, mem_twoEdgeNearTwin_vertexSet I₀ _,
      mem_twoEdgeNearTwin_vertexSet I₀ _,
      List.IsChain.cons_cons hadj1 (List.IsChain.cons_cons hadj2 (List.IsChain.singleton none))⟩
  have hsomeI₁K : some I₁ ∈ ((twoEdgeNearTwin I₀).relabel σ).part K := by simp [I₁, hI₁ne]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwL
  rcases hwL with rfl | rfl | rfl
  · exact notMem_coordCut_of_mem_part hjJ hsomeJ hwCut
  · exact notMem_coordCut_of_mem_part hjK hsomeI₁K hwCut
  · exact notMem_coordCut_of_mem_part hjJ hnoneJ hwCut
/-- For every `1 ≤ ℓ < d - 1`, the class of `(d, ℓ)`-hypergraphs is a proper subclass of all
`Nat.choose d ℓ`-partite hypergraphs: there exists a finite non-isolated
`CoordSubset d ℓ`-partite hypergraph that is not `(d, ℓ)`-representable under any part
relabeling. -/
theorem exists_not_isRepresentable_of_lt_sub_one {d ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓ₂ : ℓ + 1 < d) :
    ∃ (V : Type) (_ : Fintype V) (H : PartiteHypergraph (CoordSubset d ℓ) V),
      HasNoIsolatedVertices H.toHypergraph ∧ ¬ IsRepresentable d ℓ H := by
  have hle : ℓ ≤ (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨I₀s, -, hI₀card⟩ := Finset.exists_subset_card_eq hle
  exact ⟨Option (CoordSubset d ℓ), inferInstance, twoEdgeNearTwin ⟨I₀s, hI₀card⟩,
    twoEdgeNearTwin_noIsolated _, twoEdgeNearTwin_not_isRepresentable hℓ₁ hℓ₂ _⟩
/-- For every `k ≥ 3`, the class of `(k, 1)`-hypergraphs is a proper subclass of all
`Fin k`-partite hypergraphs: there exists a finite non-isolated `Fin k`-partite hypergraph that is
not line-representable in `ℝ^k`. -/
theorem exists_not_isLineRepresentable_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (H : PartiteHypergraph (Fin k) V),
      HasNoIsolatedVertices H.toHypergraph ∧ ¬ IsLineRepresentable k H := by
  obtain ⟨V, hFin, H, hnoIso, hnotRep⟩ :=
    exists_not_isRepresentable_of_lt_sub_one (d := k) (ℓ := 1) le_rfl (by omega)
  refine ⟨V, hFin, H.relabel (coordSubsetOneEquiv k).symm, hnoIso, fun hline ↦ hnotRep ?_⟩
  obtain ⟨e, he⟩ := (isRepresentable_def k 1 _).mp
    ((isLineRepresentable_iff_isRepresentable _).mp hline)
  rw [PartiteHypergraph.relabel_relabel] at he
  exact ⟨(coordSubsetOneEquiv k).symm.trans e, he⟩
end RichnessAndProperSubclass

end Papers.arxiv_2111_13555

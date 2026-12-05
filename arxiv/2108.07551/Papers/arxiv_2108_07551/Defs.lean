module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A heuristic for listing
   almost-clique minimal separators of a graph", arXiv:2108.07551,
   https://arxiv.org/abs/2108.07551. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Chordal.RunningIntersection

/-!
# Core Definitions for Almost-Clique Minimal Separators and Treewidth

This module defines the graph-theoretic notions from Sections 1–2 of Hisao Tamaki,
*A heuristic for listing almost-clique minimal separators of a graph* (`arXiv:2108.07551`),
built directly on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers
(`SimpleGraph.IsTreeDecomposition`, `SimpleGraph.treewidth`, `SimpleGraph.IsChordal`,
`SimpleGraph.IsVertexSep`, `SimpleGraph.IsMinVertexSep`, `SimpleGraph.IsJunctionTree`,
`SimpleGraph.cliqueUnionGraph`, `SimpleGraph.IsMinor`, `SimpleGraph.IsMinorModel`).

## Main definitions

* `completeOn`, `fillClique`, `fillCliques`, `tdFill`: filling one or more vertex sets (or all
  bags of a tree-decomposition) into cliques (`main.tex:403-413, 522-525`).
* `externalNeighborhood`, `IsComponentOf`, `componentOf`, `IsSeparator`, `IsFullComponent`,
  `IsMinimalSeparator`, `Crosses`, `IsPairwiseNonCrossing`: neighborhoods, connected
  components, separators, full components, minimal separators, and crossing separators
  (`main.tex:416-444`).
* `treeSide`, `sideVertices`, `sideVerticesLiteral`, `InducesSeparator`: tree-decomposition
  edge sides and induced separators (`main.tex:477-494`).
* `IsTriangulation`, `IsMinimalTriangulation`: chordal triangulations and minimal
  triangulations (`main.tex:516-521`).
* `IsRootedMinorModel`, `IsRootedMinor`, `contractInto`, `IsRootedStepMinorOn`,
  `IsRootedStepMinor`, `HasRootedCliqueMinor`: rooted minors and step-by-step rooted
  contractions (`main.tex:587-592`).
* `IsCliqueSeparator`, `IsCliqueMinimalSeparator`, `IsCliqueSeparatorDecomp`: clique
  separators and Tarjan-style clique-separator decompositions (`main.tex:596-625`).
* `IsSafeSeparator`, `IsMinorSafeSeparator`, `IsStronglyMinorSafeSeparator`, `IsAlmostClique`,
  `IsAlmostCliqueMinimalSeparator`, `triangAlmostCliqueMinSeps`: safe separators, minor-safe
  separators, almost-clique minimal separators, and the minimal-triangulation family
  `A(H, G)` (`main.tex:154-160, 638-660`).
-/

public section

namespace Papers.arxiv_2108_07551

open SimpleGraph

section CliqueFilling

variable {V I : Type*}

/-- The complete graph `K(U)` on a subset `U ⊆ V`, embedded as a graph on `V`. -/
def completeOn (U : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ U ∧ v ∈ U
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `completeOn`. -/
theorem completeOn_adj_iff {U : Set V} {u v : V} :
    (completeOn U).Adj u v ↔ u ≠ v ∧ u ∈ U ∧ v ∈ U :=
  Iff.rfl

/-- `U` is a clique of `completeOn U`. -/
theorem isClique_completeOn (U : Set V) : (completeOn U).IsClique U :=
  fun _ hu _ hv hne ↦ ⟨hne, hu, hv⟩

/-- Monotonicity of `completeOn` in the vertex subset. -/
theorem completeOn_mono {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) : completeOn U₁ ≤ completeOn U₂ :=
  fun _ _ hadj ↦ ⟨hadj.1, h hadj.2.1, h hadj.2.2⟩

/-- `completeOn U ≤ G` if and only if `U` is a clique of `G`. -/
theorem completeOn_le_iff {G : SimpleGraph V} {U : Set V} :
    completeOn U ≤ G ↔ G.IsClique U := by
  constructor
  · intro hle u hu v hv hne
    exact hle ⟨hne, hu, hv⟩
  · intro hcl u v ⟨hne, hu, hv⟩
    exact hcl hu hv hne

/-- Filling a vertex set `U` into a clique in `G`, yielding `G ∪ K(U)` (`main.tex:412-413`). -/
def fillClique (G : SimpleGraph V) (U : Set V) : SimpleGraph V :=
  G ⊔ completeOn U

/-- Adjacency characterization of `fillClique`. -/
theorem fillClique_adj_iff {G : SimpleGraph V} {U : Set V} {u v : V} :
    (fillClique G U).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ u ∈ U ∧ v ∈ U) :=
  Iff.rfl

/-- Filling a vertex set into a clique produces a supergraph of `G`. -/
theorem le_fillClique (G : SimpleGraph V) (U : Set V) : G ≤ fillClique G U :=
  le_sup_left

/-- `U` is a clique in `fillClique G U`. -/
theorem isClique_fillClique (G : SimpleGraph V) (U : Set V) : (fillClique G U).IsClique U :=
  fun _ hu _ hv hne ↦ Or.inr ⟨hne, hu, hv⟩

/-- Filling a clique leaves `G` unchanged. -/
theorem fillClique_eq_self_of_isClique {G : SimpleGraph V} {U : Set V} (hU : G.IsClique U) :
    fillClique G U = G :=
  sup_eq_left.mpr (completeOn_le_iff.mpr hU)

/-- `fillClique` is monotone in the base graph. -/
theorem fillClique_mono_left {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (U : Set V) :
    fillClique G₁ U ≤ fillClique G₂ U :=
  sup_le_sup_right h _

/-- `fillClique` is monotone in the filled vertex set. -/
theorem fillClique_mono_right (G : SimpleGraph V) {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    fillClique G U₁ ≤ fillClique G U₂ :=
  sup_le_sup_left (completeOn_mono h) _

/-- Filling a family `ℱ` of vertex sets into cliques in `G`, yielding `G ∪ ⋃_{U ∈ ℱ} K(U)`. -/
def fillCliques (G : SimpleGraph V) (ℱ : Set (Set V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ ∃ U ∈ ℱ, u ∈ U ∧ v ∈ U)
  symm := ⟨by
    rintro u v (h | ⟨hne, U, hU, hu, hv⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, U, hU, hv, hu⟩⟩
  loopless := ⟨fun u h ↦ h.elim (G.loopless.irrefl u) fun h' ↦ h'.1 rfl⟩

/-- Adjacency characterization of `fillCliques`. -/
theorem fillCliques_adj_iff {G : SimpleGraph V} {ℱ : Set (Set V)} {u v : V} :
    (fillCliques G ℱ).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ ∃ U ∈ ℱ, u ∈ U ∧ v ∈ U) :=
  Iff.rfl

/-- Filling an empty family leaves `G` unchanged. -/
@[simp]
theorem fillCliques_empty (G : SimpleGraph V) : fillCliques G ∅ = G := by
  ext u v
  simp [fillCliques_adj_iff]

/-- Filling a family with one additional set equals filling the rest and then that set. -/
theorem fillCliques_insert (G : SimpleGraph V) (S : Set V) (ℱ : Set (Set V)) :
    fillCliques G (insert S ℱ) = fillClique (fillCliques G ℱ) S := by
  ext u v
  simp only [fillCliques_adj_iff, fillClique_adj_iff, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨hne, U, rfl | hU, hu, hv⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨hne, hu, hv⟩
    · exact Or.inl (Or.inr ⟨hne, U, hU, hu, hv⟩)
  · rintro ((h | ⟨hne, U, hU, hu, hv⟩) | ⟨hne, hu, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hne, U, Or.inr hU, hu, hv⟩
    · exact Or.inr ⟨hne, S, Or.inl rfl, hu, hv⟩

/-- Filling a family produces a supergraph of `G`. -/
theorem le_fillCliques (G : SimpleGraph V) (ℱ : Set (Set V)) : G ≤ fillCliques G ℱ :=
  fun _ _ h ↦ Or.inl h

/-- Every set in `ℱ` is a clique of `fillCliques G ℱ`. -/
theorem isClique_fillCliques_of_mem {G : SimpleGraph V} {ℱ : Set (Set V)} {U : Set V}
    (hU : U ∈ ℱ) : (fillCliques G ℱ).IsClique U :=
  fun _ hu _ hv hne ↦ Or.inr ⟨hne, U, hU, hu, hv⟩

/-- `fill(G, T)`: filling every bag of a tree-decomposition `(T, X)` into a clique
(`main.tex:522-525`). -/
def tdFill (G : SimpleGraph V) (X : I → Set V) : SimpleGraph V :=
  G ⊔ cliqueUnionGraph X

/-- Adjacency characterization of `tdFill`. -/
theorem tdFill_adj_iff {G : SimpleGraph V} {X : I → Set V} {u v : V} :
    (tdFill G X).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ ∃ i : I, u ∈ X i ∧ v ∈ X i) := by
  simp [tdFill, cliqueUnionGraph_adj]

/-- `G` is a spanning subgraph of `tdFill G X`. -/
theorem le_tdFill (G : SimpleGraph V) (X : I → Set V) : G ≤ tdFill G X :=
  le_sup_left

/-- Every bag `X i` is a clique in `tdFill G X`. -/
theorem isClique_tdFill_bag (G : SimpleGraph V) (X : I → Set V) (i : I) :
    (tdFill G X).IsClique (X i) :=
  fun _ hu _ hv hne ↦ Or.inr ⟨hne, i, hu, hv⟩

/-- For any tree-decomposition `(T, X)` of `G`, `tdFill G X` equals `cliqueUnionGraph X`. -/
theorem tdFill_eq_cliqueUnionGraph {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) : tdFill G X = cliqueUnionGraph X := by
  apply sup_eq_right.mpr
  intro u v hadj
  obtain ⟨i, hu, hv⟩ := hTD.exists_bag_of_adj hadj
  exact cliqueUnionGraph_adj.mpr ⟨hadj.ne, i, hu, hv⟩

end CliqueFilling

section NeighborhoodsAndComponents

variable {V : Type*}

/-- The external neighborhood `N_G(U) = (⋃_{v ∈ U} N_G(v)) \ U` of a vertex subset `U ⊆ V`
in `G` (`main.tex:416-418`). -/
def externalNeighborhood (G : SimpleGraph V) (U : Set V) : Set V :=
  {v : V | v ∉ U ∧ ∃ u ∈ U, G.Adj u v}

/-- Membership characterization of `externalNeighborhood`. -/
theorem mem_externalNeighborhood_iff {G : SimpleGraph V} {U : Set V} {v : V} :
    v ∈ externalNeighborhood G U ↔ v ∉ U ∧ ∃ u ∈ U, G.Adj u v :=
  Iff.rfl

/-- `U` and `N_G(U)` are disjoint. -/
theorem disjoint_externalNeighborhood (G : SimpleGraph V) (U : Set V) :
    Disjoint U (externalNeighborhood G U) :=
  Set.disjoint_left.mpr fun _ hv hN ↦ hN.1 hv

/-- `C` is a connected component of `G[U]` if `C ⊆ U`, `G[C]` is connected, and no edge of `G`
joins `C` to `U \ C` (`main.tex:420-423`). -/
def IsComponentOf (G : SimpleGraph V) (U C : Set V) : Prop :=
  C ⊆ U ∧ (G.induce C).Connected ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ U \ C → ¬ G.Adj x y

/-- Characterization of `IsComponentOf`. -/
theorem isComponentOf_iff {G : SimpleGraph V} {U C : Set V} :
    IsComponentOf G U C ↔
      C ⊆ U ∧ (G.induce C).Connected ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ U \ C → ¬ G.Adj x y :=
  Iff.rfl

/-- A component `C` of `G[U]` is a subset of `U`. -/
theorem IsComponentOf.subset {G : SimpleGraph V} {U C : Set V} (h : IsComponentOf G U C) :
    C ⊆ U :=
  h.1

/-- A component `C` of `G[U]` induces a connected subgraph. -/
theorem IsComponentOf.connected {G : SimpleGraph V} {U C : Set V} (h : IsComponentOf G U C) :
    (G.induce C).Connected :=
  h.2.1

/-- A component `C` of `G[U]` is nonempty. -/
theorem IsComponentOf.nonempty {G : SimpleGraph V} {U C : Set V} (h : IsComponentOf G U C) :
    C.Nonempty := by
  obtain ⟨⟨x, hx⟩⟩ := h.connected.nonempty
  exact ⟨x, hx⟩

/-- A component `C` of `G[U]` has no edge to `U \ C`. -/
theorem IsComponentOf.not_adj {G : SimpleGraph V} {U C : Set V} (h : IsComponentOf G U C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ U \ C) : ¬ G.Adj x y :=
  h.2.2 hx hy

/-- Any walk staying in `U` that starts in a component `C` of `G[U]` remains in `C`. -/
theorem IsComponentOf.walk_mem {G : SimpleGraph V} {U C : Set V} (hC : IsComponentOf G U C)
    {x y : V} (p : G.Walk x y) (hx : x ∈ C) (hp : ∀ w ∈ p.support, w ∈ U) : y ∈ C := by
  induction p with
  | nil => exact hx
  | @cons a b c hab p ih =>
    have hbU : b ∈ U := hp b (by simp)
    have hbC : b ∈ C := by
      by_contra hnb
      exact hC.not_adj hx ⟨hbU, hnb⟩ hab
    exact ih hbC fun w hw ↦ hp w (by simp [hw])

private theorem mem_support_map_hom {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} (p : G.Walk u v) {w : W} (hw : w ∈ (p.map f).support) :
    ∃ z ∈ p.support, f z = w := by
  induction p with
  | nil =>
    simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hw
    exact ⟨_, by simp, hw.symm⟩
  | cons hadj p ih =>
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨_, by simp, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := ih hw
      exact ⟨z, by simp [hz], rfl⟩

/-- Any connected subset `D ⊆ U` meeting a component `C` of `G[U]` is contained in `C`. -/
theorem IsComponentOf.subset_of_connected {G : SimpleGraph V} {U C D : Set V}
    (hC : IsComponentOf G U C) (hD : (G.induce D).Connected) (hDU : D ⊆ U)
    (hinter : (C ∩ D).Nonempty) : D ⊆ C := by
  obtain ⟨x, hxC, hxD⟩ := hinter
  intro y hyD
  obtain ⟨p⟩ := hD.preconnected ⟨x, hxD⟩ ⟨y, hyD⟩
  refine hC.walk_mem (p.map (Embedding.induce D).toHom) hxC fun w hw ↦ ?_
  obtain ⟨z, _, rfl⟩ := mem_support_map_hom (Embedding.induce D).toHom p hw
  exact hDU z.2

/-- Two components of `G[U]` are either equal or disjoint. -/
theorem IsComponentOf.eq_or_disjoint {G : SimpleGraph V} {U C₁ C₂ : Set V}
    (h₁ : IsComponentOf G U C₁) (h₂ : IsComponentOf G U C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ := by
  by_cases h : (C₁ ∩ C₂).Nonempty
  · left
    exact Set.Subset.antisymm
      (h₂.subset_of_connected h₁.connected h₁.subset ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩)
      (h₁.subset_of_connected h₂.connected h₂.subset h)
  · right
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact Set.disjoint_iff_inter_eq_empty.mpr h

/-- `IsComponentOf G U C` is equivalent to being an inclusion-maximal connected subset of `U`
(`main.tex:422-423`). -/
theorem isComponentOf_iff_maximal_connected {G : SimpleGraph V} {U C : Set V} :
    IsComponentOf G U C ↔
      C ⊆ U ∧ (G.induce C).Connected ∧
        ∀ H : Set V, C ⊆ H → H ⊆ U → (G.induce H).Connected → H = C := by
  constructor
  · intro hC
    refine ⟨hC.subset, hC.connected, fun H hCH hHU hH ↦ ?_⟩
    obtain ⟨x, hxC⟩ := hC.nonempty
    exact Set.Subset.antisymm
      (hC.subset_of_connected hH hHU ⟨x, hxC, hCH hxC⟩) hCH
  · rintro ⟨hCU, hconn, hmax⟩
    refine ⟨hCU, hconn, fun x hxC y hy hadj ↦ ?_⟩
    have hHconn : (G.induce (insert y C)).Connected := by
      refine Connected.mk ?_
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have hreach : ∀ z : (insert y C : Set V),
          (G.induce (insert y C)).Reachable ⟨x, Or.inr hxC⟩ z := by
        rintro ⟨z, rfl | hzC⟩
        · exact Adj.reachable hadj
        · obtain ⟨p⟩ := hconn.preconnected ⟨x, hxC⟩ ⟨z, hzC⟩
          let f : G.induce C →g G.induce (insert y C) :=
            ⟨fun w ↦ ⟨w.1, Or.inr w.2⟩, fun h ↦ h⟩
          exact ⟨p.map f⟩
      exact (hreach ⟨a, ha⟩).symm.trans (hreach ⟨b, hb⟩)
    have hsub : insert y C ⊆ U := Set.insert_subset hy.1 hCU
    have heq := hmax (insert y C) (Set.subset_insert y C) hsub hHconn
    have hyC : y ∈ C := by
      rw [← heq]
      exact Set.mem_insert y C
    exact hy.2 hyC

/-- The external neighborhood of a component of `G[U]` lies in `Uᶜ`. -/
theorem IsComponentOf.externalNeighborhood_subset_compl {G : SimpleGraph V} {U C : Set V}
    (hC : IsComponentOf G U C) : externalNeighborhood G C ⊆ Uᶜ := by
  rintro v ⟨hvC, u, huC, huv⟩ hvU
  exact hC.not_adj huC ⟨hvU, hvC⟩ huv

/-- For a component `C` of `G \ S`, `N_G(C) ⊆ S`. -/
theorem IsComponentOf.externalNeighborhood_subset {G : SimpleGraph V} {S C : Set V}
    (hC : IsComponentOf G Sᶜ C) : externalNeighborhood G C ⊆ S := by
  have h := hC.externalNeighborhood_subset_compl
  rwa [compl_compl] at h

/-- The connected component of `x ∈ U` in `G[U]`. -/
def componentOf (G : SimpleGraph V) (U : Set V) (x : V) (hx : x ∈ U) : Set V :=
  {y : V | ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- Membership characterization of `componentOf`. -/
theorem mem_componentOf_iff {G : SimpleGraph V} {U : Set V} {x y : V} (hx : x ∈ U) :
    y ∈ componentOf G U x hx ↔ ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
  Iff.rfl

/-- `x` belongs to its own component `componentOf G U x hx`. -/
theorem self_mem_componentOf (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    x ∈ componentOf G U x hx :=
  ⟨hx, Reachable.refl _⟩

/-- `componentOf G U x hx` is a connected component of `G[U]`. -/
theorem isComponentOf_componentOf (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    IsComponentOf G U (componentOf G U x hx) := by
  refine ⟨fun y hy ↦ hy.1, ?_, ?_⟩
  · have : Nonempty (componentOf G U x hx) := ⟨⟨x, self_mem_componentOf G U hx⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    have hreach : ∀ z : componentOf G U x hx,
        (G.induce (componentOf G U x hx)).Reachable
          ⟨x, self_mem_componentOf G U hx⟩ z := by
      rintro ⟨z, hzU, hp⟩
      classical
      obtain ⟨p⟩ := hp
      have hpC : ∀ w ∈ (p.map (Embedding.induce U).toHom).support,
          w ∈ componentOf G U x hx := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := mem_support_map_hom (Embedding.induce U).toHom p hw
        exact ⟨u.2, ⟨p.takeUntil u hu⟩⟩
      exact ⟨(p.map (Embedding.induce U).toHom).induce (componentOf G U x hx) hpC⟩
    exact (hreach ⟨a, ha⟩).symm.trans (hreach ⟨b, hb⟩)
  · rintro a ⟨haU, ha⟩ b ⟨hbU, hnb⟩ hab
    exact hnb ⟨hbU, ha.trans (Adj.reachable (show (G.induce U).Adj ⟨a, haU⟩ ⟨b, hbU⟩ from hab))⟩

/-- A component `C` of `G[U]` containing `x` equals `componentOf G U x hx`. -/
theorem IsComponentOf.eq_componentOf {G : SimpleGraph V} {U C : Set V}
    (hC : IsComponentOf G U C) {x : V} (hx : x ∈ C) :
    C = componentOf G U x (hC.subset hx) := by
  have hcomp := isComponentOf_componentOf G U (hC.subset hx)
  rcases hC.eq_or_disjoint hcomp with heq | hdisj
  · exact heq
  · exact False.elim (Set.disjoint_left.mp hdisj hx (self_mem_componentOf G U (hC.subset hx)))

/-- Every vertex `x ∈ U` belongs to a connected component of `G[U]`. -/
theorem exists_isComponentOf_mem (G : SimpleGraph V) {U : Set V} {x : V} (hx : x ∈ U) :
    ∃ C : Set V, IsComponentOf G U C ∧ x ∈ C :=
  ⟨componentOf G U x hx, isComponentOf_componentOf G U hx, self_mem_componentOf G U hx⟩

end NeighborhoodsAndComponents

section SeparatorsAndCrossing

variable {V : Type*}

/-- A vertex set `S ⊆ V` is a *separator* of `G` if `G \ S` has at least two connected components
(`main.tex:424-425`). -/
def IsSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ C₁ C₂ : Set V, IsComponentOf G Sᶜ C₁ ∧ IsComponentOf G Sᶜ C₂ ∧ C₁ ≠ C₂

/-- Characterization of `IsSeparator`. -/
theorem isSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsSeparator G S ↔
      ∃ C₁ C₂ : Set V, IsComponentOf G Sᶜ C₁ ∧ IsComponentOf G Sᶜ C₂ ∧ C₁ ≠ C₂ :=
  Iff.rfl

/-- A vertex set `S` is a separator of `G` if and only if it separates some pair of vertices
`a, b` in `G` (`main.tex:430-432`). -/
theorem isSeparator_iff_exists_isVertexSep {G : SimpleGraph V} {S : Set V} :
    IsSeparator G S ↔ ∃ a b : V, G.IsVertexSep a b S := by
  constructor
  · rintro ⟨C₁, C₂, hC₁, hC₂, hne⟩
    obtain ⟨a, ha⟩ := hC₁.nonempty
    obtain ⟨b, hb⟩ := hC₂.nonempty
    refine ⟨a, b, ?_⟩
    rw [isVertexSep_iff_not_reachable_induce_compl]
    refine ⟨hC₁.subset ha, hC₂.subset hb, fun hreach ↦ hne ?_⟩
    have hdisj : Disjoint C₁ C₂ := (hC₁.eq_or_disjoint hC₂).resolve_left hne
    have hb₁ : b ∈ C₁ := by
      rw [hC₁.eq_componentOf ha, mem_componentOf_iff (hC₁.subset ha)]
      exact ⟨hC₂.subset hb, hreach⟩
    exact False.elim (Set.disjoint_left.mp hdisj hb₁ hb)
  · rintro ⟨a, b, hsep⟩
    rw [isVertexSep_iff_not_reachable_induce_compl] at hsep
    obtain ⟨ha, hb, hnreach⟩ := hsep
    refine ⟨componentOf G Sᶜ a ha, componentOf G Sᶜ b hb,
      isComponentOf_componentOf G Sᶜ ha, isComponentOf_componentOf G Sᶜ hb, ?_⟩
    intro heq
    have hbmem : b ∈ componentOf G Sᶜ a ha := by
      rw [heq]
      exact self_mem_componentOf G Sᶜ hb
    rw [mem_componentOf_iff ha] at hbmem
    exact hnreach hbmem.2

/-- A component `C` of `S` in `G` is *full* if `N_G(C) = S` (`main.tex:429`). -/
def IsFullComponent (G : SimpleGraph V) (S C : Set V) : Prop :=
  IsComponentOf G Sᶜ C ∧ externalNeighborhood G C = S

/-- Characterization of `IsFullComponent`. -/
theorem isFullComponent_iff {G : SimpleGraph V} {S C : Set V} :
    IsFullComponent G S C ↔ IsComponentOf G Sᶜ C ∧ externalNeighborhood G C = S :=
  Iff.rfl

/-- A full component of `S` is a component of `G \ S`. -/
theorem IsFullComponent.isComponentOf {G : SimpleGraph V} {S C : Set V}
    (h : IsFullComponent G S C) : IsComponentOf G Sᶜ C :=
  h.1

/-- The external neighborhood of a full component of `S` equals `S`. -/
theorem IsFullComponent.externalNeighborhood_eq {G : SimpleGraph V} {S C : Set V}
    (h : IsFullComponent G S C) : externalNeighborhood G C = S :=
  h.2

/-- `S` is a *minimal separator* of `G` if it is a minimal `a`-`b` separator for some pair of
vertices `a, b` (`main.tex:434-435`). -/
def IsMinimalSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a b : V, G.IsMinVertexSep a b S

/-- Characterization of `IsMinimalSeparator`. -/
theorem isMinimalSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsMinimalSeparator G S ↔ ∃ a b : V, G.IsMinVertexSep a b S :=
  Iff.rfl

/-- Every minimal separator is a separator. -/
theorem isSeparator_of_isMinimalSeparator {G : SimpleGraph V} {S : Set V}
    (hS : IsMinimalSeparator G S) : IsSeparator G S := by
  obtain ⟨u, v, huv⟩ := hS
  rw [isSeparator_iff_exists_isVertexSep]
  exact ⟨u, v, huv.1⟩

/-- Separator `R` *crosses* separator `S` in `G` if `R` separates some pair of vertices in `S`
(`main.tex:442-444`). -/
def Crosses (G : SimpleGraph V) (R S : Set V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, G.IsVertexSep a b R

/-- Characterization of `Crosses`. -/
theorem crosses_iff {G : SimpleGraph V} {R S : Set V} :
    Crosses G R S ↔ ∃ a ∈ S, ∃ b ∈ S, G.IsVertexSep a b R :=
  Iff.rfl

/-- A family `ℱ` of separators is *pairwise non-crossing* in `G` if no member crosses another
(`main.tex:151, 318-319, 562`). -/
def IsPairwiseNonCrossing (G : SimpleGraph V) (ℱ : Set (Set V)) : Prop :=
  ∀ R ∈ ℱ, ∀ S ∈ ℱ, ¬ Crosses G R S

/-- Characterization of `IsPairwiseNonCrossing`. -/
theorem isPairwiseNonCrossing_iff {G : SimpleGraph V} {ℱ : Set (Set V)} :
    IsPairwiseNonCrossing G ℱ ↔ ∀ R ∈ ℱ, ∀ S ∈ ℱ, ¬ Crosses G R S :=
  Iff.rfl

/-- Every subset of a pairwise non-crossing family is pairwise non-crossing. -/
theorem IsPairwiseNonCrossing.mono {G : SimpleGraph V} {ℱ₁ ℱ₂ : Set (Set V)}
    (h : IsPairwiseNonCrossing G ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) : IsPairwiseNonCrossing G ℱ₁ :=
  fun _ hR _ hS ↦ h _ (hsub hR) _ (hsub hS)

end SeparatorsAndCrossing

section TreeDecompositionSides

variable {V I : Type*}

/-- The vertex set of `T(i, j)`, the maximal subtree of tree `T` containing `i` and not `j`,
defined as the connected component of `i` in `T` after deleting the edge `{i, j}`
(`main.tex:478-479`). -/
def treeSide (T : SimpleGraph I) (i j : I) : Set I :=
  {t : I | (T.deleteEdges {s(i, j)}).Reachable i t}

/-- Membership characterization of `treeSide`. -/
theorem mem_treeSide_iff {T : SimpleGraph I} {i j t : I} :
    t ∈ treeSide T i j ↔ (T.deleteEdges {s(i, j)}).Reachable i t :=
  Iff.rfl

/-- `i` always belongs to `treeSide T i j`. -/
theorem self_mem_treeSide (T : SimpleGraph I) (i j : I) : i ∈ treeSide T i j :=
  Reachable.refl i

/-- The vertex union `V_T(i, j) = ⋃_{t ∈ V(T(i, j))} X_t` on the `i`-side of edge `{i, j}`
in a tree-decomposition `(T, X)`. -/
def sideVertices (T : SimpleGraph I) (X : I → Set V) (i j : I) : Set V :=
  ⋃ t ∈ treeSide T i j, X t

/-- Membership characterization of `sideVertices`. -/
theorem mem_sideVertices_iff {T : SimpleGraph I} {X : I → Set V} {i j : I} {v : V} :
    v ∈ sideVertices T X i j ↔ ∃ t ∈ treeSide T i j, v ∈ X t := by
  simp [sideVertices]

/-- The literal formula `(⋃_{t ∈ V(T(i, j))} X_t) \ X_i` written in `main.tex:480-482`,
retained to document the counterexample in `TreeDecompositions.lean` and `README.md`. -/
def sideVerticesLiteral (T : SimpleGraph I) (X : I → Set V) (i j : I) : Set V :=
  sideVertices T X i j \ X i

/-- Membership characterization of `sideVerticesLiteral`. -/
theorem mem_sideVerticesLiteral_iff {T : SimpleGraph I} {X : I → Set V} {i j : I} {v : V} :
    v ∈ sideVerticesLiteral T X i j ↔ v ∈ sideVertices T X i j ∧ v ∉ X i :=
  Iff.rfl

/-- A tree-decomposition `(T, X)` *induces* vertex set `S` if some edge `{i, j}` of `T` has
`X i ∩ X j = S` (`main.tex:491-494`). -/
def InducesSeparator (T : SimpleGraph I) (X : I → Set V) (S : Set V) : Prop :=
  ∃ i j : I, T.Adj i j ∧ X i ∩ X j = S

/-- Characterization of `InducesSeparator`. -/
theorem inducesSeparator_iff {T : SimpleGraph I} {X : I → Set V} {S : Set V} :
    InducesSeparator T X S ↔ ∃ i j : I, T.Adj i j ∧ X i ∩ X j = S :=
  Iff.rfl

end TreeDecompositionSides

section Triangulations

variable {V : Type*}

/-- `H` is a *triangulation* of `G` if `H` is chordal and `G ≤ H` (`main.tex:516-518`). -/
def IsTriangulation (G H : SimpleGraph V) : Prop :=
  G ≤ H ∧ H.IsChordal

/-- Characterization of `IsTriangulation`. -/
theorem isTriangulation_iff {G H : SimpleGraph V} :
    IsTriangulation G H ↔ G ≤ H ∧ H.IsChordal :=
  Iff.rfl

/-- `H` is a *minimal triangulation* of `G` if `H` is an inclusion-minimal triangulation of `G`
(`main.tex:519-521`). -/
def IsMinimalTriangulation (G H : SimpleGraph V) : Prop :=
  Minimal (IsTriangulation G) H

/-- Characterization of `IsMinimalTriangulation`. -/
theorem isMinimalTriangulation_iff {G H : SimpleGraph V} :
    IsMinimalTriangulation G H ↔
      IsTriangulation G H ∧ ∀ H' : SimpleGraph V, IsTriangulation G H' → H' ≤ H → H' = H := by
  constructor
  · intro h
    refine ⟨h.prop, fun H' hT hle ↦ le_antisymm hle (h.le_of_le hT hle)⟩
  · rintro ⟨hT, hmin⟩
    exact ⟨hT, fun H' hT' hle ↦ (hmin H' hT' hle).ge⟩

end Triangulations

section RootedMinors

variable {V : Type*}

/-- A minor model `B : R → Set V` of `M : SimpleGraph R` in `G` is *rooted on `R`* if every
root vertex `r ∈ R` belongs to its own branch set `B r`. -/
def IsRootedMinorModel {R : Set V} (M : SimpleGraph R) (G : SimpleGraph V)
    (B : R → Set V) : Prop :=
  IsMinorModel M G B ∧ ∀ r : R, r.1 ∈ B r

/-- Characterization of `IsRootedMinorModel`. -/
theorem isRootedMinorModel_iff {R : Set V} {M : SimpleGraph R} {G : SimpleGraph V}
    {B : R → Set V} :
    IsRootedMinorModel M G B ↔ IsMinorModel M G B ∧ ∀ r : R, r.1 ∈ B r :=
  Iff.rfl

/-- `M : SimpleGraph R` is a *rooted minor* of `G` on `R ⊆ V` if it admits a rooted minor model
in `G`. -/
def IsRootedMinor {R : Set V} (M : SimpleGraph R) (G : SimpleGraph V) : Prop :=
  ∃ B : R → Set V, IsRootedMinorModel M G B

/-- Characterization of `IsRootedMinor`. -/
theorem isRootedMinor_iff {R : Set V} {M : SimpleGraph R} {G : SimpleGraph V} :
    IsRootedMinor M G ↔ ∃ B : R → Set V, IsRootedMinorModel M G B :=
  Iff.rfl

/-- Every rooted minor is in particular a minor. -/
theorem IsRootedMinor.isMinor {R : Set V} {M : SimpleGraph R} {G : SimpleGraph V}
    (h : IsRootedMinor M G) : IsMinor M G :=
  let ⟨B, hB, _⟩ := h
  ⟨B, hB⟩

/-- Contracting an edge `{u, v}` of `H : SimpleGraph U` into `u`, producing a graph on
`U \ {v.1}` where `u` inherits all neighbors of `v` (`main.tex:568-572, 588-592`). -/
def contractInto {U : Set V} (H : SimpleGraph U) (u v : U) : SimpleGraph (U \ {v.1} : Set V) where
  Adj x y :=
    x ≠ y ∧
      let x' : U := ⟨x.1, x.2.1⟩
      let y' : U := ⟨y.1, y.2.1⟩
      H.Adj x' y' ∨ (x' = u ∧ H.Adj v y') ∨ (y' = u ∧ H.Adj x' v)
  symm := ⟨by
    rintro x y ⟨hne, h | ⟨hx, hadj⟩ | ⟨hy, hadj⟩⟩
    · exact ⟨hne.symm, Or.inl (H.symm.symm _ _ h)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨hx, H.symm.symm _ _ hadj⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨hy, H.symm.symm _ _ hadj⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `contractInto`. -/
theorem contractInto_adj_iff {U : Set V} {H : SimpleGraph U} {u v : U}
    {x y : (U \ {v.1} : Set V)} :
    (contractInto H u v).Adj x y ↔
      x ≠ y ∧
        (H.Adj ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ ∨
          (⟨x.1, x.2.1⟩ = u ∧ H.Adj v ⟨y.1, y.2.1⟩) ∨
          (⟨y.1, y.2.1⟩ = u ∧ H.Adj ⟨x.1, x.2.1⟩ v)) :=
  Iff.rfl

/-- Step-by-step rooted minor relation on vertex subsets containing `R`: a sequence of zero or
more edge deletions, deletions of vertices outside `R`, and contractions of edges `{u, v}`
with `u ∈ R` and `v ∉ R` into `u` (`main.tex:588-592`). -/
inductive IsRootedStepMinorOn (R : Set V) :
    ∀ {W U : Set V}, SimpleGraph W → SimpleGraph U → Prop
  | refl {U : Set V} (H : SimpleGraph U) (hRU : R ⊆ U) :
      IsRootedStepMinorOn R H H
  | deleteEdge {U : Set V} {H₁ H₂ : SimpleGraph U} (hle : H₁ ≤ H₂) (hRU : R ⊆ U) :
      IsRootedStepMinorOn R H₁ H₂
  | deleteVertex {U : Set V} (H : SimpleGraph U) (hRU : R ⊆ U) (v : U) (hv : v.1 ∉ R) :
      IsRootedStepMinorOn R
        (H.comap (Set.inclusion (Set.sdiff_subset : (U \ {v.1} : Set V) ⊆ U))) H
  | contractEdge {U : Set V} (H : SimpleGraph U) (hRU : R ⊆ U)
      (u v : U) (hu : u.1 ∈ R) (hv : v.1 ∉ R) (hadj : H.Adj u v) :
      IsRootedStepMinorOn R (contractInto H u v) H
  | trans {A B C : Set V} {F : SimpleGraph A} {H : SimpleGraph B} {G : SimpleGraph C} :
      IsRootedStepMinorOn R F H → IsRootedStepMinorOn R H G → IsRootedStepMinorOn R F G

/-- `M : SimpleGraph R` is obtained from `G : SimpleGraph V` as a step-by-step minor rooted
on `R` (`main.tex:588-592`). -/
def IsRootedStepMinor {R : Set V} (M : SimpleGraph R) (G : SimpleGraph V) : Prop :=
  IsRootedStepMinorOn R M (G.induce Set.univ)

/-- Characterization of `IsRootedStepMinor`. -/
theorem isRootedStepMinor_iff {R : Set V} {M : SimpleGraph R} {G : SimpleGraph V} :
    IsRootedStepMinor M G ↔ IsRootedStepMinorOn R M (G.induce Set.univ) :=
  Iff.rfl

/-- `G` has a clique-minor rooted on `R ⊆ V` (`main.tex:587-592, 648-649`). -/
def HasRootedCliqueMinor (G : SimpleGraph V) (R : Set V) : Prop :=
  IsRootedMinor (⊤ : SimpleGraph R) G

/-- Characterization of `HasRootedCliqueMinor`. -/
theorem hasRootedCliqueMinor_iff {G : SimpleGraph V} {R : Set V} :
    HasRootedCliqueMinor G R ↔ IsRootedMinor (⊤ : SimpleGraph R) G :=
  Iff.rfl

end RootedMinors

section CliqueAndSafeSeparators

variable {V I : Type*}

/-- A separator `S` of `G` is a *clique separator* if `S` is a clique of `G`
(`main.tex:596-597`). -/
def IsCliqueSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  IsSeparator G S ∧ G.IsClique S

/-- Characterization of `IsCliqueSeparator`. -/
theorem isCliqueSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsCliqueSeparator G S ↔ IsSeparator G S ∧ G.IsClique S :=
  Iff.rfl

/-- `S` is a *clique minimal separator* of `G` if `S` is both a minimal separator and a clique
of `G` (`main.tex:216-217, 608-609`). -/
def IsCliqueMinimalSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  IsMinimalSeparator G S ∧ G.IsClique S

/-- Characterization of `IsCliqueMinimalSeparator`. -/
theorem isCliqueMinimalSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsCliqueMinimalSeparator G S ↔ IsMinimalSeparator G S ∧ G.IsClique S :=
  Iff.rfl

/-- Every clique minimal separator is a clique separator. -/
theorem isCliqueSeparator_of_isCliqueMinimalSeparator {G : SimpleGraph V} {S : Set V}
    (hS : IsCliqueMinimalSeparator G S) : IsCliqueSeparator G S :=
  ⟨isSeparator_of_isMinimalSeparator hS.1, hS.2⟩

/-- A tree-decomposition `(T, X)` of `G` is a *clique-separator decomposition* of `G` if
(1) every pair of adjacent bags intersects in a clique minimal separator of `G`, and
(2) no atom `G[X i]` contains a clique separator (`main.tex:226-233, 613-620`). -/
def IsCliqueSeparatorDecomp (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) : Prop :=
  G.IsTreeDecomposition T X ∧
    (∀ ⦃i j : I⦄, T.Adj i j → IsCliqueMinimalSeparator G (X i ∩ X j)) ∧
    (∀ i : I, ¬ ∃ S : Set (X i), IsCliqueSeparator (G.induce (X i)) S)

/-- Characterization of `IsCliqueSeparatorDecomp`. -/
theorem isCliqueSeparatorDecomp_iff {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} :
    IsCliqueSeparatorDecomp G T X ↔
      G.IsTreeDecomposition T X ∧
        (∀ ⦃i j : I⦄, T.Adj i j → IsCliqueMinimalSeparator G (X i ∩ X j)) ∧
        (∀ i : I, ¬ ∃ S : Set (X i), IsCliqueSeparator (G.induce (X i)) S) :=
  Iff.rfl

/-- A separator `S` of a finite graph `G` is *safe for treewidth* if `tw(G) = tw(G ∪ K(S))`
(`main.tex:240-241, 640-642`). -/
def IsSafeSeparator [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  IsSeparator G S ∧ G.treewidth = (fillClique G S).treewidth

/-- Characterization of `IsSafeSeparator`. -/
theorem isSafeSeparator_iff [Finite V] {G : SimpleGraph V} {S : Set V} :
    IsSafeSeparator G S ↔ IsSeparator G S ∧ G.treewidth = (fillClique G S).treewidth :=
  Iff.rfl

/-- A separator `S` of `G` is *minor-safe* (Tamaki's `N_G(C)`-rooted definition,
`main.tex:647-649`) if for every component `C` of `S` in `G`, `G \ C` has a clique-minor
rooted on `N_G(C)`. -/
def IsMinorSafeSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  IsSeparator G S ∧
    ∀ C : Set V, IsComponentOf G Sᶜ C →
      HasRootedCliqueMinor (G.induce Cᶜ) (Subtype.val ⁻¹' externalNeighborhood G C)

/-- Characterization of `IsMinorSafeSeparator`. -/
theorem isMinorSafeSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsMinorSafeSeparator G S ↔
      IsSeparator G S ∧
        ∀ C : Set V, IsComponentOf G Sᶜ C →
          HasRootedCliqueMinor (G.induce Cᶜ) (Subtype.val ⁻¹' externalNeighborhood G C) :=
  Iff.rfl

/-- A separator `S` of `G` is *strongly minor-safe* (Bodlaender–Koster's `S`-rooted definition,
2006) if for every component `C` of `S` in `G`, `G \ C` has a clique-minor rooted on `S`. -/
def IsStronglyMinorSafeSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  IsSeparator G S ∧
    ∀ C : Set V, IsComponentOf G Sᶜ C →
      HasRootedCliqueMinor (G.induce Cᶜ) (Subtype.val ⁻¹' S)

/-- Characterization of `IsStronglyMinorSafeSeparator`. -/
theorem isStronglyMinorSafeSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsStronglyMinorSafeSeparator G S ↔
      IsSeparator G S ∧
        ∀ C : Set V, IsComponentOf G Sᶜ C →
          HasRootedCliqueMinor (G.induce Cᶜ) (Subtype.val ⁻¹' S) :=
  Iff.rfl

/-- A vertex set `S` is an *almost-clique* of `G` if `S \ {q}` is a clique of `G` for some
`q ∈ S` (`main.tex:139-141, 657-658`). -/
def IsAlmostClique (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ q ∈ S, G.IsClique (S \ {q})

/-- Characterization of `IsAlmostClique`. -/
theorem isAlmostClique_iff {G : SimpleGraph V} {S : Set V} :
    IsAlmostClique G S ↔ ∃ q ∈ S, G.IsClique (S \ {q}) :=
  Iff.rfl

/-- Every nonempty clique is an almost-clique. -/
theorem isAlmostClique_of_isClique {G : SimpleGraph V} {S : Set V}
    (hS : G.IsClique S) (hne : S.Nonempty) : IsAlmostClique G S :=
  let ⟨q, hq⟩ := hne
  ⟨q, hq, hS.subset Set.sdiff_subset⟩

/-- `S` is an *almost-clique minimal separator* of `G` if it is both an almost-clique and a
minimal separator of `G` (`main.tex:659-660`). -/
def IsAlmostCliqueMinimalSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  IsAlmostClique G S ∧ IsMinimalSeparator G S

/-- Characterization of `IsAlmostCliqueMinimalSeparator`. -/
theorem isAlmostCliqueMinimalSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsAlmostCliqueMinimalSeparator G S ↔ IsAlmostClique G S ∧ IsMinimalSeparator G S :=
  Iff.rfl

/-- `A(H, G)`: the set of all almost-clique minimal separators of `G` that are minimal
separators of `H` (`main.tex:156-158, 315-318, 797-799`). -/
def triangAlmostCliqueMinSeps (G H : SimpleGraph V) : Set (Set V) :=
  {S : Set V | IsAlmostCliqueMinimalSeparator G S ∧ IsMinimalSeparator H S}

/-- Membership characterization of `triangAlmostCliqueMinSeps`. -/
theorem mem_triangAlmostCliqueMinSeps_iff {G H : SimpleGraph V} {S : Set V} :
    S ∈ triangAlmostCliqueMinSeps G H ↔
      IsAlmostCliqueMinimalSeparator G S ∧ IsMinimalSeparator H S :=
  Iff.rfl

end CliqueAndSafeSeparators

end Papers.arxiv_2108_07551

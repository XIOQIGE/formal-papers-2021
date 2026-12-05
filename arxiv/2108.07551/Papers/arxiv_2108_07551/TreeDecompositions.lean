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

public import Papers.arxiv_2108_07551.Defs
public import PaperLib.Combinatorics.GraphMinor.Contraction

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Minimal Separators, Tree-Decomposition Sides, and Rooted Minors

This module formalizes Sections 2.1, 2.2, and 2.4 of Hisao Tamaki,
*A heuristic for listing almost-clique minimal separators of a graph* (`arXiv:2108.07551`).

## Main results

* `isMinVertexSep_iff_exists_two_fullComponents`,
  `isMinimalSeparator_iff_exists_two_fullComponents`: characterization of minimal separators via
  at least two full components (`main.tex:436-437`).
* `crosses_comm_of_isMinimalSeparator`: symmetry of crossing on minimal separators
  (`main.tex:443-444`).
* `prop_clique_bag`, `cor_tw_clique`: clique containment in bags (`prop:clique-bag`,
  `main.tex:466-470`) and the clique-number lower bound on treewidth (`cor:tw-clique`,
  `main.tex:471-475`), directly recalling `PaperLib.Combinatorics.GraphMinor.Treewidth`.
* `prop_edge_separator`, `counterexample_edge_separator_literal`: edge-induced separation in
  tree-decompositions (`main.tex:480-490`), together with the counterexample showing that the
  literal `\setminus X_i` subtraction in `main.tex:480-482` yields an empty intersection
  whenever `X_i ∩ X_j` is nonempty.
* `prop_minor_treewidth_le`, `prop_stepMinor_treewidth_le`: minor monotonicity of treewidth
  (`main.tex:583-585`).
* `isRootedMinor_iff_isRootedStepMinor`: equivalence between rooted minor models and the
  step-by-step rooted contraction definition (`main.tex:588-592`) on finite graphs.
-/

public section

namespace Papers.arxiv_2108_07551

open SimpleGraph

/-! ### Section 2.1: Minimal Separators and Crossing Symmetry -/

section MinimalSeparators

variable {V : Type*}

private theorem mem_support_map_hom' {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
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

/-- If `x ∈ C` for a component `C` of `G \ S` and `s ∈ N_G(C)`, then there is a walk from `x`
to `s` whose vertices before `s` all lie in `C`. -/
private theorem exists_walk_to_externalNeighborhood {G : SimpleGraph V} {S C : Set V}
    (hC : IsComponentOf G Sᶜ C) {x s : V} (hx : x ∈ C) (hs : s ∈ externalNeighborhood G C) :
    ∃ p : G.Walk x s, ∀ w ∈ p.support, w ∈ C ∨ w = s := by
  rw [mem_externalNeighborhood_iff] at hs
  obtain ⟨_, u, huC, hus⟩ := hs
  obtain ⟨p⟩ := hC.connected.preconnected ⟨x, hx⟩ ⟨u, huC⟩
  let q : G.Walk x u := p.map (Embedding.induce C).toHom
  refine ⟨q.append (Walk.cons hus Walk.nil), fun w hw ↦ ?_⟩
  rw [Walk.support_append] at hw
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
    List.mem_singleton] at hw
  rcases hw with hw | rfl
  · obtain ⟨z, _, rfl⟩ := mem_support_map_hom' (Embedding.induce C).toHom p hw
    exact Or.inl z.2
  · exact Or.inr rfl

/-- Characterization of a minimal `a`-`b` separator via distinct full components containing `a`
and `b` (`main.tex:432-437`). -/
theorem isMinVertexSep_iff_exists_two_fullComponents {G : SimpleGraph V} {a b : V} {S : Set V} :
    G.IsMinVertexSep a b S ↔
      ∃ Ca Cb : Set V,
        IsFullComponent G S Ca ∧ IsFullComponent G S Cb ∧ Ca ≠ Cb ∧ a ∈ Ca ∧ b ∈ Cb := by
  constructor
  · intro hmin
    have hsep := hmin.1
    rw [isVertexSep_iff_not_reachable_induce_compl] at hsep
    obtain ⟨ha, hb, hnreach⟩ := hsep
    let Ca := componentOf G Sᶜ a ha
    let Cb := componentOf G Sᶜ b hb
    have hCa : IsComponentOf G Sᶜ Ca := isComponentOf_componentOf G Sᶜ ha
    have hCb : IsComponentOf G Sᶜ Cb := isComponentOf_componentOf G Sᶜ hb
    have hne : Ca ≠ Cb := by
      intro heq
      have hbmem : b ∈ Ca := by rw [heq]; exact self_mem_componentOf G Sᶜ hb
      rw [mem_componentOf_iff ha] at hbmem
      exact hnreach hbmem.2
    have hfull : ∀ (C : Set V) (hC : IsComponentOf G Sᶜ C),
        (a ∈ C ∧ b ∉ C) ∨ (b ∈ C ∧ a ∉ C) → externalNeighborhood G C = S := by
      intro C hC hab
      apply Set.Subset.antisymm hC.externalNeighborhood_subset
      intro s hs
      by_contra hns
      have hsub : S \ {s} ⊆ S := Set.sdiff_subset
      have hsep' : G.IsVertexSep a b (S \ {s}) := by
        rw [isVertexSep_iff]
        refine ⟨fun h ↦ ha h.1, fun h ↦ hb h.1, fun p ↦ ?_⟩
        by_contra hno
        push Not at hno
        have hp_in : ∀ w ∈ p.support, w ∈ Sᶜ ∨ w = s := by
          intro w hw
          by_cases hws : w = s
          · exact Or.inr hws
          · left
            intro hwS
            exact hno w hw ⟨hwS, hws⟩
        have hC_closed : ∀ ⦃x y : V⦄ (q : G.Walk x y), x ∈ C →
            (∀ w ∈ q.support, w ∈ Sᶜ ∨ w = s) → y ∈ C := by
          intro x y q hxC hq
          induction q with
          | nil => exact hxC
          | @cons u v w huv q' ih =>
            have hv := hq v (by simp)
            have hvC : v ∈ C := by
              rcases hv with hvSc | rfl
              · by_contra hnvC
                exact hC.not_adj hxC ⟨hvSc, hnvC⟩ huv
              · exfalso
                exact hns (mem_externalNeighborhood_iff.mpr
                  ⟨fun hsC ↦ hC.subset hsC hs, u, hxC, huv⟩)
            exact ih hvC fun z hz ↦ hq z (by simp [hz])
        rcases hab with ⟨haC, hnbC⟩ | ⟨hbC, hnaC⟩
        · exact hnbC (hC_closed p haC hp_in)
        · exact hnaC (hC_closed p.reverse hbC fun w hw ↦ hp_in w (by simpa using hw))
      have heq := hmin.2 hsub hsep'
      have hs_mem : s ∈ S \ {s} := by rw [heq]; exact hs
      exact hs_mem.2 rfl
    have hdisj : Disjoint Ca Cb := (hCa.eq_or_disjoint hCb).resolve_left hne
    have hfullA : externalNeighborhood G Ca = S :=
      hfull Ca hCa (Or.inl ⟨self_mem_componentOf G Sᶜ ha,
        Set.disjoint_right.mp hdisj (self_mem_componentOf G Sᶜ hb)⟩)
    have hfullB : externalNeighborhood G Cb = S :=
      hfull Cb hCb (Or.inr ⟨self_mem_componentOf G Sᶜ hb,
        Set.disjoint_left.mp hdisj (self_mem_componentOf G Sᶜ ha)⟩)
    exact ⟨Ca, Cb, isFullComponent_iff.mpr ⟨hCa, hfullA⟩,
      isFullComponent_iff.mpr ⟨hCb, hfullB⟩, hne,
      self_mem_componentOf G Sᶜ ha, self_mem_componentOf G Sᶜ hb⟩
  · rintro ⟨Ca, Cb, hCa, hCb, hne, ha, hb⟩
    have hdisj : Disjoint Ca Cb :=
      (hCa.isComponentOf.eq_or_disjoint hCb.isComponentOf).resolve_left hne
    rw [isMinVertexSep_iff]
    constructor
    · rw [isVertexSep_iff_not_reachable_induce_compl]
      refine ⟨hCa.isComponentOf.subset ha, hCb.isComponentOf.subset hb, fun hreach ↦ ?_⟩
      have hbCa : b ∈ Ca := by
        rw [hCa.isComponentOf.eq_componentOf ha,
          mem_componentOf_iff (hCa.isComponentOf.subset ha)]
        exact ⟨hCb.isComponentOf.subset hb, hreach⟩
      exact Set.disjoint_left.mp hdisj hbCa hb
    · intro T hTS hTsep
      apply Set.Subset.antisymm hTS
      intro s hs
      by_contra hnsT
      have hsCa : s ∈ externalNeighborhood G Ca := hCa.externalNeighborhood_eq.symm ▸ hs
      have hsCb : s ∈ externalNeighborhood G Cb := hCb.externalNeighborhood_eq.symm ▸ hs
      obtain ⟨p₁, hp₁⟩ := exists_walk_to_externalNeighborhood hCa.isComponentOf ha hsCa
      obtain ⟨p₂, hp₂⟩ := exists_walk_to_externalNeighborhood hCb.isComponentOf hb hsCb
      obtain ⟨w, hw, hwT⟩ := (isVertexSep_iff.mp hTsep).2.2 (p₁.append p₂.reverse)
      rw [Walk.support_append] at hw
      simp only [List.mem_append] at hw
      rcases hw with hw₁ | hw₂
      · rcases hp₁ w hw₁ with hwCa | rfl
        · exact hCa.isComponentOf.subset hwCa (hTS hwT)
        · exact hnsT hwT
      · have hw₂' : w ∈ p₂.support := by
          have hsub : p₂.reverse.support.tail ⊆ p₂.reverse.support := List.tail_subset _
          have := hsub hw₂
          simpa [Walk.support_reverse] using this
        rcases hp₂ w hw₂' with hwCb | rfl
        · exact hCb.isComponentOf.subset hwCb (hTS hwT)
        · exact hnsT hwT

/-- `S` is a minimal separator of `G` if and only if `S` has at least two distinct full
components in `G` (`main.tex:436-437`). -/
theorem isMinimalSeparator_iff_exists_two_fullComponents {G : SimpleGraph V} {S : Set V} :
    IsMinimalSeparator G S ↔
      ∃ C₁ C₂ : Set V, IsFullComponent G S C₁ ∧ IsFullComponent G S C₂ ∧ C₁ ≠ C₂ := by
  constructor
  · intro hS
    rw [isMinimalSeparator_iff] at hS
    obtain ⟨a, b, hmin⟩ := hS
    obtain ⟨Ca, Cb, hCa, hCb, hne, _, _⟩ :=
      isMinVertexSep_iff_exists_two_fullComponents.mp hmin
    exact ⟨Ca, Cb, hCa, hCb, hne⟩
  · rintro ⟨C₁, C₂, hC₁, hC₂, hne⟩
    obtain ⟨a, ha⟩ := hC₁.isComponentOf.nonempty
    obtain ⟨b, hb⟩ := hC₂.isComponentOf.nonempty
    rw [isMinimalSeparator_iff]
    exact ⟨a, b, isMinVertexSep_iff_exists_two_fullComponents.mpr
      ⟨C₁, C₂, hC₁, hC₂, hne, ha, hb⟩⟩

/-- When `R` and `S` are minimal separators of `G`, `R` crosses `S` if and only if `S` crosses
`R` (`main.tex:443-444`). -/
theorem crosses_comm_of_isMinimalSeparator {G : SimpleGraph V} {R S : Set V}
    (hR : IsMinimalSeparator G R) (hS : IsMinimalSeparator G S) :
    Crosses G R S ↔ Crosses G S R := by
  have hdir : ∀ ⦃A B : Set V⦄, IsMinimalSeparator G B → Crosses G A B → Crosses G B A := by
    intro A B hB hcross
    rw [crosses_iff] at hcross ⊢
    obtain ⟨a, haB, b, hbB, habA⟩ := hcross
    obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hB
    have hmeet : ∀ C, IsFullComponent G B C → ∃ r ∈ C, r ∈ A := by
      intro C hC
      obtain ⟨x, hxC⟩ := hC.isComponentOf.nonempty
      obtain ⟨p₁, hp₁⟩ := exists_walk_to_externalNeighborhood hC.isComponentOf hxC
        (hC.externalNeighborhood_eq.symm ▸ haB)
      obtain ⟨p₂, hp₂⟩ := exists_walk_to_externalNeighborhood hC.isComponentOf hxC
        (hC.externalNeighborhood_eq.symm ▸ hbB)
      obtain ⟨w, hw, hwA⟩ := (isVertexSep_iff.mp habA).2.2 (p₁.reverse.append p₂)
      rw [Walk.support_append] at hw
      simp only [List.mem_append] at hw
      rcases hw with hw₁ | hw₂
      · have hw₁' : w ∈ p₁.support := by simpa [Walk.support_reverse] using hw₁
        rcases hp₁ w hw₁' with hwC | rfl
        · exact ⟨w, hwC, hwA⟩
        · exact False.elim (habA.1 hwA)
      · have hw₂' : w ∈ p₂.support := List.tail_subset _ hw₂
        rcases hp₂ w hw₂' with hwC | rfl
        · exact ⟨w, hwC, hwA⟩
        · exact False.elim (habA.2.1 hwA)
    obtain ⟨r₁, hr₁C₁, hr₁A⟩ := hmeet C₁ hC₁
    obtain ⟨r₂, hr₂C₂, hr₂A⟩ := hmeet C₂ hC₂
    have hdisj : Disjoint C₁ C₂ :=
      (hC₁.isComponentOf.eq_or_disjoint hC₂.isComponentOf).resolve_left hne
    refine ⟨r₁, hr₁A, r₂, hr₂A, ?_⟩
    rw [isVertexSep_iff_not_reachable_induce_compl]
    refine ⟨hC₁.isComponentOf.subset hr₁C₁, hC₂.isComponentOf.subset hr₂C₂, fun hreach ↦ ?_⟩
    have hr₂C₁ : r₂ ∈ C₁ := by
      rw [hC₁.isComponentOf.eq_componentOf hr₁C₁,
        mem_componentOf_iff (hC₁.isComponentOf.subset hr₁C₁)]
      exact ⟨hC₂.isComponentOf.subset hr₂C₂, hreach⟩
    exact Set.disjoint_left.mp hdisj hr₂C₁ hr₂C₂
  exact ⟨hdir hS, hdir hR⟩

end MinimalSeparators

/-! ### Section 2.2: Tree-Decompositions, Clique Bags, and Edge Separators -/

section TreeDecompositionProps

variable {V I : Type*}

/-- **Proposition (`prop:clique-bag`, `main.tex:466-470`)**:
Every tree-decomposition of `G` contains a bag that is a superset of any finite clique `K`
of `G`. Directly recalls `SimpleGraph.IsTreeDecomposition.exists_subset_bag_of_isClique`. -/
theorem prop_clique_bag {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {K : Set V} (hfin : K.Finite) (hcl : G.IsClique K) :
    ∃ i : I, K ⊆ X i :=
  hTD.exists_subset_bag_of_isClique hfin hcl

/-- **Corollary (`cor:tw-clique`, `main.tex:471-475`)**:
For every finite graph `G`, `ω(G) - 1 ≤ tw(G)`. Directly recalls
`SimpleGraph.cliqueNum_sub_one_le_treewidth`. -/
theorem cor_tw_clique [Finite V] (G : SimpleGraph V) : G.cliqueNum - 1 ≤ G.treewidth :=
  G.cliqueNum_sub_one_le_treewidth

/-- Deleting an edge `{i, j}` from a tree `T` disconnects `i` from `j`. -/
theorem not_mem_treeSide_right {T : SimpleGraph I} (hT : T.IsTree) {i j : I} (hij : T.Adj i j) :
    j ∉ treeSide T i j := by
  classical
  intro hmem
  rw [mem_treeSide_iff] at hmem
  obtain ⟨p⟩ := hmem
  have hp_path : p.toPath.1.IsPath := p.toPath.2
  let q : T.Walk i j := p.toPath.1.map (Hom.ofLE (deleteEdges_le _))
  have hsupp_map : ∀ {a b : I} (r : (T.deleteEdges {s(i, j)}).Walk a b),
      (r.map (Hom.ofLE (deleteEdges_le _))).support = r.support := by
    intro a b r
    induction r with
    | nil => rfl
    | cons h r ih => simp [Walk.map_cons, ih]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hsupp_map]
    exact hp_path.support_nodup
  have hedge : Walk.cons hij Walk.nil = q :=
    (hT.existsUnique_path i j).unique
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hij.ne])) hq_path
  have hmem_e : s(i, j) ∈ q.edges := by
    rw [← hedge]
    simp
  have hno_e : s(i, j) ∉ q.edges := by
    change s(i, j) ∉ (p.toPath.1.map (Hom.ofLE _)).edges
    have hsub : ∀ {a b : I} (r : (T.deleteEdges {s(i, j)}).Walk a b),
        s(i, j) ∉ (r.map (Hom.ofLE (deleteEdges_le _))).edges := by
      intro a b r
      induction r with
      | nil => simp
      | @cons a b c hab r ih =>
        simp only [Walk.map_cons, Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨fun heq ↦ hab.2 ⟨heq.symm, hab.1.ne⟩, ih⟩
    exact hsub p.toPath.1
  exact hno_e hmem_e

/-- In a tree `T` with edge `{i, j}`, the two sides `T(i, j)` and `T(j, i)` are disjoint. -/
theorem treeSide_disjoint {T : SimpleGraph I} (hT : T.IsTree) {i j : I} (hij : T.Adj i j) :
    Disjoint (treeSide T i j) (treeSide T j i) := by
  rw [Set.disjoint_left]
  intro t hti htj
  rw [mem_treeSide_iff] at hti htj
  have hsymm : T.deleteEdges {s(j, i)} = T.deleteEdges {s(i, j)} := by
    rw [Sym2.eq_swap]
  rw [hsymm] at htj
  exact not_mem_treeSide_right hT hij (mem_treeSide_iff.mpr (hti.trans htj.symm))

/-- In a tree `T` with edge `{i, j}`, every vertex lies in `T(i, j)` or `T(j, i)`. -/
theorem treeSide_union_eq_univ {T : SimpleGraph I} (hT : T.IsTree) {i j : I} (hij : T.Adj i j) :
    treeSide T i j ∪ treeSide T j i = Set.univ := by
  classical
  ext t
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path i t
  by_cases hmem : s(i, j) ∈ q.edges
  · right
    have hj_mem : j ∈ q.support := Walk.snd_mem_support_of_mem_edges q hmem
    let r := q.dropUntil j hj_mem
    have hi_not : i ∉ r.support := by
      intro hi_in
      have hsplit := Walk.take_spec q hj_mem
      have hnodup : q.support.Nodup := hq.support_nodup
      have htail : q.support = (q.takeUntil j hj_mem).support ++ r.support.tail := by
        rw [← Walk.support_append, Walk.take_spec]
      have hi_take : i ∈ (q.takeUntil j hj_mem).support := Walk.start_mem_support _
      have hi_tail : i ∈ r.support.tail := by
        cases hr : r with
        | nil =>
          rw [hr, Walk.support_nil, List.mem_singleton] at hi_in
          exact False.elim (hij.ne hi_in)
        | cons _ r' =>
          rw [hr, Walk.support_cons, List.mem_cons] at hi_in
          rcases hi_in with rfl | hi_tl
          · exact False.elim (hij.ne rfl)
          · simpa [hr] using hi_tl
      rw [htail, List.nodup_append] at hnodup
      exact hnodup.2.2 i hi_take i hi_tail rfl
    have hr_no : s(j, i) ∉ r.edges := fun he ↦
      hi_not (Walk.snd_mem_support_of_mem_edges r he)
    rw [mem_treeSide_iff]
    exact ⟨r.toDeleteEdges {s(j, i)} fun e he hmem_e ↦ by
      simp only [Set.mem_singleton_iff] at hmem_e
      exact hr_no (hmem_e ▸ he)⟩
  · left
    rw [mem_treeSide_iff]
    exact ⟨q.toDeleteEdges {s(i, j)} fun e he hmem_e ↦ by
      simp only [Set.mem_singleton_iff] at hmem_e
      exact hmem (hmem_e ▸ he)⟩

/-- Any path in tree `T` from a node in `T(i, j)` to a node in `T(j, i)` visits both `i` and
`j`. -/
theorem mem_support_of_treeSide_path {T : SimpleGraph I} (hT : T.IsTree) {i j t₁ t₂ : I}
    (hij : T.Adj i j) (ht₁ : t₁ ∈ treeSide T i j) (ht₂ : t₂ ∈ treeSide T j i)
    {p : T.Walk t₁ t₂} (hp : p.IsPath) : i ∈ p.support ∧ j ∈ p.support := by
  classical
  rw [mem_treeSide_iff] at ht₁ ht₂
  have h1 : (T.deleteEdges {s(i, j)}).Reachable t₁ i := ht₁.symm
  have h2 : (T.deleteEdges {s(i, j)}).Reachable j t₂ := by
    have hsymm : T.deleteEdges {s(j, i)} = T.deleteEdges {s(i, j)} := by rw [Sym2.eq_swap]
    exact hsymm ▸ ht₂
  obtain ⟨p₁⟩ := h1
  obtain ⟨p₂⟩ := h2
  let q₁ : T.Walk t₁ i := p₁.toPath.1.map (Hom.ofLE (deleteEdges_le _))
  let q₂ : T.Walk j t₂ := p₂.toPath.1.map (Hom.ofLE (deleteEdges_le _))
  have hsupp_map : ∀ {a b : I} (r : (T.deleteEdges {s(i, j)}).Walk a b),
      (r.map (Hom.ofLE (deleteEdges_le _))).support = r.support := by
    intro a b r
    induction r with
    | nil => rfl
    | cons h r ih => simp [Walk.map_cons, ih]
  have hq₁_path : q₁.IsPath := by
    rw [Walk.isPath_def, hsupp_map]
    exact p₁.toPath.2.support_nodup
  have hq₂_path : q₂.IsPath := by
    rw [Walk.isPath_def, hsupp_map]
    exact p₂.toPath.2.support_nodup
  have hq₁_side : ∀ w ∈ q₁.support, w ∈ treeSide T i j := by
    intro w hw
    rw [hsupp_map] at hw
    rw [mem_treeSide_iff]
    exact ⟨(p₁.toPath.1.dropUntil w hw).reverse⟩
  have hq₂_side : ∀ w ∈ q₂.support, w ∈ treeSide T j i := by
    intro w hw
    rw [hsupp_map] at hw
    have hsymm : T.deleteEdges {s(j, i)} = T.deleteEdges {s(i, j)} := by rw [Sym2.eq_swap]
    rw [mem_treeSide_iff, hsymm]
    exact ⟨p₂.toPath.1.takeUntil w hw⟩
  have hdisj : Disjoint (treeSide T i j) (treeSide T j i) := treeSide_disjoint hT hij
  let q : T.Walk t₁ t₂ := q₁.append (Walk.cons hij q₂)
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hsupp_q : q.support = q₁.support ++ q₂.support := by
      simp [q, Walk.support_append]
    rw [hsupp_q, List.nodup_append]
    refine ⟨hq₁_path.support_nodup, hq₂_path.support_nodup, fun a ha b hb hab ↦ ?_⟩
    exact Set.disjoint_left.mp hdisj (hq₁_side a ha) (hab ▸ hq₂_side b hb)
  have heq : p = q := (hT.existsUnique_path t₁ t₂).unique hp hq_path
  rw [heq]
  have hsupp_q : q.support = q₁.support ++ q₂.support := by simp [q, Walk.support_append]
  rw [hsupp_q, List.mem_append, List.mem_append]
  exact ⟨Or.inl (Walk.end_mem_support q₁), Or.inr (Walk.start_mem_support q₂)⟩

/-- **Unnumbered Proposition (`main.tex:484-490`, repaired with standard `V_T(i, j)`)**:
For any tree-decomposition `(T, X)` of `G` and any edge `{i, j}` of `T`,
(1) `V_T(i, j) ∩ V_T(j, i) = X i ∩ X j`, and
(2) `X i ∩ X j` is an `a`-`b` separator for every `a ∈ V_T(i, j) \ V_T(j, i)` and
`b ∈ V_T(j, i) \ V_T(i, j)`. -/
theorem prop_edge_separator {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {i j : I} (hij : T.Adj i j) :
    sideVertices T X i j ∩ sideVertices T X j i = X i ∩ X j ∧
      ∀ a ∈ sideVertices T X i j \ sideVertices T X j i,
        ∀ b ∈ sideVertices T X j i \ sideVertices T X i j,
          G.IsVertexSep a b (X i ∩ X j) := by
  have hT := hTD.isTree
  have hinter : sideVertices T X i j ∩ sideVertices T X j i = X i ∩ X j := by
    ext v
    simp only [Set.mem_inter_iff, mem_sideVertices_iff]
    constructor
    · rintro ⟨⟨t₁, ht₁, hv₁⟩, ⟨t₂, ht₂, hv₂⟩⟩
      obtain ⟨p, hp, _⟩ := hT.existsUnique_path t₁ t₂
      have hmem := mem_support_of_treeSide_path hT hij ht₁ ht₂ hp
      have hpath_closed := (hT.preconnected_induce_iff_forall_isPath_subset.mp
        (hTD.preconnected_fiber v)) hv₁ hv₂ hp
      exact ⟨hpath_closed hmem.1, hpath_closed hmem.2⟩
    · rintro ⟨hvi, hvj⟩
      exact ⟨⟨i, self_mem_treeSide T i j, hvi⟩, ⟨j, self_mem_treeSide T j i, hvj⟩⟩
  refine ⟨hinter, fun a ha b hb ↦ ?_⟩
  rw [isVertexSep_iff]
  have ha_not : a ∉ X i ∩ X j := by rw [← hinter]; exact fun h ↦ ha.2 h.2
  have hb_not : b ∉ X i ∩ X j := by rw [← hinter]; exact fun h ↦ hb.2 h.1
  refine ⟨ha_not, hb_not, fun p ↦ ?_⟩
  have hstep : ∀ ⦃u v : V⦄ (q : G.Walk u v),
      u ∈ sideVertices T X i j → v ∉ sideVertices T X i j →
        ∃ w ∈ q.support, w ∈ X i ∩ X j := by
    intro u v q hu hv
    induction q with
    | nil => exact False.elim (hv hu)
    | @cons x y z hxy q' ih =>
      by_cases hy : y ∈ sideVertices T X i j
      · obtain ⟨w, hw, hwS⟩ := ih hy hv
        exact ⟨w, by simp [hw], hwS⟩
      · obtain ⟨t, hx, hy_bag⟩ := hTD.exists_bag_of_adj hxy
        have ht_ji : t ∈ treeSide T j i := by
          have hunion : t ∈ treeSide T i j ∪ treeSide T j i := by
            rw [treeSide_union_eq_univ hT hij]; trivial
          rcases hunion with ht_ij | ht_ji
          · exact False.elim (hy (mem_sideVertices_iff.mpr ⟨t, ht_ij, hy_bag⟩))
          · exact ht_ji
        have hx_ji : x ∈ sideVertices T X j i := mem_sideVertices_iff.mpr ⟨t, ht_ji, hx⟩
        have hxS : x ∈ X i ∩ X j := by rw [← hinter]; exact ⟨hu, hx_ji⟩
        exact ⟨x, by simp, hxS⟩
  exact hstep p ha.1 hb.2

/-- **Formalization-note counterexample (`main.tex:480-490`)**:
Under the literal formula `V_T^{lit}(i, j) = (⋃_{t ∈ V(T(i, j))} X_t) \ X_i` written in
`main.tex:480-482`, the claimed equality `X_i ∩ X_j = V_T^{lit}(i, j) ∩ V_T^{lit}(j, i)` fails
on the path graph `P_3` with its two-bag tree-decomposition `{0, 1}` and `{1, 2}`: the right-hand
side is empty while `X_0 ∩ X_1 = {1}`. -/
theorem counterexample_edge_separator_literal :
    ∃ (T : SimpleGraph (Fin 2)) (X : Fin 2 → Set (Fin 3)),
      (pathGraph 3).IsTreeDecomposition T X ∧ T.Adj 0 1 ∧
        sideVerticesLiteral T X 0 1 ∩ sideVerticesLiteral T X 1 0 ≠ X 0 ∩ X 1 := by
  let T : SimpleGraph (Fin 2) := completeGraph (Fin 2)
  let X : Fin 2 → Set (Fin 3) := ![({0, 1} : Set (Fin 3)), ({1, 2} : Set (Fin 3))]
  refine ⟨T, X, ?_, by decide, ?_⟩
  · rw [isTreeDecomposition_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
      · fin_cases a <;> fin_cases b
        · exact Reachable.refl _
        · exact Adj.reachable (by decide)
        · exact Adj.reachable (by decide)
        · exact Reachable.refl _
      · intro v c hc
        have hlen := hc.three_le_length
        have hnodup := hc.support_nodup
        have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := by
          have := hnodup.length_le_card
          simpa using this
        have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
        have htail : c.support.tail.length = c.length := by simp [Walk.length_support]
        omega
    · ext v
      fin_cases v <;> simp [X]
    · intro u v hadj
      fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at hadj
      · exact ⟨0, by simp [X]⟩
      · exact ⟨0, by simp [X]⟩
      · exact ⟨1, by simp [X]⟩
      · exact ⟨1, by simp [X]⟩
    · intro v
      fin_cases v
      · intro ⟨a, ha⟩ ⟨b, hb⟩
        fin_cases a <;> fin_cases b <;> simp [X] at ha hb
        exact Reachable.refl _
      · intro ⟨a, ha⟩ ⟨b, hb⟩
        fin_cases a <;> fin_cases b
        · exact Reachable.refl _
        · exact Adj.reachable (show T.Adj 0 1 by decide)
        · exact Adj.reachable (show T.Adj 1 0 by decide)
        · exact Reachable.refl _
      · intro ⟨a, ha⟩ ⟨b, hb⟩
        fin_cases a <;> fin_cases b <;> simp [X] at ha hb
        exact Reachable.refl _
  · intro heq
    have h1 : (1 : Fin 3) ∈ X 0 ∩ X 1 := by simp [X]
    rw [← heq] at h1
    exact (mem_sideVerticesLiteral_iff.mp h1.1).2 (by simp [X])

end TreeDecompositionProps

/-! ### Section 2.4: Graph Minors and Rooted Minors -/

section Minors

universe u

variable {V W : Type*}

/-- **Unnumbered Proposition (`main.tex:583-585`)**:
If `H` is a minor of `G`, then `tw(H) ≤ tw(G)`. Directly recalls
`SimpleGraph.IsMinor.treewidth_le`. -/
theorem prop_minor_treewidth_le [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : IsMinor H G) : H.treewidth ≤ G.treewidth :=
  hHG.treewidth_le

/-- Step-minor version of `main.tex:583-585`: if `H` is obtained from `G` by zero or more edge
contractions, vertex deletions, and edge deletions, then `tw(H) ≤ tw(G)`. -/
theorem prop_stepMinor_treewidth_le {V W : Type u} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hHG : IsStepMinor H G) :
    H.treewidth ≤ G.treewidth :=
  hHG.isMinor.treewidth_le

/-- Every step-by-step rooted minor `IsRootedStepMinorOn R F H` admits a minor model in `H`
that preserves every root vertex in `R`. -/
private theorem exists_rooted_model_of_isRootedStepMinorOn {R W U : Set V}
    {F : SimpleGraph W} {H : SimpleGraph U} (h : IsRootedStepMinorOn R F H) :
    R ⊆ W ∧ R ⊆ U ∧
      ∃ B : W → Set U, IsMinorModel F H B ∧
        ∀ w : W, w.1 ∈ R → ∃ hwU : w.1 ∈ U, ⟨w.1, hwU⟩ ∈ B w := by
  induction h with
  | refl H hRU =>
    refine ⟨hRU, hRU, fun w ↦ {w}, ?_, fun w _ ↦ ⟨w.2, rfl⟩⟩
    rw [isMinorModel_iff]
    refine ⟨fun _ ↦ Set.singleton_nonempty _, fun w ↦ ?_, fun a b hab ↦ by simp [hab],
      fun _ _ hadj ↦ ⟨_, rfl, _, rfl, hadj⟩⟩
    have : Nonempty ({w} : Set _) := ⟨⟨w, rfl⟩⟩
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
      subst this; exact Reachable.refl _⟩
  | deleteEdge hle hRU =>
    refine ⟨hRU, hRU, fun w ↦ {w}, ?_, fun w _ ↦ ⟨w.2, rfl⟩⟩
    rw [isMinorModel_iff]
    refine ⟨fun _ ↦ Set.singleton_nonempty _, fun w ↦ ?_, fun a b hab ↦ by simp [hab],
      fun _ _ hadj ↦ ⟨_, rfl, _, rfl, hle hadj⟩⟩
    have : Nonempty ({w} : Set _) := ⟨⟨w, rfl⟩⟩
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
      subst this; exact Reachable.refl _⟩
  | deleteVertex H hRU v hv =>
    rename_i U'
    have hRsub : R ⊆ U' \ {v.1} := fun r hr ↦ ⟨hRU hr, fun heq ↦ hv (heq ▸ hr)⟩
    refine ⟨hRsub, hRU, fun w ↦ {⟨w.1, w.2.1⟩}, ?_, fun w _ ↦ ⟨w.2.1, Set.mem_singleton _⟩⟩
    rw [isMinorModel_iff]
    refine ⟨fun _ ↦ Set.singleton_nonempty _, fun w ↦ ?_, ?_, fun _ _ hadj ↦ ⟨_, rfl, _, rfl, hadj⟩⟩
    · have : Nonempty ({(⟨w.1, w.2.1⟩ : U')} : Set U') := ⟨⟨_, rfl⟩⟩
      exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
        subst this; exact Reachable.refl _⟩
    · intro a b hab
      simp only [Set.disjoint_singleton]
      intro heq
      apply hab
      ext
      exact congrArg (fun z : U' ↦ z.1) heq
  | contractEdge H hRU u v hu hv hadj =>
    rename_i U'
    classical
    have hRsub : R ⊆ U' \ {v.1} := fun r hr ↦ ⟨hRU hr, fun heq ↦ hv (heq ▸ hr)⟩
    let B : (U' \ {v.1} : Set V) → Set U' := fun w ↦
      if w.1 = u.1 then {u, v} else {⟨w.1, w.2.1⟩}
    have hmem_self : ∀ w : (U' \ {v.1} : Set V), (⟨w.1, w.2.1⟩ : U') ∈ B w := by
      intro w
      by_cases hwu : w.1 = u.1
      · simp [B, hwu]
      · simp [B, hwu]
    refine ⟨hRsub, hRU, B, ?_, fun w _ ↦ ⟨w.2.1, hmem_self w⟩⟩
    rw [isMinorModel_iff]
    refine ⟨fun w ↦ ⟨⟨w.1, w.2.1⟩, hmem_self w⟩, ?_, ?_, ?_⟩
    · intro w
      by_cases hwu : w.1 = u.1
      · have hBw : B w = {u, v} := by simp [B, hwu]
        rw [hBw]
        have : Nonempty ({u, v} : Set U') := ⟨⟨u, by simp⟩⟩
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Reachable.refl _
        · exact Adj.reachable hadj
        · exact Adj.reachable (H.symm.symm _ _ hadj)
        · exact Reachable.refl _
      · have hBw : B w = {⟨w.1, w.2.1⟩} := by simp [B, hwu]
        rw [hBw]
        have : Nonempty ({(⟨w.1, w.2.1⟩ : U')} : Set U') := ⟨⟨_, rfl⟩⟩
        exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
          subst this; exact Reachable.refl _⟩
    · intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      by_cases hau : a.1 = u.1 <;> by_cases hbu : b.1 = u.1
      · exact hab (Subtype.ext (hau.trans hbu.symm))
      · simp only [B, hau, hbu, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hxa hxb
        rcases hxa with rfl | rfl
        · exact hbu (congrArg Subtype.val hxb).symm
        · exact b.2.2 (congrArg Subtype.val hxb).symm
      · simp only [B, hau, hbu, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hxa hxb
        rcases hxb with rfl | rfl
        · exact hau (congrArg Subtype.val hxa).symm
        · exact a.2.2 (congrArg Subtype.val hxa).symm
      · simp only [B, hau, hbu, ↓reduceIte, Set.mem_singleton_iff] at hxa hxb
        exact hab (Subtype.ext ((congrArg Subtype.val hxa).symm.trans (congrArg Subtype.val hxb)))
    · intro x y hxy
      rw [contractInto_adj_iff] at hxy
      rcases hxy.2 with h1 | ⟨hx, h2⟩ | ⟨hy, h3⟩
      · exact ⟨⟨x.1, x.2.1⟩, hmem_self x, ⟨y.1, y.2.1⟩, hmem_self y, h1⟩
      · have hxu : x.1 = u.1 := congrArg Subtype.val hx
        refine ⟨v, ?_, ⟨y.1, y.2.1⟩, hmem_self y, h2⟩
        simp [B, hxu]
      · have hyu : y.1 = u.1 := congrArg Subtype.val hy
        refine ⟨⟨x.1, x.2.1⟩, hmem_self x, v, ?_, h3⟩
        simp [B, hyu]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨hRA, hRB, B₁, hB₁, hroot₁⟩ := ih₁
    obtain ⟨_, hRC, B₂, hB₂, hroot₂⟩ := ih₂
    refine ⟨hRA, hRC, fun a ↦ ⋃ b ∈ B₁ a, B₂ b, hB₁.comp hB₂, fun a haR ↦ ?_⟩
    obtain ⟨haB, ha_mem₁⟩ := hroot₁ a haR
    obtain ⟨haC, ha_mem₂⟩ := hroot₂ ⟨a.1, haB⟩ haR
    exact ⟨haC, Set.mem_biUnion ha_mem₁ ha_mem₂⟩

/-- Helper when `H.Adj u w`: `u ≠ w`, so replacing `w` by `u` maps any walk in `H.induce S`
(with `u ∈ S`) to a walk in `(contractInto H u w).induce S'`. -/
private theorem connected_contractInto_branch {U : Set V} {H : SimpleGraph U} {u w : U}
    (huw : H.Adj u w) {S : Set U} (huS : u ∈ S) (hconn : (H.induce S).Connected) :
    ((contractInto H u w).induce {z : (U \ {w.1} : Set V) | ⟨z.1, z.2.1⟩ ∈ S}).Connected := by
  classical
  let S' : Set (U \ {w.1} : Set V) := {z | ⟨z.1, z.2.1⟩ ∈ S}
  have hu_ne_w : u.1 ≠ w.1 := fun h ↦ huw.ne (Subtype.ext h)
  let u' : S' := ⟨⟨u.1, u.2, hu_ne_w⟩, huS⟩
  let φ : S → S' := fun z ↦
    if hz : z.1.1 = w.1 then u' else ⟨⟨z.1.1, z.1.2, hz⟩, z.2⟩
  have hstep : ∀ a b : S, (H.induce S).Adj a b →
      ((contractInto H u w).induce S').Reachable (φ a) (φ b) := by
    intro a b hab
    by_cases hfa : φ a = φ b
    · rw [hfa]
    · apply Adj.reachable
      rw [induce_adj, contractInto_adj_iff]
      refine ⟨fun h ↦ hfa (Subtype.ext h), ?_⟩
      by_cases ha : a.1.1 = w.1
      · have hb : b.1.1 ≠ w.1 := fun h ↦ hab.ne (Subtype.ext (Subtype.ext (ha.trans h.symm)))
        have haw : a.1 = w := Subtype.ext ha
        have hfa' : (φ a).1 = ⟨u.1, u.2, hu_ne_w⟩ := by simp [φ, ha, u']
        have hfb' : (φ b).1 = ⟨b.1.1, b.1.2, hb⟩ := by simp [φ, hb]
        rw [hfa', hfb']
        exact Or.inr (Or.inl ⟨rfl, haw ▸ hab⟩)
      · by_cases hb : b.1.1 = w.1
        · have hbw : b.1 = w := Subtype.ext hb
          have hfa' : (φ a).1 = ⟨a.1.1, a.1.2, ha⟩ := by simp [φ, ha]
          have hfb' : (φ b).1 = ⟨u.1, u.2, hu_ne_w⟩ := by simp [φ, hb, u']
          rw [hfa', hfb']
          exact Or.inr (Or.inr ⟨rfl, hbw ▸ hab⟩)
        · have hfa' : (φ a).1 = ⟨a.1.1, a.1.2, ha⟩ := by simp [φ, ha]
          have hfb' : (φ b).1 = ⟨b.1.1, b.1.2, hb⟩ := by simp [φ, hb]
          rw [hfa', hfb']
          exact Or.inl hab
  have hwalk : ∀ {a b : S} (p : (H.induce S).Walk a b),
      ((contractInto H u w).induce S').Reachable (φ a) (φ b) := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | cons hadj p ih => exact (hstep _ _ hadj).trans ih
  have : Nonempty S' := ⟨u'⟩
  refine ⟨fun x y ↦ ?_⟩
  let x₀ : S := ⟨⟨x.1.1, x.1.2.1⟩, x.2⟩
  let y₀ : S := ⟨⟨y.1.1, y.1.2.1⟩, y.2⟩
  obtain ⟨p⟩ := hconn.preconnected x₀ y₀
  have hxne : x.1.1 ≠ w.1 := x.1.2.2
  have hyne : y.1.1 ≠ w.1 := y.1.2.2
  have hx : φ x₀ = x := by
    apply Subtype.ext; apply Subtype.ext
    simp [φ, x₀, hxne]
  have hy : φ y₀ = y := by
    apply Subtype.ext; apply Subtype.ext
    simp [φ, y₀, hyne]
  simpa [hx, hy] using hwalk p

/-- Strong induction helper: any finite graph `H` on `U ⊇ R` admitting a rooted minor model of
`M : SimpleGraph R` satisfies `IsRootedStepMinorOn R M H`. -/
private theorem isRootedStepMinorOn_of_rooted_model [Finite V] {R : Set V}
    {M : SimpleGraph R} :
    ∀ (n : ℕ) {U : Set V} (hRU : R ⊆ U) (H : SimpleGraph U) (B : R → Set U),
      (U \ R).ncard = n →
      IsMinorModel M H B →
      (∀ r : R, ⟨r.1, hRU r.2⟩ ∈ B r) →
      IsRootedStepMinorOn R M H := by
  intro n
  induction n with
  | zero =>
    intro U hRU H B hcard hB hroot
    have hUR : U = R := by
      have hfin : (U \ R).Finite := Set.toFinite _
      have hemp : U \ R = ∅ := (Set.ncard_eq_zero hfin).mp hcard
      exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp hemp) hRU
    subst hUR
    apply IsRootedStepMinorOn.deleteEdge _ (Set.Subset.refl _)
    intro r₁ r₂ hadj
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    have huniq : ∀ r : U, ∀ z ∈ B r, z = r := by
      intro r z hz
      by_contra hne
      have hz_mem : z ∈ B z := hroot z
      exact Set.disjoint_left.mp (hB.disjoint hne) hz_mem hz
    rw [← huniq r₁ x hx, ← huniq r₂ y hy]
    exact hxy
  | succ k ih =>
    intro U hRU H B hcard hB hroot
    classical
    have hne_diff : (U \ R).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.ncard_empty] at hcard
      exact Nat.succ_ne_zero k hcard.symm
    by_cases hunused : ∃ v : U, v.1 ∉ R ∧ ∀ r : R, v ∉ B r
    · obtain ⟨v, hvR, hvB⟩ := hunused
      have hRsub : R ⊆ U \ {v.1} := fun r hr ↦ ⟨hRU hr, fun heq ↦ hvR (heq ▸ hr)⟩
      let B' : R → Set (U \ {v.1} : Set V) := fun r ↦ {z | ⟨z.1, z.2.1⟩ ∈ B r}
      have hcard' : ((U \ {v.1}) \ R).ncard = k := by
        have heq : (U \ {v.1}) \ R = (U \ R) \ {v.1} := by ext x; simp; tauto
        have hvmem : v.1 ∈ U \ R := ⟨v.2, hvR⟩
        rw [heq, Set.ncard_sdiff_singleton_of_mem hvmem, hcard]
        simp
      have hB' : IsMinorModel M
          (H.comap (Set.inclusion (Set.sdiff_subset : (U \ {v.1} : Set V) ⊆ U))) B' := by
        rw [isMinorModel_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r
          exact ⟨⟨r.1, hRsub r.2⟩, hroot r⟩
        · intro r
          have : Nonempty (B' r) := ⟨⟨⟨r.1, hRsub r.2⟩, hroot r⟩⟩
          refine ⟨fun x y ↦ ?_⟩
          obtain ⟨p⟩ := (hB.connected r).preconnected
            ⟨⟨x.1.1, x.1.2.1⟩, x.2⟩ ⟨⟨y.1.1, y.1.2.1⟩, y.2⟩
          let f : (H.induce (B r)) →g
              ((H.comap (Set.inclusion (Set.sdiff_subset : (U \ {v.1} : Set V) ⊆ U))).induce
                (B' r)) :=
            ⟨fun z ↦ ⟨⟨z.1.1, z.1.2, fun heq ↦ hvB r (Subtype.ext heq ▸ z.2)⟩, z.2⟩,
              fun hadj ↦ hadj⟩
          exact ⟨p.map f⟩
        · intro r₁ r₂ hne
          rw [Set.disjoint_left]
          intro z hz₁ hz₂
          exact Set.disjoint_left.mp (hB.disjoint hne) hz₁ hz₂
        · intro r₁ r₂ hadj
          obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
          have hxv : x.1 ≠ v.1 := fun h ↦ hvB r₁ (Subtype.ext h ▸ hx)
          have hyv : y.1 ≠ v.1 := fun h ↦ hvB r₂ (Subtype.ext h ▸ hy)
          exact ⟨⟨x.1, x.2, hxv⟩, hx, ⟨y.1, y.2, hyv⟩, hy, hxy⟩
      have hstep := ih hRsub
        (H.comap (Set.inclusion (Set.sdiff_subset : (U \ {v.1} : Set V) ⊆ U))) B' hcard' hB'
        (fun r ↦ hroot r)
      exact IsRootedStepMinorOn.trans hstep (IsRootedStepMinorOn.deleteVertex H hRU v hvR)
    · push Not at hunused
      obtain ⟨v₀, hv₀U, hv₀R⟩ := hne_diff
      obtain ⟨r, hv₀Br⟩ := hunused ⟨v₀, hv₀U⟩ hv₀R
      let u : U := ⟨r.1, hRU r.2⟩
      have hu_ne : (⟨u, hroot r⟩ : B r) ≠ ⟨⟨v₀, hv₀U⟩, hv₀Br⟩ := by
        intro h
        have hval : r.1 = v₀ := congrArg (fun z : B r ↦ z.1.1) h
        exact hv₀R (hval ▸ r.2)
      obtain ⟨p⟩ := (hB.connected r).preconnected ⟨u, hroot r⟩ ⟨⟨v₀, hv₀U⟩, hv₀Br⟩
      have hex_adj_aux : ∀ {a b : B r}, (H.induce (B r)).Walk a b → a ≠ b →
          ∃ w : B r, (H.induce (B r)).Adj a w := by
        intro a b q hne
        cases q with
        | nil => exact False.elim (hne rfl)
        | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨w, huw⟩ := hex_adj_aux p hu_ne
      have huwH : H.Adj u w.1 := huw
      have hwR : w.1.1 ∉ R := by
        intro hwR_mem
        let r' : R := ⟨w.1.1, hwR_mem⟩
        have hr_ne : r ≠ r' := fun heq ↦ by
          have : u = w.1 := Subtype.ext (congrArg (fun z : R ↦ z.1) heq)
          exact huwH.ne this
        exact Set.disjoint_left.mp (hB.disjoint hr_ne) w.2 (hroot r')
      have hRsub : R ⊆ U \ {w.1.1} := fun s hs ↦ ⟨hRU hs, fun heq ↦ hwR (heq ▸ hs)⟩
      let B' : R → Set (U \ {w.1.1} : Set V) := fun s ↦ {z | ⟨z.1, z.2.1⟩ ∈ B s}
      have hcard' : ((U \ {w.1.1}) \ R).ncard = k := by
        have heq : (U \ {w.1.1}) \ R = (U \ R) \ {w.1.1} := by ext x; simp; tauto
        have hwmem : w.1.1 ∈ U \ R := ⟨w.1.2, hwR⟩
        rw [heq, Set.ncard_sdiff_singleton_of_mem hwmem, hcard]
        simp
      have hB' : IsMinorModel M (contractInto H u w.1) B' := by
        rw [isMinorModel_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s
          exact ⟨⟨s.1, hRsub s.2⟩, hroot s⟩
        · intro s
          by_cases hsr : s = r
          · subst hsr
            exact connected_contractInto_branch huwH (hroot s) (hB.connected s)
          · have hw_not : w.1 ∉ B s :=
              Set.disjoint_right.mp (hB.disjoint hsr) w.2
            have : Nonempty (B' s) := ⟨⟨⟨s.1, hRsub s.2⟩, hroot s⟩⟩
            refine ⟨fun x y ↦ ?_⟩
            obtain ⟨p'⟩ := (hB.connected s).preconnected
              ⟨⟨x.1.1, x.1.2.1⟩, x.2⟩ ⟨⟨y.1.1, y.1.2.1⟩, y.2⟩
            let f : (H.induce (B s)) →g ((contractInto H u w.1).induce (B' s)) :=
              ⟨fun z ↦ ⟨⟨z.1.1, z.1.2, fun heq ↦ hw_not (Subtype.ext heq ▸ z.2)⟩, z.2⟩,
                fun hadj ↦ contractInto_adj_iff.mpr
                  ⟨fun heq ↦ hadj.ne (Subtype.ext (Subtype.ext
                    (congrArg (fun z : (U \ {w.1.1} : Set V) ↦ z.1) heq))), Or.inl hadj⟩⟩
            exact ⟨p'.map f⟩
        · intro s₁ s₂ hne
          rw [Set.disjoint_left]
          intro z hz₁ hz₂
          exact Set.disjoint_left.mp (hB.disjoint hne) hz₁ hz₂
        · intro s₁ s₂ hadj
          obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
          have hu_ne_w : u.1 ≠ w.1.1 := fun h ↦ huwH.ne (Subtype.ext h)
          by_cases hxw : x = w.1
          · subst hxw
            have hs₁ : s₁ = r := by
              by_contra hne
              exact Set.disjoint_left.mp (hB.disjoint hne) hx w.2
            have hyw : y ≠ w.1 := fun h ↦ hxy.ne h.symm
            have hs₂_ne_r : s₂ ≠ r := fun h ↦ hadj.ne (hs₁.trans h.symm)
            refine ⟨⟨u.1, u.2, hu_ne_w⟩, show u ∈ B s₁ from hs₁ ▸ hroot r,
              ⟨y.1, y.2, fun h ↦ hyw (Subtype.ext h)⟩, hy, ?_⟩
            rw [contractInto_adj_iff]
            refine ⟨fun h ↦ ?_, Or.inr (Or.inl ⟨rfl, hxy⟩)⟩
            have huy : u = y := Subtype.ext (congrArg (fun z : (U \ {w.1.1} : Set V) ↦ z.1) h)
            exact Set.disjoint_left.mp (hB.disjoint hs₂_ne_r) hy (huy ▸ hroot r)
          · by_cases hyw : y = w.1
            · subst hyw
              have hs₂ : s₂ = r := by
                by_contra hne
                exact Set.disjoint_left.mp (hB.disjoint hne) hy w.2
              have hs₁_ne_r : s₁ ≠ r := fun h ↦ hadj.ne (h.trans hs₂.symm)
              refine ⟨⟨x.1, x.2, fun h ↦ hxw (Subtype.ext h)⟩, hx,
                ⟨u.1, u.2, hu_ne_w⟩, show u ∈ B s₂ from hs₂ ▸ hroot r, ?_⟩
              rw [contractInto_adj_iff]
              refine ⟨fun h ↦ ?_, Or.inr (Or.inr ⟨rfl, hxy⟩)⟩
              have hxu : x = u := Subtype.ext (congrArg (fun z : (U \ {w.1.1} : Set V) ↦ z.1) h)
              exact Set.disjoint_left.mp (hB.disjoint hs₁_ne_r) hx (hxu ▸ hroot r)
            · refine ⟨⟨x.1, x.2, fun h ↦ hxw (Subtype.ext h)⟩, hx,
                ⟨y.1, y.2, fun h ↦ hyw (Subtype.ext h)⟩, hy, ?_⟩
              rw [contractInto_adj_iff]
              exact ⟨fun h ↦ hxy.ne (Subtype.ext
                (congrArg (fun z : (U \ {w.1.1} : Set V) ↦ z.1) h)), Or.inl hxy⟩
      have hstep := ih hRsub (contractInto H u w.1) B' hcard' hB' (fun s ↦ hroot s)
      exact IsRootedStepMinorOn.trans hstep
        (IsRootedStepMinorOn.contractEdge H hRU u w.1 r.2 hwR huwH)

/-- On finite graphs, a rooted minor model on `R ⊆ V` is equivalent to the step-by-step rooted
minor definition via contractions of edges `{u, v}` (`u ∈ R`, `v ∉ R`) into `u`, vertex
deletions outside `R`, and edge deletions (`main.tex:588-592`). -/
theorem isRootedMinor_iff_isRootedStepMinor [Finite V] {R : Set V}
    {M : SimpleGraph R} {G : SimpleGraph V} :
    IsRootedMinor M G ↔ IsRootedStepMinor M G := by
  rw [isRootedMinor_iff, isRootedStepMinor_iff]
  constructor
  · rintro ⟨B, hB⟩
    rw [isRootedMinorModel_iff] at hB
    obtain ⟨hB, hroot⟩ := hB
    let B' : R → Set (Set.univ : Set V) := fun r ↦ {z | z.1 ∈ B r}
    have hB' : IsMinorModel M (G.induce Set.univ) B' := by
      rw [isMinorModel_iff]
      refine ⟨fun r ↦ ⟨⟨r.1, trivial⟩, hroot r⟩, fun r ↦ ?_, fun a b hab ↦ ?_, fun a b hadj ↦ ?_⟩
      · have : Nonempty (B' r) := ⟨⟨⟨r.1, trivial⟩, hroot r⟩⟩
        refine ⟨fun x y ↦ ?_⟩
        obtain ⟨p⟩ := (hB.connected r).preconnected ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
        let f : G.induce (B r) →g (G.induce Set.univ).induce (B' r) :=
          ⟨fun z ↦ ⟨⟨z.1, trivial⟩, z.2⟩, fun h ↦ h⟩
        exact ⟨p.map f⟩
      · dsimp only
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        exact Set.disjoint_left.mp (hB.disjoint hab) hz₁ hz₂
      · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
        exact ⟨⟨x, trivial⟩, hx, ⟨y, trivial⟩, hy, hxy⟩
    exact isRootedStepMinorOn_of_rooted_model ((Set.univ : Set V) \ R).ncard
      (Set.subset_univ R) (G.induce Set.univ) B' rfl hB' (fun r ↦ hroot r)
  · intro hstep
    obtain ⟨_, _, B, hB, hroot⟩ := exists_rooted_model_of_isRootedStepMinorOn hstep
    let B' : R → Set V := fun r ↦ Subtype.val '' B r
    refine ⟨B', isRootedMinorModel_iff.mpr ⟨?_, fun r ↦ ?_⟩⟩
    · rw [isMinorModel_iff]
      refine ⟨fun r ↦ (hB.nonempty r).image _, fun r ↦ ?_, fun a b hab ↦ ?_, fun a b hadj ↦ ?_⟩
      · obtain ⟨x, hx⟩ := hB.nonempty r
        have : Nonempty (B' r) := ⟨⟨x.1, x, hx, rfl⟩⟩
        refine ⟨fun ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ ↦ ?_⟩
        obtain ⟨p⟩ := (hB.connected r).preconnected ⟨x, hx⟩ ⟨y, hy⟩
        let f : (G.induce Set.univ).induce (B r) →g G.induce (B' r) :=
          ⟨fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩, fun h ↦ h⟩
        exact ⟨p.map f⟩
      · dsimp only
        rw [Set.disjoint_left]
        rintro v ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        exact Set.disjoint_left.mp (hB.disjoint hab) hx (Subtype.ext heq ▸ hy)
      · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
        exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, hxy⟩
    · obtain ⟨_, hr⟩ := hroot r r.2
      exact ⟨⟨r.1, trivial⟩, hr, rfl⟩

end Minors

end Papers.arxiv_2108_07551

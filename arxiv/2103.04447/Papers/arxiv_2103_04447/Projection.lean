module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Latapy, Thi Ha Duong Phan,
   Christophe Crespelle, Thanh Qui Nguyen, "Termination of Multipartite Graph Series Arising
   from Complex Network Modelling", arXiv:2103.04447 (v1), https://arxiv.org/abs/2103.04447, DOI:
   https://doi.org/10.1007/978-3-642-17458-2_1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04447.CleanFactor

/-!
# Iterated Projection of `CFS(G)` and Factorised Multipartite Graphs Back to `B(G)`

This module establishes the faithful encoding property for iterated factorisations (Sections 1–4
of Latapy, Phan, Crespelle, and Nguyen, *Termination of Multipartite Graph Series Arising from
Complex Network Modelling*, `arXiv:2103.04447v1`):

1. Although single-step projection does not invert single-step factorisation at stages `k ≥ 3`
   when `M.factorise F` deletes cross-level edges between levels `k - 1` and `< k - 1` (since
   single-step projection of `M.factorise F` restores all edges between distinct lower levels of
   `X ∈ V_k`), projecting `M.factorise F` twice recovers `M.project` up to canonical
   level-preserving isomorphism (`projectProjectFactoriseIso`) whenever `F ⊆ M.weakFactorSet`.
2. Inductively, `n`-fold iterated projection of stage `cleanFactorSeries G n` and
   `weakFactorSeries G n` recovers the original clique incidence bipartite graph
   `B(G) = cliqueIncidenceGraph G` (`cleanFactorSeries_iterProject_iso`,
   `weakFactorSeries_iterProject_iso`), establishing that every stage of both series faithfully
   encodes `G` (`cleanFactorSeries_iterProject_encodes_graph`,
   `weakFactorSeries_iterProject_encodes_graph`).

## Main declarations

- `projectFactoriseLowerEquiv`
- `project_project_factorise_adj_iff`, `projectProjectFactoriseIso`
- `iterProject`, `projectIso`, `iterProjectIso`
- `cleanFactorSeries_iterProject_iso`, `weakFactorSeries_iterProject_iso`
- `cleanFactorSeries_iterProject_encodes_graph`, `weakFactorSeries_iterProject_encodes_graph`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 1 converse remark,
Section 2, and Section 4, `arXiv:2103.04447v1`).

## Formalization notes

See `Papers/arxiv-2103.04447/Errata.lean` and `README.md#formalization-notes` for why
`(M.factorise F).project` differs from `M` starting at stage `3` while `iterProject n` always
recovers `B(G)`.
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

section IteratedProjection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical equivalence `M.LowerVertex ≃ ((M.factorise F).project).LowerVertex` identifying
each vertex below level `k + 1` of `M` with its image below level `k + 1` of `M.factorise F`. -/
def projectFactoriseLowerEquiv {k : ℕ} {W : Type*} (M : MultipartiteGraph (k + 2) W)
    (F : Finset (Finset W)) :
    M.LowerVertex ≃ ((M.factorise F).project).LowerVertex where
  toFun v := ⟨⟨Sum.inl v.1, Fin.castSucc_ne_last _⟩, fun h ↦ v.2 (by
    ext
    exact congrArg Fin.val h)⟩
  invFun
    | ⟨⟨Sum.inl v, _⟩, hv⟩ => ⟨v, fun h ↦ hv (by
      ext
      exact congrArg Fin.val h)⟩
    | ⟨⟨Sum.inr _, h⟩, _⟩ => absurd rfl h
  left_inv _ := rfl
  right_inv
    | ⟨⟨Sum.inl _, _⟩, _⟩ => rfl
    | ⟨⟨Sum.inr _, h⟩, _⟩ => absurd rfl h

@[simp]
lemma projectFactoriseLowerEquiv_apply_val {k : ℕ} {W : Type*} (M : MultipartiteGraph (k + 2) W)
    (F : Finset (Finset W)) (u : M.LowerVertex) :
    ((projectFactoriseLowerEquiv M F u).1.1 : MultipartiteGraph.FactoriseVertex W F) =
      Sum.inl u.1 :=
  rfl

/-- For any `(k + 2)`-partite graph `M` and any candidate family `F ⊆ M.weakFactorSet`,
projecting `M.factorise F` twice recovers `M.project` up to canonical level-preserving
isomorphism (`((M.factorise F).project).project ≃ M.project`). -/
theorem project_project_factorise_adj_iff {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (M : MultipartiteGraph (k + 2) W) {F : Finset (Finset W)} (hF : F ⊆ M.weakFactorSet)
    (u v : M.LowerVertex) :
    ((M.factorise F).project).project.graph.Adj
        (projectFactoriseLowerEquiv M F u) (projectFactoriseLowerEquiv M F v) ↔
      M.project.graph.Adj u v := by
  let M' := M.factorise F
  have hproj1_adj : ∀ a b : W,
      M'.project.graph.Adj ⟨Sum.inl a, Fin.castSucc_ne_last _⟩
        ⟨Sum.inl b, Fin.castSucc_ne_last _⟩ ↔
        M.graph.Adj a b ∨ (M.part a ≠ M.part b ∧
          ∃ X ∈ MultipartiteGraph.maximalElements F, a ∈ X ∧ b ∈ X) := by
    intro a b
    constructor
    · rintro (⟨hab, _⟩ | ⟨hne, t, ht, hat, hbt⟩)
      · exact Or.inl hab
      · rcases t with w | X
        · exact absurd ht (Fin.castSucc_ne_last _)
        · right
          have hne' : M.part a ≠ M.part b := fun h ↦ hne (congrArg Fin.castSucc h)
          exact ⟨hne', X.1, X.2, hat, hbt⟩
    · rintro (hab | ⟨hne, X, hX, haX, hbX⟩)
      · by_cases hrem : ∃ X ∈ MultipartiteGraph.maximalElements F,
            ((a ∈ X ∧ M.part a = Fin.last (k + 1) ∧ b ∈ X ∧ M.part b ≠ Fin.last (k + 1)) ∨
             (b ∈ X ∧ M.part b = Fin.last (k + 1) ∧ a ∈ X ∧ M.part a ≠ Fin.last (k + 1)))
        · obtain ⟨X, hX, hcase⟩ := hrem
          right
          refine ⟨fun h ↦ M.part_ne_of_adj hab (Fin.castSucc_inj.mp h), Sum.inr ⟨X, hX⟩, rfl,
            ?_, ?_⟩
          · rcases hcase with ⟨ha, _, _, _⟩ | ⟨_, _, ha, _⟩ <;> exact ha
          · rcases hcase with ⟨_, _, hb, _⟩ | ⟨hb, _, _, _⟩ <;> exact hb
        · left; exact ⟨hab, hrem⟩
      · right
        refine ⟨fun h ↦ hne (Fin.castSucc_inj.mp h), Sum.inr ⟨X, hX⟩, rfl, haX, hbX⟩
  have hweak_adj_top : ∀ {a w : W}, M.part w = Fin.last (k + 1) → M.part a ≠ Fin.last (k + 1) →
      (M'.project.graph.Adj ⟨Sum.inl a, Fin.castSucc_ne_last _⟩
        ⟨Sum.inl w, Fin.castSucc_ne_last _⟩ ↔ M.graph.Adj a w) := by
    intro a w hw ha
    rw [hproj1_adj a w]
    constructor
    · rintro (haw | ⟨_, X, hX, haX, hwX⟩)
      · exact haw
      · have hXwf := hF (MultipartiteGraph.maximalElements_subset F hX)
        obtain ⟨S, hSsub, hS2, _, rfl⟩ := (M.mem_weakFactorSet_iff).mp hXwf
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hwS : w ∈ S := by
          rcases Finset.mem_union.mp hwX with hwS | hwI
          · exact hwS
          · obtain ⟨z, hzS⟩ := hSne
            have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨z, hzS⟩).mp hwI z hzS
            exact absurd ((MultipartiteGraph.mem_level_iff M).mp (hSsub hzS) |>.trans hw.symm)
              (M.part_ne_of_adj hadj)
        have haI : a ∈ S.inf M.neighbors := by
          rcases Finset.mem_union.mp haX with haS | haI
          · exact absurd ((MultipartiteGraph.mem_level_iff M).mp (hSsub haS)) ha
          · exact haI
        exact M.graph.symm.symm _ _ ((MultipartiteGraph.mem_inf_neighbors_iff hSne).mp haI w hwS)
    · exact Or.inl
  constructor
  · rintro (h | ⟨hne, t, ht, hut, hvt⟩)
    · change M'.project.graph.Adj ⟨Sum.inl u.1, _⟩ ⟨Sum.inl v.1, _⟩ at h
      rw [hproj1_adj u.1 v.1] at h
      rcases h with huv | ⟨hpart, X, hX, huX, hvX⟩
      · exact Or.inl huv
      · have hXwf := hF (MultipartiteGraph.maximalElements_subset F hX)
        obtain ⟨S, hSsub, hS2, _, rfl⟩ := (M.mem_weakFactorSet_iff).mp hXwf
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        have huI : u.1 ∈ S.inf M.neighbors := by
          rcases Finset.mem_union.mp huX with huS | huI
          · exact absurd ((MultipartiteGraph.mem_level_iff M).mp (hSsub huS)) u.2
          · exact huI
        have hvI : v.1 ∈ S.inf M.neighbors := by
          rcases Finset.mem_union.mp hvX with hvS | hvI
          · exact absurd ((MultipartiteGraph.mem_level_iff M).mp (hSsub hvS)) v.2
          · exact hvI
        obtain ⟨w, hwS⟩ := hSne
        have hw_part : M.part w = Fin.last (k + 1) :=
          (MultipartiteGraph.mem_level_iff M).mp (hSsub hwS)
        exact Or.inr ⟨hpart, w, hw_part,
          M.graph.symm.symm _ _ ((MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp huI w hwS),
          M.graph.symm.symm _ _ ((MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp hvI w hwS)⟩
    · rcases t with ⟨tw, htw⟩
      rcases tw with w | X
      · have hw_part : M.part w = Fin.last (k + 1) := by
          ext; exact congrArg Fin.val ht
        change M'.project.graph.Adj ⟨Sum.inl u.1, _⟩ ⟨Sum.inl w, _⟩ at hut
        change M'.project.graph.Adj ⟨Sum.inl v.1, _⟩ ⟨Sum.inl w, _⟩ at hvt
        have huw := (hweak_adj_top hw_part u.2).mp hut
        have hvw := (hweak_adj_top hw_part v.2).mp hvt
        refine Or.inr ⟨fun h ↦ hne ?_, w, hw_part, huw, hvw⟩
        ext
        exact congrArg Fin.val h
      · exact absurd (rfl : (M.factorise F).part (Sum.inr X) = Fin.last (k + 2)) htw
  · rintro (huv | ⟨hpart, w, hw_part, huw, hvw⟩)
    · left
      change M'.project.graph.Adj ⟨Sum.inl u.1, _⟩ ⟨Sum.inl v.1, _⟩
      exact (hproj1_adj u.1 v.1).mpr (Or.inl huv)
    · right
      refine ⟨fun h ↦ hpart (Fin.ext (congrArg Fin.val h)),
        ⟨Sum.inl w, Fin.castSucc_ne_last _⟩, ?_, ?_, ?_⟩
      · ext; exact congrArg Fin.val hw_part
      · change M'.project.graph.Adj ⟨Sum.inl u.1, _⟩ ⟨Sum.inl w, _⟩
        exact (hweak_adj_top hw_part u.2).mpr huw
      · change M'.project.graph.Adj ⟨Sum.inl v.1, _⟩ ⟨Sum.inl w, _⟩
        exact (hweak_adj_top hw_part v.2).mpr hvw

/-- Level-preserving isomorphism `M.project ≃ ((M.factorise F).project).project` whenever
`F ⊆ M.weakFactorSet`. -/
def projectProjectFactoriseIso {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (M : MultipartiteGraph (k + 2) W) {F : Finset (Finset W)} (hF : F ⊆ M.weakFactorSet) :
    M.project.Iso ((M.factorise F).project).project where
  toGraphIso :=
    { toEquiv := projectFactoriseLowerEquiv M F
      map_rel_iff' := project_project_factorise_adj_iff M hF _ _ }
  map_part v := by ext; rfl

/-- Iterated `k`-fold projection of a `(k + 2)`-partite graph down to a `2`-partite graph. -/
def iterProject {W : Type*} : (k : ℕ) → MultipartiteGraph (k + 2) W →
    Σ U : Type _, MultipartiteGraph 2 U
  | 0, M => ⟨W, M⟩
  | k + 1, M => iterProject k M.project

/-- Equivalence invariance of single-step projection adjacency. -/
theorem projectIso_adj_iff {k : ℕ} {U W : Type*} {M : MultipartiteGraph (k + 2) U}
    {N : MultipartiteGraph (k + 2) W} (e : M.Iso N) (u v : M.LowerVertex) :
    N.project.graph.Adj
        ⟨e.toGraphIso u.1, fun h ↦ u.2 (by
          have hp := e.map_part u.1; rw [h] at hp; exact hp.symm)⟩
        ⟨e.toGraphIso v.1, fun h ↦ v.2 (by
          have hp := e.map_part v.1; rw [h] at hp; exact hp.symm)⟩ ↔
      M.project.graph.Adj u v := by
  constructor
  · rintro (h | ⟨hne, w, hw, huw, hvw⟩)
    · exact Or.inl (e.toGraphIso.map_rel_iff.mp h)
    · refine Or.inr ⟨fun h ↦ hne (by rw [e.map_part, e.map_part, h]), e.toGraphIso.symm w, ?_,
        ?_, ?_⟩
      · have hp := e.map_part (e.toGraphIso.symm w); simpa [hw] using hp.symm
      · exact e.toGraphIso.map_rel_iff.mp (by simpa using huw)
      · exact e.toGraphIso.map_rel_iff.mp (by simpa using hvw)
  · rintro (h | ⟨hne, t, ht, hut, hvt⟩)
    · exact Or.inl (e.toGraphIso.map_rel_iff.mpr h)
    · refine Or.inr ⟨fun h ↦ hne (by rw [e.map_part, e.map_part] at h; exact h), e.toGraphIso t, ?_,
        ?_, ?_⟩
      · rw [e.map_part, ht]
      · exact e.toGraphIso.map_rel_iff.mpr hut
      · exact e.toGraphIso.map_rel_iff.mpr hvt

/-- Isomorphism invariance of single-step projection under multipartite graph isomorphisms. -/
def projectIso {k : ℕ} {U W : Type*} {M : MultipartiteGraph (k + 2) U}
    {N : MultipartiteGraph (k + 2) W} (e : M.Iso N) :
    M.project.Iso N.project where
  toGraphIso :=
    { toFun := fun v ↦ ⟨e.toGraphIso v.1, fun h ↦ v.2 (by
        have hp := e.map_part v.1
        rw [h] at hp
        exact hp.symm)⟩
      invFun := fun w ↦ ⟨e.toGraphIso.symm w.1, fun h ↦ w.2 (by
        have hp := e.map_part (e.toGraphIso.symm w.1)
        simpa [h] using hp)⟩
      left_inv := fun v ↦ by ext; simp
      right_inv := fun w ↦ by ext; simp
      map_rel_iff' := fun {_ _} ↦ projectIso_adj_iff e _ _ }
  map_part := by
    intro v
    ext
    change (N.part (e.toGraphIso v.1)).val = (M.part v.1).val
    exact congrArg Fin.val (e.map_part v.1)

/-- Isomorphism invariance of iterated projection. -/
def iterProjectIso :
    ∀ {k : ℕ} {U W : Type*} {M : MultipartiteGraph (k + 2) U} {N : MultipartiteGraph (k + 2) W},
      M.Iso N → (iterProject k M).2.Iso (iterProject k N).2
  | 0, _, _, _, _, e => e
  | k + 1, _, _, _, _, e => @iterProjectIso k _ _ _ _ (projectIso e)

/-- Transitivity for `MultipartiteGraph.Iso`. -/
def MultipartiteGraph.Iso.trans {k : ℕ} {U W Z : Type*}
    {M₁ : MultipartiteGraph k U} {M₂ : MultipartiteGraph k W} {M₃ : MultipartiteGraph k Z}
    (e₁ : M₁.Iso M₂) (e₂ : M₂.Iso M₃) :
    M₁.Iso M₃ where
  toGraphIso := e₁.toGraphIso.trans e₂.toGraphIso
  map_part v := (e₂.map_part (e₁.toGraphIso v)).trans (e₁.map_part v)

/-- Every `(cleanFactorSeries G n).project` (`n ≥ 1`) recovers
`(cleanFactorSeries G (n - 1)).project`, and inductively every `cleanFactorSeries G n` projects
`n` times back to `B(G)` (`cliqueIncidenceGraph G`). -/
theorem cleanFactorSeries_iterProject_iso (G : SimpleGraph V) (n : ℕ) :
    Nonempty ((cliqueIncidenceGraph G).Iso (iterProject n (cleanFactorSeries G n)).2) := by
  induction n with
  | zero =>
    exact ⟨{ toGraphIso := RelIso.refl _, map_part := fun _ ↦ rfl }⟩
  | succ n ih =>
    obtain ⟨e_ih⟩ := ih
    rcases n with _ | m
    · have e_step := MultipartiteGraph.projectFactoriseIso (cliqueIncidenceGraph G)
        (cleanFactorStepCand G 0) (MultipartiteGraph.isProjectableFamily_bipartite _
          (MultipartiteGraph.factorSet_subset_weakFactorSet _))
      exact ⟨e_ih.trans e_step⟩
    · have e_step : (cleanFactorSeries G (m + 1)).project.Iso
          (cleanFactorSeries G (m + 1 + 1)).project.project := by
        rcases m with _ | r
        · exact projectProjectFactoriseIso (cleanFactorSeries G 1)
            (MultipartiteGraph.factorSet_subset_weakFactorSet _)
        · exact projectProjectFactoriseIso (cleanFactorSeries G (r + 2))
            (MultipartiteGraph.cleanFactorSet_subset_weakFactorSet _)
      exact ⟨e_ih.trans (iterProjectIso (k := m) e_step)⟩

/-- Every `(weakFactorSeries G n).project` (`n ≥ 1`) recovers
`(weakFactorSeries G (n - 1)).project`, and inductively every `weakFactorSeries G n` projects
`n` times back to `B(G)` (`cliqueIncidenceGraph G`). -/
theorem weakFactorSeries_iterProject_iso (G : SimpleGraph V) (n : ℕ) :
    Nonempty ((cliqueIncidenceGraph G).Iso (iterProject n (weakFactorSeries G n)).2) := by
  induction n with
  | zero =>
    exact ⟨{ toGraphIso := RelIso.refl _, map_part := fun _ ↦ rfl }⟩
  | succ n ih =>
    obtain ⟨e_ih⟩ := ih
    rcases n with _ | m
    · have e_step := MultipartiteGraph.projectFactoriseIso (cliqueIncidenceGraph G)
        (cliqueIncidenceGraph G).weakFactorSet
        (MultipartiteGraph.isProjectableFamily_bipartite _ Finset.Subset.rfl)
      exact ⟨e_ih.trans e_step⟩
    · have e_step : (weakFactorSeries G (m + 1)).project.Iso
          (weakFactorSeries G (m + 1 + 1)).project.project :=
        projectProjectFactoriseIso (weakFactorSeries G (m + 1)) Finset.Subset.rfl
      exact ⟨e_ih.trans (iterProjectIso (k := m) e_step)⟩

/-- Transporting the common-neighbor edge characterization of `cliqueIncidenceGraph G` along
any level-preserving isomorphism `e : (cliqueIncidenceGraph G).Iso M`. -/
theorem adj_iff_exists_common_neighbor_of_iso_cliqueIncidenceGraph {U W : Type*} [Fintype U]
    {G : SimpleGraph U} {M : MultipartiteGraph 2 W}
    (e : (cliqueIncidenceGraph G).Iso M) (u v : U) :
    G.Adj u v ↔
      u ≠ v ∧ ∃ t : W,
        M.part t = 1 ∧
        M.graph.Adj (e.toGraphIso (Sum.inl u)) t ∧
        M.graph.Adj (e.toGraphIso (Sum.inl v)) t := by
  rw [adj_iff_exists_common_neighbor_cliqueIncidenceGraph G u v]
  constructor
  · rintro ⟨hne, t, ht, hut, hvt⟩
    refine ⟨hne, e.toGraphIso t, ?_, e.toGraphIso.map_rel_iff.mpr hut,
      e.toGraphIso.map_rel_iff.mpr hvt⟩
    rw [e.map_part, ht]
  · rintro ⟨hne, t, ht, hut, hvt⟩
    refine ⟨hne, e.toGraphIso.symm t, ?_,
      e.toGraphIso.map_rel_iff.mp (by simpa using hut),
      e.toGraphIso.map_rel_iff.mp (by simpa using hvt)⟩
    have hp := e.map_part (e.toGraphIso.symm t)
    simpa [ht] using hp.symm

/-- Every stage `cleanFactorSeries G n` faithfully encodes `G`: projecting `n` times produces a
`2`-partite graph `M` with an embedding `f : V → (iterProject n (cleanFactorSeries G n)).1`
into level `0` of `M` such that `G.Adj u v` holds iff `u ≠ v` and `f u`, `f v` share a common
neighbor at level `1` of `M` (`Multipartis.tex:293-294`). -/
theorem cleanFactorSeries_iterProject_encodes_graph (G : SimpleGraph V) (n : ℕ) :
    ∃ f : V → (iterProject n (cleanFactorSeries G n)).1,
      Function.Injective f ∧
      (∀ v : V, (iterProject n (cleanFactorSeries G n)).2.part (f v) = 0) ∧
      ∀ u v : V, G.Adj u v ↔
        u ≠ v ∧ ∃ t : (iterProject n (cleanFactorSeries G n)).1,
          (iterProject n (cleanFactorSeries G n)).2.part t = 1 ∧
          (iterProject n (cleanFactorSeries G n)).2.graph.Adj (f u) t ∧
          (iterProject n (cleanFactorSeries G n)).2.graph.Adj (f v) t := by
  obtain ⟨e⟩ := cleanFactorSeries_iterProject_iso G n
  refine ⟨fun v ↦ e.toGraphIso (Sum.inl v), e.toGraphIso.injective.comp Sum.inl_injective,
    fun v ↦ (e.map_part (Sum.inl v)).trans (cliqueIncidenceGraph_part_inl G v),
    fun u v ↦ adj_iff_exists_common_neighbor_of_iso_cliqueIncidenceGraph e u v⟩

/-- Every stage `weakFactorSeries G n` faithfully encodes `G`: projecting `n` times produces a
`2`-partite graph `M` with an embedding `f : V → (iterProject n (weakFactorSeries G n)).1`
into level `0` of `M` such that `G.Adj u v` holds iff `u ≠ v` and `f u`, `f v` share a common
neighbor at level `1` of `M` (`Multipartis.tex:293-294`). -/
theorem weakFactorSeries_iterProject_encodes_graph (G : SimpleGraph V) (n : ℕ) :
    ∃ f : V → (iterProject n (weakFactorSeries G n)).1,
      Function.Injective f ∧
      (∀ v : V, (iterProject n (weakFactorSeries G n)).2.part (f v) = 0) ∧
      ∀ u v : V, G.Adj u v ↔
        u ≠ v ∧ ∃ t : (iterProject n (weakFactorSeries G n)).1,
          (iterProject n (weakFactorSeries G n)).2.part t = 1 ∧
          (iterProject n (weakFactorSeries G n)).2.graph.Adj (f u) t ∧
          (iterProject n (weakFactorSeries G n)).2.graph.Adj (f v) t := by
  obtain ⟨e⟩ := weakFactorSeries_iterProject_iso G n
  refine ⟨fun v ↦ e.toGraphIso (Sum.inl v), e.toGraphIso.injective.comp Sum.inl_injective,
    fun v ↦ (e.map_part (Sum.inl v)).trans (cliqueIncidenceGraph_part_inl G v),
    fun u v ↦ adj_iff_exists_common_neighbor_of_iso_cliqueIncidenceGraph e u v⟩

end IteratedProjection

end Papers.arxiv_2103_04447

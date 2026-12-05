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

public import Papers.arxiv_2103_04447.Multipartite
public import Papers.arxiv_2103_04447.CliqueLattice
public import PaperLib.Combinatorics.Domination.Biclique
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Weak Factor Series, Regular Factor Graph, and Non-Termination Counterexample

This module formalizes Sections 2 and 3 of Latapy, Phan, Crespelle, and Nguyen, *Termination of
Multipartite Graph Series Arising from Complex Network Modelling* (`arXiv:2103.04447v1`):

1. **Weak factor candidate family `V_k^•` (`MultipartiteGraph.weakFactorSet`)** and
   **weak factor graph `G^•` (`MultipartiteGraph.weakFactorGraph`)**:
   all sets `{x_1, ..., x_l} ∪ ⋂_{i=1}^l N(x_i)` with `x_1, ..., x_l ∈ V_{k-1}`, `l ≥ 2`, and
   `|⋂_{i=1}^l N(x_i)| ≥ 2`, each forming a biclique (`SimpleGraph.IsBiclique` and
   `SimpleGraph.IsBicliqueSet`) in `M.graph.between V_k V_kᶜ`.
2. **Weak factor series `WFS(G) = (G_i)_{i ≥ 1}` (`weakFactorSeries`)**:
   `G_1 = B(G)` and `G_{i+1} = G_i^•`, together with `IsFiniteWeakFactorSeries` (termination
   iff some step `G_i` is not effective, i.e., `V_{i+1}` becomes empty).
3. **Factor candidate family `V_k^∘` (`MultipartiteGraph.factorSet`)** and
   **factor graph `G^∘` (`MultipartiteGraph.factorGraph`)**:
   sets `X ∈ V_k^•` satisfying `|⋂_{y ∈ X ∩ V_{k-1}} N_{k-2}(y)| ≥ 2`.
4. **Infinite weak factor series counterexample (`wheel4Graph`) and finite witness
   (`twoTrianglesGraph`)**:
   - formal proof that the 4-wheel graph `W_4` on 5 vertices (where hub vertex `0` is joined to all
     4 maximal cliques of `C_4` plus hub) has an infinite weak factor series: at every step
     `i ≥ 1`, level `i` contains 4 vertices, the hub `0` is adjacent to all 4 of them, and pairs of
     vertices at level `i` share `{0}` plus a vertex at level `i - 1`, forcing `weakFactorSet` to
     produce 4 new vertices at level `i + 1` forever;
   - formal proof that the diamond graph `twoTrianglesGraph` (two triangles sharing an edge) has an
     effective step `0` producing a single level-`2` vertex and terminates at step `1`
     (`twoTrianglesGraph_step0_effective`, `twoTriangles_isFiniteWeakFactorSeries`).
5. **Projectability** of `weakFactorSet` and `factorSet` on multipartite graphs satisfying the
   lower-level biclique invariant.

## Main declarations

- `MultipartiteGraph.weakFactorSet`,
  `MultipartiteGraph.weakFactorGraph`,
  `MultipartiteGraph.weakFactorSet_isBiclique`,
  `MultipartiteGraph.weakFactorSet_isBicliqueSet`,
  `MultipartiteGraph.weakFactorSet_isBiclique_bipartite`,
  `MultipartiteGraph.weakFactorSet_isBicliqueSet_bipartite`
- `weakFactorSeriesVertex`, `weakFactorSeries`,
  `IsFiniteWeakFactorSeries`
- `MultipartiteGraph.factorSet`, `MultipartiteGraph.factorGraph`
- `wheel4Graph`, `wheel4Graph_infinite_weakFactorSeries`
- `twoTrianglesGraph`, `twoTrianglesGraph_step0_effective`,
  `twoTriangles_isFiniteWeakFactorSeries`

## Source correspondence

Corresponds to `Multipartis.tex` (Sections 2 and 3,
`arXiv:2103.04447v1`):
- `weakFactorSet`, `weakFactorGraph`: `\label{weakfactor}` ($V^\bullet_k$ and $G^\bullet$).
- `weakFactorSeries`, `IsFiniteWeakFactorSeries`: $\mathcal{WFS}(G)$ and finiteness.
- `twoTrianglesGraph`, `twoTrianglesGraph_step0_effective`,
  `twoTriangles_isFiniteWeakFactorSeries`: non-trivial terminating witness for $\mathcal{WFS}(G)$
  (Section 2, `\label{fig-multipartite}`).
- `wheel4Graph_infinite_weakFactorSeries`: counterexample from `\label{fig-infinite}`
  (non-terminating weak factor series).
- `factorSet`, `factorGraph`: `\label{factor}` ($V^\circ_k$ and $G^\circ$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

namespace MultipartiteGraph

section WeakAndRegularFactor

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The weak factor candidate family `V_k^•` for a `(k + 1)`-partite graph `M`:
sets `S ∪ ⋂_{x ∈ S} N(x)` where `S ⊆ V_k` has cardinality at least `2` and the common
neighborhood `⋂_{x ∈ S} N(x)` has cardinality at least `2`. -/
noncomputable def weakFactorSet (M : MultipartiteGraph (k + 1) V) : Finset (Finset V) := by
  classical
  exact ((M.level (Fin.last k)).powerset.filter fun S ↦ 2 ≤ S.card).image (fun S ↦
    S ∪ S.inf M.neighbors) |>.filter fun X ↦ 2 ≤ (X \ M.level (Fin.last k)).card

/-- Helper characterization: `S.inf M.neighbors` (with `S.Nonempty`) is the intersection of
`M.neighbors x` for `x ∈ S`. -/
theorem mem_inf_neighbors_iff {M : MultipartiteGraph (k + 1) V} {S : Finset V}
    (hS : S.Nonempty) {v : V} :
    v ∈ S.inf M.neighbors ↔ ∀ x ∈ S, M.graph.Adj x v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · simp only [Finset.inf_insert, Finset.mem_inter, Finset.mem_insert, forall_eq_or_imp,
        mem_neighbors_iff]
      exact and_congr_right fun _ ↦ ih hT
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      simp

/-- Every `X ∈ M.weakFactorSet` decomposes cleanly into `S = X ∩ V_k` and `I = X \ V_k`,
where `I` is the common neighborhood of `S`. -/
theorem mem_weakFactorSet_iff (M : MultipartiteGraph (k + 1) V) {X : Finset V} :
    X ∈ M.weakFactorSet ↔
      ∃ S ⊆ M.level (Fin.last k), 2 ≤ S.card ∧ 2 ≤ (S.inf M.neighbors).card ∧
        X = S ∪ S.inf M.neighbors := by
  classical
  simp only [weakFactorSet, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨S, ⟨hSsub, hS2⟩, rfl⟩, hdiff⟩
    refine ⟨S, hSsub, hS2, ?_, rfl⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hdisj : Disjoint (S.inf M.neighbors) (M.level (Fin.last k)) := by
      rw [Finset.disjoint_left]
      intro v hv hvL
      obtain ⟨x, hxS⟩ := hSne
      have hadj : M.graph.Adj x v := (mem_inf_neighbors_iff ⟨x, hxS⟩).mp hv x hxS
      exact M.part_ne_of_adj hadj
        ((mem_level_iff M).mp (hSsub hxS) |>.trans ((mem_level_iff M).mp hvL).symm)
    have hsdiff : (S ∪ S.inf M.neighbors) \ M.level (Fin.last k) = S.inf M.neighbors := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hnot⟩
        · exact absurd (hSsub h) hnot
        · exact h
      · intro h
        exact ⟨Or.inr h, Finset.disjoint_left.mp hdisj h⟩
    rwa [hsdiff] at hdiff
  · rintro ⟨S, hSsub, hS2, hI2, rfl⟩
    refine ⟨⟨S, ⟨hSsub, hS2⟩, rfl⟩, ?_⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hdisj : Disjoint (S.inf M.neighbors) (M.level (Fin.last k)) := by
      rw [Finset.disjoint_left]
      intro v hv hvL
      obtain ⟨x, hxS⟩ := hSne
      have hadj : M.graph.Adj x v := (mem_inf_neighbors_iff ⟨x, hxS⟩).mp hv x hxS
      exact M.part_ne_of_adj hadj
        ((mem_level_iff M).mp (hSsub hxS) |>.trans ((mem_level_iff M).mp hvL).symm)
    have hsdiff : (S ∪ S.inf M.neighbors) \ M.level (Fin.last k) = S.inf M.neighbors := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hnot⟩
        · exact absurd (hSsub h) hnot
        · exact h
      · intro h
        exact ⟨Or.inr h, Finset.disjoint_left.mp hdisj h⟩
    rwa [hsdiff]

/-- For `X ∈ M.weakFactorSet` written as `S ∪ S.inf M.neighbors` with `S ⊆ V_k`,
`X ∩ V_k = S` and `X \ V_k = S.inf M.neighbors`. -/
theorem weakFactorSet_inter_level_last {M : MultipartiteGraph (k + 1) V} {S : Finset V}
    (hS : S ⊆ M.level (Fin.last k)) (hSne : S.Nonempty) :
    (S ∪ S.inf M.neighbors) ∩ M.level (Fin.last k) = S := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hv | hv, hvL⟩
    · exact hv
    · obtain ⟨x, hxS⟩ := hSne
      have hadj := (mem_inf_neighbors_iff ⟨x, hxS⟩).mp hv x hxS
      exact absurd ((mem_level_iff M).mp (hS hxS) |>.trans ((mem_level_iff M).mp hvL).symm)
        (M.part_ne_of_adj hadj)
  · intro hv
    exact ⟨Or.inl hv, hS hv⟩

/-- The **weak factor graph** `M^•` is the factorisation of `M` with respect to
`M.weakFactorSet`. -/
noncomputable def weakFactorGraph (M : MultipartiteGraph (k + 1) V) :
    MultipartiteGraph (k + 2) (FactoriseVertex V M.weakFactorSet) :=
  M.factorise M.weakFactorSet

/-- The factor candidate family `V_k^∘` for a `(k + 2)`-partite graph `M`:
elements `X ∈ M.weakFactorSet` whose upper vertices `X ∩ V_{k+1}` share at least `2` common
neighbors at level `k`. -/
noncomputable def factorSet (M : MultipartiteGraph (k + 2) V) : Finset (Finset V) := by
  classical
  exact M.weakFactorSet.filter fun X ↦
    2 ≤ (((X ∩ M.level (Fin.last (k + 1))).inf M.neighbors) ∩
      M.level (⟨k, by omega⟩ : Fin (k + 2))).card

/-- Characterization of membership in `M.factorSet`: `X ∈ V_{k+2}^∘` iff `X ∈ V_{k+2}^•` and
`|⋂_{y ∈ X ∩ V_{k+1}} N_k(y)| ≥ 2`. -/
theorem mem_factorSet_iff (M : MultipartiteGraph (k + 2) V) {X : Finset V} :
    X ∈ M.factorSet ↔
      X ∈ M.weakFactorSet ∧
        2 ≤ ((X \ M.level (Fin.last (k + 1))) ∩
          M.level (⟨k, by omega⟩ : Fin (k + 2))).card := by
  classical
  simp only [factorSet, Finset.mem_filter]
  refine and_congr_right fun hX ↦ ?_
  obtain ⟨S, hSsub, hS2, _, hXeq⟩ := (M.mem_weakFactorSet_iff).mp hX
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  subst hXeq
  rw [weakFactorSet_inter_level_last hSsub hSne]
  have hsdiff : (S ∪ S.inf M.neighbors) \ M.level (Fin.last (k + 1)) = S.inf M.neighbors := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hnot⟩
      · exact absurd (hSsub h) hnot
      · exact h
    · intro h
      obtain ⟨x, hxS⟩ := hSne
      have hadj := (mem_inf_neighbors_iff ⟨x, hxS⟩).mp h x hxS
      refine ⟨Or.inr h, fun hvL ↦ M.part_ne_of_adj hadj ?_⟩
      exact (mem_level_iff M).mp (hSsub hxS) |>.trans ((mem_level_iff M).mp hvL).symm
  rw [hsdiff]

/-- Every element of `M.factorSet` lies in `M.weakFactorSet`. -/
theorem factorSet_subset_weakFactorSet (M : MultipartiteGraph (k + 2) V) :
    M.factorSet ⊆ M.weakFactorSet :=
  Finset.filter_subset _ _

/-- The **factor graph** `M^∘` is the factorisation of `M` with respect to
`M.factorSet`. -/
noncomputable def factorGraph (M : MultipartiteGraph (k + 2) V) :
    MultipartiteGraph (k + 3) (FactoriseVertex V M.factorSet) :=
  M.factorise M.factorSet

/-- Every `X ∈ M.weakFactorSet` forms a biclique between `X ∩ V_k` and `X \ V_k`; hence if no
distinct lower-level vertices in `X \ V_k` are missing edges in `M`, then `weakFactorSet` is
projectable. -/
theorem isProjectableFamily_of_lower_adj (M : MultipartiteGraph (k + 1) V)
    {F : Finset (Finset V)} (hFsub : F ⊆ M.weakFactorSet)
    (hLower : ∀ X ∈ maximalElements F, ∀ u ∈ X, ∀ v ∈ X,
      M.part u ≠ Fin.last k → M.part v ≠ Fin.last k → M.part u ≠ M.part v → M.graph.Adj u v) :
    M.IsProjectableFamily F := by
  intro X hXmax u huX v hvX huv
  have hXF : X ∈ M.weakFactorSet := hFsub (maximalElements_subset F hXmax)
  obtain ⟨S, hSsub, hS2, _, hXeq⟩ := (M.mem_weakFactorSet_iff).mp hXF
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  subst hXeq
  by_cases hu : M.part u = Fin.last k
  · by_cases hv : M.part v = Fin.last k
    · exact absurd (hu.trans hv.symm) huv
    · have huS : u ∈ S := by
        rcases Finset.mem_union.mp huX with huS | huI
        · exact huS
        · obtain ⟨x, hxS⟩ := hSne
          have hadj := (mem_inf_neighbors_iff ⟨x, hxS⟩).mp huI x hxS
          exact absurd ((mem_level_iff M).mp (hSsub hxS) |>.trans hu.symm)
            (M.part_ne_of_adj hadj)
      have hvI : v ∈ S.inf M.neighbors := by
        rcases Finset.mem_union.mp hvX with hvS | hvI
        · exact absurd ((mem_level_iff M).mp (hSsub hvS)) hv
        · exact hvI
      exact (mem_inf_neighbors_iff hSne).mp hvI u huS
  · by_cases hv : M.part v = Fin.last k
    · have hvS : v ∈ S := by
        rcases Finset.mem_union.mp hvX with hvS | hvI
        · exact hvS
        · obtain ⟨x, hxS⟩ := hSne
          have hadj := (mem_inf_neighbors_iff ⟨x, hxS⟩).mp hvI x hxS
          exact absurd ((mem_level_iff M).mp (hSsub hxS) |>.trans hv.symm)
            (M.part_ne_of_adj hadj)
      have huI : u ∈ S.inf M.neighbors := by
        rcases Finset.mem_union.mp huX with huS | huI
        · exact absurd ((mem_level_iff M).mp (hSsub huS)) hu
        · exact huI
      exact M.graph.symm.symm _ _ ((mem_inf_neighbors_iff hSne).mp huI v hvS)
    · exact hLower (S ∪ S.inf M.neighbors) hXmax u huX v hvX hu hv huv

/-- Every `X ∈ M.weakFactorSet` forms a biclique (`SimpleGraph.IsBiclique`) with bipartition
`(X ∩ V_k, X \ V_k)` in the bipartite graph `M.graph.between V_k V_kᶜ` between the upper level
`V_k` and the lower levels `V \ V_k` of `M`. -/
theorem weakFactorSet_isBiclique (M : MultipartiteGraph (k + 1) V) {X : Finset V}
    (hX : X ∈ M.weakFactorSet) :
    (M.graph.between (M.level (Fin.last k) : Set V) (M.level (Fin.last k) : Set V)ᶜ).IsBiclique
      ((X ∩ M.level (Fin.last k) : Finset V) : Set V)
      ((X \ M.level (Fin.last k) : Finset V) : Set V) := by
  obtain ⟨S, hSsub, hS2, hI2, rfl⟩ := (M.mem_weakFactorSet_iff).mp hX
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hIne : (S.inf M.neighbors).Nonempty := Finset.card_pos.mp (by omega)
  have hInotL : ∀ {v : V}, v ∈ S.inf M.neighbors → v ∉ M.level (Fin.last k) := by
    intro v hv hvL
    obtain ⟨x, hxS⟩ := hSne
    have hadj := (mem_inf_neighbors_iff ⟨x, hxS⟩).mp hv x hxS
    exact M.part_ne_of_adj hadj
      ((mem_level_iff M).mp (hSsub hxS) |>.trans ((mem_level_iff M).mp hvL).symm)
  have hsdiff : (S ∪ S.inf M.neighbors) \ M.level (Fin.last k) = S.inf M.neighbors := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hnot⟩
      · exact absurd (hSsub h) hnot
      · exact h
    · intro h
      exact ⟨Or.inr h, hInotL h⟩
  rw [weakFactorSet_inter_level_last hSsub hSne, hsdiff, SimpleGraph.isBiclique_iff]
  refine ⟨Finset.coe_nonempty.mpr hSne, Finset.coe_nonempty.mpr hIne, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro u huS huI
    exact hInotL huI (hSsub huS)
  · intro a ha b hb _ hadj
    rw [SimpleGraph.between_adj] at hadj
    rcases hadj.2 with ⟨_, hbn⟩ | ⟨han, _⟩
    · exact hbn (hSsub hb)
    · exact han (hSsub ha)
  · intro a ha b hb _ hadj
    rw [SimpleGraph.between_adj] at hadj
    rcases hadj.2 with ⟨haL, _⟩ | ⟨_, hbL⟩
    · exact hInotL ha haL
    · exact hInotL hb hbL
  · intro a ha b hb
    rw [SimpleGraph.between_adj]
    exact ⟨(mem_inf_neighbors_iff hSne).mp hb a ha, Or.inl ⟨hSsub ha, hInotL hb⟩⟩

/-- Every `X ∈ M.weakFactorSet` is a biclique vertex set (`SimpleGraph.IsBicliqueSet`) in the
bipartite graph `M.graph.between V_k V_kᶜ` between the upper level `V_k` and the lower levels
`V \ V_k` of `M`. -/
theorem weakFactorSet_isBicliqueSet (M : MultipartiteGraph (k + 1) V) {X : Finset V}
    (hX : X ∈ M.weakFactorSet) :
    (M.graph.between (M.level (Fin.last k) : Set V)
      (M.level (Fin.last k) : Set V)ᶜ).IsBicliqueSet (X : Set V) := by
  have h := (M.weakFactorSet_isBiclique hX).isBicliqueSet
  have hunion :
      ((X ∩ M.level (Fin.last k) : Finset V) : Set V) ∪
        ((X \ M.level (Fin.last k) : Finset V) : Set V) = (X : Set V) := by
    rw [← Finset.coe_union]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rwa [hunion] at h

/-- On any `2`-partite graph `M`, every `X ∈ M.weakFactorSet` forms a biclique
(`SimpleGraph.IsBiclique`) directly in `M.graph` with bipartition `(X ∩ V_1, X \ V_1)`. -/
theorem weakFactorSet_isBiclique_bipartite (M : MultipartiteGraph 2 V) {X : Finset V}
    (hX : X ∈ M.weakFactorSet) :
    M.graph.IsBiclique
      ((X ∩ M.level (Fin.last 1) : Finset V) : Set V)
      ((X \ M.level (Fin.last 1) : Finset V) : Set V) := by
  have hbetween :
      M.graph.between (M.level (Fin.last 1) : Set V) (M.level (Fin.last 1) : Set V)ᶜ =
        M.graph := by
    ext u v
    rw [SimpleGraph.between_adj]
    refine ⟨And.left, fun hadj ↦ ⟨hadj, ?_⟩⟩
    have hne := M.part_ne_of_adj hadj
    simp only [Finset.mem_coe, mem_level_iff, Set.mem_compl_iff]
    omega
  have h := M.weakFactorSet_isBiclique hX
  rwa [hbetween] at h

/-- On any `2`-partite graph `M`, every `X ∈ M.weakFactorSet` is a biclique vertex set
(`SimpleGraph.IsBicliqueSet`) directly in `M.graph`. -/
theorem weakFactorSet_isBicliqueSet_bipartite (M : MultipartiteGraph 2 V) {X : Finset V}
    (hX : X ∈ M.weakFactorSet) :
    M.graph.IsBicliqueSet (X : Set V) := by
  have h := (M.weakFactorSet_isBiclique_bipartite hX).isBicliqueSet
  have hunion :
      ((X ∩ M.level (Fin.last 1) : Finset V) : Set V) ∪
        ((X \ M.level (Fin.last 1) : Finset V) : Set V) = (X : Set V) := by
    rw [← Finset.coe_union]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rwa [hunion] at h

/-- On any `2`-partite graph (in particular `B(G)`), every family `F ⊆ weakFactorSet` is
automatically projectable because there is only one lower level (`0`). -/
theorem isProjectableFamily_bipartite (M : MultipartiteGraph 2 V) {F : Finset (Finset V)}
    (hFsub : F ⊆ M.weakFactorSet) :
    M.IsProjectableFamily F := by
  refine isProjectableFamily_of_lower_adj M hFsub fun _ _ u _ v _ hu hv huv ↦ ?_
  exfalso
  have hu0 : M.part u = 0 := Fin.ext (by omega)
  have hv0 : M.part v = 0 := Fin.ext (by omega)
  exact huv (hu0.trans hv0.symm)

end WeakAndRegularFactor

end MultipartiteGraph

/-! ### 2. The Weak Factor Series `WFS(G)` -/

section WeakFactorSeries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Dependent step pair `(Vertex_n, M_n)` for the weak factor series `WFS(G)`:
`n = 0` corresponds to `G_1 = B(G)` (a `2`-partite graph), and `n + 1` applies `weakFactorGraph`. -/
noncomputable def weakFactorSeriesPair (G : SimpleGraph V) :
    (n : ℕ) → Σ W : Type _, Σ (_ : Fintype W) (_ : DecidableEq W),
      MultipartiteGraph (n + 2) W
  | 0 => ⟨CliqueIncidenceVertex G, inferInstance, inferInstance, cliqueIncidenceGraph G⟩
  | n + 1 =>
    let ⟨W, instF, instD, M⟩ := weakFactorSeriesPair G n
    let _ := instF
    let _ := instD
    ⟨MultipartiteGraph.FactoriseVertex W M.weakFactorSet, inferInstance, inferInstance,
      M.weakFactorGraph⟩

/-- Vertex type at step `n` of `WFS(G)` (`n = 0` gives `G_1 = B(G)`). -/
abbrev weakFactorSeriesVertex (G : SimpleGraph V) (n : ℕ) : Type _ :=
  (weakFactorSeriesPair G n).1

/-- Fintype instance on `weakFactorSeriesVertex`. -/
noncomputable instance instFintypeWeakFactorSeriesVertex (G : SimpleGraph V) (n : ℕ) :
    Fintype (weakFactorSeriesVertex G n) :=
  (weakFactorSeriesPair G n).2.1

/-- DecidableEq instance on `weakFactorSeriesVertex`. -/
noncomputable instance instDecidableEqWeakFactorSeriesVertex (G : SimpleGraph V) (n : ℕ) :
    DecidableEq (weakFactorSeriesVertex G n) :=
  (weakFactorSeriesPair G n).2.2.1

/-- The `(n + 2)`-partite graph `G_{n + 1}` in the weak factor series `WFS(G)`,
where `weakFactorSeries G 0 = cliqueIncidenceGraph G`. -/
noncomputable def weakFactorSeries (G : SimpleGraph V) (n : ℕ) :
    MultipartiteGraph (n + 2) (weakFactorSeriesVertex G n) :=
  (weakFactorSeriesPair G n).2.2.2

/-- The weak factor series `WFS(G)` is *finite* (terminates) if at some step `n`, the weak
factorisation step `V_{n+2}^•` is not effective. -/
def IsFiniteWeakFactorSeries (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, ¬MultipartiteGraph.IsEffective (weakFactorSeries G n).weakFactorSet

/-- Definitional expansion of `IsFiniteWeakFactorSeries`. -/
lemma isFiniteWeakFactorSeries_def (G : SimpleGraph V) :
    IsFiniteWeakFactorSeries G =
      (∃ n : ℕ, ¬MultipartiteGraph.IsEffective (weakFactorSeries G n).weakFactorSet) := rfl

end WeakFactorSeries

/-! ### 3. Non-Termination Counterexample: The 4-Wheel Graph `W_4` (`\label{fig-infinite}`) -/

section Counterexample

/-- The 4-wheel graph `W_4` on `Fin 5`: vertex `0` is the central hub
`e` adjacent to all four rim vertices `1, 2, 3, 4`, and the rim forms the 4-cycle `1-2-3-4-1`.
Its four maximal cliques are the triangles `{0,1,2}`, `{0,2,3}`, `{0,3,4}`, `{0,4,1}`. -/
def wheel4Adj (u v : Fin 5) : Prop :=
  (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 4)) ∨ (v = 1 ∧ (u = 2 ∨ u = 4)) ∨
    (u = 3 ∧ (v = 2 ∨ v = 4)) ∨ (v = 3 ∧ (u = 2 ∨ u = 4))

/-- Decidability of `wheel4Adj`. -/
private instance instDecidableRelWheel4Adj : DecidableRel wheel4Adj := by
  intro u v
  unfold wheel4Adj
  infer_instance

/-- The 4-wheel graph `W_4` on `Fin 5`. -/
def wheel4Graph : SimpleGraph (Fin 5) where
  Adj := wheel4Adj
  symm := ⟨by
    intro u v h
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  loopless := ⟨by
    intro u h
    fin_cases u <;> simp [wheel4Adj] at h⟩

/-- The four maximal cliques of `wheel4Graph`, indexed by `i : Fin 4`: `{0, i + 1, (i + 1) + 1}`
on rim `{1, 2, 3, 4}`. -/
def wheel4Clique (i : Fin 4) : Finset (Fin 5) :=
  {0, ⟨i.val + 1, by omega⟩, ⟨(i.val + 1) % 4 + 1, by omega⟩}

/-- Explicit edge check in `wheel4Graph` for each `wheel4Clique i`. -/
lemma wheel4Clique_isClique (i : Fin 4) :
    wheel4Graph.IsClique (wheel4Clique i : Set (Fin 5)) := by
  intro x hx y hy hxy
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    simp_all [wheel4Clique, wheel4Graph, wheel4Adj]

/-- Each `wheel4Clique i` is an inclusion-maximal clique of `wheel4Graph`. -/
lemma wheel4Clique_mem_maximalCliquesFinset (i : Fin 4) :
    wheel4Clique i ∈ wheel4Graph.maximalCliquesFinset := by
  rw [SimpleGraph.mem_maximalCliquesFinset_iff,
    SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
  refine ⟨wheel4Clique_isClique i, fun x hx ↦ ?_⟩
  fin_cases i <;> fin_cases x <;> dsimp only at hx
  · exact absurd (by decide : (0 : Fin 5) ∈ wheel4Clique 0) hx
  · exact absurd (by decide : (1 : Fin 5) ∈ wheel4Clique 0) hx
  · exact absurd (by decide : (2 : Fin 5) ∈ wheel4Clique 0) hx
  · exact ⟨1, by decide, by simp [wheel4Graph, wheel4Adj]⟩
  · exact ⟨2, by decide, by simp [wheel4Graph, wheel4Adj]⟩
  · exact absurd (by decide : (0 : Fin 5) ∈ wheel4Clique 1) hx
  · exact ⟨3, by decide, by simp [wheel4Graph, wheel4Adj]⟩
  · exact absurd (by decide : (2 : Fin 5) ∈ wheel4Clique 1) hx
  · exact absurd (by decide : (3 : Fin 5) ∈ wheel4Clique 1) hx
  · exact ⟨2, by decide, by simp [wheel4Graph, wheel4Adj]⟩
  · exact absurd (by decide : (0 : Fin 5) ∈ wheel4Clique 2) hx
  · exact ⟨3, by decide, by simp [wheel4Graph, wheel4Adj]⟩
  · exact ⟨4, by decide, by simp [wheel4Graph, wheel4Adj]⟩
  · exact absurd (by decide : (3 : Fin 5) ∈ wheel4Clique 2) hx
  · exact absurd (by decide : (4 : Fin 5) ∈ wheel4Clique 2) hx
  · exact absurd (by decide : (0 : Fin 5) ∈ wheel4Clique 3) hx
  · exact absurd (by decide : (1 : Fin 5) ∈ wheel4Clique 3) hx
  · exact ⟨4, by decide, by simp [wheel4Graph, wheel4Adj]⟩
  · exact ⟨1, by decide, by simp [wheel4Graph, wheel4Adj]⟩
  · exact absurd (by decide : (4 : Fin 5) ∈ wheel4Clique 3) hx

/-- Every maximal clique of `wheel4Graph` is one of `wheel4Clique i` (`i : Fin 4`). -/
lemma mem_maximalCliquesFinset_wheel4Graph_iff (C : Finset (Fin 5)) :
    C ∈ wheel4Graph.maximalCliquesFinset ↔ ∃ i : Fin 4, C = wheel4Clique i := by
  constructor
  · intro hC
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj] at hC
    have h0 : (0 : Fin 5) ∈ C := by
      by_contra h0
      obtain ⟨y, _, hn⟩ := hC.2 0 h0
      exact hn (Or.inl ⟨rfl, by rintro rfl; exact h0 ‹_›⟩)
    by_cases h1 : (1 : Fin 5) ∈ C
    · by_cases h2 : (2 : Fin 5) ∈ C
      · refine ⟨0, Finset.Subset.antisymm ?_ ?_⟩
        · intro x hx
          fin_cases x
          · simp [wheel4Clique]
          · simp [wheel4Clique]
          · simp [wheel4Clique]
          · exfalso; have h := hC.1 h1 hx (by decide); simp [wheel4Graph, wheel4Adj] at h
          · exfalso; have h := hC.1 h2 hx (by decide); simp [wheel4Graph, wheel4Adj] at h
        · intro x hx
          fin_cases x <;> simp_all [wheel4Clique]
      · by_cases h4 : (4 : Fin 5) ∈ C
        · refine ⟨3, Finset.Subset.antisymm ?_ ?_⟩
          · intro x hx
            fin_cases x
            · simp [wheel4Clique]
            · simp [wheel4Clique]
            · exact absurd hx h2
            · exfalso; have h := hC.1 h1 hx (by decide); simp [wheel4Graph, wheel4Adj] at h
            · simp [wheel4Clique]
          · intro x hx
            fin_cases x <;> simp_all [wheel4Clique]
        · exfalso
          obtain ⟨y, hy, hn⟩ := hC.2 2 h2
          fin_cases y
          · exact hn (Or.inr (Or.inl ⟨rfl, by decide⟩))
          · exact hn (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
          · exact h2 hy
          · exact hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))))
          · exact h4 hy
    · by_cases h2 : (2 : Fin 5) ∈ C
      · by_cases h3 : (3 : Fin 5) ∈ C
        · refine ⟨1, Finset.Subset.antisymm ?_ ?_⟩
          · intro x hx
            fin_cases x
            · simp [wheel4Clique]
            · exact absurd hx h1
            · simp [wheel4Clique]
            · simp [wheel4Clique]
            · exfalso; have h := hC.1 h2 hx (by decide); simp [wheel4Graph, wheel4Adj] at h
          · intro x hx
            fin_cases x <;> simp_all [wheel4Clique]
        · exfalso
          obtain ⟨y, hy, hn⟩ := hC.2 1 h1
          fin_cases y
          · exact hn (Or.inr (Or.inl ⟨rfl, by decide⟩))
          · exact h1 hy
          · exact hn (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
          · exact h3 hy
          · exact hn (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
      · by_cases h3 : (3 : Fin 5) ∈ C
        · by_cases h4 : (4 : Fin 5) ∈ C
          · refine ⟨2, Finset.Subset.antisymm ?_ ?_⟩
            · intro x hx
              fin_cases x
              · simp [wheel4Clique]
              · exact absurd hx h1
              · exact absurd hx h2
              · simp [wheel4Clique]
              · simp [wheel4Clique]
            · intro x hx
              fin_cases x <;> simp_all [wheel4Clique]
          · exfalso
            obtain ⟨y, hy, hn⟩ := hC.2 2 h2
            fin_cases y
            · exact hn (Or.inr (Or.inl ⟨rfl, by decide⟩))
            · exact h1 hy
            · exact h2 hy
            · exact hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))))
            · exact h4 hy
        · exfalso
          obtain ⟨y, hy, hn⟩ := hC.2 2 h2
          fin_cases y
          · exact hn (Or.inr (Or.inl ⟨rfl, by decide⟩))
          · exact h1 hy
          · exact h2 hy
          · exact h3 hy
          · by_cases h4 : (4 : Fin 5) ∈ C
            · obtain ⟨z, hz, hnz⟩ := hC.2 1 h1
              fin_cases z
              · exact hnz (Or.inr (Or.inl ⟨rfl, by decide⟩))
              · exact h1 hz
              · exact h2 hz
              · exact h3 hz
              · exact hnz (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
            · exact h4 hy
  · rintro ⟨i, rfl⟩
    exact wheel4Clique_mem_maximalCliquesFinset i

/-- At step `n`, `wheel4Hub n` is the hub vertex `0` embedded into `weakFactorSeriesVertex`. -/
private noncomputable def wheel4Hub : (n : ℕ) → weakFactorSeriesVertex wheel4Graph n
  | 0 => Sum.inl 0
  | n + 1 => Sum.inl (wheel4Hub n)

/-- Inductive state data at step `n` of `WFS(wheel4Graph)`:
- `upper : Fin 4 → weakFactorSeriesVertex wheel4Graph n` lists the 4 upper-level vertices;
- `shared : Fin 4 → weakFactorSeriesVertex wheel4Graph n` lists the 4 non-hub common neighbors
  (`shared i` is shared by `upper i` and `upper (i + 1)`). -/
private structure Wheel4Invariant (n : ℕ) where
  /-- The four vertices at the upper level `n + 1`. -/
  upper : Fin 4 → weakFactorSeriesVertex wheel4Graph n
  /-- The four non-hub shared neighbors (`shared i` adjacent to `upper i` and `upper (i + 1)`). -/
  shared : Fin 4 → weakFactorSeriesVertex wheel4Graph n
  /-- `upper` is injective. -/
  upper_inj : Function.Injective upper
  /-- Every upper-level vertex is in the range of `upper`. -/
  upper_surj : ∀ v, (weakFactorSeries wheel4Graph n).part v = Fin.last (n + 1) →
    ∃ i, v = upper i
  /-- Every `upper i` lies in the upper level `n + 1`. -/
  upper_part : ∀ i, (weakFactorSeries wheel4Graph n).part (upper i) = Fin.last (n + 1)
  /-- The hub is strictly below level `n + 1`. -/
  hub_part_ne_last : (weakFactorSeries wheel4Graph n).part (wheel4Hub n) ≠ Fin.last (n + 1)
  /-- Each `shared i` is strictly below level `n + 1`. -/
  shared_part_ne_last : ∀ i,
    (weakFactorSeries wheel4Graph n).part (shared i) ≠ Fin.last (n + 1)
  /-- `shared i` is distinct from `wheel4Hub n`. -/
  shared_ne_hub : ∀ i, shared i ≠ wheel4Hub n
  /-- Every upper vertex is adjacent to the hub. -/
  adj_hub : ∀ i, (weakFactorSeries wheel4Graph n).graph.Adj (upper i) (wheel4Hub n)
  /-- Exact adjacency between `upper i` and `shared j`. -/
  adj_shared_iff : ∀ i j,
    (weakFactorSeries wheel4Graph n).graph.Adj (upper i) (shared j) ↔ (i = j ∨ i = j + 1)
  /-- Any common neighbor of two distinct upper vertices is either the hub or a shared vertex. -/
  common_neighbors_subset : ∀ i₁ i₂, i₁ ≠ i₂ →
    ∀ w, (weakFactorSeries wheel4Graph n).graph.Adj (upper i₁) w →
      (weakFactorSeries wheel4Graph n).graph.Adj (upper i₂) w →
      w = wheel4Hub n ∨ ∃ j, w = shared j ∧ (i₁ = j ∨ i₁ = j + 1) ∧ (i₂ = j ∨ i₂ = j + 1)

private lemma wheel4_adj_inr_inl_iff (v : Fin 5) (i : Fin 4) :
    (weakFactorSeries wheel4Graph 0).graph.Adj
      (Sum.inr ⟨wheel4Clique i, wheel4Clique_mem_maximalCliquesFinset i⟩ :
        CliqueIncidenceVertex wheel4Graph)
      (Sum.inl v) ↔ v ∈ wheel4Clique i :=
  Iff.rfl

/-- Base step `n = 0` (`B(wheel4Graph)`) satisfies `Wheel4Invariant 0`. -/
private noncomputable def wheel4InvariantZero : Wheel4Invariant 0 where
  upper i := (Sum.inr ⟨wheel4Clique i, wheel4Clique_mem_maximalCliquesFinset i⟩ :
    CliqueIncidenceVertex wheel4Graph)
  shared j := (Sum.inl ⟨(j.val + 1) % 4 + 1, by omega⟩ : CliqueIncidenceVertex wheel4Graph)
  upper_inj := by
    intro i₁ i₂ h
    have hcl : wheel4Clique i₁ = wheel4Clique i₂ :=
      congrArg (fun x : CliqueIncidenceVertex wheel4Graph ↦
        match x with | Sum.inl _ => ∅ | Sum.inr C => C.1) h
    fin_cases i₁ <;> fin_cases i₂ <;> revert hcl <;> decide
  upper_surj := by
    intro v hv
    change (cliqueIncidenceGraph wheel4Graph).part v = 1 at hv
    rcases v with x | C
    · exact absurd hv (by simp)
    · obtain ⟨i, hi⟩ := (mem_maximalCliquesFinset_wheel4Graph_iff C.1).mp C.2
      exact ⟨i, congrArg (Sum.inr : _ → CliqueIncidenceVertex wheel4Graph) (Subtype.ext hi)⟩
  upper_part _ := rfl
  hub_part_ne_last := by simp [wheel4Hub, weakFactorSeries, weakFactorSeriesPair]
  shared_part_ne_last j := by simp [weakFactorSeries, weakFactorSeriesPair]
  shared_ne_hub j h := by
    have hinj : (⟨(j.val + 1) % 4 + 1, by omega⟩ : Fin 5) = 0 :=
      Sum.inl.inj (h : (Sum.inl _ : CliqueIncidenceVertex wheel4Graph) = Sum.inl 0)
    fin_cases j <;> simp at hinj
  adj_hub i := by
    change (weakFactorSeries wheel4Graph 0).graph.Adj
      (Sum.inr ⟨wheel4Clique i, wheel4Clique_mem_maximalCliquesFinset i⟩ :
        CliqueIncidenceVertex wheel4Graph)
      (Sum.inl 0)
    rw [wheel4_adj_inr_inl_iff]
    fin_cases i <;> decide
  adj_shared_iff i j := by
    change (weakFactorSeries wheel4Graph 0).graph.Adj
      (Sum.inr ⟨wheel4Clique i, wheel4Clique_mem_maximalCliquesFinset i⟩ :
        CliqueIncidenceVertex wheel4Graph)
      (Sum.inl ⟨(j.val + 1) % 4 + 1, by omega⟩) ↔ i = j ∨ i = j + 1
    rw [wheel4_adj_inr_inl_iff]
    fin_cases i <;> fin_cases j <;> decide
  common_neighbors_subset i₁ i₂ hne w hw₁ hw₂ := by
    rcases w with v | C
    · change (weakFactorSeries wheel4Graph 0).graph.Adj
        (Sum.inr ⟨wheel4Clique i₁, wheel4Clique_mem_maximalCliquesFinset i₁⟩ :
          CliqueIncidenceVertex wheel4Graph) (Sum.inl v) at hw₁
      change (weakFactorSeries wheel4Graph 0).graph.Adj
        (Sum.inr ⟨wheel4Clique i₂, wheel4Clique_mem_maximalCliquesFinset i₂⟩ :
          CliqueIncidenceVertex wheel4Graph) (Sum.inl v) at hw₂
      rw [wheel4_adj_inr_inl_iff] at hw₁ hw₂
      by_cases hv0 : v = 0
      · exact Or.inl (by subst hv0; rfl)
      · right
        fin_cases v
        · exact absurd rfl hv0
        · refine ⟨3, rfl, ?_⟩; fin_cases i₁ <;> fin_cases i₂ <;> revert hne hw₁ hw₂ <;> decide
        · refine ⟨0, rfl, ?_⟩; fin_cases i₁ <;> fin_cases i₂ <;> revert hne hw₁ hw₂ <;> decide
        · refine ⟨1, rfl, ?_⟩; fin_cases i₁ <;> fin_cases i₂ <;> revert hne hw₁ hw₂ <;> decide
        · refine ⟨2, rfl, ?_⟩; fin_cases i₁ <;> fin_cases i₂ <;> revert hne hw₁ hw₂ <;> decide
    · exfalso; exact hw₁

/-- Candidate set `X_j = {upper j, upper (j + 1), wheel4Hub n, shared j}` in
`(weakFactorSeries wheel4Graph n).weakFactorSet`. -/
private noncomputable def wheel4NextCand {n : ℕ} (inv : Wheel4Invariant n) (j : Fin 4) :
    Finset (weakFactorSeriesVertex wheel4Graph n) :=
  {inv.upper j, inv.upper (j + 1)} ∪
    ({inv.upper j, inv.upper (j + 1)} : Finset _).inf (weakFactorSeries wheel4Graph n).neighbors

private lemma wheel4_inf_neighbors {n : ℕ} (inv : Wheel4Invariant n) (j : Fin 4) :
    ({inv.upper j, inv.upper (j + 1)} : Finset _).inf
        (weakFactorSeries wheel4Graph n).neighbors =
      {wheel4Hub n, inv.shared j} := by
  ext w
  have hne : ({inv.upper j, inv.upper (j + 1)} : Finset _).Nonempty := ⟨inv.upper j, by simp⟩
  rw [MultipartiteGraph.mem_inf_neighbors_iff hne]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨hw1, hw2⟩
    have hdiff : j ≠ j + 1 := by fin_cases j <;> decide
    rcases inv.common_neighbors_subset j (j + 1) hdiff w hw1 hw2 with rfl | ⟨m, rfl, hm1, hm2⟩
    · simp
    · have hm : m = j := by
        fin_cases j <;> fin_cases m <;> revert hm1 hm2 <;> decide
      subst hm
      simp
  · rintro (rfl | rfl)
    · exact ⟨inv.adj_hub j, inv.adj_hub (j + 1)⟩
    · exact ⟨(inv.adj_shared_iff j j).mpr (Or.inl rfl),
        (inv.adj_shared_iff (j + 1) j).mpr (Or.inr rfl)⟩

/-- Characterization of the maximal elements of `weakFactorSet` at step `n` of
`WFS(wheel4Graph)`. -/
private theorem wheel4_maximalElements_weakFactorSet {n : ℕ} (inv : Wheel4Invariant n)
    (X : Finset (weakFactorSeriesVertex wheel4Graph n)) :
    X ∈ MultipartiteGraph.maximalElements (weakFactorSeries wheel4Graph n).weakFactorSet ↔
      ∃ j : Fin 4, X = wheel4NextCand inv j := by
  let M := weakFactorSeries wheel4Graph n
  constructor
  · intro hXmax
    have hXF : X ∈ M.weakFactorSet := MultipartiteGraph.maximalElements_subset _ hXmax
    obtain ⟨S, hSsub, hS2, hI2, rfl⟩ := (M.mem_weakFactorSet_iff).mp hXF
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hS2
    obtain ⟨i₁, rfl⟩ := inv.upper_surj u₁ ((MultipartiteGraph.mem_level_iff M).mp (hSsub hu₁))
    obtain ⟨i₂, rfl⟩ := inv.upper_surj u₂ ((MultipartiteGraph.mem_level_iff M).mp (hSsub hu₂))
    have hi12 : i₁ ≠ i₂ := fun h ↦ hu12 (by rw [h])
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp hI2
    have hnotboth : ¬(w₁ = wheel4Hub n ∧ w₂ = wheel4Hub n) :=
      fun ⟨h1, h2⟩ ↦ hw12 (h1.trans h2.symm)
    have ex_shared : ∃ w, (w = w₁ ∨ w = w₂) ∧ w ≠ wheel4Hub n := by
      by_cases h1 : w₁ = wheel4Hub n
      · exact ⟨w₂, Or.inr rfl, fun h2 ↦ hnotboth ⟨h1, h2⟩⟩
      · exact ⟨w₁, Or.inl rfl, h1⟩
    obtain ⟨w, hw12_case, hw_ne⟩ := ex_shared
    have hw_mem : w ∈ S.inf M.neighbors := by
      rcases hw12_case with rfl | rfl <;> assumption
    have hwa1 : M.graph.Adj (inv.upper i₁) w :=
      (MultipartiteGraph.mem_inf_neighbors_iff hSne).mp hw_mem (inv.upper i₁) hu₁
    have hwa2 : M.graph.Adj (inv.upper i₂) w :=
      (MultipartiteGraph.mem_inf_neighbors_iff hSne).mp hw_mem (inv.upper i₂) hu₂
    rcases inv.common_neighbors_subset i₁ i₂ hi12 w hwa1 hwa2 with hhub | ⟨j, rfl, hj1, hj2⟩
    · exact absurd hhub hw_ne
    · have hS_eq : S = {inv.upper j, inv.upper (j + 1)} := by
        apply Finset.Subset.antisymm
        · intro u huS
          obtain ⟨i, rfl⟩ := inv.upper_surj u ((MultipartiteGraph.mem_level_iff M).mp (hSsub huS))
          have hadj : M.graph.Adj (inv.upper i) (inv.shared j) :=
            (MultipartiteGraph.mem_inf_neighbors_iff hSne).mp hw_mem (inv.upper i) huS
          rcases (inv.adj_shared_iff i j).mp hadj with rfl | rfl <;> simp
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          have hi_pair : (i₁ = j ∧ i₂ = j + 1) ∨ (i₁ = j + 1 ∧ i₂ = j) := by
            fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
              revert hi12 hj1 hj2 <;> decide
          rcases hu with rfl | rfl <;> rcases hi_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            assumption
      refine ⟨j, ?_⟩
      unfold wheel4NextCand
      rw [hS_eq]
  · rintro ⟨j, rfl⟩
    rw [MultipartiteGraph.mem_maximalElements_iff]
    have hcand_mem : wheel4NextCand inv j ∈ M.weakFactorSet := by
      rw [M.mem_weakFactorSet_iff]
      refine ⟨{inv.upper j, inv.upper (j + 1)}, ?_, ?_, ?_, rfl⟩
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;>
          exact (MultipartiteGraph.mem_level_iff M).mpr (inv.upper_part _)
      · have hne : inv.upper j ≠ inv.upper (j + 1) := by
          intro h
          have := inv.upper_inj h
          fin_cases j <;> revert this <;> decide
        rw [Finset.card_pair hne]
      · rw [wheel4_inf_neighbors inv j, Finset.card_pair (inv.shared_ne_hub j).symm]
    refine ⟨hcand_mem, fun Y hYF hsub ↦ ?_⟩
    obtain ⟨S, hSsub, hS2, hI2, rfl⟩ := (M.mem_weakFactorSet_iff).mp hYF
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSsub_cand : {inv.upper j, inv.upper (j + 1)} ⊆ S := by
      intro u hu
      have huY : u ∈ S ∪ S.inf M.neighbors := hsub (Finset.mem_union_left _ hu)
      rcases Finset.mem_union.mp huY with huS | huI
      · exact huS
      · exfalso
        obtain ⟨x, hxS⟩ := hSne
        have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨x, hxS⟩).mp huI x hxS
        have hu_part : M.part u = Fin.last (n + 1) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> exact inv.upper_part _
        have hx_part : M.part x = Fin.last (n + 1) :=
          (MultipartiteGraph.mem_level_iff M).mp (hSsub hxS)
        exact M.part_ne_of_adj hadj (hx_part.trans hu_part.symm)
    have hI_sub : S.inf M.neighbors ⊆
        ({inv.upper j, inv.upper (j + 1)} : Finset _).inf M.neighbors := by
      intro w hw
      have hne2 : ({inv.upper j, inv.upper (j + 1)} : Finset _).Nonempty := ⟨inv.upper j, by simp⟩
      rw [MultipartiteGraph.mem_inf_neighbors_iff hne2]
      intro u hu
      exact (MultipartiteGraph.mem_inf_neighbors_iff hSne).mp hw u (hSsub_cand hu)
    rw [wheel4_inf_neighbors inv j] at hI_sub
    have hS_eq : S = {inv.upper j, inv.upper (j + 1)} := by
      apply Finset.Subset.antisymm _ hSsub_cand
      intro u huS
      obtain ⟨i, rfl⟩ := inv.upper_surj u ((MultipartiteGraph.mem_level_iff M).mp (hSsub huS))
      have hI_eq : S.inf M.neighbors = {wheel4Hub n, inv.shared j} :=
        Finset.eq_of_subset_of_card_le hI_sub (by
          rw [Finset.card_pair (inv.shared_ne_hub j).symm]
          exact hI2)
      have hsh_in : inv.shared j ∈ S.inf M.neighbors := by rw [hI_eq]; simp
      have hadj := (MultipartiteGraph.mem_inf_neighbors_iff hSne).mp hsh_in (inv.upper i) huS
      rcases (inv.adj_shared_iff i j).mp hadj with rfl | rfl <;> simp
    unfold wheel4NextCand
    rw [hS_eq]

/-- Membership characterization for `wheel4NextCand inv j`. -/
private theorem mem_wheel4NextCand_iff {n : ℕ} (inv : Wheel4Invariant n) (j : Fin 4)
    {w : weakFactorSeriesVertex wheel4Graph n} :
    w ∈ wheel4NextCand inv j ↔
      w = inv.upper j ∨ w = inv.upper (j + 1) ∨ w = wheel4Hub n ∨ w = inv.shared j := by
  unfold wheel4NextCand
  rw [wheel4_inf_neighbors inv j]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Inductive step: `Wheel4Invariant n` lifts to `Wheel4Invariant (n + 1)`. -/
private noncomputable def wheel4InvariantSucc {n : ℕ} (inv : Wheel4Invariant n) :
    Wheel4Invariant (n + 1) := by
  let M := weakFactorSeries wheel4Graph n
  have hmem : ∀ j : Fin 4, wheel4NextCand inv j ∈
      MultipartiteGraph.maximalElements M.weakFactorSet :=
    fun j ↦ (wheel4_maximalElements_weakFactorSet inv _).mpr ⟨j, rfl⟩
  have hupper_cand : ∀ j k, inv.upper k ∈ wheel4NextCand inv j ↔ (k = j ∨ k = j + 1) := by
    intro j k
    rw [mem_wheel4NextCand_iff]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (inv.upper_inj h)
      · exact Or.inr (inv.upper_inj h)
      · exact absurd (inv.upper_part k) (h ▸ inv.hub_part_ne_last)
      · exact absurd (inv.upper_part k) (h ▸ inv.shared_part_ne_last j)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  refine
    { upper := fun j ↦ (Sum.inr ⟨wheel4NextCand inv j, hmem j⟩ :
        MultipartiteGraph.FactoriseVertex _ M.weakFactorSet)
      shared := fun j ↦ (Sum.inl (inv.upper (j + 1)) :
        MultipartiteGraph.FactoriseVertex _ M.weakFactorSet)
      upper_inj := ?_
      upper_surj := ?_
      upper_part := fun _ ↦ rfl
      hub_part_ne_last := by
        change (M.factorise M.weakFactorSet).part (Sum.inl (wheel4Hub n)) ≠ Fin.last (n + 2)
        rw [MultipartiteGraph.factorise_part_inl]
        exact Fin.castSucc_ne_last _
      shared_part_ne_last := fun j ↦ by
        change (M.factorise M.weakFactorSet).part
          (Sum.inl (inv.upper (j + 1))) ≠ Fin.last (n + 2)
        rw [MultipartiteGraph.factorise_part_inl]
        exact Fin.castSucc_ne_last _
      shared_ne_hub := ?_
      adj_hub := ?_
      adj_shared_iff := ?_
      common_neighbors_subset := ?_ }
  · intro j₁ j₂ h
    have hcand : wheel4NextCand inv j₁ = wheel4NextCand inv j₂ :=
      congrArg (fun v : MultipartiteGraph.FactoriseVertex _ M.weakFactorSet ↦
        match v with | Sum.inl _ => ∅ | Sum.inr X => X.1) h
    have h1 : j₁ = j₂ ∨ j₁ = j₂ + 1 := (hupper_cand j₂ j₁).mp (by
      rw [← hcand]; exact (hupper_cand j₁ j₁).mpr (Or.inl rfl))
    have h2 : j₁ + 1 = j₂ ∨ j₁ + 1 = j₂ + 1 := (hupper_cand j₂ (j₁ + 1)).mp (by
      rw [← hcand]; exact (hupper_cand j₁ (j₁ + 1)).mpr (Or.inr rfl))
    fin_cases j₁ <;> fin_cases j₂ <;> revert h1 h2 <;> decide
  · intro v hv
    change (M.factorise M.weakFactorSet).part v = Fin.last (n + 2) at hv
    have hv_cases : ∃ X : {X : Finset _ // X ∈ MultipartiteGraph.maximalElements M.weakFactorSet},
        v = Sum.inr X := by
      cases v with
      | inl u =>
        exfalso
        exact Fin.castSucc_ne_last _ hv
      | inr X => exact ⟨X, rfl⟩
    obtain ⟨X, rfl⟩ := hv_cases
    obtain ⟨j, hj⟩ := (wheel4_maximalElements_weakFactorSet inv X.1).mp X.2
    exact ⟨j, congrArg
      (Sum.inr : _ → MultipartiteGraph.FactoriseVertex _ M.weakFactorSet) (Subtype.ext hj)⟩
  · intro j h
    have hinj : inv.upper (j + 1) = wheel4Hub n :=
      Sum.inl.inj (h : (Sum.inl (inv.upper (j + 1)) :
        MultipartiteGraph.FactoriseVertex _ M.weakFactorSet) = Sum.inl (wheel4Hub n))
    exact absurd (inv.upper_part (j + 1)) (hinj ▸ inv.hub_part_ne_last)
  · intro j
    change (M.factorise M.weakFactorSet).graph.Adj (Sum.inr ⟨wheel4NextCand inv j, hmem j⟩)
      (Sum.inl (wheel4Hub n))
    rw [MultipartiteGraph.factorise_adj_inr_inl]
    exact (mem_wheel4NextCand_iff inv j).mpr (Or.inr (Or.inr (Or.inl rfl)))
  · intro i j
    change (M.factorise M.weakFactorSet).graph.Adj (Sum.inr ⟨wheel4NextCand inv i, hmem i⟩)
      (Sum.inl (inv.upper (j + 1))) ↔ i = j ∨ i = j + 1
    rw [MultipartiteGraph.factorise_adj_inr_inl, hupper_cand i (j + 1)]
    fin_cases i <;> fin_cases j <;> decide
  · intro i₁ i₂ hne w hw₁ hw₂
    change (M.factorise M.weakFactorSet).graph.Adj
      (Sum.inr ⟨wheel4NextCand inv i₁, hmem i₁⟩) w at hw₁
    change (M.factorise M.weakFactorSet).graph.Adj
      (Sum.inr ⟨wheel4NextCand inv i₂, hmem i₂⟩) w at hw₂
    cases w with
    | inr Y => exact absurd hw₁ id
    | inl u =>
      have hw₁' : u ∈ wheel4NextCand inv i₁ := hw₁
      have hw₂' : u ∈ wheel4NextCand inv i₂ := hw₂
      rw [mem_wheel4NextCand_iff] at hw₁' hw₂'
      rcases hw₁' with rfl | rfl | rfl | rfl
      · rcases hw₂' with h | h | h | h
        · exact absurd (inv.upper_inj h) hne
        · have hi2 : i₂ + 1 = i₁ := inv.upper_inj h.symm
          right
          exact ⟨i₂, congrArg
            (Sum.inl : _ → MultipartiteGraph.FactoriseVertex _ M.weakFactorSet) (by simp [hi2]),
            by fin_cases i₁ <;> fin_cases i₂ <;> revert hi2 <;> decide,
            Or.inl rfl⟩
        · exact absurd (inv.upper_part i₁) (h ▸ inv.hub_part_ne_last)
        · exact absurd (inv.upper_part i₁) (h ▸ inv.shared_part_ne_last i₂)
      · rcases hw₂' with h | h | h | h
        · have hi1 : i₁ + 1 = i₂ := inv.upper_inj h
          right
          exact ⟨i₁, rfl, Or.inl rfl, Or.inr hi1.symm⟩
        · have h_eq : i₁ + 1 = i₂ + 1 := inv.upper_inj h
          exact absurd (by fin_cases i₁ <;> fin_cases i₂ <;> revert h_eq <;> decide : i₁ = i₂)
            hne
        · exact absurd (inv.upper_part (i₁ + 1)) (h ▸ inv.hub_part_ne_last)
        · exact absurd (inv.upper_part (i₁ + 1)) (h ▸ inv.shared_part_ne_last i₂)
      · exact Or.inl rfl
      · rcases hw₂' with h | h | h | h
        · exact absurd (inv.upper_part i₂) (h.symm ▸ inv.shared_part_ne_last i₁)
        · exact absurd (inv.upper_part (i₂ + 1)) (h.symm ▸ inv.shared_part_ne_last i₁)
        · exact absurd h (inv.shared_ne_hub i₁)
        · have hsh_eq : inv.shared i₁ = inv.shared i₂ := h
          have hadj1 : M.graph.Adj (inv.upper i₁) (inv.shared i₁) :=
            (inv.adj_shared_iff i₁ i₁).mpr (Or.inl rfl)
          have hadj2 : M.graph.Adj (inv.upper (i₁ + 1)) (inv.shared i₁) :=
            (inv.adj_shared_iff (i₁ + 1) i₁).mpr (Or.inr rfl)
          rw [hsh_eq] at hadj1 hadj2
          have h1 : i₁ = i₂ ∨ i₁ = i₂ + 1 := (inv.adj_shared_iff i₁ i₂).mp hadj1
          have h2 : i₁ + 1 = i₂ ∨ i₁ + 1 = i₂ + 1 := (inv.adj_shared_iff (i₁ + 1) i₂).mp hadj2
          exfalso
          fin_cases i₁ <;> fin_cases i₂ <;> revert hne h1 h2 <;> decide

/-- Existence of `Wheel4Invariant n` for every `n : ℕ`. -/
private noncomputable def wheel4Invariant (n : ℕ) : Wheel4Invariant n :=
  Nat.rec wheel4InvariantZero (fun _ ih ↦ wheel4InvariantSucc ih) n

/-- **Counterexample Theorem**: the weak factor series of the 4-wheel graph `W_4` is infinite
(every step `n` has an effective weak factorisation producing 4 new vertices). -/
theorem wheel4Graph_infinite_weakFactorSeries :
    ¬IsFiniteWeakFactorSeries wheel4Graph := by
  rintro ⟨n, hnot⟩
  have hmem : wheel4NextCand (wheel4Invariant n) 0 ∈
      MultipartiteGraph.maximalElements (weakFactorSeries wheel4Graph n).weakFactorSet :=
    (wheel4_maximalElements_weakFactorSet (wheel4Invariant n) _).mpr ⟨0, rfl⟩
  exact hnot ⟨wheel4NextCand (wheel4Invariant n) 0, hmem⟩

end Counterexample

/-! ### 4. Positive Finite Witness: Two Triangles Sharing an Edge (`twoTrianglesGraph`) -/

section FiniteWitness

/-- The diamond graph on `Fin 4`, consisting of two triangles `{0, 1, 2}` and `{1, 2, 3}` sharing
the edge `{1, 2}` (all distinct pairs are adjacent except `{0, 3}`). -/
def twoTrianglesGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬(u = 0 ∧ v = 3) ∧ ¬(u = 3 ∧ v = 0)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦
    ⟨hne.symm, fun ⟨hu, hv⟩ ↦ h2 ⟨hv, hu⟩, fun ⟨hu, hv⟩ ↦ h1 ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelTwoTrianglesAdj : DecidableRel twoTrianglesGraph.Adj := by
  intro u v
  unfold twoTrianglesGraph
  dsimp only
  infer_instance

private def twoTrianglesClique0 : Finset (Fin 4) := {0, 1, 2}

private def twoTrianglesClique1 : Finset (Fin 4) := {1, 2, 3}

private lemma twoTrianglesClique0_mem :
    twoTrianglesClique0 ∈ twoTrianglesGraph.maximalCliquesFinset := by
  rw [SimpleGraph.mem_maximalCliquesFinset_iff,
    SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [twoTrianglesClique0, twoTrianglesGraph]
  · fin_cases x <;> dsimp only at hx
    · exact absurd (by decide : (0 : Fin 4) ∈ twoTrianglesClique0) hx
    · exact absurd (by decide : (1 : Fin 4) ∈ twoTrianglesClique0) hx
    · exact absurd (by decide : (2 : Fin 4) ∈ twoTrianglesClique0) hx
    · exact ⟨0, by decide, by decide⟩

private lemma twoTrianglesClique1_mem :
    twoTrianglesClique1 ∈ twoTrianglesGraph.maximalCliquesFinset := by
  rw [SimpleGraph.mem_maximalCliquesFinset_iff,
    SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [twoTrianglesClique1, twoTrianglesGraph]
  · fin_cases x <;> dsimp only at hx
    · exact ⟨3, by decide, by decide⟩
    · exact absurd (by decide : (1 : Fin 4) ∈ twoTrianglesClique1) hx
    · exact absurd (by decide : (2 : Fin 4) ∈ twoTrianglesClique1) hx
    · exact absurd (by decide : (3 : Fin 4) ∈ twoTrianglesClique1) hx

private lemma mem_maximalCliquesFinset_twoTrianglesGraph_iff (C : Finset (Fin 4)) :
    C ∈ twoTrianglesGraph.maximalCliquesFinset ↔
      C = twoTrianglesClique0 ∨ C = twoTrianglesClique1 := by
  constructor
  · intro hC
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj] at hC
    have h1 : (1 : Fin 4) ∈ C := by
      by_contra h1
      obtain ⟨y, hy, hn⟩ := hC.2 1 h1
      exact hn ⟨fun h ↦ h1 (h ▸ hy), fun ⟨h, _⟩ ↦ absurd h (by decide),
        fun ⟨h, _⟩ ↦ absurd h (by decide)⟩
    have h2 : (2 : Fin 4) ∈ C := by
      by_contra h2
      obtain ⟨y, hy, hn⟩ := hC.2 2 h2
      exact hn ⟨fun h ↦ h2 (h ▸ hy), fun ⟨h, _⟩ ↦ absurd h (by decide),
        fun ⟨h, _⟩ ↦ absurd h (by decide)⟩
    have h03 : ¬((0 : Fin 4) ∈ C ∧ (3 : Fin 4) ∈ C) := by
      rintro ⟨h0, h3⟩
      exact (hC.1 h0 h3 (by decide)).2.1 ⟨rfl, rfl⟩
    by_cases h0 : (0 : Fin 4) ∈ C
    · have h3 : (3 : Fin 4) ∉ C := fun h3 ↦ h03 ⟨h0, h3⟩
      left
      ext x
      fin_cases x <;> simp [twoTrianglesClique0, h0, h1, h2, h3]
    · right
      have h3 : (3 : Fin 4) ∈ C := by
        obtain ⟨y, hy, hn⟩ := hC.2 0 h0
        fin_cases y
        · exact absurd hy h0
        · exact absurd (by decide : twoTrianglesGraph.Adj 0 1) hn
        · exact absurd (by decide : twoTrianglesGraph.Adj 0 2) hn
        · exact hy
      ext x
      fin_cases x <;> simp [twoTrianglesClique1, h0, h1, h2, h3]
  · rintro (rfl | rfl)
    · exact twoTrianglesClique0_mem
    · exact twoTrianglesClique1_mem

private noncomputable def twoTrianglesUpper0 : weakFactorSeriesVertex twoTrianglesGraph 0 :=
  (Sum.inr ⟨twoTrianglesClique0, twoTrianglesClique0_mem⟩ :
    CliqueIncidenceVertex twoTrianglesGraph)

private noncomputable def twoTrianglesUpper1 : weakFactorSeriesVertex twoTrianglesGraph 0 :=
  (Sum.inr ⟨twoTrianglesClique1, twoTrianglesClique1_mem⟩ :
    CliqueIncidenceVertex twoTrianglesGraph)

private lemma twoTrianglesUpper0_ne_upper1 : twoTrianglesUpper0 ≠ twoTrianglesUpper1 := by
  intro h
  have hcl : twoTrianglesClique0 = twoTrianglesClique1 :=
    congrArg (fun x : CliqueIncidenceVertex twoTrianglesGraph ↦
      match x with | Sum.inl _ => ∅ | Sum.inr C => C.1) h
  have h0 : (0 : Fin 4) ∈ twoTrianglesClique1 :=
    hcl ▸ (by decide : (0 : Fin 4) ∈ twoTrianglesClique0)
  exact absurd h0 (by decide)

private lemma twoTriangles_level1_eq :
    (weakFactorSeries twoTrianglesGraph 0).level (Fin.last 1) =
      {twoTrianglesUpper0, twoTrianglesUpper1} := by
  ext v
  simp only [MultipartiteGraph.mem_level_iff, Finset.mem_insert, Finset.mem_singleton]
  change (cliqueIncidenceGraph twoTrianglesGraph).part v = 1 ↔
    v = twoTrianglesUpper0 ∨ v = twoTrianglesUpper1
  rcases v with x | C
  · simp [twoTrianglesUpper0, twoTrianglesUpper1]
  · constructor
    · intro _
      rcases (mem_maximalCliquesFinset_twoTrianglesGraph_iff C.1).mp C.2 with hC | hC
      · exact Or.inl (congrArg
          (Sum.inr : _ → CliqueIncidenceVertex twoTrianglesGraph) (Subtype.ext hC))
      · exact Or.inr (congrArg
          (Sum.inr : _ → CliqueIncidenceVertex twoTrianglesGraph) (Subtype.ext hC))
    · intro _
      rfl

private noncomputable def twoTrianglesLower (u : Fin 4) :
    weakFactorSeriesVertex twoTrianglesGraph 0 :=
  (Sum.inl u : CliqueIncidenceVertex twoTrianglesGraph)

private lemma twoTriangles_inf_neighbors :
    ({twoTrianglesUpper0, twoTrianglesUpper1} :
        Finset (weakFactorSeriesVertex twoTrianglesGraph 0)).inf
      (weakFactorSeries twoTrianglesGraph 0).neighbors =
      {twoTrianglesLower 1, twoTrianglesLower 2} := by
  ext w
  have hne : ({twoTrianglesUpper0, twoTrianglesUpper1} :
      Finset (weakFactorSeriesVertex twoTrianglesGraph 0)).Nonempty :=
    ⟨twoTrianglesUpper0, by simp⟩
  rw [MultipartiteGraph.mem_inf_neighbors_iff hne]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  rcases w with u | C
  · change (u ∈ twoTrianglesClique0 ∧ u ∈ twoTrianglesClique1) ↔
      (Sum.inl u : CliqueIncidenceVertex twoTrianglesGraph) = Sum.inl 1 ∨
        (Sum.inl u : CliqueIncidenceVertex twoTrianglesGraph) = Sum.inl 2
    simp only [Sum.inl.injEq]
    fin_cases u <;> decide
  · change (False ∧ False) ↔
      (Sum.inr C : CliqueIncidenceVertex twoTrianglesGraph) = Sum.inl 1 ∨
        (Sum.inr C : CliqueIncidenceVertex twoTrianglesGraph) = Sum.inl 2
    simp

/-- Step `0` of `WFS(twoTrianglesGraph)` is effective: the two maximal triangles `{0, 1, 2}` and
`{1, 2, 3}` share the two vertices `{1, 2}`, forming a valid biclique candidate in
`weakFactorSet`. -/
theorem twoTrianglesGraph_step0_effective :
    MultipartiteGraph.IsEffective (weakFactorSeries twoTrianglesGraph 0).weakFactorSet := by
  rw [MultipartiteGraph.isEffective_iff]
  let S : Finset (weakFactorSeriesVertex twoTrianglesGraph 0) :=
    {twoTrianglesUpper0, twoTrianglesUpper1}
  refine ⟨S ∪ S.inf (weakFactorSeries twoTrianglesGraph 0).neighbors, ?_⟩
  rw [(weakFactorSeries twoTrianglesGraph 0).mem_weakFactorSet_iff]
  refine ⟨S, ?_, ?_, ?_, rfl⟩
  · rw [twoTriangles_level1_eq]
  · rw [Finset.card_pair twoTrianglesUpper0_ne_upper1]
  · rw [twoTriangles_inf_neighbors, Finset.card_pair]
    intro h
    have h12 : (1 : Fin 4) = 2 := Sum.inl.inj h
    exact absurd h12 (by decide)

/-- **Finite Witness Theorem**: the weak factor series of `twoTrianglesGraph` terminates at step
`1` (after one effective weak factorisation producing a single level-`2` vertex). -/
theorem twoTriangles_isFiniteWeakFactorSeries :
    IsFiniteWeakFactorSeries twoTrianglesGraph := by
  refine ⟨1, fun hEff ↦ ?_⟩
  rw [MultipartiteGraph.isEffective_iff] at hEff
  obtain ⟨X, hX⟩ := hEff
  obtain ⟨S, hSsub, hS2, _, _⟩ :=
    ((weakFactorSeries twoTrianglesGraph 1).mem_weakFactorSet_iff).mp hX
  have hS_le : S.card ≤ ((weakFactorSeries twoTrianglesGraph 1).level (Fin.last 2)).card :=
    Finset.card_le_card hSsub
  have hL2_card :
      ((weakFactorSeries twoTrianglesGraph 1).level (Fin.last 2)).card =
        (MultipartiteGraph.maximalElements
          (weakFactorSeries twoTrianglesGraph 0).weakFactorSet).card :=
    MultipartiteGraph.card_level_last_factorise
      (weakFactorSeries twoTrianglesGraph 0)
      (weakFactorSeries twoTrianglesGraph 0).weakFactorSet
  have hWFS0_le : (weakFactorSeries twoTrianglesGraph 0).weakFactorSet.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro A hA B hB
    obtain ⟨SA, hSAsub, hSA2, _, rfl⟩ :=
      ((weakFactorSeries twoTrianglesGraph 0).mem_weakFactorSet_iff).mp hA
    obtain ⟨SB, hSBsub, hSB2, _, rfl⟩ :=
      ((weakFactorSeries twoTrianglesGraph 0).mem_weakFactorSet_iff).mp hB
    rw [twoTriangles_level1_eq] at hSAsub hSBsub
    have hSA_eq : SA = {twoTrianglesUpper0, twoTrianglesUpper1} :=
      Finset.eq_of_subset_of_card_le hSAsub
        (by rw [Finset.card_pair twoTrianglesUpper0_ne_upper1]; exact hSA2)
    have hSB_eq : SB = {twoTrianglesUpper0, twoTrianglesUpper1} :=
      Finset.eq_of_subset_of_card_le hSBsub
        (by rw [Finset.card_pair twoTrianglesUpper0_ne_upper1]; exact hSB2)
    rw [hSA_eq, hSB_eq]
  have hmax_le :
      (MultipartiteGraph.maximalElements
        (weakFactorSeries twoTrianglesGraph 0).weakFactorSet).card ≤ 1 :=
    (Finset.card_le_card (MultipartiteGraph.maximalElements_subset _)).trans hWFS0_le
  omega

end FiniteWitness

end Papers.arxiv_2103_04447

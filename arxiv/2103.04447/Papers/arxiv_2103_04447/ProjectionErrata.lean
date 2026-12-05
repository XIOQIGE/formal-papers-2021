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

public import Papers.arxiv_2103_04447.CharSeq

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Section 1 Projection and Converse Discrepancy Counterexamples

This module formalizes counterexamples to two statements in Section 1 of
`Multipartis.tex` (`arXiv:2103.04447v1`):

1. **Lower-level index range in `\begin{definition}[projection]`**:
   `MultipartiteGraph.projectOneBased` implements the literal `1 ≤ i, j ≤ k - 2` range printed in
   `Multipartis.tex:250`, and `exists_not_iso_projectOneBased_cliqueIncidenceGraph` (with its
   universal negation `not_forall_projectOneBased_iso_cliqueIncidenceGraph`) proves on
   `g4 : SimpleGraph (Fin 4)` (two triangles sharing `{0, 1}`) that
   `(cleanFactorSeries g4 1).projectOneBased` is not isomorphic to
   `B(g4) = cliqueIncidenceGraph g4`, contrasting 0-based `MultipartiteGraph.project`,
   `MultipartiteGraph.projectFactoriseIso`, and `nonempty_project_cleanFactorSeries_g4_iso`.
2. **Converse remark following `\begin{definition}[projection]`**:
   - `exists_not_iso_project_factorise` and `not_forall_project_factorise_iso` show that
     projecting `M.factorise F` fails to invert factorisation when `F` is an arbitrary candidate
     family violating `IsProjectableFamily`.
   - `not_nonempty_project_cleanFactorSeries_two_iso` and
     `not_forall_project_cleanFactorSeries_iso` show on `g6 : SimpleGraph (Fin 6)` that even for
     clean/regular factor series, single-step projection `(cleanFactorSeries g6 2).project` at
     stage `3` is not isomorphic to `cleanFactorSeries g6 1` (whereas iterated projection recovers
     `B(g6)` via `cleanFactorSeries_iterProject_iso`).

## Main declarations

- `MultipartiteGraph.projectOneBased`
- `g4`, `exists_not_iso_projectOneBased_cliqueIncidenceGraph`,
  `nonempty_project_cleanFactorSeries_g4_iso`,
  `not_forall_projectOneBased_iso_cliqueIncidenceGraph`
- `exists_not_iso_project_factorise`, `not_forall_project_factorise_iso`
- `g6`, `not_nonempty_project_cleanFactorSeries_two_iso`,
  `not_forall_project_cleanFactorSeries_iso`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 1,
`\begin{definition}[projection]` and following remark, `arXiv:2103.04447v1`).
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

namespace MultipartiteGraph

section ProjectionErrata

/-- Literal `1`-based projection (`1 ≤ i, j ≤ k - 2` on both retained lower edges and `A_+`): keeps
the vertex levels `0, ..., k` while restricting both retained edges and restored common-neighbor
edges to levels `1 ≤ i, j ≤ k` (isolating level `0`). -/
def projectOneBased {k : ℕ} {V : Type*} (M : MultipartiteGraph (k + 2) V) :
    MultipartiteGraph (k + 1) M.LowerVertex where
  graph :=
    { Adj := fun u v ↦
        1 ≤ (M.part u.1).val ∧ 1 ≤ (M.part v.1).val ∧
          (M.graph.Adj u.1 v.1 ∨
            (M.part u.1 ≠ M.part v.1 ∧
              ∃ t : V, M.part t = Fin.last (k + 1) ∧ M.graph.Adj u.1 t ∧ M.graph.Adj v.1 t))
      symm := ⟨by
        intro u v ⟨hu, hv, h⟩
        refine ⟨hv, hu, ?_⟩
        rcases h with h | ⟨hne, t, ht, hut, hvt⟩
        · exact Or.inl (M.graph.symm.symm _ _ h)
        · exact Or.inr ⟨hne.symm, t, ht, hvt, hut⟩⟩
      loopless := ⟨by
        intro u ⟨_, _, h⟩
        rcases h with h | ⟨hne, _⟩
        · exact M.graph.loopless.irrefl u.1 h
        · exact hne rfl⟩ }
  part v := ⟨(M.part v.1).val, lt_of_le_of_ne (Nat.lt_succ_iff.mp (M.part v.1).isLt)
    (fun h ↦ v.2 (Fin.ext h))⟩
  part_ne_of_adj := by
    intro u v ⟨_, _, h⟩ heq
    have hval : (M.part u.1).val = (M.part v.1).val := congrArg (fun x : Fin (k + 1) ↦ x.val) heq
    have hpart : M.part u.1 = M.part v.1 := Fin.ext hval
    rcases h with h | ⟨hne, _⟩
    · exact M.part_ne_of_adj h hpart
    · exact hne hpart

@[simp]
theorem projectOneBased_part {k : ℕ} {V : Type*} (M : MultipartiteGraph (k + 2) V)
    (v : M.LowerVertex) :
    (M.projectOneBased.part v).val = (M.part v.1).val :=
  rfl

end ProjectionErrata

end MultipartiteGraph

section ProjectionCounterexamples

/-! ### 1. Finite Graphs `g4` and `g6` -/

/-- Decidable adjacency on `Fin 4` whose maximal cliques are `{0, 1, 2}` and `{0, 1, 3}`. -/
def g4AdjBool (u v : Fin 4) : Bool :=
  u != v && !((u == 2 && v == 3) || (u == 3 && v == 2))

/-- Finite `4`-vertex graph `g4` with two triangles `{0, 1, 2}` and `{0, 1, 3}` sharing `{0, 1}`. -/
def g4 : SimpleGraph (Fin 4) where
  Adj u v := g4AdjBool u v = true
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by intro u h; fin_cases u <;> revert h <;> decide⟩

private instance instDecidableRelG4Adj : DecidableRel g4.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (g4AdjBool _ _ = true))

private lemma mem_maximalCliquesFinset_g4_iff (C : Finset (Fin 4)) :
    C ∈ g4.maximalCliquesFinset ↔ C = {0, 1, 2} ∨ C = {0, 1, 3} := by
  have hmax2 : ({0, 1, 2} : Finset (Fin 4)) ∈ g4.maximalCliquesFinset := by
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · intro a ha b hb hab; fin_cases a <;> fin_cases b <;> revert ha hb hab <;> decide
    · fin_cases x <;>
        first
        | exact absurd (by decide : _ ∈ ({0, 1, 2} : Finset (Fin 4))) hx
        | exact ⟨2, by decide, by decide⟩
  have hmax3 : ({0, 1, 3} : Finset (Fin 4)) ∈ g4.maximalCliquesFinset := by
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · intro a ha b hb hab; fin_cases a <;> fin_cases b <;> revert ha hb hab <;> decide
    · fin_cases x <;>
        first
        | exact absurd (by decide : _ ∈ ({0, 1, 3} : Finset (Fin 4))) hx
        | exact ⟨3, by decide, by decide⟩
  constructor
  · intro hC
    rw [SimpleGraph.mem_maximalCliquesFinset_iff] at hC
    by_cases h2 : (2 : Fin 4) ∈ C
    · left
      have h3 : (3 : Fin 4) ∉ C := fun h3 ↦ (by decide : ¬g4.Adj 2 3) (hC.1 h2 h3 (by decide))
      have hsub : (C : Set (Fin 4)) ⊆ (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        intro v hv; fin_cases v <;> first | decide | exact absurd hv h3
      exact Finset.Subset.antisymm (Finset.coe_subset.mp hsub)
        (Finset.coe_subset.mp (hC.2 (g4.isClique_of_mem_maximalCliquesFinset hmax2) hsub))
    · right
      have hsub : (C : Set (Fin 4)) ⊆ (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
        intro v hv; fin_cases v <;> first | decide | exact absurd hv h2
      exact Finset.Subset.antisymm (Finset.coe_subset.mp hsub)
        (Finset.coe_subset.mp (hC.2 (g4.isClique_of_mem_maximalCliquesFinset hmax3) hsub))
  · rintro (rfl | rfl) <;> assumption

/-- **Erratum counterexample (`1`-based vs `0`-based projection indexing)**:
Applying literal `1`-based `projectOneBased` (`1 ≤ i, j ≤ k - 2`) to `cleanFactorSeries g4 1` fails
to recover `B(g4) = cliqueIncidenceGraph g4`. -/
theorem exists_not_iso_projectOneBased_cliqueIncidenceGraph :
    ¬Nonempty ((cliqueIncidenceGraph g4).Iso (cleanFactorSeries g4 1).projectOneBased) := by
  let C2 : {C : Finset (Fin 4) // C ∈ g4.maximalCliquesFinset} :=
    ⟨{0, 1, 2}, (mem_maximalCliquesFinset_g4_iff _).mpr (Or.inl rfl)⟩
  let u0 : CliqueIncidenceVertex g4 := Sum.inl 0
  have hadj02 : (cliqueIncidenceGraph g4).graph.Adj u0 (Sum.inr C2) := by
    change (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)); decide
  rintro ⟨e⟩
  have hpart0 : ((cleanFactorSeries g4 1).projectOneBased.part (e.toGraphIso u0)).val = 0 := by
    have hp := congrArg Fin.val (e.map_part u0); simpa [u0] using hp
  have hadj_img : (cleanFactorSeries g4 1).projectOneBased.graph.Adj
      (e.toGraphIso u0) (e.toGraphIso (Sum.inr C2)) :=
    e.toGraphIso.map_rel_iff.mpr hadj02
  have h1 : 1 ≤ ((cleanFactorSeries g4 1).part (e.toGraphIso u0).1).val := hadj_img.1
  change ((cleanFactorSeries g4 1).part (e.toGraphIso u0).1).val = 0 at hpart0
  omega

/-- Positive contrast on `g4`: with `0`-based `MultipartiteGraph.project`, projecting
`cleanFactorSeries g4 1` recovers `B(g4) = cliqueIncidenceGraph g4` up to level-preserving
isomorphism. -/
theorem nonempty_project_cleanFactorSeries_g4_iso :
    Nonempty ((cliqueIncidenceGraph g4).Iso (cleanFactorSeries g4 1).project) :=
  ⟨MultipartiteGraph.projectFactoriseIso (cliqueIncidenceGraph g4)
    (cleanFactorStepCand g4 0)
    (MultipartiteGraph.isProjectableFamily_bipartite _
      (MultipartiteGraph.factorSet_subset_weakFactorSet _))⟩

/-- Literal universal negation of the `1`-based projection converse at stage `1`: not every
finite graph satisfies `B(G) ≃ (cleanFactorSeries G 1).projectOneBased`. -/
theorem not_forall_projectOneBased_iso_cliqueIncidenceGraph :
    ¬∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
      Nonempty ((cliqueIncidenceGraph G).Iso (cleanFactorSeries G 1).projectOneBased) := by
  intro h
  exact exists_not_iso_projectOneBased_cliqueIncidenceGraph (h (Fin 4) g4)

/-- **Erratum counterexample (projection of factorisation for arbitrary `V'_k`)**:
Projecting `M.factorise F` does *not* invert factorisation independently of `F`: on
`M = cliqueIncidenceGraph g4`, choosing `F = {{Sum.inr C2, Sum.inl 3}}` (a non-biclique pair not
adjacent in `M`) creates an extra adjacency in `(M.factorise F).project` that did not exist in
`M`. -/
theorem exists_not_iso_project_factorise :
    ∃ (M : MultipartiteGraph 2 (CliqueIncidenceVertex g4))
      (F : Finset (Finset (CliqueIncidenceVertex g4))),
      ¬Nonempty (M.Iso (M.factorise F).project) := by
  classical
  let C2 : {C : Finset (Fin 4) // C ∈ g4.maximalCliquesFinset} :=
    ⟨{0, 1, 2}, (mem_maximalCliquesFinset_g4_iff _).mpr (Or.inl rfl)⟩
  let C3 : {C : Finset (Fin 4) // C ∈ g4.maximalCliquesFinset} :=
    ⟨{0, 1, 3}, (mem_maximalCliquesFinset_g4_iff _).mpr (Or.inr rfl)⟩
  let X0 : Finset (CliqueIncidenceVertex g4) := {Sum.inr C2, Sum.inl 3}
  refine ⟨cliqueIncidenceGraph g4, {X0}, ?_⟩
  rintro ⟨e⟩
  have hX0_max : X0 ∈ MultipartiteGraph.maximalElements ({X0} : Finset _) := by
    rw [MultipartiteGraph.mem_maximalElements_iff]
    exact ⟨Finset.mem_singleton_self _, fun Y hY _ ↦ Finset.mem_singleton.mp hY⟩
  have hX0_part : ∀ (u v : CliqueIncidenceVertex g4), u ∈ X0 → v ∈ X0 →
      (cliqueIncidenceGraph g4).part u ≠ (cliqueIncidenceGraph g4).part v →
      (u = Sum.inr C2 ∧ v = Sum.inl 3) ∨ (u = Sum.inl 3 ∧ v = Sum.inr C2) := by
    intro u v hu hv huv
    simp only [X0, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl huv
  have h_all_proj_adj : ∀ u : Fin 4,
      ((cliqueIncidenceGraph g4).factorise {X0}).project.graph.Adj
        (MultipartiteGraph.factoriseLowerEquiv (cliqueIncidenceGraph g4) {X0} (Sum.inl u))
        (MultipartiteGraph.factoriseLowerEquiv (cliqueIncidenceGraph g4) {X0} (Sum.inr C2)) := by
    intro u
    by_cases hu3 : u = 3
    · subst hu3
      right
      refine ⟨by decide, Sum.inr ⟨X0, hX0_max⟩, rfl, ?_, ?_⟩
      · change Sum.inl 3 ∈ X0; simp [X0]
      · change Sum.inr C2 ∈ X0; simp [X0]
    · left
      have hadj_u : (cliqueIncidenceGraph g4).graph.Adj (Sum.inl u) (Sum.inr C2) := by
        change u ∈ ({0, 1, 2} : Finset (Fin 4))
        fin_cases u
        · decide
        · decide
        · decide
        · exact absurd rfl hu3
      refine ⟨hadj_u, ?_⟩
      rintro ⟨Z, hZ, hcond⟩
      rw [Finset.mem_singleton.mp (MultipartiteGraph.mem_maximalElements_iff.mp hZ).1] at hcond
      rcases hcond with ⟨h1, h2, _, _⟩ | ⟨h1, h2, h3, _⟩
      · rcases Finset.mem_insert.mp h1 with heq | heq
        · exact absurd (congrArg (cliqueIncidenceGraph g4).part heq) (by simp)
        · rw [Finset.mem_singleton] at heq; rw [heq] at h2; simp at h2
      · rcases hX0_part _ _ h3 h1
            (fun h ↦ by change (0 : Fin 2) = 1 at h; exact absurd h (by decide)) with
          ⟨h3', _⟩ | ⟨_, h1'⟩
        · fin_cases u <;> exact absurd h3' (by decide)
        · exact hu3 (Sum.inl.inj (by
            rcases Finset.mem_insert.mp h3 with h | h
            · fin_cases u <;> exact absurd h (by decide)
            · rw [Finset.mem_singleton] at h; exact h))
  have himg_deg3 : ∀ C : {C : Finset (Fin 4) // C ∈ g4.maximalCliquesFinset},
      (Finset.univ.filter fun u : CliqueIncidenceVertex g4 ↦
        (cliqueIncidenceGraph g4).graph.Adj u (Sum.inr C)).card = 3 := by
    intro C
    have heq : (Finset.univ.filter fun u : CliqueIncidenceVertex g4 ↦
        (cliqueIncidenceGraph g4).graph.Adj u (Sum.inr C)) = C.1.image Sum.inl := by
      ext (v | D) <;> simp
    rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]
    rcases (mem_maximalCliquesFinset_g4_iff C.1).mp C.2 with hC | hC <;> simp [hC]
  have hC2_ge4 : 4 ≤ (Finset.univ.filter fun
      w : ((cliqueIncidenceGraph g4).factorise {X0}).LowerVertex ↦
      ((cliqueIncidenceGraph g4).factorise {X0}).project.graph.Adj w
        (MultipartiteGraph.factoriseLowerEquiv (cliqueIncidenceGraph g4) {X0}
          (Sum.inr C2))).card := by
    have hsub : (Finset.univ.image fun v : Fin 4 ↦
        MultipartiteGraph.factoriseLowerEquiv (cliqueIncidenceGraph g4) {X0} (Sum.inl v)) ⊆
        Finset.univ.filter fun w : ((cliqueIncidenceGraph g4).factorise {X0}).LowerVertex ↦
          ((cliqueIncidenceGraph g4).factorise {X0}).project.graph.Adj w
            (MultipartiteGraph.factoriseLowerEquiv (cliqueIncidenceGraph g4) {X0}
              (Sum.inr C2)) := by
      intro w hw; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_all_proj_adj v⟩
    have hinj : Function.Injective (fun v : Fin 4 ↦
        MultipartiteGraph.factoriseLowerEquiv (cliqueIncidenceGraph g4) {X0} (Sum.inl v)) :=
      fun a b h ↦ Sum.inl.inj ((MultipartiteGraph.factoriseLowerEquiv _ {X0}).injective h)
    have hcard4 : (Finset.univ.image fun v : Fin 4 ↦
        MultipartiteGraph.factoriseLowerEquiv (cliqueIncidenceGraph g4) {X0}
          (Sum.inl v)).card = 4 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact le_of_eq_of_le hcard4.symm (Finset.card_le_card hsub)
  have hdeg_le3 : ∀ w : ((cliqueIncidenceGraph g4).factorise {X0}).LowerVertex,
      ((cliqueIncidenceGraph g4).factorise {X0}).project.part w = 1 →
      (Finset.univ.filter fun u : ((cliqueIncidenceGraph g4).factorise {X0}).LowerVertex ↦
        ((cliqueIncidenceGraph g4).factorise {X0}).project.graph.Adj u w).card = 3 := by
    intro w hw
    let u := e.toGraphIso.symm w
    have hu_part : (cliqueIncidenceGraph g4).part u = 1 := by
      have hp := e.map_part u
      simpa [u, hw] using hp.symm
    obtain ⟨C, hCu⟩ : ∃ C, u = Sum.inr C := by
      rcases u with v | C
      · exfalso; change (0 : Fin 2) = 1 at hu_part; exact absurd hu_part (by decide)
      · exact ⟨C, rfl⟩
    have heq : (Finset.univ.filter fun z : ((cliqueIncidenceGraph g4).factorise {X0}).LowerVertex ↦
        ((cliqueIncidenceGraph g4).factorise {X0}).project.graph.Adj z w) =
        (Finset.univ.filter fun y : CliqueIncidenceVertex g4 ↦
          (cliqueIncidenceGraph g4).graph.Adj y (Sum.inr C)).image e.toGraphIso := by
      ext z; rw [Finset.mem_image, Finset.mem_filter]; constructor
      · rintro ⟨_, hz⟩
        refine ⟨e.toGraphIso.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          e.toGraphIso.apply_symm_apply z⟩
        have hwu : e.toGraphIso (Sum.inr C) = w := by simp [← hCu, u]
        rw [← e.toGraphIso.map_rel_iff, hwu]; simpa using hz
      · rintro ⟨y, hy, rfl⟩
        rw [Finset.mem_filter] at hy
        have hwu : e.toGraphIso (Sum.inr C) = w := by simp [← hCu, u]
        rw [← hwu]; exact ⟨Finset.mem_univ _, e.toGraphIso.map_rel_iff.mpr hy.2⟩
    rw [heq, Finset.card_image_of_injective _ e.toGraphIso.injective, himg_deg3 C]
  have := hdeg_le3 (MultipartiteGraph.factoriseLowerEquiv _ {X0} (Sum.inr C2)) rfl
  omega

/-- Literal universal negation of the arbitrary-`V'_k` converse claim: not every
factorisation `M.factorise F` satisfies `M ≃ (M.factorise F).project`. -/
theorem not_forall_project_factorise_iso :
    ¬∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (M : MultipartiteGraph (k + 2) V) (F : Finset (Finset V)),
      Nonempty (M.Iso (M.factorise F).project) := by
  intro h
  obtain ⟨M, F, hnot⟩ := exists_not_iso_project_factorise
  exact hnot (h 0 (CliqueIncidenceVertex g4) M F)

/-! ### 2. Stage-3 Converse Counterexample on `g6 : SimpleGraph (Fin 6)` -/

/-- Decidable adjacency on `Fin 6` whose maximal cliques are `{0, 1, 2, 3}`, `{0, 1, 2, 4}`, and
`{0, 1, 5}`. -/
def g6AdjBool (u v : Fin 6) : Bool :=
  u != v &&
    ((u.val ≤ 3 && v.val ≤ 3) ||
     ((u.val ≤ 2 || u.val == 4) && (v.val ≤ 2 || v.val == 4)) ||
     ((u.val ≤ 1 || u.val == 5) && (v.val ≤ 1 || v.val == 5)))

/-- Finite `6`-vertex graph `g6` with maximal cliques `{0, 1, 2, 3}`, `{0, 1, 2, 4}`, and
`{0, 1, 5}`. -/
def g6 : SimpleGraph (Fin 6) where
  Adj u v := g6AdjBool u v = true
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by intro u h; fin_cases u <;> revert h <;> decide⟩

private instance instDecidableRelG6Adj : DecidableRel g6.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (g6AdjBool _ _ = true))

private lemma mem_maximalCliquesFinset_g6_iff (C : Finset (Fin 6)) :
    C ∈ g6.maximalCliquesFinset ↔ C = {0, 1, 2, 3} ∨ C = {0, 1, 2, 4} ∨ C = {0, 1, 5} := by
  have hmax3 : ({0, 1, 2, 3} : Finset (Fin 6)) ∈ g6.maximalCliquesFinset := by
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · intro a ha b hb hab; fin_cases a <;> fin_cases b <;> revert ha hb hab <;> decide
    · fin_cases x <;>
        first
        | exact absurd (by decide : _ ∈ ({0, 1, 2, 3} : Finset (Fin 6))) hx
        | exact ⟨3, by decide, by decide⟩
  have hmax4 : ({0, 1, 2, 4} : Finset (Fin 6)) ∈ g6.maximalCliquesFinset := by
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · intro a ha b hb hab; fin_cases a <;> fin_cases b <;> revert ha hb hab <;> decide
    · fin_cases x <;>
        first
        | exact absurd (by decide : _ ∈ ({0, 1, 2, 4} : Finset (Fin 6))) hx
        | exact ⟨4, by decide, by decide⟩
  have hmax5 : ({0, 1, 5} : Finset (Fin 6)) ∈ g6.maximalCliquesFinset := by
    rw [SimpleGraph.mem_maximalCliquesFinset_iff,
      SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · intro a ha b hb hab; fin_cases a <;> fin_cases b <;> revert ha hb hab <;> decide
    · fin_cases x <;>
        first
        | exact absurd (by decide : _ ∈ ({0, 1, 5} : Finset (Fin 6))) hx
        | exact ⟨5, by decide, by decide⟩
  constructor
  · intro hC
    rw [SimpleGraph.mem_maximalCliquesFinset_iff] at hC
    by_cases h5 : (5 : Fin 6) ∈ C
    · right; right
      have h2 : (2 : Fin 6) ∉ C := fun h2 ↦ (by decide : ¬g6.Adj 2 5) (hC.1 h2 h5 (by decide))
      have h3 : (3 : Fin 6) ∉ C := fun h3 ↦ (by decide : ¬g6.Adj 3 5) (hC.1 h3 h5 (by decide))
      have h4 : (4 : Fin 6) ∉ C := fun h4 ↦ (by decide : ¬g6.Adj 4 5) (hC.1 h4 h5 (by decide))
      have hsub : (C : Set (Fin 6)) ⊆ (({0, 1, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
        intro v hv; fin_cases v <;> first | decide | exact absurd hv h2 | exact absurd hv h3 |
          exact absurd hv h4
      exact Finset.Subset.antisymm (Finset.coe_subset.mp hsub)
        (Finset.coe_subset.mp (hC.2 (g6.isClique_of_mem_maximalCliquesFinset hmax5) hsub))
    · by_cases h3 : (3 : Fin 6) ∈ C
      · left
        have h4 : (4 : Fin 6) ∉ C := fun h4 ↦ (by decide : ¬g6.Adj 3 4) (hC.1 h3 h4 (by decide))
        have hsub : (C : Set (Fin 6)) ⊆ (({0, 1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
          intro v hv; fin_cases v <;> first | decide | exact absurd hv h4 | exact absurd hv h5
        exact Finset.Subset.antisymm (Finset.coe_subset.mp hsub)
          (Finset.coe_subset.mp (hC.2 (g6.isClique_of_mem_maximalCliquesFinset hmax3) hsub))
      · right; left
        have hsub : (C : Set (Fin 6)) ⊆ (({0, 1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
          intro v hv; fin_cases v <;> first | decide | exact absurd hv h3 | exact absurd hv h5
        exact Finset.Subset.antisymm (Finset.coe_subset.mp hsub)
          (Finset.coe_subset.mp (hC.2 (g6.isClique_of_mem_maximalCliquesFinset hmax4) hsub))
  · rintro (rfl | rfl | rfl) <;> assumption

private lemma g6_mem_nontrivialCliqueIntersections_012 :
    ({0, 1, 2} : Finset (Fin 6)) ∈ nontrivialCliqueIntersections g6 := by
  classical
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨(mem_cliqueIntersections_iff g6).mpr ⟨{{0, 1, 2, 3}, {0, 1, 2, 4}}, ?_, ?_, ?_⟩,
    by decide⟩
  · intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> exact (mem_maximalCliquesFinset_g6_iff _).mpr (by simp)
  · rw [Finset.card_pair (by decide)]
  · ext v; rw [mem_cliqueSetOfCliques_iff]; fin_cases v <;> decide

private lemma g6_mem_nontrivialCliqueIntersections_01 :
    ({0, 1} : Finset (Fin 6)) ∈ nontrivialCliqueIntersections g6 := by
  classical
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨(mem_cliqueIntersections_iff g6).mpr ⟨{{0, 1, 2, 3}, {0, 1, 5}}, ?_, ?_, ?_⟩,
    by decide⟩
  · intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> exact (mem_maximalCliquesFinset_g6_iff _).mpr (by simp)
  · rw [Finset.card_pair (by decide)]
  · ext v; rw [mem_cliqueSetOfCliques_iff]; fin_cases v <;> decide

private lemma g6_unique_clique_of_mem_345 {w : Fin 6} (hw : w ∈ ({3, 4, 5} : Finset (Fin 6)))
    {C D : Finset (Fin 6)}
    (hC : C = {0, 1, 2, 3} ∨ C = {0, 1, 2, 4} ∨ C = {0, 1, 5})
    (hD : D = {0, 1, 2, 3} ∨ D = {0, 1, 2, 4} ∨ D = {0, 1, 5})
    (hwC : w ∈ C) (hwD : w ∈ D) : C = D := by
  rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl <;>
    first | rfl | (exfalso; fin_cases w <;> (revert hw hwC hwD; decide))

/-- **Erratum counterexample (single-step projection of stage `3` of clean factor series)**:
Single-step projection `(cleanFactorSeries g6 2).project` of the tripartite stage `G_3` is *not*
isomorphic to `G_2 = cleanFactorSeries g6 1`: in `G_2`, vertices `0`, `1`, and `2` have no neighbors
in level `1` (at most `3` level-0 vertices `{3, 4, 5}` have a level-1 neighbor), whereas in
`(G_3).project`, projecting level `2` restores edges from `0` and `1` to `{0, 1, 2, 3}`, so `5`
level-0 vertices `{0, 1, 3, 4, 5}` have a level-1 neighbor. (Iterated projection recovers `B(g6)`
via `cleanFactorSeries_iterProject_iso`.) -/
theorem not_nonempty_project_cleanFactorSeries_two_iso :
    ¬Nonempty ((cleanFactorSeries g6 2).project.Iso (cleanFactorSeries g6 1)) := by
  classical
  rintro ⟨e⟩
  let active0 {W : Type _} [Fintype W] (M : MultipartiteGraph 3 W) : Finset W :=
    Finset.univ.filter fun u ↦ M.part u = 0 ∧ ∃ w, M.part w = 1 ∧ M.graph.Adj u w
  have hG2_sub : active0 (cleanFactorSeries g6 1) ⊆
      ({3, 4, 5} : Finset (Fin 6)).image (cfsToStage g6 0 1 (by omega)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨_, hu0, w, hw1, huw⟩ := hu
    obtain ⟨v, hv⟩ := (mem_level_cfsToStage_iff g6 1 (by omega)).mp
      ((MultipartiteGraph.mem_level_iff _).mpr hu0)
    have hv' : cfsToStage g6 0 1 (Nat.zero_le _) v = u := hv
    rw [← hv'] at huw ⊢
    obtain ⟨C, hw⟩ := (mem_level_cfsToStage_iff g6 1 (by omega)).mp
      ((MultipartiteGraph.mem_level_iff _).mpr hw1)
    have hw' : cfsToStage g6 1 1 (by omega) C = w := hw
    rw [← hw'] at huw
    have hv_ne0 : v ≠ (0 : Fin 6) := by
      intro hv0; subst hv0; apply huw.2
      obtain ⟨y01, hy01⟩ := exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections g6
        g6_mem_nontrivialCliqueIntersections_01
      refine ⟨y01.1, y01.2, Or.inr ⟨?_, rfl, ?_, by decide⟩⟩
      · have hC_in : C.1 ∈ cfsLevelOneCliques g6 2 (by omega) y01 := by
          rw [(cfsLevelTwo_v0_mem_nontrivialCliqueIntersections g6 y01).2, hy01,
            mem_containingCliques_iff]
          refine ⟨C.2, ?_⟩
          rcases (mem_maximalCliquesFinset_g6_iff C.1).mp C.2 with hC | hC | hC <;> simp [hC]
        exact (mem_cfsLevelNeighbors_succ_iff g6 (m := 1) (j := 1) (by omega) y01 C).mp
          ((mem_cfsLevelOneCliques_iff g6 (by omega) y01).mp hC_in).2
      · have h0_in : ((0 : Fin 6) : CFSLevelVertex g6 0) ∈
            cfsLevelNeighbors g6 2 0 (by omega) y01 := by
          rw [hy01]; change (0 : Fin 6) ∈ ({0, 1} : Finset (Fin 6)); decide
        exact (mem_cfsLevelNeighbors_succ_iff g6 (m := 1) (j := 0) (by omega) y01 (0 : Fin 6)).mp
          h0_in
    have hv_ne1 : v ≠ (1 : Fin 6) := by
      intro hv1; subst hv1; apply huw.2
      obtain ⟨y01, hy01⟩ := exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections g6
        g6_mem_nontrivialCliqueIntersections_01
      refine ⟨y01.1, y01.2, Or.inr ⟨?_, rfl, ?_, by decide⟩⟩
      · have hC_in : C.1 ∈ cfsLevelOneCliques g6 2 (by omega) y01 := by
          rw [(cfsLevelTwo_v0_mem_nontrivialCliqueIntersections g6 y01).2, hy01,
            mem_containingCliques_iff]
          refine ⟨C.2, ?_⟩
          rcases (mem_maximalCliquesFinset_g6_iff C.1).mp C.2 with hC | hC | hC <;> simp [hC]
        exact (mem_cfsLevelNeighbors_succ_iff g6 (m := 1) (j := 1) (by omega) y01 C).mp
          ((mem_cfsLevelOneCliques_iff g6 (by omega) y01).mp hC_in).2
      · have h1_in : ((1 : Fin 6) : CFSLevelVertex g6 0) ∈
            cfsLevelNeighbors g6 2 0 (by omega) y01 := by
          rw [hy01]; change (1 : Fin 6) ∈ ({0, 1} : Finset (Fin 6)); decide
        exact (mem_cfsLevelNeighbors_succ_iff g6 (m := 1) (j := 0) (by omega) y01 (1 : Fin 6)).mp
          h1_in
    have hv_ne2 : v ≠ (2 : Fin 6) := by
      intro hv2; subst hv2; apply huw.2
      obtain ⟨y012, hy012⟩ := exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections g6
        g6_mem_nontrivialCliqueIntersections_012
      refine ⟨y012.1, y012.2, Or.inr ⟨?_, rfl, ?_, by decide⟩⟩
      · have hC_in : C.1 ∈ cfsLevelOneCliques g6 2 (by omega) y012 := by
          rw [(cfsLevelTwo_v0_mem_nontrivialCliqueIntersections g6 y012).2, hy012,
            mem_containingCliques_iff]
          refine ⟨C.2, ?_⟩
          have h2C : (2 : Fin 6) ∈ C.1 := huw.1
          rcases (mem_maximalCliquesFinset_g6_iff C.1).mp C.2 with hC | hC | hC
          · simp [hC]
          · simp [hC]
          · exfalso; rw [hC] at h2C; revert h2C; decide
        exact (mem_cfsLevelNeighbors_succ_iff g6 (m := 1) (j := 1) (by omega) y012 C).mp
          ((mem_cfsLevelOneCliques_iff g6 (by omega) y012).mp hC_in).2
      · have h2_in : ((2 : Fin 6) : CFSLevelVertex g6 0) ∈
            cfsLevelNeighbors g6 2 0 (by omega) y012 := by
          rw [hy012]; change (2 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)); decide
        exact (mem_cfsLevelNeighbors_succ_iff g6 (m := 1) (j := 0) (by omega) y012 (2 : Fin 6)).mp
          h2_in
    have hv_fin : (v : Fin 6) ∈ ({3, 4, 5} : Finset (Fin 6)) := by
      fin_cases v <;>
        first | exact absurd rfl hv_ne0 | exact absurd rfl hv_ne1 |
          exact absurd rfl hv_ne2 | decide
    exact Finset.mem_image_of_mem _ hv_fin
  have hG2_le3 : (active0 (cleanFactorSeries g6 1)).card ≤ 3 :=
    (Finset.card_le_card hG2_sub).trans (Finset.card_image_le.trans (by decide))
  let s : Fin 2 → Finset (Fin 6) := ![{0, 1}, {0, 1, 2}]
  have hs : ∀ i, s i ∈ nontrivialCliqueIntersections g6 := by
    intro i; fin_cases i
    · exact g6_mem_nontrivialCliqueIntersections_01
    · exact g6_mem_nontrivialCliqueIntersections_012
  have hmono : StrictMono s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [s]; decide)
  obtain ⟨x3, hx3⟩ := charSeq_surjective_of_nontrivialCliqueIntersections g6 (by omega : 2 ≤ 3) s
    hs hmono
  have hG3p_active : ∀ v ∈ ({0, 1, 3, 4, 5} : Finset (Fin 6)),
      (⟨cfsToStage g6 0 2 (by omega) v, by
          intro h; have := congrArg Fin.val (cfsToStage_part g6 0 2 (by omega) v |>.symm.trans h)
          simp at this⟩ : (cleanFactorSeries g6 2).LowerVertex) ∈
        active0 (cleanFactorSeries g6 2).project := by
    intro v hv_mem
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · ext; simp only [MultipartiteGraph.project_part]
      rw [cfsToStage_part g6 0 2 (by omega) (v : CFSLevelVertex g6 0)]; rfl
    · have hex : ∃ C : CFSLevelVertex g6 1,
          (cleanFactorSeries g6 2).project.graph.Adj
            ⟨cfsToStage g6 0 2 (by omega) v, by
              intro h
              have := congrArg Fin.val (cfsToStage_part g6 0 2 (by omega) v |>.symm.trans h)
              simp at this⟩
            ⟨cfsToStage g6 1 2 (by omega) C, by
              intro h
              have := congrArg Fin.val (cfsToStage_part g6 1 2 (by omega) C |>.symm.trans h)
              simp at this⟩ := by
        let C3 : CFSLevelVertex g6 1 :=
          ⟨{0, 1, 2, 3}, (mem_maximalCliquesFinset_g6_iff _).mpr (Or.inl rfl)⟩
        let C4 : CFSLevelVertex g6 1 :=
          ⟨{0, 1, 2, 4}, (mem_maximalCliquesFinset_g6_iff _).mpr (Or.inr (Or.inl rfl))⟩
        let C5 : CFSLevelVertex g6 1 :=
          ⟨{0, 1, 5}, (mem_maximalCliquesFinset_g6_iff _).mpr (Or.inr (Or.inr rfl))⟩
        have hadj_x3 : ∀ w : CFSLevelVertex g6 0, w ∈ ({0, 1} : Finset (Fin 6)) →
            (cleanFactorSeries g6 2).graph.Adj
              (cfsToStage g6 0 2 (by omega) w) (cfsToStage g6 3 2 le_rfl x3) := by
          intro w hw
          have hw_char : charSeqElem g6 3 (by omega) x3 0 = ({0, 1} : Finset (Fin 6)) := by
            change charSeq g6 3 (by omega) x3 ⟨0, by omega⟩ = {0, 1}
            rw [hx3]; rfl
          have hw_nbr : w ∈ cfsLevelNeighbors g6 3 0 (by omega) x3 := by
            rw [← hw_char] at hw; exact hw
          exact ((cleanFactorSeries g6 2).graph.symm.symm _ _)
            ((mem_cfsLevelNeighbors_succ_iff g6 (m := 2) (j := 0) (by omega) x3 w).mp hw_nbr)
        have hC3_x3 : (cleanFactorSeries g6 2).graph.Adj
            (cfsToStage g6 1 2 (by omega) C3) (cfsToStage g6 3 2 le_rfl x3) := by
          have hC3_K : C3.1 ∈ containingCliques g6 (charSeqElem g6 3 (by omega) x3 1) := by
            have htop : charSeqElem g6 3 (by omega) x3 1 = {0, 1, 2} := by
              change charSeq g6 3 (by omega) x3 ⟨1, by omega⟩ = {0, 1, 2}
              rw [hx3]; rfl
            rw [htop, mem_containingCliques_iff]; exact ⟨C3.2, by decide⟩
          have hcl := ((charSeqInvariant g6 3 (by omega)).last_closed x3).2
          rw [hcl, mem_cfsLevelOneCliques_iff] at hC3_K
          exact ((cleanFactorSeries g6 2).graph.symm.symm _ _)
            ((mem_cfsLevelNeighbors_succ_iff g6 (m := 2) (j := 1) (by omega) x3 C3).mp hC3_K.2)
        have h_keep : ∀ (w : Fin 6) (C : CFSLevelVertex g6 1),
            w ∈ ({3, 4, 5} : Finset (Fin 6)) → (w : Fin 6) ∈ C.1 →
            (cleanFactorSeries g6 2).graph.Adj
              (cfsToStage g6 0 2 (by omega) w) (cfsToStage g6 1 2 (by omega) C) := by
          intro w C hw345 hwC
          let w0 : CFSLevelVertex g6 0 := w
          have h1a : (cleanFactorSeries g6 1).part (cfsToStage g6 0 1 (Nat.zero_le _) w0) ≠
              Fin.last 2 := by rw [cfsToStage_part g6 0 1 (Nat.zero_le _) w0]; decide
          have h1b : (cleanFactorSeries g6 1).part (cfsToStage g6 1 1 (by omega) C) ≠
              Fin.last 2 := by rw [cfsToStage_part g6 1 1 (by omega) C]; decide
          change (cleanFactorSeries g6 2).graph.Adj
            (cfsStepInl g6 1 (cfsToStage g6 0 1 (Nat.zero_le _) w0))
            (cfsStepInl g6 1 (cfsToStage g6 1 1 (by omega) C))
          rw [cfsStepInl_adj_cfsStepInl_of_part_ne_last g6 1 h1a h1b]
          refine ⟨hwC, ?_⟩
          rintro ⟨y, hy, hcase⟩
          let y2 : CFSLevelVertex g6 2 := ⟨y, hy⟩
          have hy_v0 := ((mem_nontrivialCliqueIntersections_iff g6).mp
            (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections g6 y2).1).1
          obtain ⟨S, hSsub, hS2, hS_eq⟩ := (mem_cliqueIntersections_iff g6).mp hy_v0
          have hwy : w0 ∈ cfsLevelNeighbors g6 2 0 (by omega) y2 := by
            rcases hcase with ⟨_, hpart, _, _⟩ | ⟨_, _, h2, _⟩
            · exfalso; change (0 : Fin 2) = 1 at hpart; exact absurd hpart (by decide)
            · exact (mem_cfsLevelNeighbors_succ_iff g6 (m := 1) (j := 0) (by omega)
                y2 w0).mpr h2
          have hw_in_O := (mem_cliqueSetOfCliques_iff).mp (hS_eq ▸ hwy)
          obtain ⟨D0, hD0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hCD0 : C.1 = D0 := g6_unique_clique_of_mem_345 hw345
            ((mem_maximalCliquesFinset_g6_iff C.1).mp C.2)
            ((mem_maximalCliquesFinset_g6_iff D0).mp (hSsub hD0S)) hwC (hw_in_O D0 hD0S)
          have hCy : C.1 ∈ S := hCD0 ▸ hD0S
          obtain ⟨D2, hD2S, hD2ne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) C.1
          exact hD2ne (g6_unique_clique_of_mem_345 hw345
            ((mem_maximalCliquesFinset_g6_iff D2).mp (hSsub hD2S))
            ((mem_maximalCliquesFinset_g6_iff C.1).mp C.2) (hw_in_O D2 hD2S) hwC)
        fin_cases v
        · exact ⟨C3, Or.inr ⟨by decide, cfsToStage g6 3 2 le_rfl x3, by simp,
            hadj_x3 (0 : Fin 6) (by decide), hC3_x3⟩⟩
        · exact ⟨C3, Or.inr ⟨by decide, cfsToStage g6 3 2 le_rfl x3, by simp,
            hadj_x3 (1 : Fin 6) (by decide), hC3_x3⟩⟩
        · exfalso; revert hv_mem; decide
        · exact ⟨C3, Or.inl (h_keep 3 C3 (by decide) (by simp [C3]))⟩
        · exact ⟨C4, Or.inl (h_keep 4 C4 (by decide) (by simp [C4]))⟩
        · exact ⟨C5, Or.inl (h_keep 5 C5 (by decide) (by simp [C5]))⟩
      obtain ⟨C, hC⟩ := hex
      exact ⟨⟨cfsToStage g6 1 2 (by omega) C, by
        intro h; have := congrArg Fin.val (cfsToStage_part g6 1 2 (by omega) C |>.symm.trans h)
        simp at this⟩,
        by ext; simp only [MultipartiteGraph.project_part]; rw [cfsToStage_part g6 1 2]; rfl,
        hC⟩
  have hG3p_ge5 : 5 ≤ (active0 (cleanFactorSeries g6 2).project).card := by
    let f : Fin 6 → (cleanFactorSeries g6 2).LowerVertex := fun v ↦
      ⟨cfsToStage g6 0 2 (by omega) v, by
        intro h; have := congrArg Fin.val (cfsToStage_part g6 0 2 (by omega) v |>.symm.trans h)
        simp at this⟩
    have hf_inj : Function.Injective f := fun a b h ↦
      cfsToStage_injective g6 0 2 (by omega) (congrArg Subtype.val h)
    have hsub : ({0, 1, 3, 4, 5} : Finset (Fin 6)).image f ⊆
        active0 (cleanFactorSeries g6 2).project := by
      intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw; exact hG3p_active v hv
    have hcard5 : (({0, 1, 3, 4, 5} : Finset (Fin 6)).image f).card = 5 := by
      rw [Finset.card_image_of_injective _ hf_inj]; decide
    exact le_of_eq_of_le hcard5.symm (Finset.card_le_card hsub)
  have heq_active : (active0 (cleanFactorSeries g6 2).project).image e.toGraphIso =
      active0 (cleanFactorSeries g6 1) := by
    ext z; rw [Finset.mem_image]; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Finset.mem_filter] at hu ⊢
      obtain ⟨_, hu0, w, hw1, huw⟩ := hu
      refine ⟨Finset.mem_univ _, (e.map_part u).trans hu0, e.toGraphIso w,
        (e.map_part w).trans hw1, e.toGraphIso.map_rel_iff.mpr huw⟩
    · intro hz; rw [Finset.mem_filter] at hz
      obtain ⟨_, hz0, w, hw1, hzw⟩ := hz
      refine ⟨e.toGraphIso.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        e.toGraphIso.symm w, ?_, ?_⟩, e.toGraphIso.apply_symm_apply z⟩
      · have hp := e.map_part (e.toGraphIso.symm z); simpa [hz0] using hp.symm
      · have hp := e.map_part (e.toGraphIso.symm w); simpa [hw1] using hp.symm
      · rw [← e.toGraphIso.map_rel_iff]; simpa using hzw
  have hcard_eq : (active0 (cleanFactorSeries g6 2).project).card =
      (active0 (cleanFactorSeries g6 1)).card := by
    rw [← heq_active, Finset.card_image_of_injective _ e.toGraphIso.injective]
  omega

/-- Literal universal negation of single-step projection inversion along `CFS(G)`:
not every stage `n + 1 ≥ 2` satisfies `(cleanFactorSeries G (n + 1)).project ≃
cleanFactorSeries G n`. -/
theorem not_forall_project_cleanFactorSeries_iso :
    ¬∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (n : ℕ),
      Nonempty ((cleanFactorSeries G (n + 1)).project.Iso (cleanFactorSeries G n)) := by
  intro h
  exact not_nonempty_project_cleanFactorSeries_two_iso (h (Fin 6) g6 1)

end ProjectionCounterexamples

end Papers.arxiv_2103_04447

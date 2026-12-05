module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Duffy, Todd Mullen, "An
   Analogue of Quasi-Transitivity for Edge-Coloured Graphs", arXiv:2105.08676,
   https://arxiv.org/abs/2105.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08676.EdgePartition
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Intersection of Equivalence Classes and Graphs with Three Classes

This module formalizes under standard Lean axioms Section 3 (lines 846–1258) of Christopher
Duffy and Todd Mullen, *An Analogue of Quasi-Transitivity for Edge-Coloured Graphs*
(`arXiv:2105.08676v1`): complete tripartite graphs, induced joins, overlapping equivalence classes,
the `K_4 - e` witness, the characterization of connected three-class graphs, and the infinite
non-complete-tripartite family from two paths and a universal vertex.

## Main declarations

- `IsCompleteTripartite`, `isCompleteTripartite_iff_exists_parts`
- `IsInducedJoin`, `isInducedJoin_iff_exists_iso_join`, `isInducedJoin_iff_not_connected_compl`
- `exists_mem_edgeVertices_inter_of_nontrivial`, `not_mem_minClosedEdges_of_mem_sdiff`
- `k4MinusE`, `card_colorEquivClass_k4MinusE`, `isCompleteTripartite_k4MinusE`
- `adj_of_mem_minClosedEdges_of_not_mem`, `adj_of_inter_and_sdiff_nonempty`,
  `not_mem_minClosedEdges_of_mem_inter`, `exists_mem_inter_of_mem_minClosedEdges`,
  `not_isInducedJoin_sdiff_and_inter`, `exists_minClosedEdges_between_sdiff`
- `isCompleteTripartite_of_nonempty_sdiff_inter`,
  `exists_edgeVertices_minClosedEdges_eq_univ_of_card_three`
- `twoPathsUniversal`, `card_colorEquivClass_twoPathsUniversal`,
  `not_isCompleteTripartite_twoPathsUniversal`,
  `exists_infinite_family_three_classes_not_completeTripartite`

## Source correspondence

Corresponds to `QT2EC_Publication_ArXiV_May_18,_2021.tex`:
- Section 3 (lines 855–887): `exists_mem_edgeVertices_inter_of_nontrivial`,
  `exists_mem_edgeVertices_inter_of_two_le_card`, `not_mem_minClosedEdges_of_mem_sdiff`.
- Section 3, Figure `\label{fig:K4-e}` (888–924): `k4MinusE`, `connected_k4MinusE`,
  `isCompleteTripartite_k4MinusE`, `card_colorEquivClass_k4MinusE`,
  `edgeVertices_k4MinusE_01_inter_03`, `edgeVertices_k4MinusE_01_inter_31`.
- Section 3, `\label{lem:tinylemma}` (928–994): `adj_of_mem_minClosedEdges_of_not_mem`
  (sharpened by omitting redundant connectedness and `V(S_e) \setminus V(S_f)` hypotheses).
- Section 3, `\label{thm:redmiddle}` (996–1034): `not_mem_minClosedEdges_of_mem_inter`.
- Section 3, `\label{lem:allred}` (1038–1118): `adj_of_inter_and_sdiff_nonempty`.
- Section 3, `\label{cor:allcross}` (1120–1133): `exists_mem_inter_of_mem_minClosedEdges`.
- Section 3, `\label{lem:notajoin}` (1136–1162): `not_isInducedJoin_sdiff_and_inter`.
- Section 3, `\label{lem:allblack}` (1164–1187): `minClosedEdges_eq_of_mem_sdiff`,
  `exists_minClosedEdges_between_sdiff` (proved on arbitrary vertex types).
- Section 3, `\label{thm:completetripartite}` (1194–1222):
  `isCompleteTripartite_of_nonempty_sdiff_inter`.
- Section 3, `\label{thm:3Equiv}` (1227–1242):
  `exists_edgeVertices_minClosedEdges_eq_univ_of_card_three`.
- Section 3 (1244–1258): `twoPathsUniversal`, `card_colorEquivClass_twoPathsUniversal`,
  `not_isCompleteTripartite_twoPathsUniversal`,
  `exists_infinite_family_three_classes_not_completeTripartite`, and `k = 1` sharpness
  `card_colorEquivClass_twoPathsUniversal_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08676

/-! ### 1. Complete Tripartite Graphs and Induced Joins -/

section TripartiteAndJoin

variable {V : Type*}

/-- A simple graph `G` is *complete tripartite* if it is complete multipartite and its
non-adjacency equivalence relation has exactly `3` parts. -/
@[expose] def IsCompleteTripartite (G : SimpleGraph V) : Prop :=
  ∃ h : G.IsCompleteMultipartite, Nat.card (Quotient h.setoid) = 3
/-- Definitional unfolding of `IsCompleteTripartite`. -/
lemma isCompleteTripartite_def (G : SimpleGraph V) :
    IsCompleteTripartite G =
      ∃ h : G.IsCompleteMultipartite, Nat.card (Quotient h.setoid) = 3 := rfl
/-- Logical characterization of `IsCompleteTripartite`. -/
@[grind =] theorem isCompleteTripartite_iff {G : SimpleGraph V} :
    IsCompleteTripartite G ↔
      ∃ h : G.IsCompleteMultipartite, Nat.card (Quotient h.setoid) = 3 := .rfl
/-- A complete tripartite graph is complete multipartite. -/
theorem IsCompleteTripartite.isCompleteMultipartite {G : SimpleGraph V}
    (h : IsCompleteTripartite G) : G.IsCompleteMultipartite := h.1
/-- Any witness to `SimpleGraph.IsPathGraph3Compl` rules out `IsCompleteTripartite`. -/
theorem IsCompleteTripartite.not_of_isPathGraph3Compl {G : SimpleGraph V} {v w₁ w₂ : V}
    (h : G.IsPathGraph3Compl v w₁ w₂) : ¬ IsCompleteTripartite G :=
  fun htri ↦ SimpleGraph.not_isCompleteMultipartite_iff_exists_isPathGraph3Compl.mpr ⟨v, w₁, w₂, h⟩
    htri.isCompleteMultipartite

/-- A simple graph `G` is complete tripartite if and only if its vertices partition into three
nonempty pairwise disjoint independent sets with every cross-edge present. -/
theorem isCompleteTripartite_iff_exists_parts {G : SimpleGraph V} :
    IsCompleteTripartite G ↔
      ∃ A B C : Set V, A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
        G.IsIndepSet A ∧ G.IsIndepSet B ∧ G.IsIndepSet C ∧
        (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧ (∀ a ∈ A, ∀ c ∈ C, G.Adj a c) ∧
        (∀ b ∈ B, ∀ c ∈ C, G.Adj b c) := by
  classical
  constructor
  · rintro ⟨h, hcard⟩
    have hfin : Finite (Quotient h.setoid) := Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite (Quotient h.setoid)
    let e : Quotient h.setoid ≃ Fin 3 :=
      Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)
    let P : Fin 3 → Set V := fun i ↦ {v : V | e (Quotient.mk h.setoid v) = i}
    have hP_ne : ∀ i : Fin 3, (P i).Nonempty := fun i ↦ by
      obtain ⟨v, hv⟩ := Quotient.mk_surjective (e.symm i)
      exact ⟨v, by change e (Quotient.mk h.setoid v) = i; rw [hv, e.apply_symm_apply]⟩
    have hP_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (P i) (P j) := fun hij ↦
      Set.disjoint_left.mpr fun _ hvi hvj ↦ hij (hvi.symm.trans hvj)
    have hP_indep : ∀ i : Fin 3, G.IsIndepSet (P i) := fun _ _ hu _ hv _ hadj ↦
      Quotient.exact (e.injective (hu.trans hv.symm)) hadj
    have hP_cross : ∀ {i j : Fin 3}, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v :=
      fun hij _ hu _ hv ↦ by
        by_contra hnadj; exact hij (hu.symm.trans ((congrArg e (Quotient.sound hnadj)).trans hv))
    refine ⟨P 0, P 1, P 2, hP_ne 0, hP_ne 1, hP_ne 2, hP_disj (by decide), hP_disj (by decide),
      hP_disj (by decide), Set.eq_univ_of_forall fun v ↦ ?_, hP_indep 0, hP_indep 1, hP_indep 2,
      hP_cross (by decide), hP_cross (by decide), hP_cross (by decide)⟩
    generalize hidx : e (Quotient.mk h.setoid v) = idx
    fin_cases idx
    · exact Or.inl (Or.inl hidx)
    · exact Or.inl (Or.inr hidx)
    · exact Or.inr hidx
  · rintro ⟨A, B, C, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩, hAB, hAC, hBC, huniv, hAi, hBi, hCi,
        hABe, hACe, hBCe⟩
    have hmem : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C := fun v ↦
      (huniv ▸ Set.mem_univ v : v ∈ A ∪ B ∪ C).elim (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl))
        (Or.inr ∘ Or.inr)
    have hsame_part : ∀ {u v : V}, ¬ G.Adj u v →
        (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ (u ∈ C ∧ v ∈ C) := fun hnadj ↦ by
      rcases hmem _ with hu | hu | hu <;> rcases hmem _ with hv | hv | hv
      · exact Or.inl ⟨hu, hv⟩
      · exact (hnadj (hABe _ hu _ hv)).elim
      · exact (hnadj (hACe _ hu _ hv)).elim
      · exact (hnadj (hABe _ hv _ hu).symm).elim
      · exact Or.inr (Or.inl ⟨hu, hv⟩)
      · exact (hnadj (hBCe _ hu _ hv)).elim
      · exact (hnadj (hACe _ hv _ hu).symm).elim
      · exact (hnadj (hBCe _ hv _ hu).symm).elim
      · exact Or.inr (Or.inr ⟨hu, hv⟩)
    have hpart_nadj : ∀ {u v : V},
        ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ (u ∈ C ∧ v ∈ C)) → ¬ G.Adj u v := by
      rintro u v (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩) hadj
      exacts [hAi hu hv hadj.ne hadj, hBi hu hv hadj.ne hadj, hCi hu hv hadj.ne hadj]
    have hm : G.IsCompleteMultipartite := ⟨fun x y z hxy hyz ↦ hpart_nadj <| by
      rcases hsame_part hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases hsame_part hyz with ⟨hy', hz⟩ | ⟨hy', hz⟩ | ⟨hy', hz⟩
      · exact Or.inl ⟨hx, hz⟩
      · exact (Set.disjoint_left.mp hAB hy hy').elim
      · exact (Set.disjoint_left.mp hAC hy hy').elim
      · exact (Set.disjoint_left.mp hAB hy' hy).elim
      · exact Or.inr (Or.inl ⟨hx, hz⟩)
      · exact (Set.disjoint_left.mp hBC hy hy').elim
      · exact (Set.disjoint_left.mp hAC hy' hy).elim
      · exact (Set.disjoint_left.mp hBC hy' hy).elim
      · exact Or.inr (Or.inr ⟨hx, hz⟩)⟩
    refine ⟨hm, ?_⟩
    let idx : V → Fin 3 := fun v ↦ if v ∈ A then 0 else if v ∈ B then 1 else 2
    have hidxA : ∀ {v : V}, v ∈ A → idx v = 0 := fun hv ↦ by simp [idx, hv]
    have hidxB : ∀ {v : V}, v ∈ B → idx v = 1 := fun hv ↦ by
      simp [idx, Set.disjoint_right.mp hAB hv, hv]
    have hidxC : ∀ {v : V}, v ∈ C → idx v = 2 := fun hv ↦ by
      simp [idx, Set.disjoint_right.mp hAC hv, Set.disjoint_right.mp hBC hv]
    let e : Quotient hm.setoid ≃ Fin 3 :=
      { toFun := Quotient.lift idx fun u v hr ↦ by
          rcases hsame_part hr with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
          exacts [(hidxA hu).trans (hidxA hv).symm, (hidxB hu).trans (hidxB hv).symm,
            (hidxC hu).trans (hidxC hv).symm]
        invFun := fun | 0 => Quotient.mk hm.setoid a₀ | 1 => Quotient.mk hm.setoid b₀
                      | 2 => Quotient.mk hm.setoid c₀
        left_inv := fun q ↦ by
          induction q using Quotient.inductionOn with | h v =>
          rcases hmem v with hv | hv | hv
          · simpa only [Quotient.lift_mk, hidxA hv] using
              Quotient.sound (s := hm.setoid) (hpart_nadj (Or.inl ⟨ha₀, hv⟩))
          · simpa only [Quotient.lift_mk, hidxB hv] using
              Quotient.sound (s := hm.setoid) (hpart_nadj (Or.inr (Or.inl ⟨hb₀, hv⟩)))
          · simpa only [Quotient.lift_mk, hidxC hv] using
              Quotient.sound (s := hm.setoid) (hpart_nadj (Or.inr (Or.inr ⟨hc₀, hv⟩)))
        right_inv := fun i ↦ by
          fin_cases i <;> [exact hidxA ha₀; exact hidxB hb₀; exact hidxC hc₀] }
    exact (Nat.card_congr e).trans (Nat.card_fin 3)

/-- A vertex subset `S : Set V` *induces a join* in `G` if `S` partitions into two nonempty
disjoint sets `A` and `B` such that every vertex in `A` is adjacent to every vertex in `B`. -/
@[expose] def IsInducedJoin (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b
/-- Definitional unfolding of `IsInducedJoin`. -/
lemma isInducedJoin_def (G : SimpleGraph V) (S : Set V) :
    IsInducedJoin G S =
      ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := rfl
/-- Logical characterization of `IsInducedJoin`. -/
@[grind =] theorem isInducedJoin_iff {G : SimpleGraph V} {S : Set V} :
    IsInducedJoin G S ↔
      ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := .rfl

/-- `IsInducedJoin G S` holds if and only if `G.induce S` is isomorphic to the complete join
`SimpleGraph.join` of two nonempty induced subgraphs of `G`. -/
theorem isInducedJoin_iff_exists_iso_join {G : SimpleGraph V} {S : Set V} :
    IsInducedJoin G S ↔
      ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧
        Nonempty (G.induce S ≃g (G.induce A).join (G.induce B)) := by
  classical
  constructor
  · rintro ⟨A, B, hA, hB, hdisj, hunion, hadj⟩
    refine ⟨A, B, hA, hB, ⟨?_⟩⟩
    have mem_B : ∀ {v : V}, v ∈ S → v ∉ A → v ∈ B := fun hv hvA ↦
      ((Set.mem_union _ _ _).mp (hunion ▸ hv)).resolve_left hvA
    exact
      { toFun := fun v ↦ if hv : v.1 ∈ A then Sum.inl ⟨v.1, hv⟩ else Sum.inr ⟨v.1, mem_B v.2 hv⟩
        invFun := fun | .inl a => ⟨a.1, hunion ▸ Or.inl a.2⟩
                      | .inr b => ⟨b.1, hunion ▸ Or.inr b.2⟩
        left_inv := fun v ↦ by by_cases hv : v.1 ∈ A <;> simp [hv]
        right_inv := fun
          | .inl a => by simp [a.2]
          | .inr b => by simp [Set.disjoint_right.mp hdisj b.2]
        map_rel_iff' := fun {u v} ↦ by
          by_cases hu : u.1 ∈ A <;> by_cases hv : v.1 ∈ A
          · simp [hu, hv]
          · simp [hu, hv, hadj u.1 hu v.1 (mem_B v.2 hv)]
          · simp [hu, hv, (hadj v.1 hv u.1 (mem_B u.2 hu)).symm]
          · simp [hu, hv] }
  · rintro ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨e⟩⟩
    let A' : Set V := {v : V | ∃ hv : v ∈ S, ∃ a : A, e ⟨v, hv⟩ = Sum.inl a}
    let B' : Set V := {v : V | ∃ hv : v ∈ S, ∃ b : B, e ⟨v, hv⟩ = Sum.inr b}
    refine ⟨A', B', ?_, ?_, ?_, ?_, ?_⟩
    · let w := e.symm (Sum.inl ⟨a₀, ha₀⟩); exact ⟨w.1, w.2, ⟨a₀, ha₀⟩, by simp [w]⟩
    · let w := e.symm (Sum.inr ⟨b₀, hb₀⟩); exact ⟨w.1, w.2, ⟨b₀, hb₀⟩, by simp [w]⟩
    · exact Set.disjoint_left.mpr fun _ ⟨_, _, ha⟩ ⟨_, _, hb⟩ ↦ by cases ha.symm.trans hb
    · ext v; refine ⟨fun h ↦ h.elim (fun ⟨hv, _⟩ ↦ hv) (fun ⟨hv, _⟩ ↦ hv), fun hv ↦ ?_⟩
      cases hval : e ⟨v, hv⟩ with
      | inl a => exact Or.inl ⟨hv, a, hval⟩
      | inr b => exact Or.inr ⟨hv, b, hval⟩
    · rintro u ⟨hu, a, hua⟩ v ⟨hv, b, hvb⟩
      have hadj_join : ((G.induce A).join (G.induce B)).Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩) := by
        rw [hua, hvb]; exact SimpleGraph.join_adj_inl_inr a b
      exact e.map_rel_iff.mp hadj_join

/-- For any nonempty subset `S : Set V`, `S` induces a join in `G` if and only if the complement
`(G.induce S)ᶜ` is disconnected. -/
theorem isInducedJoin_iff_not_connected_compl {G : SimpleGraph V} {S : Set V}
    (hS : S.Nonempty) : IsInducedJoin G S ↔ ¬ (G.induce S)ᶜ.Connected := by
  constructor
  · intro hij hconn
    obtain ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨e⟩⟩ := isInducedJoin_iff_exists_iso_join.mp hij
    let eCompl : (G.induce S)ᶜ ≃g (G.induce A)ᶜ ⊕g (G.induce B)ᶜ :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {x y} ↦ by
          rw [← SimpleGraph.compl_join_eq_sum_compl (G.induce A) (G.induce B)]
          simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv, ne_eq,
            e.map_rel_iff, e.injective.eq_iff] }
    have hpre : ((G.induce A)ᶜ ⊕g (G.induce B)ᶜ).Preconnected := fun x y ↦ by
      obtain ⟨p⟩ := hconn (eCompl.symm x) (eCompl.symm y)
      exact ⟨(p.map eCompl.toHom).copy (eCompl.apply_symm_apply x) (eCompl.apply_symm_apply y)⟩
    obtain ⟨p⟩ := hpre (Sum.inl ⟨a₀, ha₀⟩) (Sum.inr ⟨b₀, hb₀⟩)
    obtain ⟨d, _, hd₁, hd₂⟩ := p.exists_boundary_dart (Set.range Sum.inl) ⟨⟨a₀, ha₀⟩, rfl⟩
      (by rintro ⟨_, h⟩; cases h)
    rcases hd₁ with ⟨a, ha⟩
    cases hfst : d.fst with
    | inl a' =>
      cases hsnd : d.snd with
      | inl a'' => exact hd₂ ⟨a'', hsnd.symm⟩
      | inr b' => have hadj := d.adj; rw [hfst, hsnd] at hadj; simp at hadj
    | inr b' => rw [hfst] at ha; cases ha
  · intro hnconn
    have hne : Nonempty S := ⟨⟨hS.some, hS.some_mem⟩⟩
    have hnpre : ¬ (G.induce S)ᶜ.Preconnected := fun hpre ↦ hnconn ⟨hpre⟩
    rw [SimpleGraph.Preconnected] at hnpre; push Not at hnpre
    obtain ⟨x, y, hnreach⟩ := hnpre
    let A : Set V := {v : V | ∃ hv : v ∈ S, (G.induce S)ᶜ.Reachable x ⟨v, hv⟩}
    refine ⟨A, S \ A, ⟨x.1, x.2, .refl x⟩, ⟨y.1, y.2, fun ⟨_, hyr⟩ ↦ hnreach hyr⟩,
      Set.disjoint_left.mpr fun _ ha hb ↦ hb.2 ha, ?_, ?_⟩
    · ext v; refine ⟨fun h ↦ h.elim (fun ⟨hv, _⟩ ↦ hv) (fun ⟨hv, _⟩ ↦ hv), fun hv ↦
        (em (v ∈ A)).elim Or.inl fun hvA ↦ Or.inr ⟨hv, hvA⟩⟩
    · rintro a ⟨ha, har⟩ b ⟨hb, hbA⟩
      have hab : a ≠ b := fun h ↦ hbA ⟨hb, by subst h; exact har⟩
      by_contra hnadj
      exact hbA ⟨hb, har.trans (SimpleGraph.Adj.reachable
        (G := (G.induce S)ᶜ) ⟨fun heq ↦ hab (congrArg Subtype.val heq), hnadj⟩)⟩

end TripartiteAndJoin

/-! ### 2. Intersecting Classes, Cross-Edges, and the `K_4 - e` Witness -/

section IntersectingClassesAndK4MinusE

variable {V : Type*}

/-- Two edges belong to the same `\mathcal{C}_G`-equivalence class if and only if their minimal
closed edge sets coincide. -/
theorem colorEquivClass_mk_eq_iff {G : SimpleGraph V} {e f : G.edgeSet} :
    Quotient.mk (colorSameSetoid G) e = Quotient.mk (colorSameSetoid G) f ↔
      minClosedEdges G e = minClosedEdges G f := by
  rw [Quotient.eq, colorSameSetoid_r, colorSameRel_iff_mem_minClosedEdges,
    ← minClosedEdges_eq_iff_mem, eq_comm]

/-- Distinct `\mathcal{C}_G`-equivalence classes correspond to distinct minimal closed edge
sets. -/
theorem colorEquivClass_mk_ne_iff {G : SimpleGraph V} {e f : G.edgeSet} :
    Quotient.mk (colorSameSetoid G) e ≠ Quotient.mk (colorSameSetoid G) f ↔
      minClosedEdges G e ≠ minClosedEdges G f :=
  not_congr colorEquivClass_mk_eq_iff

/-- If `M : Set V` is a module of `G` and `d` has both endpoints in `M`, then every edge of
`minClosedEdges G d` has both endpoints in `M`. -/
theorem minClosedEdges_subset_within_isModule {G : SimpleGraph V} {M : Set V}
    (hM : G.IsModule M) {d : G.edgeSet} (hd : ∀ w ∈ (d : Sym2 V), w ∈ M) :
    minClosedEdges G d ⊆ {s : G.edgeSet | ∀ w ∈ (s : Sym2 V), w ∈ M} := by
  refine minClosedEdges_subset ⟨hd, fun s hs t ht hp3 ↦ hs ?_⟩
  obtain ⟨x, y, z, _, hnadj, hxy, hyz, rfl, rfl⟩ := hp3
  have hyM : y ∈ M := ht y (Sym2.mem_mk_left y z)
  have hzM : z ∈ M := ht z (Sym2.mem_mk_right y z)
  intro w hw; rcases Sym2.mem_iff.mp hw with hwx | hwy
  · rw [hwx]; by_contra hxM; exact hnadj ((hM hxM hyM hzM).mp hxy)
  · rw [hwy]; exact hyM

/-- In a connected graph `G` with at least two `\mathcal{C}_G`-equivalence classes, there exist
distinct equivalence classes `S_e ≠ S_f` whose vertex sets share a vertex. -/
theorem exists_mem_edgeVertices_inter_of_nontrivial {G : SimpleGraph V}
    (hG : G.Connected) (hnt : Nontrivial (ColorEquivClass G)) :
    ∃ (e f : G.edgeSet) (v : V),
      minClosedEdges G e ≠ minClosedEdges G f ∧
      v ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f) := by
  obtain ⟨q₁, q₂, hq_ne⟩ := hnt
  induction q₁ using Quotient.inductionOn with | h e =>
  induction q₂ using Quotient.inductionOn with | h f₀ =>
  have hef₀ : minClosedEdges G e ≠ minClosedEdges G f₀ := colorEquivClass_mk_ne_iff.mp hq_ne
  rcases e with ⟨z₁, hz₁⟩; induction z₁ using Sym2.ind with | _ u u' =>
  rcases f₀ with ⟨z₂, hz₂⟩; induction z₂ using Sym2.ind with | _ w w' =>
  let e₀ : G.edgeSet := ⟨s(u, u'), hz₁⟩; let f₀' : G.edgeSet := ⟨s(w, w'), hz₂⟩
  have hu : u ∈ edgeVertices G (minClosedEdges G e₀) :=
    mem_edgeVertices_left (self_mem_minClosedEdges e₀)
  by_cases hw : w ∈ edgeVertices G (minClosedEdges G e₀)
  · exact ⟨e₀, f₀', w, hef₀, hw, mem_edgeVertices_left (self_mem_minClosedEdges f₀')⟩
  · obtain ⟨p⟩ := hG u w
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart (edgeVertices G (minClosedEdges G e₀))
      hu hw
    let f : G.edgeSet := ⟨s(d.fst, d.snd), d.adj⟩
    exact ⟨e₀, f, d.fst, fun heq ↦ hdsnd (heq ▸ mem_edgeVertices_right (self_mem_minClosedEdges f)),
      hdfst, mem_edgeVertices_left (self_mem_minClosedEdges f)⟩

/-- Cardinality version: if `G` is connected and `2 ≤ Nat.card (ColorEquivClass G)`, there exist
distinct equivalence classes `S_e ≠ S_f` whose vertex sets intersect. -/
theorem exists_mem_edgeVertices_inter_of_two_le_card {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Nat.card (ColorEquivClass G)) :
    ∃ (e f : G.edgeSet) (v : V),
      minClosedEdges G e ≠ minClosedEdges G f ∧
      v ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f) := by
  have hnt : Nontrivial (ColorEquivClass G) := by
    by_contra hn; rw [not_nontrivial_iff_subsingleton] at hn
    by_cases hf : Finite (ColorEquivClass G)
    · let _ := Fintype.ofFinite (ColorEquivClass G)
      have hle : Nat.card (ColorEquivClass G) ≤ 1 := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr hn
      omega
    · let _ : Infinite (ColorEquivClass G) := not_finite_iff_infinite.mp hf
      have h0 : Nat.card (ColorEquivClass G) = 0 := Nat.card_eq_zero_of_infinite
      omega
  exact exists_mem_edgeVertices_inter_of_nontrivial hG hnt

/-- Every edge joining a vertex of `V(S_e) \ V(S_f)` to a vertex of `V(S_f) \ V(S_e)` belongs to
neither `S_e` nor `S_f`. -/
theorem not_mem_minClosedEdges_of_mem_sdiff {G : SimpleGraph V} {e f : G.edgeSet}
    {u v : V}
    (hu : u ∈ edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f))
    (hv : v ∈ edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e))
    (huv : G.Adj u v) :
    ⟨s(u, v), huv⟩ ∉ minClosedEdges G e ∧ ⟨s(u, v), huv⟩ ∉ minClosedEdges G f :=
  ⟨fun he ↦ hv.2 (mem_edgeVertices_right he), fun hf ↦ hu.2 (mem_edgeVertices_left hf)⟩

/-- The graph `K_4 - e` on `Fin 4`, obtained by deleting the edge `s(1, 2)` from `⊤`. -/
@[expose] def k4MinusE : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 2)}

/-- Adjacency characterization in `k4MinusE`. -/
@[simp, grind =] theorem k4MinusE_adj {u v : Fin 4} :
    k4MinusE.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(1, 2) := by
  simp [k4MinusE, SimpleGraph.deleteEdges_adj]

/-- Decidability of adjacency in `k4MinusE`. -/
instance instDecidableRelK4MinusEAdj : DecidableRel k4MinusE.Adj :=
  fun u v ↦ decidable_of_iff' (u ≠ v ∧ s(u, v) ≠ s(1, 2)) k4MinusE_adj

/-- `k4MinusE` is connected (vertex `0` is universal). -/
theorem connected_k4MinusE : k4MinusE.Connected :=
  SimpleGraph.Connected.of_isUniversal (v := (0 : Fin 4)) fun w hne ↦ by revert w hne; decide

/-- `k4MinusE` is complete tripartite with parts `{0}`, `{3}`, and `{1, 2}`. -/
theorem isCompleteTripartite_k4MinusE : IsCompleteTripartite k4MinusE := by
  rw [isCompleteTripartite_iff_exists_parts]
  refine ⟨{0}, {3}, {1, 2}, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨1, Or.inl rfl⟩,
    Set.disjoint_left.mpr (fun _ hx₁ hx₂ ↦ by simp_all),
    Set.disjoint_left.mpr (fun _ hx₁ hx₂ ↦ by simp_all),
    Set.disjoint_left.mpr (fun _ hx₁ hx₂ ↦ by simp_all),
    by ext x; fin_cases x <;> simp, Set.pairwise_singleton _ _, Set.pairwise_singleton _ _,
    fun x hx y hy hne ↦ by revert x y hx hy hne; decide,
    fun x hx y hy ↦ by subst hx hy; decide,
    fun x hx y hy ↦ by revert x y hx hy; decide,
    fun x hx y hy ↦ by revert x y hx hy; decide⟩

private def k4Edge03 : k4MinusE.edgeSet := ⟨s(0, 3), by decide⟩
private def k4Edge01 : k4MinusE.edgeSet := ⟨s(0, 1), by decide⟩
private def k4Edge02 : k4MinusE.edgeSet := ⟨s(0, 2), by decide⟩
private def k4Edge31 : k4MinusE.edgeSet := ⟨s(3, 1), by decide⟩
private def k4Edge32 : k4MinusE.edgeSet := ⟨s(3, 2), by decide⟩

/-- The bridge edge `s(0, 3)` forms a singleton equivalence class in `k4MinusE`. -/
theorem minClosedEdges_k4MinusE_03 :
    minClosedEdges k4MinusE ⟨s(0, 3), by decide⟩ = {⟨s(0, 3), by decide⟩} := by
  refine Set.Subset.antisymm (minClosedEdges_subset ⟨rfl, fun d hd s hs hp3 ↦ hd ?_⟩)
    (Set.singleton_subset_iff.mpr (self_mem_minClosedEdges _))
  obtain ⟨x, y, z, hxz, hnadj, hxy, hyz, rfl, hsz⟩ := hp3
  have hs0 : s(y, z) = s(0, 3) := congrArg Subtype.val (hsz.symm.trans hs)
  have hcheck : ∀ a b c : Fin 4,
      k4MinusE.Adj a b → k4MinusE.Adj b c → a ≠ c → ¬ k4MinusE.Adj a c →
      s(b, c) = s(0, 3) → s(a, b) = s(0, 3) := by decide
  exact Subtype.ext (hcheck x y z hxy hyz hxz hnadj hs0)

private lemma minClosedEdges_k4MinusE_pair_eq (e₁ e₂ : k4MinusE.edgeSet)
    (hcheck : ∀ a b c : Fin 4,
      k4MinusE.Adj a b → k4MinusE.Adj b c → a ≠ c → ¬ k4MinusE.Adj a c →
      (s(b, c) = e₁.1 ∨ s(b, c) = e₂.1) → (s(a, b) = e₁.1 ∨ s(a, b) = e₂.1))
    (hp3 : FormsInducedP3 k4MinusE e₂ e₁) :
    minClosedEdges k4MinusE e₁ = {e₁, e₂} := by
  refine Set.Subset.antisymm (minClosedEdges_subset ⟨Or.inl rfl, fun d hd s hs hds ↦ hd ?_⟩) ?_
  · obtain ⟨x, y, z, hxz, hnadj, hxy, hyz, rfl, hsz⟩ := hds
    have hs0 : s(y, z) = e₁.1 ∨ s(y, z) = e₂.1 := by rcases hs with rfl | rfl <;> simp [hsz]
    exact (hcheck x y z hxy hyz hxz hnadj hs0).elim (fun h ↦ Or.inl (Subtype.ext h))
      (fun h ↦ Or.inr (Subtype.ext h))
  · rintro d (rfl | rfl)
    · exact self_mem_minClosedEdges _
    · by_contra hnot
      exact (minClosedEdges_mem_closedEdgeFamily k4MinusE e₁).2 _ hnot _
        (self_mem_minClosedEdges _) hp3

/-- The equivalence class of `s(0, 1)` in `k4MinusE` is `{s(0, 1), s(0, 2)}`. -/
theorem minClosedEdges_k4MinusE_01 :
    minClosedEdges k4MinusE ⟨s(0, 1), by decide⟩ =
      {⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩} :=
  minClosedEdges_k4MinusE_pair_eq k4Edge01 k4Edge02 (by decide)
    ⟨2, 0, 1, by decide, by decide, by decide, by decide, Subtype.ext Sym2.eq_swap, rfl⟩

/-- The equivalence class of `s(3, 1)` in `k4MinusE` is `{s(3, 1), s(3, 2)}`. -/
theorem minClosedEdges_k4MinusE_31 :
    minClosedEdges k4MinusE ⟨s(3, 1), by decide⟩ =
      {⟨s(3, 1), by decide⟩, ⟨s(3, 2), by decide⟩} :=
  minClosedEdges_k4MinusE_pair_eq k4Edge31 k4Edge32 (by decide)
    ⟨2, 3, 1, by decide, by decide, by decide, by decide, Subtype.ext Sym2.eq_swap, rfl⟩

private def k4ClassIdx (e : k4MinusE.edgeSet) : Fin 3 :=
  if e.1 = s(0, 3) then 0 else if e.1 = s(0, 1) ∨ e.1 = s(0, 2) then 1 else 2

private def k4Rep : Fin 3 → k4MinusE.edgeSet | 0 => k4Edge03 | 1 => k4Edge01 | 2 => k4Edge31

private lemma minClosedEdges_k4MinusE_idx (e : k4MinusE.edgeSet) :
    minClosedEdges k4MinusE e = minClosedEdges k4MinusE (k4Rep (k4ClassIdx e)) := by
  have hadj : ∀ a b : Fin 4, k4MinusE.Adj a b →
      s(a, b) = s(0, 3) ∨ s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 2) ∨
      s(a, b) = s(3, 1) ∨ s(a, b) = s(3, 2) := by decide
  rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
  rcases hadj u v hz with h | h | h | h | h
  · rw [show (⟨s(u, v), hz⟩ : k4MinusE.edgeSet) = k4Edge03 from Subtype.ext h]; rfl
  · rw [show (⟨s(u, v), hz⟩ : k4MinusE.edgeSet) = k4Edge01 from Subtype.ext h]; rfl
  · rw [show (⟨s(u, v), hz⟩ : k4MinusE.edgeSet) = k4Edge02 from Subtype.ext h]
    refine minClosedEdges_eq_iff_mem.mpr ?_
    change k4Edge02 ∈ minClosedEdges k4MinusE ⟨s(0, 1), by decide⟩
    rw [minClosedEdges_k4MinusE_01]; exact Or.inr rfl
  · rw [show (⟨s(u, v), hz⟩ : k4MinusE.edgeSet) = k4Edge31 from Subtype.ext h]; rfl
  · rw [show (⟨s(u, v), hz⟩ : k4MinusE.edgeSet) = k4Edge32 from Subtype.ext h]
    refine minClosedEdges_eq_iff_mem.mpr ?_
    change k4Edge32 ∈ minClosedEdges k4MinusE ⟨s(3, 1), by decide⟩
    rw [minClosedEdges_k4MinusE_31]; exact Or.inr rfl

/-- Canonical equivalence `ColorEquivClass k4MinusE ≃ Fin 3`. -/
def colorEquivClassK4MinusEEquiv : ColorEquivClass k4MinusE ≃ Fin 3 :=
  have hrep_inj : ∀ {i j : Fin 3},
      minClosedEdges k4MinusE (k4Rep i) = minClosedEdges k4MinusE (k4Rep j) → i = j := by
    intro i j heq
    have hc : k4Rep i ∈ minClosedEdges k4MinusE (k4Rep j) := heq ▸ self_mem_minClosedEdges _
    have hc_val : ∀ {x y : k4MinusE.edgeSet}, x = y → x.1 = y.1 := fun h ↦ congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals dsimp only [k4Rep, k4Edge03, k4Edge01, k4Edge31] at hc
    · rw [minClosedEdges_k4MinusE_01] at hc
      rcases hc with h | h <;> exact absurd (hc_val h) (by decide)
    · rw [minClosedEdges_k4MinusE_31] at hc
      rcases hc with h | h <;> exact absurd (hc_val h) (by decide)
    · rw [minClosedEdges_k4MinusE_03] at hc
      exact absurd (hc_val hc) (by decide)
    · rw [minClosedEdges_k4MinusE_31] at hc
      rcases hc with h | h <;> exact absurd (hc_val h) (by decide)
    · rw [minClosedEdges_k4MinusE_03] at hc
      exact absurd (hc_val hc) (by decide)
    · rw [minClosedEdges_k4MinusE_01] at hc
      rcases hc with h | h <;> exact absurd (hc_val h) (by decide)
  { toFun := Quotient.lift k4ClassIdx fun e f hrel ↦ hrep_inj <|
      (minClosedEdges_k4MinusE_idx e).symm.trans <|
        (colorEquivClass_mk_eq_iff.mp (Quotient.sound hrel)).trans (minClosedEdges_k4MinusE_idx f)
    invFun := fun i ↦ Quotient.mk (colorSameSetoid k4MinusE) (k4Rep i)
    left_inv := fun q ↦ by
      induction q using Quotient.inductionOn with | h e =>
      exact colorEquivClass_mk_eq_iff.mpr (minClosedEdges_k4MinusE_idx e).symm
    right_inv := fun i ↦ hrep_inj (minClosedEdges_k4MinusE_idx (k4Rep i)).symm }

/-- `k4MinusE` (`K_4 - e`) has exactly `3` equivalence classes. -/
theorem card_colorEquivClass_k4MinusE : Nat.card (ColorEquivClass k4MinusE) = 3 :=
  (Nat.card_congr colorEquivClassK4MinusEEquiv).trans (Nat.card_fin 3)

/-- In `k4MinusE`, the vertex intersection of `S_{01}` and `S_{03}` is the singleton `{0}`. -/
theorem edgeVertices_k4MinusE_01_inter_03 :
    edgeVertices k4MinusE (minClosedEdges k4MinusE ⟨s(0, 1), by decide⟩) ∩
      edgeVertices k4MinusE (minClosedEdges k4MinusE ⟨s(0, 3), by decide⟩) = {0} := by
  rw [minClosedEdges_k4MinusE_01, minClosedEdges_k4MinusE_03]
  ext v
  simp only [Set.mem_inter_iff, mem_edgeVertices_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  fin_cases v <;> decide

/-- In `k4MinusE`, the vertex intersection of `S_{01}` and `S_{31}` is the non-adjacent pair
`{1, 2}` of cardinality `2`. -/
theorem edgeVertices_k4MinusE_01_inter_31 :
    edgeVertices k4MinusE (minClosedEdges k4MinusE ⟨s(0, 1), by decide⟩) ∩
      edgeVertices k4MinusE (minClosedEdges k4MinusE ⟨s(3, 1), by decide⟩) = {1, 2} ∧
    (edgeVertices k4MinusE (minClosedEdges k4MinusE ⟨s(0, 1), by decide⟩) ∩
      edgeVertices k4MinusE (minClosedEdges k4MinusE ⟨s(3, 1), by decide⟩)).ncard = 2 ∧
    ¬ k4MinusE.Adj 1 2 := by
  have hinter : edgeVertices k4MinusE (minClosedEdges k4MinusE ⟨s(0, 1), by decide⟩) ∩
      edgeVertices k4MinusE (minClosedEdges k4MinusE ⟨s(3, 1), by decide⟩) = {1, 2} := by
    rw [minClosedEdges_k4MinusE_01, minClosedEdges_k4MinusE_31]
    ext v
    simp only [Set.mem_inter_iff, mem_edgeVertices_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    fin_cases v <;> decide
  exact ⟨hinter, by rw [hinter, Set.ncard_pair (by decide)], by decide⟩

end IntersectingClassesAndK4MinusE

/-! ### 3. Overlapping Equivalence Classes `S_e` and `S_f` -/

section OverlappingClasses

variable {V : Type*}

/-- If `x ∉ V(S_e)`, `uv, vx ∈ S_f`, `uy ∈ S_e`, and `vy ∉ S_f`, then `G.Adj u x`. -/
theorem adj_of_mem_minClosedEdges_of_not_mem {G : SimpleGraph V} {e f : G.edgeSet}
    {u v x y : V} (hx : x ∉ edgeVertices G (minClosedEdges G e))
    (huv_adj : G.Adj u v) (huv : ⟨s(u, v), huv_adj⟩ ∈ minClosedEdges G f)
    (hvx_adj : G.Adj v x) (hvx : ⟨s(v, x), hvx_adj⟩ ∈ minClosedEdges G f)
    (huy_adj : G.Adj u y) (huy : ⟨s(u, y), huy_adj⟩ ∈ minClosedEdges G e)
    (hvy_not : ∀ hvy : G.Adj v y, ⟨s(v, y), hvy⟩ ∉ minClosedEdges G f) :
    G.Adj u x := by
  have hef : minClosedEdges G e ≠ minClosedEdges G f := fun heq ↦
    hx (heq ▸ mem_edgeVertices_right hvx)
  have hvu_eq : minClosedEdges G ⟨s(v, u), huv_adj.symm⟩ = minClosedEdges G f :=
    minClosedEdges_eq_iff_mem.mpr (by convert huv using 1; exact Subtype.ext Sym2.eq_swap)
  have huy_eq : minClosedEdges G ⟨s(u, y), huy_adj⟩ = minClosedEdges G e :=
    minClosedEdges_eq_iff_mem.mpr huy
  have hvy : G.Adj v y :=
    adj_of_minClosedEdges_ne huv_adj.symm huy_adj (by rw [hvu_eq, huy_eq]; exact hef.symm)
  have hyx : G.Adj y x := adj_of_minClosedEdges_ne hvy.symm hvx_adj <| by
    rw [minClosedEdges_eq_iff_mem.mpr hvx]; intro heq
    exact hvy_not hvy (by
      have h : ⟨s(y, v), hvy.symm⟩ ∈ minClosedEdges G f := heq ▸ self_mem_minClosedEdges _
      convert h using 1; exact Subtype.ext Sym2.eq_swap)
  exact adj_of_minClosedEdges_ne huy_adj hyx <| by
    rw [huy_eq]; intro heq; exact hx (mem_edgeVertices_right (heq.symm ▸ self_mem_minClosedEdges _))

private lemma exists_adj_inter_sdiff {G : SimpleGraph V} {e f : G.edgeSet}
    (hsdiff : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    ∃ a ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f),
      ∃ c ∈ edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f),
        G.Adj c a := by
  obtain ⟨a₁, ha₁⟩ := hint; obtain ⟨c₁, hc₁⟩ := hsdiff
  obtain ⟨p⟩ := connected_edgeSubgraph_minClosedEdges G e ⟨a₁, ha₁.1⟩ ⟨c₁, hc₁.1⟩
  obtain ⟨d, _, hdfst, hdsnd⟩ :=
    p.exists_boundary_dart {w | w.1 ∈ edgeVertices G (minClosedEdges G f)} ha₁.2 hc₁.2
  exact ⟨d.fst.1, ⟨d.fst.2, hdfst⟩, d.snd.1, ⟨d.snd.2, hdsnd⟩, d.adj.1.symm⟩

private lemma adj_edgeVertices_of_mem_sdiff_left {G : SimpleGraph V} {e f : G.edgeSet}
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    ∀ u ∈ edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f),
      ∀ v ∈ edgeVertices G (minClosedEdges G f), G.Adj u v := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hba₀⟩ := exists_adj_inter_sdiff hfe (Set.inter_comm _ _ ▸ hint)
  have hb₀_all := adj_all_edgeVertices_minClosedEdges_of_not_mem hb₀.2 ha₀.2 hba₀
  exact fun u hu v hv ↦ adj_all_edgeVertices_minClosedEdges_of_not_mem hu.2 hb₀.1
    (hb₀_all u hu.1).symm v hv

/-- If `V(S_e) \ V(S_f)`, `V(S_f) \ V(S_e)`, and `V(S_e) ∩ V(S_f)` are all nonempty, then every
vertex of `V(S_e) \ V(S_f)` is adjacent to every vertex of `V(S_f)`, and symmetrically every
vertex of `V(S_f) \ V(S_e)` is adjacent to every vertex of `V(S_e)`. -/
theorem adj_of_inter_and_sdiff_nonempty {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    (∀ u ∈ edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f),
      ∀ v ∈ edgeVertices G (minClosedEdges G f), G.Adj u v) ∧
    (∀ v ∈ edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e),
      ∀ u ∈ edgeVertices G (minClosedEdges G e), G.Adj v u) :=
  ⟨adj_edgeVertices_of_mem_sdiff_left hfe hint,
    adj_edgeVertices_of_mem_sdiff_left hef (Set.inter_comm _ _ ▸ hint)⟩

private lemma not_mem_minClosedEdges_right_of_mem_inter {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    {u v : V}
    (hu : u ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f))
    (hv : v ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f))
    (huv : G.Adj u v) : ⟨s(u, v), huv⟩ ∉ minClosedEdges G f := by
  intro hf
  have hred := adj_of_inter_and_sdiff_nonempty hef hfe ⟨u, hu⟩
  let T : Set G.edgeSet := {s | ∀ w ∈ (s : Sym2 V),
    w ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)}
  have hsub : minClosedEdges G f ⊆ T := minClosedEdges_eq_iff_mem.mpr hf ▸
    minClosedEdges_subset ⟨fun w hw ↦ (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv),
      fun d hd s hs hp3 ↦ hd fun w hw ↦ by
        obtain ⟨x, y, z, _, hnadj, hxy, _, rfl, rfl⟩ := hp3
        have hy := hs y (Sym2.mem_mk_left y z); have hz := hs z (Sym2.mem_mk_right y z)
        rcases Sym2.mem_iff.mp hw with hwx | hwy
        · rw [hwx]; by_contra hx; by_cases hxf : x ∈ edgeVertices G (minClosedEdges G f)
          · exact hnadj (hred.2 x ⟨hxf, fun hxe ↦ hx ⟨hxe, hxf⟩⟩ z hz.1)
          · exact hnadj (adj_all_edgeVertices_minClosedEdges_of_not_mem hxf hy.2 hxy z hz.2)
        · rw [hwy]; exact hy⟩
  obtain ⟨b, hb⟩ := hfe; obtain ⟨s, hs, hbs⟩ := hb.1; exact hb.2 (hsub hs b hbs).1

/-- If `V(S_e) \ V(S_f)`, `V(S_f) \ V(S_e)`, and `V(S_e) ∩ V(S_f)` are all nonempty, then no edge
with both endpoints in `V(S_e) ∩ V(S_f)` belongs to `S_e` or `S_f`. -/
theorem not_mem_minClosedEdges_of_mem_inter {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    {u v : V}
    (hu : u ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f))
    (hv : v ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f))
    (huv : G.Adj u v) :
    ⟨s(u, v), huv⟩ ∉ minClosedEdges G e ∧ ⟨s(u, v), huv⟩ ∉ minClosedEdges G f :=
  ⟨not_mem_minClosedEdges_right_of_mem_inter hfe hef (Set.inter_comm _ _ ▸ hu)
      (Set.inter_comm _ _ ▸ hv) huv,
    not_mem_minClosedEdges_right_of_mem_inter hef hfe hu hv huv⟩

private lemma exists_mem_inter_of_mem_minClosedEdges_right {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    ∀ s ∈ minClosedEdges G f,
      ∃ w ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f),
        w ∈ (s : Sym2 V) := by
  intro s hs; by_contra hno; push Not at hno
  have hred := adj_edgeVertices_of_mem_sdiff_left hef (Set.inter_comm _ _ ▸ hint)
  let T : Set G.edgeSet := {d | ∀ w ∈ (d : Sym2 V),
    w ∈ edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)}
  have hsub : minClosedEdges G f ⊆ T := minClosedEdges_eq_iff_mem.mpr hs ▸
    minClosedEdges_subset ⟨fun w hw ↦ ⟨⟨s, hs, hw⟩, fun hwe ↦ hno w ⟨hwe, ⟨s, hs, hw⟩⟩ hw⟩,
      fun d hd t ht hp3 ↦ hd fun w hw ↦ by
        obtain ⟨x, y, z, _, hnadj, hxy, _, rfl, rfl⟩ := hp3
        have hy := ht y (Sym2.mem_mk_left y z); have hz := ht z (Sym2.mem_mk_right y z)
        rcases Sym2.mem_iff.mp hw with hwx | hwy
        · rw [hwx]; by_contra hx; by_cases hxf : x ∈ edgeVertices G (minClosedEdges G f)
          · exact hnadj (hred z hz x (by by_contra hne; exact hx ⟨hxf, hne⟩)).symm
          · exact hnadj (adj_all_edgeVertices_minClosedEdges_of_not_mem hxf hy.1 hxy z hz.1)
        · rw [hwy]; exact hy⟩
  obtain ⟨a, ha⟩ := hint; obtain ⟨t, ht, hat⟩ := ha.2; exact (hsub ht a hat).2 ha.1

/-- If `V(S_e) \ V(S_f)`, `V(S_f) \ V(S_e)`, and `V(S_e) ∩ V(S_f)` are all nonempty, then every
edge in `S_e` and every edge in `S_f` has an endpoint in `V(S_e) ∩ V(S_f)`. -/
theorem exists_mem_inter_of_mem_minClosedEdges {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    (∀ s ∈ minClosedEdges G e,
      ∃ w ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f),
        w ∈ (s : Sym2 V)) ∧
    (∀ s ∈ minClosedEdges G f,
      ∃ w ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f),
        w ∈ (s : Sym2 V)) :=
  ⟨fun s hs ↦ by
    obtain ⟨w, hw, hws⟩ := exists_mem_inter_of_mem_minClosedEdges_right hfe
      (Set.inter_comm _ _ ▸ hint) s hs
    exact ⟨w, Set.inter_comm _ _ ▸ hw, hws⟩,
    exists_mem_inter_of_mem_minClosedEdges_right hef hint⟩

private lemma not_isInducedJoin_of_subset_edgeVertices {G : SimpleGraph V} {e : G.edgeSet}
    {S : Set V} (hS : S ⊆ edgeVertices G (minClosedEdges G e))
    (hcross_e : ∃ u ∈ S, ∃ v ∉ S, u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V))
    (hjoin_comp : ∀ u ∈ S, ∀ v ∈ edgeVertices G (minClosedEdges G e) \ S, G.Adj u v) :
    ¬ IsInducedJoin G S := by
  rintro ⟨A, B, hA, hB, hdisj, hunion, hadj⟩
  obtain ⟨u, huS, v, hvS, hue, hve⟩ := hcross_e
  have hmem_uv : ∀ t ∈ (e : Sym2 V), t = u ∨ t = v := fun t ht ↦ by
    rcases e with ⟨z, _⟩; induction z using Sym2.ind with | _ a b =>
    have huv_ne : u ≠ v := fun h ↦ hvS (h ▸ huS)
    rcases Sym2.mem_iff.mp ht with rfl | rfl <;> rcases Sym2.mem_iff.mp hue with ha | hb <;>
      rcases Sym2.mem_iff.mp hve with ha' | hb'
    exacts [Or.inl ha.symm, Or.inl ha.symm, Or.inr ha'.symm, (huv_ne (hb.trans hb'.symm)).elim,
      (huv_ne (ha.trans ha'.symm)).elim, Or.inr hb'.symm, Or.inl hb.symm, Or.inl hb.symm]
  have haux : ∀ (X Y : Set V), Y.Nonempty → Disjoint X Y → X ∪ Y = S →
      (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) → u ∈ X → False := by
    intro X Y ⟨y₀, hy₀⟩ hXYdisj hXYunion hXYadj huX
    let T : Set G.edgeSet := {s ∈ minClosedEdges G e | ∀ t ∈ (s : Sym2 V), t ∉ Y}
    have heT : e ∈ T := ⟨self_mem_minClosedEdges e, fun t ht htY ↦
      (hmem_uv t ht).elim (fun htu ↦ Set.disjoint_left.mp hXYdisj (htu ▸ huX) htY)
        (fun htv ↦ hvS (htv ▸ hXYunion ▸ Or.inr htY))⟩
    have hT_mem : T ∈ closedEdgeFamily G e := by
      refine ⟨heT, fun d hd s hs hp3 ↦ hd ⟨?_, fun t ht htY ↦ ?_⟩⟩
      · by_contra hd_not; exact (minClosedEdges_mem_closedEdgeFamily G e).2 d hd_not s hs.1 hp3
      · obtain ⟨x, y, z', _, hnadj, _, hyz', hd_eq, hs_eq⟩ := hp3
        have hs_val : (s : Sym2 V) = s(y, z') := congrArg Subtype.val hs_eq
        have hd_val : (d : Sym2 V) = s(x, y) := congrArg Subtype.val hd_eq
        have hy_not : y ∉ Y := hs.2 y (hs_val ▸ Sym2.mem_mk_left y z')
        have hz_not : z' ∉ Y := hs.2 z' (hs_val ▸ Sym2.mem_mk_right y z')
        have hxY : x ∈ Y := (Sym2.mem_iff.mp (by rw [← hd_val]; exact ht)).elim
          (fun h ↦ by rw [← h]; exact htY) (fun h ↦ (hy_not (by rw [← h]; exact htY)).elim)
        have hz_ve : z' ∈ edgeVertices G (minClosedEdges G e) :=
          mem_edgeVertices_right (by rw [← hs_eq]; exact hs.1)
        by_cases hzS : z' ∈ S
        · exact hnadj (hXYadj z' (((Set.mem_union _ _ _).mp
            (hXYunion.symm ▸ hzS)).resolve_right hz_not) x hxY).symm
        · exact hnadj (hjoin_comp x (hXYunion ▸ Or.inr hxY) z' ⟨hz_ve, hzS⟩)
    obtain ⟨s, hs, hys⟩ := hS (by rw [← hXYunion]; exact Or.inr hy₀)
    exact (minClosedEdges_subset hT_mem hs).2 y₀ hys hy₀
  rcases (Set.mem_union _ _ _).mp (hunion.symm ▸ huS) with huA | huB
  · exact haux A B hB hdisj hunion hadj huA
  · exact haux B A hA hdisj.symm (Set.union_comm A B ▸ hunion)
      (fun b hb a ha ↦ (hadj a ha b hb).symm) huB

private lemma e_endpoints_inter_sdiff {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    ∃ a ∈ edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f),
      ∃ b ∈ edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f),
        a ∈ (e : Sym2 V) ∧ b ∈ (e : Sym2 V) := by
  obtain ⟨w, hwI, hwe⟩ :=
    (exists_mem_inter_of_mem_minClosedEdges hef hfe hint).1 e (self_mem_minClosedEdges e)
  rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ a b =>
  have ha := mem_edgeVertices_left (self_mem_minClosedEdges ⟨s(a, b), hz⟩)
  have hb := mem_edgeVertices_right (self_mem_minClosedEdges ⟨s(a, b), hz⟩)
  rcases Sym2.mem_iff.mp hwe with hwa | hwb
  · rw [hwa] at hwI
    exact ⟨a, hwI, b, ⟨hb, fun hbf ↦ (@not_mem_minClosedEdges_of_mem_inter _ G _ f hef hfe _ _
      hwI ⟨hb, hbf⟩ hz).1 (self_mem_minClosedEdges _)⟩,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  · rw [hwb] at hwI
    exact ⟨b, hwI, a, ⟨ha, fun haf ↦ (@not_mem_minClosedEdges_of_mem_inter _ G _ f hef hfe _ _
      ⟨ha, haf⟩ hwI hz).1 (self_mem_minClosedEdges _)⟩,
      Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩

private lemma not_isInducedJoin_sdiff_left {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    ¬ IsInducedJoin G
      (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)) := by
  have hred := adj_of_inter_and_sdiff_nonempty hef hfe hint
  obtain ⟨a, haI, b, hbD, hae, hbe⟩ := e_endpoints_inter_sdiff hef hfe hint
  exact not_isInducedJoin_of_subset_edgeVertices Set.sdiff_subset
    ⟨b, hbD, a, fun ha' ↦ ha'.2 haI.2, hbe, hae⟩
    fun u hu v hv ↦ hred.1 u hu v (by by_contra hvf; exact hv.2 ⟨hv.1, hvf⟩)

/-- If `V(S_e) \ V(S_f)`, `V(S_f) \ V(S_e)`, and `V(S_e) ∩ V(S_f)` are all nonempty, then none of
those three vertex sets induces a join in `G`. -/
theorem not_isInducedJoin_sdiff_and_inter {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    ¬ IsInducedJoin G
      (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)) ∧
    ¬ IsInducedJoin G
      (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)) ∧
    ¬ IsInducedJoin G
      (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)) := by
  refine ⟨not_isInducedJoin_sdiff_left hef hfe hint,
    not_isInducedJoin_sdiff_left hfe hef (Set.inter_comm _ _ ▸ hint), ?_⟩
  have hred := adj_of_inter_and_sdiff_nonempty hef hfe hint
  obtain ⟨a, haI, b, hbD, hae, hbe⟩ := e_endpoints_inter_sdiff hef hfe hint
  exact not_isInducedJoin_of_subset_edgeVertices Set.inter_subset_left
    ⟨a, haI, b, fun hb' ↦ hbD.2 hb'.2, hae, hbe⟩
    fun u hu v hv ↦ (hred.1 v ⟨hv.1, fun hvf ↦ hv.2 ⟨hv.1, hvf⟩⟩ u hu.2).symm

/-- Every pair of edges bridging `V(S_e) \ V(S_f)` and `V(S_f) \ V(S_e)` belongs to the same
`\mathcal{C}_G`-equivalence class whenever `V(S_e) \ V(S_f)`, `V(S_f) \ V(S_e)`, and
`V(S_e) ∩ V(S_f)` are all nonempty. -/
theorem minClosedEdges_eq_of_mem_sdiff {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty)
    {u₁ u₂ v₁ v₂ : V}
    (hu₁ : u₁ ∈ edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f))
    (hu₂ : u₂ ∈ edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f))
    (hv₁ : v₁ ∈ edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e))
    (hv₂ : v₂ ∈ edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e))
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    minClosedEdges G ⟨s(u₁, v₁), h₁⟩ = minClosedEdges G ⟨s(u₂, v₂), h₂⟩ := by
  have hred := adj_of_inter_and_sdiff_nonempty hef hfe hint
  have hnojoin := not_isInducedJoin_sdiff_and_inter hef hfe hint
  let C : Set V := edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)
  let B : Set V := edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)
  have hwalk : ∀ (S : Set V), (G.induce S)ᶜ.Connected →
      ∀ (u : V), (∀ x : S, G.Adj u x.1) → ∀ x y : S,
      (hux : G.Adj u x.1) → (huy : G.Adj u y.1) →
      minClosedEdges G ⟨s(u, x.1), hux⟩ = minClosedEdges G ⟨s(u, y.1), huy⟩ := by
    intro S hconn u hall x y hux huy
    obtain ⟨p⟩ := hconn x y
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have hub : G.Adj u b.1 := hall b
      have hp3 := (formsInducedP3_mk_iff hux.symm hub).mpr ⟨fun h ↦ hab.1 (Subtype.ext h), hab.2⟩
      have hmem : ⟨s(a.1, u), hux.symm⟩ ∈ minClosedEdges G ⟨s(u, b.1), hub⟩ := by
        by_contra hnot
        exact (minClosedEdges_mem_closedEdgeFamily G _).2 _ hnot _ (self_mem_minClosedEdges _) hp3
      have hswap : (⟨s(u, a.1), hux⟩ : G.edgeSet) = ⟨s(a.1, u), hux.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      have hstep : minClosedEdges G ⟨s(u, a.1), hux⟩ = minClosedEdges G ⟨s(u, b.1), hub⟩ := by
        rw [hswap]; exact minClosedEdges_eq_iff_mem.mpr hmem
      exact hstep.trans (ih hub huy)
  have h12 : G.Adj u₁ v₂ := hred.1 u₁ hu₁ v₂ hv₂.1
  have hswap1 : (⟨s(u₁, v₂), h12⟩ : G.edgeSet) = ⟨s(v₂, u₁), h12.symm⟩ :=
    Subtype.ext Sym2.eq_swap
  have hswap2 : (⟨s(u₂, v₂), h₂⟩ : G.edgeSet) = ⟨s(v₂, u₂), h₂.symm⟩ :=
    Subtype.ext Sym2.eq_swap
  refine (hwalk B ((isInducedJoin_iff_not_connected_compl hfe).not_left.mp hnojoin.2.1)
    u₁ (fun x ↦ hred.1 u₁ hu₁ x.1 x.2.1) ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h₁ h12).trans ?_
  rw [hswap1, hswap2]
  exact hwalk C ((isInducedJoin_iff_not_connected_compl hef).not_left.mp hnojoin.1)
    v₂ (fun x ↦ hred.2 v₂ hv₂ x.1 x.2.1) ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h12.symm h₂.symm

/-- If `V(S_e) \ V(S_f)`, `V(S_f) \ V(S_e)`, and `V(S_e) ∩ V(S_f)` are all nonempty, then all
edges with one endpoint in `V(S_e) \ V(S_f)` and the other in `V(S_f) \ V(S_e)` lie in a single
equivalence class `S_d` distinct from `S_e` and `S_f`. -/
theorem exists_minClosedEdges_between_sdiff {G : SimpleGraph V} {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    ∃ d : G.edgeSet,
      minClosedEdges G d ≠ minClosedEdges G e ∧
      minClosedEdges G d ≠ minClosedEdges G f ∧
      ∀ ⦃u v : V⦄ (huv : G.Adj u v),
        u ∈ edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f) →
        v ∈ edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e) →
        ⟨s(u, v), huv⟩ ∈ minClosedEdges G d := by
  have ⟨u₀, hu₀⟩ := hef; have ⟨v₀, hv₀⟩ := hfe
  have h₀ : G.Adj u₀ v₀ := (adj_of_inter_and_sdiff_nonempty hef hfe hint).1 u₀ hu₀ v₀ hv₀.1
  let d : G.edgeSet := ⟨s(u₀, v₀), h₀⟩
  have hnot := not_mem_minClosedEdges_of_mem_sdiff hu₀ hv₀ h₀
  refine ⟨d, fun heq ↦ hnot.1 (heq ▸ self_mem_minClosedEdges d),
    fun heq ↦ hnot.2 (heq ▸ self_mem_minClosedEdges d), fun u v huv hu hv ↦ ?_⟩
  exact minClosedEdges_eq_iff_mem.mp
    (minClosedEdges_eq_of_mem_sdiff hef hfe hint hu hu₀ hv hv₀ huv h₀)

end OverlappingClasses

/-! ### 4. Classification of Connected Graphs with Three Equivalence Classes -/

section ThreeEquivClasses

variable {V : Type*}

private lemma card_colorEquivClass_lt_four_elim {G : SimpleGraph V}
    (hcard : Nat.card (ColorEquivClass G) = 3) {q₁ q₂ q₃ q₄ : ColorEquivClass G}
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    q₄ = q₁ ∨ q₄ = q₂ ∨ q₄ = q₃ := by
  by_contra hnot; push Not at hnot; obtain ⟨h41, h42, h43⟩ := hnot
  have hfin : Finite (ColorEquivClass G) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (ColorEquivClass G)
  let φ : Fin 4 → ColorEquivClass G | 0 => q₁ | 1 => q₂ | 2 => q₃ | 3 => q₄
  have hinj : Function.Injective φ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by assumption) |
      exact absurd hij.symm (by assumption)
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (ColorEquivClass G) :=
    Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard] at hle; omega

private lemma isIndepSet_sdiff_of_three_classes {G : SimpleGraph V} {e f d : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty)
    {b₀ : V} (hb₀ : b₀ ∈ edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e))
    {d₀ : G.edgeSet} (hd₀_mem : d₀ ∈ minClosedEdges G d) (hb₀_d₀ : b₀ ∈ (d₀ : Sym2 V))
    (hclass_exhaust : ∀ z : G.edgeSet,
      minClosedEdges G z = minClosedEdges G e ∨ minClosedEdges G z = minClosedEdges G f ∨
        minClosedEdges G z = minClosedEdges G d) :
    G.IsIndepSet (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)) := by
  have hC_mod := (isModule_edgeVertices_minClosedEdges G e).sdiff_of_not_subset
    (isModule_edgeVertices_minClosedEdges G f) fun hsub ↦ hb₀.2 (hsub hb₀.1)
  intro x hx y hy _ hxy
  let g : G.edgeSet := ⟨s(x, y), hxy⟩
  have hg_in_C := minClosedEdges_subset_within_isModule hC_mod (d := g) fun w hw ↦
    (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)
  rcases hclass_exhaust g with hge | hgf | hgd
  · obtain ⟨w, hwA, hwg⟩ := (exists_mem_inter_of_mem_minClosedEdges hef hfe hint).1 g
      (hge ▸ self_mem_minClosedEdges g)
    exact (hg_in_C (self_mem_minClosedEdges g) w hwg).2 hwA.2
  · exact hx.2 (hgf ▸ mem_edgeVertices_left (self_mem_minClosedEdges g))
  · exact hb₀.2 (hg_in_C (hgd ▸ hd₀_mem) b₀ hb₀_d₀).1

/-- If `G` is connected with exactly three equivalence classes and admits two equivalence classes
`S_e` and `S_f` whose differences `V(S_e) \ V(S_f)`, `V(S_f) \ V(S_e)` and intersection
`V(S_e) ∩ V(S_f)` are all nonempty, then `G` is complete tripartite. -/
theorem isCompleteTripartite_of_nonempty_sdiff_inter {G : SimpleGraph V}
    (hG : G.Connected) (hcard : Nat.card (ColorEquivClass G) = 3) {e f : G.edgeSet}
    (hef : (edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)).Nonempty)
    (hfe : (edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)).Nonempty)
    (hint : (edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)).Nonempty) :
    IsCompleteTripartite G := by
  let A : Set V := edgeVertices G (minClosedEdges G e) ∩ edgeVertices G (minClosedEdges G f)
  let B : Set V := edgeVertices G (minClosedEdges G f) \ edgeVertices G (minClosedEdges G e)
  let C : Set V := edgeVertices G (minClosedEdges G e) \ edgeVertices G (minClosedEdges G f)
  have hef_ne : minClosedEdges G e ≠ minClosedEdges G f := fun heq ↦ by
    have ⟨c, hc⟩ := hef; exact hc.2 (heq ▸ hc.1)
  obtain ⟨d, hde, hdf, hdbet⟩ := exists_minClosedEdges_between_sdiff hef hfe hint
  have hred := adj_of_inter_and_sdiff_nonempty hef hfe hint
  have hclass_exhaust : ∀ z : G.edgeSet,
      minClosedEdges G z = minClosedEdges G e ∨ minClosedEdges G z = minClosedEdges G f ∨
        minClosedEdges G z = minClosedEdges G d := fun z ↦ by
    rcases card_colorEquivClass_lt_four_elim hcard (colorEquivClass_mk_ne_iff.mpr hef_ne)
        (colorEquivClass_mk_ne_iff.mpr hde.symm) (colorEquivClass_mk_ne_iff.mpr hdf.symm)
        (q₄ := Quotient.mk (colorSameSetoid G) z) with h | h | h
    · exact Or.inl (colorEquivClass_mk_eq_iff.mp h)
    · exact Or.inr (Or.inl (colorEquivClass_mk_eq_iff.mp h))
    · exact Or.inr (Or.inr (colorEquivClass_mk_eq_iff.mp h))
  let U : Set V := edgeVertices G (minClosedEdges G e) ∪ edgeVertices G (minClosedEdges G f)
  have hU_mod := (isModule_edgeVertices_minClosedEdges G e).union_of_nonempty_inter
    (isModule_edgeVertices_minClosedEdges G f) hint
  have ⟨c₀, hc₀⟩ := hef; have ⟨b₀, hb₀⟩ := hfe
  have hc₀b₀_adj : G.Adj c₀ b₀ := hred.1 c₀ hc₀ b₀ hb₀.1
  let d₀ : G.edgeSet := ⟨s(c₀, b₀), hc₀b₀_adj⟩
  have hd₀_mem : d₀ ∈ minClosedEdges G d := hdbet hc₀b₀_adj hc₀ hb₀
  have hSd_in_U : minClosedEdges G d ⊆ {s : G.edgeSet | ∀ w ∈ (s : Sym2 V), w ∈ U} := by
    rw [← minClosedEdges_eq_iff_mem.mpr hd₀_mem]
    exact minClosedEdges_subset_within_isModule hU_mod fun w hw ↦
      (Sym2.mem_iff.mp hw).elim (fun h ↦ Or.inl (h ▸ hc₀.1)) (fun h ↦ Or.inr (h ▸ hb₀.1))
  have hU_univ : U = Set.univ := by
    by_contra hnot
    have hex : ∃ w₀ : V, w₀ ∉ U := by
      by_contra hall; push Not at hall; exact hnot (Set.eq_univ_of_forall hall)
    obtain ⟨w₀, hw₀⟩ := hex; obtain ⟨p⟩ := hG c₀ w₀
    obtain ⟨dart, _, _, hsnd⟩ := p.exists_boundary_dart U (Or.inl hc₀.1) hw₀
    let g : G.edgeSet := ⟨s(dart.fst, dart.snd), dart.adj⟩
    rcases hclass_exhaust g with hge | hgf | hgd
    · exact hsnd (Or.inl (hge ▸ mem_edgeVertices_right (self_mem_minClosedEdges g)))
    · exact hsnd (Or.inr (hgf ▸ mem_edgeVertices_right (self_mem_minClosedEdges g)))
    · exact hsnd (hSd_in_U (hgd ▸ self_mem_minClosedEdges g) dart.snd (Sym2.mem_mk_right _ _))
  have hC_indep : G.IsIndepSet C :=
    isIndepSet_sdiff_of_three_classes hef hfe hint hb₀ hd₀_mem (Sym2.mem_mk_right c₀ b₀)
      hclass_exhaust
  have hB_indep : G.IsIndepSet B :=
    isIndepSet_sdiff_of_three_classes hfe hef (Set.inter_comm _ _ ▸ hint) hc₀ hd₀_mem
      (Sym2.mem_mk_left c₀ b₀) fun z ↦ (hclass_exhaust z).elim
        (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr))
  have hA_mod :=
    (isModule_edgeVertices_minClosedEdges G e).inter (isModule_edgeVertices_minClosedEdges G f)
  have hA_indep : G.IsIndepSet A := fun x hx y hy _ hxy ↦ by
    let g : G.edgeSet := ⟨s(x, y), hxy⟩
    have hnot_ef := not_mem_minClosedEdges_of_mem_inter hef hfe hx hy hxy
    have hg_in_A := minClosedEdges_subset_within_isModule hA_mod (d := g) fun w hw ↦
      (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)
    rcases hclass_exhaust g with hge | hgf | hgd
    · exact hnot_ef.1 (hge ▸ self_mem_minClosedEdges g)
    · exact hnot_ef.2 (hgf ▸ self_mem_minClosedEdges g)
    · exact hc₀.2 (hg_in_A (hgd ▸ hd₀_mem) c₀ (Sym2.mem_mk_left c₀ b₀)).2
  rw [isCompleteTripartite_iff_exists_parts]
  refine ⟨A, B, C, hint, hfe, hef, Set.disjoint_left.mpr fun _ ha hb ↦ hb.2 ha.1,
    Set.disjoint_left.mpr fun _ ha hc ↦ hc.2 ha.2,
    Set.disjoint_left.mpr fun _ hb hc ↦ hb.2 hc.1, ?_, hA_indep, hB_indep, hC_indep,
    fun a ha b hb ↦ (hred.2 b hb a ha.1).symm, fun a ha c hc ↦ (hred.1 c hc a ha.2).symm,
    fun b hb c hc ↦ (hred.1 c hc b hb.1).symm⟩
  ext v; refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ?_⟩
  have hvU : v ∈ U := hU_univ ▸ Set.mem_univ v
  by_cases hve : v ∈ edgeVertices G (minClosedEdges G e) <;>
    by_cases hvf : v ∈ edgeVertices G (minClosedEdges G f)
  · exact Or.inl (Or.inl ⟨hve, hvf⟩)
  · exact Or.inr ⟨hve, hvf⟩
  · exact Or.inl (Or.inr ⟨hvf, hve⟩)
  · exact hvU.elim (fun h ↦ (hve h).elim) (fun h ↦ (hvf h).elim)

/-- If `G` is a connected graph with exactly three equivalence classes and is not complete
tripartite, then there exists an edge `e : G.edgeSet` such that `V(S_e) = Set.univ`. -/
theorem exists_edgeVertices_minClosedEdges_eq_univ_of_card_three {G : SimpleGraph V}
    (hG : G.Connected) (hcard : Nat.card (ColorEquivClass G) = 3)
    (hnt : ¬ IsCompleteTripartite G) :
    ∃ e : G.edgeSet, edgeVertices G (minClosedEdges G e) = Set.univ := by
  have hfin : Finite (ColorEquivClass G) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (ColorEquivClass G)
  let φ : ColorEquivClass G ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)
  obtain ⟨e₁, he₁⟩ := Quotient.mk_surjective (φ.symm 0)
  obtain ⟨e₂, he₂⟩ := Quotient.mk_surjective (φ.symm 1)
  obtain ⟨e₃, he₃⟩ := Quotient.mk_surjective (φ.symm 2)
  have hne : ∀ e : G.edgeSet, (edgeVertices G (minClosedEdges G e)).Nonempty := fun e ↦ by
    rcases e with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
    exact ⟨u, mem_edgeVertices_left (self_mem_minClosedEdges ⟨s(u, v), hz⟩)⟩
  have hclass_mem : ∀ g : G.edgeSet,
      (∀ w ∈ (g : Sym2 V), w ∈ edgeVertices G (minClosedEdges G e₁)) ∨
      (∀ w ∈ (g : Sym2 V), w ∈ edgeVertices G (minClosedEdges G e₂)) ∨
      (∀ w ∈ (g : Sym2 V), w ∈ edgeVertices G (minClosedEdges G e₃)) := fun g ↦ by
    generalize hidx : φ (Quotient.mk (colorSameSetoid G) g) = idx
    fin_cases idx
    · have h0 : φ (Quotient.mk (colorSameSetoid G) e₁) = 0 := by rw [he₁, φ.apply_symm_apply]
      exact Or.inl fun w hw ↦ ⟨g, (colorEquivClass_mk_eq_iff.mp
        (φ.injective (hidx.trans h0.symm))) ▸ self_mem_minClosedEdges g, hw⟩
    · have h1 : φ (Quotient.mk (colorSameSetoid G) e₂) = 1 := by rw [he₂, φ.apply_symm_apply]
      exact Or.inr (Or.inl fun w hw ↦ ⟨g, (colorEquivClass_mk_eq_iff.mp
        (φ.injective (hidx.trans h1.symm))) ▸ self_mem_minClosedEdges g, hw⟩)
    · have h2 : φ (Quotient.mk (colorSameSetoid G) e₃) = 2 := by rw [he₃, φ.apply_symm_apply]
      exact Or.inr (Or.inr fun w hw ↦ ⟨g, (colorEquivClass_mk_eq_iff.mp
        (φ.injective (hidx.trans h2.symm))) ▸ self_mem_minClosedEdges g, hw⟩)
  have hcov_disj : ∀ w : V, w ∈ edgeVertices G (minClosedEdges G e₁) ∨
      w ∈ edgeVertices G (minClosedEdges G e₂) ∨ w ∈ edgeVertices G (minClosedEdges G e₃) :=
    fun w ↦ by
      let _ : Nontrivial V := by
        rcases e₁ with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v => exact ⟨⟨u, v, hz.ne⟩⟩
      obtain ⟨g, _, hgv⟩ := edgeVertices_univ_of_connected hG ▸ Set.mem_univ w
      exact (hclass_mem g).elim (fun h ↦ Or.inl (h w hgv))
        (fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl (h' w hgv))) (fun h' ↦ Or.inr (Or.inr (h' w hgv))))
  have htrich : ∀ a b : G.edgeSet,
      (edgeVertices G (minClosedEdges G a) ∩ edgeVertices G (minClosedEdges G b)).Nonempty →
      edgeVertices G (minClosedEdges G a) ⊆ edgeVertices G (minClosedEdges G b) ∨
      edgeVertices G (minClosedEdges G b) ⊆ edgeVertices G (minClosedEdges G a) := fun a b hint ↦ by
    by_contra hnot; rw [not_or, Set.not_subset, Set.not_subset] at hnot
    exact hnt (isCompleteTripartite_of_nonempty_sdiff_inter hG hcard hnot.1 hnot.2 hint)
  have hcross : ∀ (S : Set V), S.Nonempty → S ≠ Set.univ →
      ∃ g : G.edgeSet, ∃ u ∈ S, ∃ v ∉ S, g.1 = s(u, v) := fun S ⟨u₀, hu₀⟩ hSu ↦ by
    have hex : ∃ v₀ : V, v₀ ∉ S := by
      by_contra hall; push Not at hall; exact hSu (Set.eq_univ_of_forall hall)
    obtain ⟨v₀, hv₀⟩ := hex; obtain ⟨p⟩ := hG u₀ v₀
    obtain ⟨d, _, hfst, hsnd⟩ := p.exists_boundary_dart S hu₀ hv₀
    exact ⟨⟨s(d.fst, d.snd), d.adj⟩, d.fst, hfst, d.snd, hsnd, rfl⟩
  have htwo_step : ∀ a b c : G.edgeSet,
      (∀ g : G.edgeSet, (∀ w ∈ (g : Sym2 V), w ∈ edgeVertices G (minClosedEdges G a)) ∨
        (∀ w ∈ (g : Sym2 V), w ∈ edgeVertices G (minClosedEdges G b)) ∨
        (∀ w ∈ (g : Sym2 V), w ∈ edgeVertices G (minClosedEdges G c))) →
      (∀ w : V, w ∈ edgeVertices G (minClosedEdges G a) ∨
        w ∈ edgeVertices G (minClosedEdges G b) ∨ w ∈ edgeVertices G (minClosedEdges G c)) →
      edgeVertices G (minClosedEdges G a) ⊆ edgeVertices G (minClosedEdges G b) →
      ∃ e : G.edgeSet, edgeVertices G (minClosedEdges G e) = Set.univ :=
    fun a b c hgm hcov' hab ↦ by
    by_cases hbu : edgeVertices G (minClosedEdges G b) = Set.univ
    · exact ⟨b, hbu⟩
    · obtain ⟨g, u, hu, v, hv, hguv⟩ := hcross _ (hne b) hbu
      have hbc : (edgeVertices G (minClosedEdges G b) ∩
          edgeVertices G (minClosedEdges G c)).Nonempty := by
        rcases hgm g with ha' | hb' | hc'
        · exact (hv (hab (ha' v (hguv ▸ Sym2.mem_mk_right u v)))).elim
        · exact (hv (hb' v (hguv ▸ Sym2.mem_mk_right u v))).elim
        · exact ⟨u, hu, hc' u (hguv ▸ Sym2.mem_mk_left u v)⟩
      rcases htrich b c hbc with hsub | hsub
      · exact ⟨c, Set.eq_univ_of_forall fun w ↦
          (hcov' w).elim (fun h ↦ hsub (hab h)) fun h ↦ h.elim (fun h' ↦ hsub h') id⟩
      · exact ⟨b, Set.eq_univ_of_forall fun w ↦
          (hcov' w).elim (fun h ↦ hab h) fun h ↦ h.elim id fun h' ↦ hsub h'⟩
  by_cases h12 : (edgeVertices G (minClosedEdges G e₁) ∩
      edgeVertices G (minClosedEdges G e₂)).Nonempty
  · rcases htrich e₁ e₂ h12 with hsub | hsub
    · exact htwo_step e₁ e₂ e₃ hclass_mem hcov_disj hsub
    · exact htwo_step e₂ e₁ e₃
        (fun g ↦ (hclass_mem g).elim (Or.inr ∘ Or.inl) (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)))
        (fun w ↦ (hcov_disj w).elim (Or.inr ∘ Or.inl) (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)))
        hsub
  · by_cases h13 : (edgeVertices G (minClosedEdges G e₁) ∩
        edgeVertices G (minClosedEdges G e₃)).Nonempty
    · rcases htrich e₁ e₃ h13 with hsub | hsub
      · exact htwo_step e₁ e₃ e₂
          (fun g ↦ (hclass_mem g).elim Or.inl (fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)))
          (fun w ↦ (hcov_disj w).elim Or.inl (fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)))
          hsub
      · exact htwo_step e₃ e₁ e₂
          (fun g ↦ (hclass_mem g).elim (Or.inr ∘ Or.inl) (fun h ↦ h.elim (Or.inr ∘ Or.inr) Or.inl))
          (fun w ↦ (hcov_disj w).elim (Or.inr ∘ Or.inl) (fun h ↦ h.elim (Or.inr ∘ Or.inr) Or.inl))
          hsub
    · exfalso
      have h1u : edgeVertices G (minClosedEdges G e₁) ≠ Set.univ := fun heq ↦ by
        obtain ⟨w, hw⟩ := hne e₂; exact h12 ⟨w, heq ▸ Set.mem_univ w, hw⟩
      obtain ⟨g, u, hu, v, hv, hguv⟩ := hcross _ (hne e₁) h1u
      rcases hclass_mem g with h1 | h2 | h3
      exacts [hv (h1 v (hguv ▸ Sym2.mem_mk_right u v)),
        h12 ⟨u, hu, h2 u (hguv ▸ Sym2.mem_mk_left u v)⟩,
        h13 ⟨u, hu, h3 u (hguv ▸ Sym2.mem_mk_left u v)⟩]

end ThreeEquivClasses

/-! ### 5. Infinite Non-Complete-Tripartite Family with Three Classes -/

section InfiniteFamily

/-- The graph formed by adding a universal vertex `Sum.inl ()` to the disjoint union of two
paths `pathGraph k ⊕g pathGraph k`. -/
@[expose] def twoPathsUniversal (k : ℕ) : SimpleGraph (Unit ⊕ (Fin k ⊕ Fin k)) :=
  (⊤ : SimpleGraph Unit).join (SimpleGraph.pathGraph k ⊕g SimpleGraph.pathGraph k)

/-- Universal vertex `Sum.inl ()` is adjacent to every vertex of `pathGraph k ⊕g pathGraph k` in
`twoPathsUniversal k`. -/
@[simp] theorem twoPathsUniversal_adj_inl_inr {k : ℕ} (w : Fin k ⊕ Fin k) :
    (twoPathsUniversal k).Adj (Sum.inl ()) (Sum.inr w) :=
  SimpleGraph.join_adj_inl_inr () w

/-- Every vertex of `pathGraph k ⊕g pathGraph k` is adjacent to `Sum.inl ()` in
`twoPathsUniversal k`. -/
@[simp] theorem twoPathsUniversal_adj_inr_inl {k : ℕ} (w : Fin k ⊕ Fin k) :
    (twoPathsUniversal k).Adj (Sum.inr w) (Sum.inl ()) :=
  SimpleGraph.join_adj_inr_inl w ()

/-- Two vertices inside the left path `Fin k` are adjacent in `twoPathsUniversal k` iff they are
adjacent in `pathGraph k`. -/
@[simp, grind =] theorem twoPathsUniversal_adj_inr_inl_inl {k : ℕ} {i j : Fin k} :
    (twoPathsUniversal k).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) ↔
      (SimpleGraph.pathGraph k).Adj i j := by
  simp [twoPathsUniversal]

/-- Two vertices inside the right path `Fin k` are adjacent in `twoPathsUniversal k` iff they are
adjacent in `pathGraph k`. -/
@[simp, grind =] theorem twoPathsUniversal_adj_inr_inr_inr {k : ℕ} {i j : Fin k} :
    (twoPathsUniversal k).Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) ↔
      (SimpleGraph.pathGraph k).Adj i j := by
  simp [twoPathsUniversal]

/-- Vertices in opposite paths are never adjacent in `twoPathsUniversal k`. -/
@[simp] theorem not_twoPathsUniversal_adj_inl_inr {k : ℕ} (i j : Fin k) :
    ¬ (twoPathsUniversal k).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := by
  simp [twoPathsUniversal]

/-- Vertices in opposite paths are never adjacent in `twoPathsUniversal k`. -/
@[simp] theorem not_twoPathsUniversal_adj_inr_inl {k : ℕ} (i j : Fin k) :
    ¬ (twoPathsUniversal k).Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) := by
  simp [twoPathsUniversal]

/-- For every `k : ℕ`, `twoPathsUniversal k` is connected via the universal vertex `Sum.inl ()`. -/
theorem connected_twoPathsUniversal (k : ℕ) : (twoPathsUniversal k).Connected :=
  SimpleGraph.Connected.of_isUniversal (v := Sum.inl ()) fun w hne ↦ by
    rcases w with _ | w'
    · exact (hne rfl).elim
    · exact twoPathsUniversal_adj_inl_inr w'

/-- For `2 ≤ k`, `twoPathsUniversal k` is not complete tripartite (in fact not complete
multipartite, witnessed by `v₀ ~ v₁` on the first path together with `v'₀`). -/
theorem not_isCompleteTripartite_twoPathsUniversal {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsCompleteTripartite (twoPathsUniversal k) := by
  let v'₀ : Unit ⊕ (Fin k ⊕ Fin k) := Sum.inr (Sum.inr ⟨0, by omega⟩)
  let v₀ : Unit ⊕ (Fin k ⊕ Fin k) := Sum.inr (Sum.inl ⟨0, by omega⟩)
  let v₁ : Unit ⊕ (Fin k ⊕ Fin k) := Sum.inr (Sum.inl ⟨1, hk⟩)
  refine IsCompleteTripartite.not_of_isPathGraph3Compl (v := v'₀) (w₁ := v₀) (w₂ := v₁) ?_
  refine ⟨?_, not_twoPathsUniversal_adj_inr_inl _ _, not_twoPathsUniversal_adj_inr_inl _ _⟩
  rw [twoPathsUniversal_adj_inr_inl_inl, SimpleGraph.pathGraph_adj]
  exact Or.inl rfl

/-- Representative edge from the universal vertex `Sum.inl ()` to `v₀` in `twoPathsUniversal k`. -/
@[expose] def twoPathsUnivEdge {k : ℕ} (hk : 1 ≤ k) : (twoPathsUniversal k).edgeSet :=
  ⟨s(Sum.inl (), Sum.inr (Sum.inl (⟨0, hk⟩ : Fin k))),
    twoPathsUniversal_adj_inl_inr (k := k) (Sum.inl ⟨0, hk⟩)⟩

/-- Representative edge `v₀ ~ v₁` on the first path in `twoPathsUniversal k`. -/
@[expose] def twoPathsLeftEdge {k : ℕ} (hk : 2 ≤ k) : (twoPathsUniversal k).edgeSet :=
  ⟨s(Sum.inr (Sum.inl (⟨0, by omega⟩ : Fin k)), Sum.inr (Sum.inl (⟨1, hk⟩ : Fin k))),
    twoPathsUniversal_adj_inr_inl_inl.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))⟩

/-- Representative edge `v'₀ ~ v'₁` on the second path in `twoPathsUniversal k`. -/
@[expose] def twoPathsRightEdge {k : ℕ} (hk : 2 ≤ k) : (twoPathsUniversal k).edgeSet :=
  ⟨s(Sum.inr (Sum.inr (⟨0, by omega⟩ : Fin k)), Sum.inr (Sum.inr (⟨1, hk⟩ : Fin k))),
    twoPathsUniversal_adj_inr_inr_inr.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))⟩

/-- The equivalence class of `twoPathsUnivEdge hk` consists exactly of all edges incident with
the universal vertex `Sum.inl ()`. -/
theorem minClosedEdges_twoPathsUnivEdge {k : ℕ} (hk : 1 ≤ k) :
    minClosedEdges (twoPathsUniversal k) (twoPathsUnivEdge hk) =
      {d : (twoPathsUniversal k).edgeSet | Sum.inl () ∈ (d : Sym2 (Unit ⊕ (Fin k ⊕ Fin k)))} := by
  have hsub_left : minClosedEdges (twoPathsUniversal k) (twoPathsUnivEdge hk) ⊆
      {d : (twoPathsUniversal k).edgeSet | Sum.inl () ∈ (d : Sym2 (Unit ⊕ (Fin k ⊕ Fin k)))} := by
    refine minClosedEdges_subset ⟨Sym2.mem_mk_left _ _, fun d hd s hs hp3 ↦ hd ?_⟩
    obtain ⟨x, y, z, hxz, hnadj, _, _, rfl, rfl⟩ := hp3
    rcases Sym2.mem_iff.mp hs with rfl | rfl
    · exact Sym2.mem_mk_right _ _
    · rcases x with _ | x'
      · exact (hxz rfl).elim
      · exact (hnadj (twoPathsUniversal_adj_inr_inl x')).elim
  refine Set.Subset.antisymm hsub_left fun d hd ↦ ?_
  have hstep_univ : ∀ {w₁ w₂ : Fin k ⊕ Fin k}, w₁ ≠ w₂ →
      ¬ (twoPathsUniversal k).Adj (Sum.inr w₁) (Sum.inr w₂) →
      ⟨s(Sum.inl (), Sum.inr w₂), twoPathsUniversal_adj_inl_inr (k := k) w₂⟩ ∈
        minClosedEdges (twoPathsUniversal k) (twoPathsUnivEdge hk) →
      ⟨s(Sum.inl (), Sum.inr w₁), twoPathsUniversal_adj_inl_inr (k := k) w₁⟩ ∈
        minClosedEdges (twoPathsUniversal k) (twoPathsUnivEdge hk) := by
    intro w₁ w₂ hne hnadj hw₂
    have hp3 := (formsInducedP3_mk_iff (twoPathsUniversal_adj_inr_inl (k := k) w₁)
      (twoPathsUniversal_adj_inl_inr (k := k) w₂)).mpr ⟨fun h ↦ hne (Sum.inr.inj h), hnadj⟩
    by_contra hnot
    have hnot' : ⟨s(Sum.inr w₁, Sum.inl ()), twoPathsUniversal_adj_inr_inl (k := k) w₁⟩ ∉
        minClosedEdges (twoPathsUniversal k) (twoPathsUnivEdge hk) := fun hm ↦
      hnot (by convert hm using 1; exact Subtype.ext Sym2.eq_swap)
    exact (minClosedEdges_mem_closedEdgeFamily _ _).2 _ hnot' _ hw₂ hp3
  have hmem_right : ∀ j : Fin k,
      ⟨s(Sum.inl (), Sum.inr (Sum.inr j)), twoPathsUniversal_adj_inl_inr (k := k) (Sum.inr j)⟩ ∈
        minClosedEdges (twoPathsUniversal k) (twoPathsUnivEdge hk) := fun j ↦
    hstep_univ (by intro h; cases h) (not_twoPathsUniversal_adj_inr_inl j ⟨0, hk⟩)
      (self_mem_minClosedEdges _)
  have hmem_left : ∀ i : Fin k,
      ⟨s(Sum.inl (), Sum.inr (Sum.inl i)), twoPathsUniversal_adj_inl_inr (k := k) (Sum.inl i)⟩ ∈
        minClosedEdges (twoPathsUniversal k) (twoPathsUnivEdge hk) := fun i ↦
    hstep_univ (by intro h; cases h) (not_twoPathsUniversal_adj_inl_inr i ⟨0, hk⟩)
      (hmem_right ⟨0, hk⟩)
  rcases d with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
  have huv : (twoPathsUniversal k).Adj u v := hz
  rcases Sym2.mem_iff.mp hd with rfl | rfl
  · rcases v with _ | (i | j)
    · exact ((twoPathsUniversal k).loopless.irrefl _ huv).elim
    · exact hmem_left i
    · exact hmem_right j
  · rw [show (⟨s(u, Sum.inl ()), huv⟩ : (twoPathsUniversal k).edgeSet) =
        ⟨s(Sum.inl (), u), huv.symm⟩ from Subtype.ext Sym2.eq_swap]
    rcases u with _ | (i | j)
    · exact ((twoPathsUniversal k).loopless.irrefl _ huv).elim
    · exact hmem_left i
    · exact hmem_right j

/-- Every vertex of `twoPathsUniversal k` (`1 ≤ k`) belongs to `V(S_{v v₀})`. -/
theorem edgeVertices_minClosedEdges_twoPathsUnivEdge {k : ℕ} (hk : 1 ≤ k) :
    edgeVertices (twoPathsUniversal k)
      (minClosedEdges (twoPathsUniversal k) (twoPathsUnivEdge hk)) = Set.univ := by
  refine Set.eq_univ_of_forall fun w ↦ ?_
  rw [minClosedEdges_twoPathsUnivEdge hk]
  rcases w with _ | w'
  · exact ⟨twoPathsUnivEdge hk, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  · exact ⟨⟨s(Sum.inl (), Sum.inr w'), twoPathsUniversal_adj_inl_inr (k := k) w'⟩,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

/-- For `2 ≤ k`, the equivalence class of `twoPathsLeftEdge hk` consists exactly of the edges of
the first path `P_k`. -/
theorem minClosedEdges_twoPathsLeftEdge {k : ℕ} (hk : 2 ≤ k) :
    minClosedEdges (twoPathsUniversal k) (twoPathsLeftEdge hk) =
      {d : (twoPathsUniversal k).edgeSet |
        ∀ w ∈ (d : Sym2 (Unit ⊕ (Fin k ⊕ Fin k))), ∃ i : Fin k, w = Sum.inr (Sum.inl i)} := by
  let inj : Fin k → Unit ⊕ (Fin k ⊕ Fin k) := fun i ↦ Sum.inr (Sum.inl i)
  have hM_mod : (twoPathsUniversal k).IsModule (Set.range inj) := fun x hx u v ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
    rw [← hi, ← hj]
    rcases x with u' | (x' | x')
    · cases u'; simp [inj]
    · exact (hx ⟨x', rfl⟩).elim
    · simp [inj]
  have hsub_left : minClosedEdges (twoPathsUniversal k) (twoPathsLeftEdge hk) ⊆
      {d : (twoPathsUniversal k).edgeSet |
        ∀ w ∈ (d : Sym2 (Unit ⊕ (Fin k ⊕ Fin k))), ∃ i : Fin k, w = Sum.inr (Sum.inl i)} :=
    fun d hd w hw ↦ by
      have h0 : ∀ v ∈ ((twoPathsLeftEdge hk : (twoPathsUniversal k).edgeSet) :
          Sym2 (Unit ⊕ (Fin k ⊕ Fin k))), v ∈ Set.range inj := fun v hv ↦
        (Sym2.mem_iff.mp hv).elim (fun h ↦ ⟨_, h.symm⟩) (fun h ↦ ⟨_, h.symm⟩)
      obtain ⟨i, hi⟩ := Set.mem_range.mp (minClosedEdges_subset_within_isModule hM_mod h0 hd w hw)
      exact ⟨i, hi.symm⟩
  have hstep : ∀ (i : ℕ) (hi : i + 1 < k),
      ⟨s(inj ⟨i, by omega⟩, inj ⟨i + 1, hi⟩), twoPathsUniversal_adj_inr_inl_inl.mpr
        (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))⟩ ∈
        minClosedEdges (twoPathsUniversal k) (twoPathsLeftEdge hk) := by
    intro i; induction i with
    | zero => intro _; exact self_mem_minClosedEdges (twoPathsLeftEdge hk)
    | succ m ih =>
      intro hi; have hm_lt : m + 1 < k := by omega
      have hadj1 : (twoPathsUniversal k).Adj (inj ⟨m, by omega⟩) (inj ⟨m + 1, hm_lt⟩) :=
        twoPathsUniversal_adj_inr_inl_inl.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      have hadj2 : (twoPathsUniversal k).Adj (inj ⟨m + 1, hm_lt⟩) (inj ⟨m + 2, hi⟩) :=
        twoPathsUniversal_adj_inr_inl_inl.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      have hne : inj ⟨m, by omega⟩ ≠ inj ⟨m + 2, hi⟩ := by
        intro h; simp [inj, Fin.ext_iff] at h
      have hnadj : ¬ (twoPathsUniversal k).Adj (inj ⟨m, by omega⟩) (inj ⟨m + 2, hi⟩) := by
        rw [twoPathsUniversal_adj_inr_inl_inl, SimpleGraph.pathGraph_adj]; dsimp; omega
      have hp3 : FormsInducedP3 (twoPathsUniversal k)
          ⟨s(inj ⟨m + 1, hm_lt⟩, inj ⟨m + 2, hi⟩), hadj2⟩
          ⟨s(inj ⟨m, by omega⟩, inj ⟨m + 1, hm_lt⟩), hadj1⟩ := by
        have hs1 : (⟨s(inj ⟨m + 1, hm_lt⟩, inj ⟨m + 2, hi⟩), hadj2⟩ :
            (twoPathsUniversal k).edgeSet) =
            ⟨s(inj ⟨m + 2, hi⟩, inj ⟨m + 1, hm_lt⟩), hadj2.symm⟩ := Subtype.ext Sym2.eq_swap
        have hs2 : (⟨s(inj ⟨m, by omega⟩, inj ⟨m + 1, hm_lt⟩), hadj1⟩ :
            (twoPathsUniversal k).edgeSet) =
            ⟨s(inj ⟨m + 1, hm_lt⟩, inj ⟨m, by omega⟩), hadj1.symm⟩ := Subtype.ext Sym2.eq_swap
        rw [hs1, hs2]
        exact (formsInducedP3_mk_iff hadj2.symm hadj1.symm).mpr ⟨hne.symm, fun h ↦ hnadj h.symm⟩
      by_contra hnot
      exact (minClosedEdges_mem_closedEdgeFamily _ _).2 _ hnot _ (ih hm_lt) hp3
  refine Set.Subset.antisymm hsub_left fun d hd ↦ ?_
  rcases d with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
  have huv : (twoPathsUniversal k).Adj u v := hz
  obtain ⟨i, rfl⟩ := hd u (Sym2.mem_mk_left u v)
  obtain ⟨j, rfl⟩ := hd v (Sym2.mem_mk_right _ v)
  rw [twoPathsUniversal_adj_inr_inl_inl, SimpleGraph.pathGraph_adj] at huv
  rcases huv with hij | hji
  · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hij.symm
    convert hstep i.1 (by omega) using 1
    exact Subtype.ext (congrArg (fun x : Fin k ↦ s(inj i, inj x)) hj)
  · have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext hji.symm
    convert hstep j.1 (by omega) using 1
    exact Subtype.ext (Sym2.eq_swap.trans (congrArg (fun x : Fin k ↦ s(inj j, inj x)) hi))

private def twoPathsSwapIso (k : ℕ) : twoPathsUniversal k ≃g twoPathsUniversal k where
  toEquiv := Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm (Fin k) (Fin k))
  map_rel_iff' := fun {u v} ↦ by
    rcases u with u' | (i | i) <;> rcases v with v' | (j | j) <;>
      first | (cases u'; cases v'; simp [twoPathsUniversal]) |
        (cases u'; simp [twoPathsUniversal]) | (cases v'; simp [twoPathsUniversal]) |
        simp [twoPathsUniversal]

private lemma iso_mem_minClosedEdges {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G ≃g H) {e s : G.edgeSet} :
    s ∈ minClosedEdges G e → ψ.mapEdgeSet s ∈ minClosedEdges H (ψ.mapEdgeSet e) := by
  intro hs
  let T : Set G.edgeSet := {d | ψ.mapEdgeSet d ∈ minClosedEdges H (ψ.mapEdgeSet e)}
  refine minClosedEdges_subset (S := T) ⟨self_mem_minClosedEdges _, fun d hd t ht hp3 ↦ hd ?_⟩ hs
  obtain ⟨x, y, z, hxz, hnadj, hxy, hyz, rfl, rfl⟩ := hp3
  have hp3' : FormsInducedP3 H (ψ.mapEdgeSet ⟨s(x, y), hxy⟩) (ψ.mapEdgeSet ⟨s(y, z), hyz⟩) :=
    ⟨ψ x, ψ y, ψ z, ψ.injective.ne hxz, fun hadj ↦ hnadj (ψ.map_rel_iff.mp hadj),
      ψ.map_rel_iff.mpr hxy, ψ.map_rel_iff.mpr hyz, rfl, rfl⟩
  by_contra hnot
  exact (minClosedEdges_mem_closedEdgeFamily H (ψ.mapEdgeSet e)).2 _ hnot _ ht hp3'

/-- For `2 ≤ k`, the equivalence class of `twoPathsRightEdge hk` consists exactly of the edges of
the second path `P'_k`. -/
theorem minClosedEdges_twoPathsRightEdge {k : ℕ} (hk : 2 ≤ k) :
    minClosedEdges (twoPathsUniversal k) (twoPathsRightEdge hk) =
      {d : (twoPathsUniversal k).edgeSet |
        ∀ w ∈ (d : Sym2 (Unit ⊕ (Fin k ⊕ Fin k))), ∃ i : Fin k, w = Sum.inr (Sum.inr i)} := by
  let ψ := twoPathsSwapIso k
  have hψ_swap : ∀ d : (twoPathsUniversal k).edgeSet,
      ψ.mapEdgeSet (ψ.mapEdgeSet d) = d := fun d ↦ by
    rcases d with ⟨z, _⟩; induction z using Sym2.ind with | _ u v =>
    rcases u with _ | (i | i) <;> rcases v with _ | (j | j) <;> rfl
  have hL : ψ.mapEdgeSet (twoPathsLeftEdge hk) = twoPathsRightEdge hk := rfl
  have hR : ψ.mapEdgeSet (twoPathsRightEdge hk) = twoPathsLeftEdge hk := rfl
  ext d; constructor
  · intro hd w hw
    have hd' : ψ.mapEdgeSet d ∈ minClosedEdges (twoPathsUniversal k) (twoPathsLeftEdge hk) :=
      hR ▸ iso_mem_minClosedEdges ψ hd
    rw [minClosedEdges_twoPathsLeftEdge hk] at hd'
    obtain ⟨i, hi⟩ := hd' (ψ w) (Sym2.mem_map.mpr ⟨w, hw, rfl⟩)
    rcases w with _ | (a | a) <;> [cases hi; cases hi; exact ⟨i, by cases hi; rfl⟩]
  · intro hd
    have hd' : ψ.mapEdgeSet d ∈ minClosedEdges (twoPathsUniversal k) (twoPathsLeftEdge hk) := by
      rw [minClosedEdges_twoPathsLeftEdge hk]
      intro w hw; obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hw
      obtain ⟨i, rfl⟩ := hd v hv; exact ⟨i, rfl⟩
    have hd'' := iso_mem_minClosedEdges ψ hd'; rw [hψ_swap, hL] at hd''; exact hd''

private def twoPathsClassIdx {k : ℕ} (d : (twoPathsUniversal k).edgeSet) : Fin 3 :=
  if Sum.inl () ∈ (d : Sym2 (Unit ⊕ (Fin k ⊕ Fin k))) then 0
  else if ∀ w ∈ (d : Sym2 (Unit ⊕ (Fin k ⊕ Fin k))), ∃ i : Fin k, w = Sum.inr (Sum.inl i) then 1
  else 2

private def twoPathsRep {k : ℕ} (hk : 2 ≤ k) : Fin 3 → (twoPathsUniversal k).edgeSet
  | 0 => twoPathsUnivEdge (by omega) | 1 => twoPathsLeftEdge hk | 2 => twoPathsRightEdge hk

private lemma minClosedEdges_twoPathsClassIdx {k : ℕ} (hk : 2 ≤ k)
    (d : (twoPathsUniversal k).edgeSet) :
    minClosedEdges (twoPathsUniversal k) d =
      minClosedEdges (twoPathsUniversal k) (twoPathsRep hk (twoPathsClassIdx d)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  rcases d with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
  have huv : (twoPathsUniversal k).Adj u v := hz
  let d₀ : (twoPathsUniversal k).edgeSet := ⟨s(u, v), huv⟩
  by_cases hin : Sum.inl () ∈ (d₀ : Sym2 (Unit ⊕ (Fin k ⊕ Fin k)))
  · have hidx : twoPathsClassIdx d₀ = 0 := by simp [twoPathsClassIdx, hin]
    rw [hidx]; dsimp only [twoPathsRep]
    exact minClosedEdges_eq_iff_mem.mpr (minClosedEdges_twoPathsUnivEdge hk1 ▸ hin)
  · rcases u with _ | (i | i) <;> rcases v with _ | (j | j)
    · exact ((twoPathsUniversal k).loopless.irrefl _ huv).elim
    · exact (hin (Sym2.mem_mk_left _ _)).elim
    · exact (hin (Sym2.mem_mk_left _ _)).elim
    · exact (hin (Sym2.mem_mk_right _ _)).elim
    · have h1 : ∀ w ∈ (d₀ : Sym2 (Unit ⊕ (Fin k ⊕ Fin k))), ∃ a : Fin k, w = Sum.inr (Sum.inl a) :=
        fun w hw ↦ (Sym2.mem_iff.mp hw).elim (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨j, h⟩)
      have hidx : twoPathsClassIdx d₀ = 1 := by
        dsimp only [twoPathsClassIdx]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hin h).elim), ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
      rw [hidx]; dsimp only [twoPathsRep]
      exact minClosedEdges_eq_iff_mem.mpr (minClosedEdges_twoPathsLeftEdge hk ▸ h1)
    · exact (not_twoPathsUniversal_adj_inl_inr i j huv).elim
    · exact (hin (Sym2.mem_mk_right _ _)).elim
    · exact (not_twoPathsUniversal_adj_inr_inl i j huv).elim
    · have hnot1 : ¬ ∀ w ∈ (d₀ : Sym2 (Unit ⊕ (Fin k ⊕ Fin k))),
          ∃ a : Fin k, w = Sum.inr (Sum.inl a) := fun h ↦ by
        obtain ⟨_, ha⟩ := h (Sum.inr (Sum.inr i)) (Sym2.mem_mk_left _ _); cases ha
      have h2 : ∀ w ∈ (d₀ : Sym2 (Unit ⊕ (Fin k ⊕ Fin k))), ∃ a : Fin k, w = Sum.inr (Sum.inr a) :=
        fun w hw ↦ (Sym2.mem_iff.mp hw).elim (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨j, h⟩)
      have hidx : twoPathsClassIdx d₀ = 2 := by
        dsimp only [twoPathsClassIdx]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hin h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim)]
      rw [hidx]; dsimp only [twoPathsRep]
      exact minClosedEdges_eq_iff_mem.mpr (minClosedEdges_twoPathsRightEdge hk ▸ h2)

/-- Canonical equivalence `ColorEquivClass (twoPathsUniversal k) ≃ Fin 3` for `2 ≤ k`. -/
noncomputable def colorEquivClassTwoPathsEquiv {k : ℕ} (hk : 2 ≤ k) :
    ColorEquivClass (twoPathsUniversal k) ≃ Fin 3 := by
  classical
  have hrep_inj : ∀ {i j : Fin 3},
      minClosedEdges (twoPathsUniversal k) (twoPathsRep hk i) =
        minClosedEdges (twoPathsUniversal k) (twoPathsRep hk j) → i = j := by
    intro i j heq
    have hmem : twoPathsRep hk i ∈ minClosedEdges (twoPathsUniversal k) (twoPathsRep hk j) :=
      heq ▸ self_mem_minClosedEdges _
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals dsimp only [twoPathsRep] at hmem
    · rw [minClosedEdges_twoPathsLeftEdge hk] at hmem
      obtain ⟨_, h⟩ := hmem _ (Sym2.mem_mk_left _ _); cases h
    · rw [minClosedEdges_twoPathsRightEdge hk] at hmem
      obtain ⟨_, h⟩ := hmem _ (Sym2.mem_mk_left _ _); cases h
    · rw [minClosedEdges_twoPathsUnivEdge (by omega)] at hmem
      simp [twoPathsLeftEdge, Sym2.mem_iff] at hmem
    · rw [minClosedEdges_twoPathsRightEdge hk] at hmem
      obtain ⟨_, h⟩ := hmem _ (Sym2.mem_mk_left _ _); cases h
    · rw [minClosedEdges_twoPathsUnivEdge (by omega)] at hmem
      simp [twoPathsRightEdge, Sym2.mem_iff] at hmem
    · rw [minClosedEdges_twoPathsLeftEdge hk] at hmem
      obtain ⟨_, h⟩ := hmem _ (Sym2.mem_mk_left _ _); cases h
  exact
    { toFun := Quotient.lift twoPathsClassIdx fun d₁ d₂ hrel ↦ hrep_inj <|
        (minClosedEdges_twoPathsClassIdx hk d₁).symm.trans <|
          (colorEquivClass_mk_eq_iff.mp (Quotient.sound hrel)).trans
            (minClosedEdges_twoPathsClassIdx hk d₂)
      invFun := fun i ↦ Quotient.mk (colorSameSetoid _) (twoPathsRep hk i)
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | h d =>
        exact colorEquivClass_mk_eq_iff.mpr (minClosedEdges_twoPathsClassIdx hk d).symm
      right_inv := fun i ↦ hrep_inj (minClosedEdges_twoPathsClassIdx hk (twoPathsRep hk i)).symm }

/-- For every `2 ≤ k`, `twoPathsUniversal k` has exactly `3` `\mathcal{C}_G`-equivalence
classes. -/
theorem card_colorEquivClass_twoPathsUniversal {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (ColorEquivClass (twoPathsUniversal k)) = 3 :=
  (Nat.card_congr (colorEquivClassTwoPathsEquiv hk)).trans (Nat.card_fin 3)

/-- Infinite family of connected graphs with exactly `3` equivalence classes that are not complete
tripartite, parameterized by `k ≥ 2` on `2 * k + 1` vertices. -/
theorem exists_infinite_family_three_classes_not_completeTripartite :
    ∀ k : ℕ, 2 ≤ k →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = 2 * k + 1 ∧ G.Connected ∧ Nat.card (ColorEquivClass G) = 3 ∧
        ¬ IsCompleteTripartite G ∧
        ∃ e : G.edgeSet, edgeVertices G (minClosedEdges G e) = Set.univ :=
  fun k hk ↦ ⟨Unit ⊕ (Fin k ⊕ Fin k), inferInstance, twoPathsUniversal k,
    by simp; omega, connected_twoPathsUniversal k, card_colorEquivClass_twoPathsUniversal hk,
    not_isCompleteTripartite_twoPathsUniversal hk, twoPathsUnivEdge (by omega),
    edgeVertices_minClosedEdges_twoPathsUnivEdge (by omega)⟩

/-- Sharpness check for `k = 1`: `twoPathsUniversal 1` (isomorphic to `P_3`) has only `1`
equivalence class. -/
theorem card_colorEquivClass_twoPathsUniversal_one :
    Nat.card (ColorEquivClass (twoPathsUniversal 1)) = 1 := by
  have hmem : ∀ d : (twoPathsUniversal 1).edgeSet,
      minClosedEdges (twoPathsUniversal 1) d =
        minClosedEdges (twoPathsUniversal 1) (twoPathsUnivEdge le_rfl) := fun d ↦ by
    refine minClosedEdges_eq_iff_mem.mpr ?_
    rw [minClosedEdges_twoPathsUnivEdge le_rfl]
    rcases d with ⟨z, hz⟩; induction z using Sym2.ind with | _ u v =>
    have huv : (twoPathsUniversal 1).Adj u v := hz
    rcases u with _ | (i | i) <;> rcases v with _ | (j | j)
    · exact ((twoPathsUniversal 1).loopless.irrefl _ huv).elim
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
    · rw [twoPathsUniversal_adj_inr_inl_inl, SimpleGraph.pathGraph_adj] at huv; omega
    · exact (not_twoPathsUniversal_adj_inl_inr i j huv).elim
    · exact Sym2.mem_mk_right _ _
    · exact (not_twoPathsUniversal_adj_inr_inl i j huv).elim
    · rw [twoPathsUniversal_adj_inr_inr_inr, SimpleGraph.pathGraph_adj] at huv; omega
  exact (Nat.card_congr (Equiv.mk (fun _ ↦ ())
    (fun _ ↦ Quotient.mk (colorSameSetoid _) (twoPathsUnivEdge le_rfl))
    (fun q ↦ by
      induction q using Quotient.inductionOn with | h d =>
      exact colorEquivClass_mk_eq_iff.mpr (hmem d).symm)
    (fun () ↦ rfl))).trans Nat.card_unique

end InfiniteFamily
end Papers.arxiv_2105_08676

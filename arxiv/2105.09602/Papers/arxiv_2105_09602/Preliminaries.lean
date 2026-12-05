module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09602.Defs
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Irving–Manlove Algorithm, Invariant Vertices, and Distributive Lattice

This module formalizes Section 2 of Changyong Hu and Vijay K. Garg,
*Characterization of Super-stable Matchings* (`arXiv:2105.09602`), establishing all cited
preliminary results unconditionally under standard Lean axioms:

* **Theorem 1** (Irving 1994; Manlove 2002): an `O(m)` algorithm (`manOptimalAlg`) that computes
  the unique man-optimal super-stable matching or determines that none exists.
* **Theorem 2** (`thm: super-stable-vertex`, Manlove 2002): the same set of vertices are matched
  in all super-stable matchings (`same_matchedMen_of_isSuperStable`,
  `same_matchedWomen_of_isSuperStable`).
* **Lemma 3** (`lem:super-stable-diff`, Manlove 2002): if an agent is matched to indifferent
  partners in two super-stable matchings, those partners coincide
  (`eq_of_manIndiff_isSuperStable`, `eq_of_womanIndiff_isSuperStable`).
* **Distributive lattice and `P`-sets** (Spieker 1995; Manlove 2002): super-stable matchings form
  a distributive lattice under man-dominance, and their `P`-sets form a ring of sets.

## Main definitions

* `Papers.arxiv_2105_09602.SMTIInstance.IrvingState`,
  `Papers.arxiv_2105_09602.SMTIInstance.manOptimalAlg`,
  `Papers.arxiv_2105_09602.SMTIInstance.manOptimalCost`,
  `Papers.arxiv_2105_09602.SMTIInstance.womanOptimalAlg`.
* `Papers.arxiv_2105_09602.SMTIInstance.manJoin`,
  `Papers.arxiv_2105_09602.SMTIInstance.manMeet`,
  `Papers.arxiv_2105_09602.SMTIInstance.pSet`,
  `Papers.arxiv_2105_09602.SMTIInstance.SuperStableMatching`.

## Main results

* `Papers.arxiv_2105_09602.SMTIInstance.manOptimalAlg_spec`,
  `Papers.arxiv_2105_09602.SMTIInstance.manOptimalAlg_cost_isBigO`.
* `Papers.arxiv_2105_09602.SMTIInstance.same_matchedMen_of_isSuperStable`,
  `Papers.arxiv_2105_09602.SMTIInstance.same_matchedWomen_of_isSuperStable`.
* `Papers.arxiv_2105_09602.SMTIInstance.eq_of_manIndiff_isSuperStable`,
  `Papers.arxiv_2105_09602.SMTIInstance.eq_of_womanIndiff_isSuperStable`.
* `Papers.arxiv_2105_09602.SMTIInstance.pSet_manJoin`,
  `Papers.arxiv_2105_09602.SMTIInstance.pSet_manMeet`.
-/

public section

namespace Papers.arxiv_2105_09602

namespace SMTIInstance

section IrvingAlgorithm

variable {A B : Type*} [Fintype A] [Fintype B]

/-- State of the Irving–Manlove super-stable matching algorithm: remaining undeleted edges `rem`,
currently active engagements `eng ⊆ rem`, and accumulated atomic edge operations `ops`. -/
@[ext]
structure IrvingState (A B : Type*) where
  /-- Remaining undeleted acceptable pairs `(m, w) ∈ E`. -/
  rem : Finset (A × B)
  /-- Currently active engagements `(m, w)`. -/
  eng : Finset (A × B)
  /-- Cumulative count of atomic edge operations (proposals and edge deletions). -/
  ops : ℕ

/-- Initial state of the Irving–Manlove algorithm: all edges remaining, no engagements, `0` ops. -/
def irvingInit (I : SMTIInstance A B) : IrvingState A B :=
  ⟨I.edgeFinset, ∅, 0⟩

/-- Potential function `|rem| + |rem \ eng|` bounding remaining atomic operations. -/
noncomputable def irvingPotential (s : IrvingState A B) : ℕ := by
  classical
  exact s.rem.card + (s.rem \ s.eng).card

/-- Woman `w` is multiply engaged in `s` if she has at least two current engagements. -/
def IsMultiplyEngaged (s : IrvingState A B) (w : B) : Prop := by
  classical
  exact 2 ≤ (s.eng.filter fun e => e.2 = w).card

/-- Man `m` is free with remaining acceptable women in `s`. -/
def IsFreeActive (s : IrvingState A B) (m : A) : Prop :=
  (∀ w, (m, w) ∉ s.eng) ∧ ∃ w, (m, w) ∈ s.rem

/-- One step of the Irving–Manlove algorithm: resolve a multiply engaged woman by deleting her
engaged tie and all worse remaining pairs, or else let a free active man propose to his best
remaining tie and delete strictly dominated pairs on those women's lists. -/
noncomputable def irvingStep (I : SMTIInstance A B) (s : IrvingState A B) : IrvingState A B := by
  classical
  exact if hmul : ∃ w : B, IsMultiplyEngaged s w then
    let w := hmul.choose
    let engW := s.eng.filter fun e => e.2 = w
    have hne : engW.Nonempty := by
      refine Finset.card_pos.1 ?_
      have hcard : 2 ≤ engW.card := hmul.choose_spec
      omega
    let r := (engW.image fun e => I.womanRank w e.1).max' (hne.image _)
    let del := s.rem.filter fun e => e.2 = w ∧ r ≤ I.womanRank w e.1
    ⟨s.rem \ del, s.eng \ del, s.ops + del.card⟩
  else if hfree : ∃ m : A, IsFreeActive s m then
    let m := hfree.choose
    let remM := s.rem.filter fun e => e.1 = m
    have hne : remM.Nonempty := by
      classical
      obtain ⟨w, hw⟩ := hfree.choose_spec.2
      exact ⟨(m, w), Finset.mem_filter.2 ⟨hw, rfl⟩⟩
    let rmin := (remM.image fun e => I.manRank m e.2).min' (hne.image _)
    let props := s.rem.filter fun e => e.1 = m ∧ I.manRank m e.2 = rmin
    let del := s.rem.filter fun e => (m, e.2) ∈ props ∧ I.womanRank e.2 m < I.womanRank e.2 e.1
    ⟨s.rem \ del, (s.eng \ del) ∪ props, s.ops + props.card + del.card⟩
  else
    s

/-- Run `k` iterations of `irvingStep` starting from `irvingInit I`. -/
noncomputable def irvingRun (I : SMTIInstance A B) (k : ℕ) : IrvingState A B :=
  (irvingStep I)^[k] (irvingInit I)

/-- Terminal state of the Irving–Manlove algorithm after `2 * I.numEdges` steps. -/
noncomputable def irvingFinal (I : SMTIInstance A B) : IrvingState A B :=
  irvingRun I (2 * I.numEdges)

/-- Invariant maintained by `irvingStep I`. -/
structure IrvingInv (I : SMTIInstance A B) (s : IrvingState A B) : Prop where
  /-- Remaining edges form a subset of `I.edgeFinset`. -/
  rem_sub : s.rem ⊆ I.edgeFinset
  /-- Active engagements are remaining edges. -/
  eng_sub : s.eng ⊆ s.rem
  /-- Every engagement `(m, w)` belongs to `m`'s top remaining tie. -/
  eng_top : ∀ m w, (m, w) ∈ s.eng → ∀ w', (m, w') ∈ s.rem → I.manRank m w ≤ I.manRank m w'
  /-- Whenever `m` is engaged to `w`, every remaining woman tied with `w` for `m` is also engaged
  to `m`. -/
  eng_tie_closed : ∀ m w, (m, w) ∈ s.eng → ∀ w', (m, w') ∈ s.rem →
    I.manRank m w' = I.manRank m w → (m, w') ∈ s.eng
  /-- Every active engagement `(m, w)` is worst among remaining edges incident to `w`. -/
  eng_worst_w : ∀ m w, (m, w) ∈ s.eng → ∀ m', (m', w) ∈ s.rem →
    I.womanRank w m' ≤ I.womanRank w m
  /-- Every deleted edge `(m, w) ∈ E \ rem` is strictly dominated by every remaining edge incident
  to `w`. -/
  del_strict_dom : ∀ m w, I.adj m w → (m, w) ∉ s.rem → ∀ m', (m', w) ∈ s.rem →
    I.womanRank w m' < I.womanRank w m
  /-- If any edge incident to `w` has been deleted, `w` is matched in every super-stable
  matching. -/
  del_woman_matched : ∀ m w, I.adj m w → (m, w) ∉ s.rem →
    ∀ M : A ≃. B, I.IsSuperStable M → (M.symm w).isSome
  /-- No edge belonging to any super-stable matching is ever deleted. -/
  no_del_stable : ∀ M : A ≃. B, I.IsSuperStable M → ∀ m w, M m = some w → (m, w) ∈ s.rem
  /-- Potential-plus-operations accounting invariant. -/
  ops_budget : s.ops + irvingPotential s ≤ 2 * I.numEdges

private theorem irvingInv_init (I : SMTIInstance A B) : IrvingInv I (irvingInit I) where
  rem_sub := Finset.Subset.rfl
  eng_sub := Finset.empty_subset _
  eng_top _ _ h := False.elim (Finset.notMem_empty _ h)
  eng_tie_closed _ _ h := False.elim (Finset.notMem_empty _ h)
  eng_worst_w _ _ h := False.elim (Finset.notMem_empty _ h)
  del_strict_dom _ _ hadj hnot := False.elim (hnot (I.mem_edgeFinset.2 hadj))
  del_woman_matched _ _ hadj hnot := False.elim (hnot (I.mem_edgeFinset.2 hadj))
  no_del_stable M hM m w hmw := I.mem_edgeFinset.2 (hM.1 m w hmw)
  ops_budget := by
    classical
    simp only [irvingInit, irvingPotential, Finset.sdiff_empty, zero_add,
      numEdges_eq_card_edgeFinset]
    omega

private theorem irvingInv_step_mul {I : SMTIInstance A B} {s : IrvingState A B}
    (hinv : IrvingInv I s) (w : B) (hmul : IsMultiplyEngaged s w) :
    let _ : DecidableEq A := Classical.decEq A
    let _ : DecidableEq B := Classical.decEq B
    let engW := s.eng.filter fun e => e.2 = w
    have hne : engW.Nonempty := Finset.card_pos.1 (by
      have hcard : 2 ≤ engW.card := by simpa only [engW, IsMultiplyEngaged] using hmul
      omega)
    let r := (engW.image fun e => I.womanRank w e.1).max' (hne.image _)
    let del := s.rem.filter fun e => e.2 = w ∧ r ≤ I.womanRank w e.1
    let s' : IrvingState A B := ⟨s.rem \ del, s.eng \ del, s.ops + del.card⟩
    IrvingInv I s' ∧ irvingPotential s' < irvingPotential s := by
  classical
  intro _ _ engW hne r del s'
  have hdel_sub : del ⊆ s.rem := Finset.filter_subset _ _
  have hengW_card : 2 ≤ engW.card := by simpa only [engW, IsMultiplyEngaged] using hmul
  have hengW_eq_r : ∀ {m}, (m, w) ∈ s.eng → I.womanRank w m = r := by
    intro m hm
    have hmem : (m, w) ∈ engW := Finset.mem_filter.2 ⟨hm, rfl⟩
    have hle : I.womanRank w m ≤ r :=
      Finset.le_max' (engW.image fun e => I.womanRank w e.1) (I.womanRank w m)
        (Finset.mem_image.2 ⟨(m, w), hmem, rfl⟩)
    obtain ⟨e, he, her⟩ := Finset.mem_image.1
      (Finset.max'_mem (engW.image fun e => I.womanRank w e.1) (hne.image _))
    obtain ⟨he_eng, he_w⟩ := Finset.mem_filter.1 he
    have he_rem : (e.1, w) ∈ s.rem := he_w ▸ hinv.eng_sub he_eng
    have hge : I.womanRank w e.1 ≤ I.womanRank w m := hinv.eng_worst_w m w hm e.1 he_rem
    omega
  have hengW_sub_del : engW ⊆ del := by
    intro e he
    obtain ⟨he_eng, he_w⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨hinv.eng_sub he_eng, he_w, ?_⟩
    have hm : (e.1, w) ∈ s.eng := he_w ▸ he_eng
    exact le_of_eq (hengW_eq_r hm).symm
  have htwo_eng : ∃ m₁ m₂, m₁ ≠ m₂ ∧ (m₁, w) ∈ s.eng ∧ (m₂, w) ∈ s.eng := by
    have h1 : 1 < engW.card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.1 h1
    obtain ⟨he₁_eng, he₁_w⟩ := Finset.mem_filter.1 he₁
    obtain ⟨he₂_eng, he₂_w⟩ := Finset.mem_filter.1 he₂
    refine ⟨e₁.1, e₂.1, fun h => hne12 (Prod.ext h (he₁_w.trans he₂_w.symm)), ?_, ?_⟩
    · exact he₁_w ▸ he₁_eng
    · exact he₂_w ▸ he₂_eng
  have hdel_card_pos : 0 < del.card :=
    lt_of_lt_of_le (by omega : 0 < engW.card) (Finset.card_le_card hengW_sub_del)
  have hpot : irvingPotential s' + del.card ≤ irvingPotential s := by
    have h1 : (s.rem \ del).card + del.card = s.rem.card :=
      Finset.card_sdiff_add_card_eq_card hdel_sub
    have h2 : ((s.rem \ del) \ (s.eng \ del)).card ≤ (s.rem \ s.eng).card := by
      refine Finset.card_le_card fun e he => ?_
      simp only [Finset.mem_sdiff] at he ⊢
      exact ⟨he.1.1, fun heng => he.2 ⟨heng, he.1.2⟩⟩
    have hps' : irvingPotential s' = (s.rem \ del).card + ((s.rem \ del) \ (s.eng \ del)).card :=
      rfl
    have hps : irvingPotential s = s.rem.card + (s.rem \ s.eng).card := rfl
    omega
  have hinv' : IrvingInv I s' := by
    refine
      { rem_sub := Finset.sdiff_subset.trans hinv.rem_sub
        eng_sub := Finset.sdiff_subset_sdiff hinv.eng_sub Finset.Subset.rfl
        eng_top := fun m₀ w₀ hm w' hw' =>
          hinv.eng_top m₀ w₀ (Finset.mem_sdiff.1 hm).1 w' (Finset.mem_sdiff.1 hw').1
        eng_tie_closed := fun m₀ w₀ hm w' hw' hrank => Finset.mem_sdiff.2
          ⟨hinv.eng_tie_closed m₀ w₀ (Finset.mem_sdiff.1 hm).1 w' (Finset.mem_sdiff.1 hw').1 hrank,
           (Finset.mem_sdiff.1 hw').2⟩
        eng_worst_w := fun m₀ w₀ hm m' hm' =>
          hinv.eng_worst_w m₀ w₀ (Finset.mem_sdiff.1 hm).1 m' (Finset.mem_sdiff.1 hm').1
        del_strict_dom := fun m₀ w₀ hadj hnot m' hm' => ?_
        del_woman_matched := fun m₀ w₀ hadj hnot M hM => ?_
        no_del_stable := fun M hM m₀ w₀ hmw₀ => ?_
        ops_budget := by
          have hb := hinv.ops_budget
          have hops : s'.ops = s.ops + del.card := rfl
          omega }
    · have hm'_rem : (m', w₀) ∈ s.rem := (Finset.mem_sdiff.1 hm').1
      have hm'_not_del : (m', w₀) ∉ del := (Finset.mem_sdiff.1 hm').2
      by_cases hrem : (m₀, w₀) ∈ s.rem
      · have hdel : (m₀, w₀) ∈ del := by
          by_contra hnd
          exact hnot (Finset.mem_sdiff.2 ⟨hrem, hnd⟩)
        obtain ⟨-, hw_eq, hrle⟩ := Finset.mem_filter.1 hdel
        have hw_eq' : w₀ = w := hw_eq
        subst hw_eq'
        have hm'_lt : I.womanRank w₀ m' < r := by
          by_contra hge
          push Not at hge
          exact hm'_not_del (Finset.mem_filter.2 ⟨hm'_rem, rfl, hge⟩)
        exact lt_of_lt_of_le hm'_lt hrle
      · exact hinv.del_strict_dom m₀ w₀ hadj hrem m' hm'_rem
    · by_cases hrem : (m₀, w₀) ∈ s.rem
      · have hdel : (m₀, w₀) ∈ del := by
          by_contra hnd
          exact hnot (Finset.mem_sdiff.2 ⟨hrem, hnd⟩)
        obtain ⟨-, hw_eq, -⟩ := Finset.mem_filter.1 hdel
        have hw_eq' : w₀ = w := hw_eq
        subst hw_eq'
        obtain ⟨m₁, -, -, hm₁_eng, -⟩ := htwo_eng
        by_contra hnone
        have hMw : M.symm w₀ = none := Option.not_isSome_iff_eq_none.1 hnone
        have hm₁_adj : I.adj m₁ w₀ := I.mem_edgeFinset.1 (hinv.rem_sub (hinv.eng_sub hm₁_eng))
        have hne_M : M m₁ ≠ some w₀ := fun h => by
          rw [M.eq_some_iff.2 h] at hMw
          cases hMw
        have hm₁_pref : I.ManWeakPrefOpt m₁ w₀ (M m₁) := by
          cases hMm : M m₁ with
          | none => trivial
          | some w' => exact hinv.eng_top m₁ w₀ hm₁_eng w' (hinv.no_del_stable M hM m₁ w' hMm)
        exact hM.2 m₁ w₀ ⟨hm₁_adj, hne_M, hm₁_pref, by rw [hMw]; trivial⟩
      · exact hinv.del_woman_matched m₀ w₀ hadj hrem M hM
    · refine Finset.mem_sdiff.2 ⟨hinv.no_del_stable M hM m₀ w₀ hmw₀, fun hdel => ?_⟩
      obtain ⟨-, hw_eq, hrle⟩ := Finset.mem_filter.1 hdel
      have hw_eq' : w₀ = w := hw_eq
      subst hw_eq'
      obtain ⟨m₁, m₂, hne12, hm₁_eng, hm₂_eng⟩ := htwo_eng
      have hpick : ∃ m', m' ≠ m₀ ∧ (m', w₀) ∈ s.eng := by
        by_cases h1 : m₁ = m₀
        · exact ⟨m₂, fun h => hne12 (h1.trans h.symm), hm₂_eng⟩
        · exact ⟨m₁, h1, hm₁_eng⟩
      obtain ⟨m', hne_m', hm'_eng⟩ := hpick
      have hm'_adj : I.adj m' w₀ := I.mem_edgeFinset.1 (hinv.rem_sub (hinv.eng_sub hm'_eng))
      have hne_Mm' : M m' ≠ some w₀ := fun h => hne_m' (M.inj h hmw₀)
      have hm'_pref : I.ManWeakPrefOpt m' w₀ (M m') := by
        cases hMm' : M m' with
        | none => trivial
        | some w' => exact hinv.eng_top m' w₀ hm'_eng w' (hinv.no_del_stable M hM m' w' hMm')
      have hw_pref : I.WomanWeakPrefOpt w₀ m' (M.symm w₀) := by
        rw [M.eq_some_iff.2 hmw₀]
        change I.womanRank w₀ m' ≤ I.womanRank w₀ m₀
        rw [hengW_eq_r hm'_eng]
        exact hrle
      exact hM.2 m' w₀ ⟨hm'_adj, hne_Mm', hm'_pref, hw_pref⟩
  exact ⟨hinv', by omega⟩

private theorem irvingInv_step_free {I : SMTIInstance A B} {s : IrvingState A B}
    (hinv : IrvingInv I s) (m : A) (hfree : IsFreeActive s m) :
    let _ : DecidableEq A := Classical.decEq A
    let _ : DecidableEq B := Classical.decEq B
    let remM := s.rem.filter fun e => e.1 = m
    have hne : remM.Nonempty := by
      obtain ⟨w, hw⟩ := hfree.2
      exact ⟨(m, w), Finset.mem_filter.2 ⟨hw, rfl⟩⟩
    let rmin := (remM.image fun e => I.manRank m e.2).min' (hne.image _)
    let props := s.rem.filter fun e => e.1 = m ∧ I.manRank m e.2 = rmin
    let del := s.rem.filter fun e => (m, e.2) ∈ props ∧ I.womanRank e.2 m < I.womanRank e.2 e.1
    let s' : IrvingState A B := ⟨s.rem \ del, (s.eng \ del) ∪ props, s.ops + props.card + del.card⟩
    IrvingInv I s' ∧ irvingPotential s' < irvingPotential s := by
  classical
  intro _ _ remM hne rmin props del s'
  have hdel_sub : del ⊆ s.rem := Finset.filter_subset _ _
  have hprops_sub : props ⊆ s.rem := Finset.filter_subset _ _
  have hprops_ne : props.Nonempty := by
    obtain ⟨e, he, her⟩ := Finset.mem_image.1
      (Finset.min'_mem (remM.image fun e => I.manRank m e.2) (hne.image _))
    obtain ⟨he_rem, he_m⟩ := Finset.mem_filter.1 he
    exact ⟨e, Finset.mem_filter.2 ⟨he_rem, he_m, her⟩⟩
  have hprops_disj_eng : Disjoint props s.eng := by
    refine Finset.disjoint_left.2 fun e he heng => ?_
    obtain ⟨-, hm_eq, -⟩ := Finset.mem_filter.1 he
    exact hfree.1 e.2 (hm_eq ▸ heng)
  have hprops_disj_del : Disjoint props del := by
    refine Finset.disjoint_left.2 fun e he hdel => ?_
    obtain ⟨-, hm_eq, -⟩ := Finset.mem_filter.1 he
    obtain ⟨-, -, hlt⟩ := Finset.mem_filter.1 hdel
    rw [hm_eq] at hlt
    exact Nat.lt_irrefl _ hlt
  have hprops_sub_sdiff : props ⊆ s.rem \ s.eng := fun e he =>
    Finset.mem_sdiff.2 ⟨hprops_sub he, Finset.disjoint_left.1 hprops_disj_eng he⟩
  have hpot : irvingPotential s' + (props.card + del.card) ≤ irvingPotential s := by
    have h1 : (s.rem \ del).card + del.card = s.rem.card :=
      Finset.card_sdiff_add_card_eq_card hdel_sub
    have hsub2 : (s.rem \ del) \ ((s.eng \ del) ∪ props) ⊆ (s.rem \ s.eng) \ props := by
      intro e he
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he ⊢
      exact ⟨⟨he.1.1, fun heng => he.2.1 ⟨heng, he.1.2⟩⟩, he.2.2⟩
    have h2 :
        ((s.rem \ del) \ ((s.eng \ del) ∪ props)).card + props.card ≤ (s.rem \ s.eng).card := by
      calc ((s.rem \ del) \ ((s.eng \ del) ∪ props)).card + props.card
          ≤ ((s.rem \ s.eng) \ props).card + props.card :=
            Nat.add_le_add_right (Finset.card_le_card hsub2) _
        _ = (s.rem \ s.eng).card := Finset.card_sdiff_add_card_eq_card hprops_sub_sdiff
    have hps' : irvingPotential s' =
        (s.rem \ del).card + ((s.rem \ del) \ ((s.eng \ del) ∪ props)).card := rfl
    have hps : irvingPotential s = s.rem.card + (s.rem \ s.eng).card := rfl
    omega
  have hrmin_le : ∀ {w'}, (m, w') ∈ s.rem → rmin ≤ I.manRank m w' := fun {w'} hw' =>
    Finset.min'_le (remM.image fun e => I.manRank m e.2) (I.manRank m w')
      (Finset.mem_image.2 ⟨(m, w'), Finset.mem_filter.2 ⟨hw', rfl⟩, rfl⟩)
  have hinv' : IrvingInv I s' := by
    refine
      { rem_sub := Finset.sdiff_subset.trans hinv.rem_sub
        eng_sub := ?_
        eng_top := fun m₀ w₀ hm w' hw' => ?_
        eng_tie_closed := fun m₀ w₀ hm w' hw' hrank => ?_
        eng_worst_w := fun m₀ w₀ hm m' hm' => ?_
        del_strict_dom := fun m₀ w₀ hadj hnot m' hm' => ?_
        del_woman_matched := fun m₀ w₀ hadj hnot M hM => ?_
        no_del_stable := fun M hM m₀ w₀ hmw₀ => ?_
        ops_budget := by
          have hb := hinv.ops_budget
          have hops : s'.ops = s.ops + props.card + del.card := rfl
          omega }
    · refine Finset.union_subset (Finset.sdiff_subset_sdiff hinv.eng_sub Finset.Subset.rfl) ?_
      intro e he
      exact Finset.mem_sdiff.2 ⟨hprops_sub he, Finset.disjoint_left.1 hprops_disj_del he⟩
    · have hw'_rem : (m₀, w') ∈ s.rem := (Finset.mem_sdiff.1 hw').1
      rcases Finset.mem_union.1 hm with hm_old | hm_prop
      · exact hinv.eng_top m₀ w₀ (Finset.mem_sdiff.1 hm_old).1 w' hw'_rem
      · obtain ⟨-, hm_eq, hrank⟩ := Finset.mem_filter.1 hm_prop
        have hm_eq' : m₀ = m := hm_eq
        subst hm_eq'
        rw [hrank]
        exact hrmin_le hw'_rem
    · have hw'_rem : (m₀, w') ∈ s.rem := (Finset.mem_sdiff.1 hw').1
      have hw'_ndel : (m₀, w') ∉ del := (Finset.mem_sdiff.1 hw').2
      rcases Finset.mem_union.1 hm with hm_old | hm_prop
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.2 ⟨hinv.eng_tie_closed m₀ w₀ (Finset.mem_sdiff.1 hm_old).1 w'
            hw'_rem hrank, hw'_ndel⟩)
      · obtain ⟨-, hm_eq, hr0⟩ := Finset.mem_filter.1 hm_prop
        have hm_eq' : m₀ = m := hm_eq
        subst hm_eq'
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw'_rem, rfl, hrank.trans hr0⟩)
    · have hm'_rem : (m', w₀) ∈ s.rem := (Finset.mem_sdiff.1 hm').1
      have hm'_ndel : (m', w₀) ∉ del := (Finset.mem_sdiff.1 hm').2
      rcases Finset.mem_union.1 hm with hm_old | hm_prop
      · exact hinv.eng_worst_w m₀ w₀ (Finset.mem_sdiff.1 hm_old).1 m' hm'_rem
      · obtain ⟨-, hm_eq, -⟩ := Finset.mem_filter.1 hm_prop
        have hm_eq' : m₀ = m := hm_eq
        subst hm_eq'
        by_contra hlt
        push Not at hlt
        exact hm'_ndel (Finset.mem_filter.2 ⟨hm'_rem, hm_prop, hlt⟩)
    · have hm'_rem : (m', w₀) ∈ s.rem := (Finset.mem_sdiff.1 hm').1
      have hm'_ndel : (m', w₀) ∉ del := (Finset.mem_sdiff.1 hm').2
      by_cases hrem : (m₀, w₀) ∈ s.rem
      · have hdel : (m₀, w₀) ∈ del := by
          by_contra hnd
          exact hnot (Finset.mem_sdiff.2 ⟨hrem, hnd⟩)
        obtain ⟨-, hmw₀_prop, hlt_m⟩ := Finset.mem_filter.1 hdel
        have hle_m : I.womanRank w₀ m' ≤ I.womanRank w₀ m := by
          by_contra hgt
          push Not at hgt
          exact hm'_ndel (Finset.mem_filter.2 ⟨hm'_rem, hmw₀_prop, hgt⟩)
        exact lt_of_le_of_lt hle_m hlt_m
      · exact hinv.del_strict_dom m₀ w₀ hadj hrem m' hm'_rem
    · by_cases hrem : (m₀, w₀) ∈ s.rem
      · have hdel : (m₀, w₀) ∈ del := by
          by_contra hnd
          exact hnot (Finset.mem_sdiff.2 ⟨hrem, hnd⟩)
        obtain ⟨-, hmw₀_prop, -⟩ := Finset.mem_filter.1 hdel
        have hmw₀_rem : (m, w₀) ∈ s.rem := hprops_sub hmw₀_prop
        have hmw₀_rank : I.manRank m w₀ = rmin := (Finset.mem_filter.1 hmw₀_prop).2.2
        by_contra hnone
        have hMw : M.symm w₀ = none := Option.not_isSome_iff_eq_none.1 hnone
        have hne_M : M m ≠ some w₀ := fun h => by
          rw [M.eq_some_iff.2 h] at hMw
          cases hMw
        have hm_pref : I.ManWeakPrefOpt m w₀ (M m) := by
          cases hMm : M m with
          | none => trivial
          | some w' =>
            change I.manRank m w₀ ≤ I.manRank m w'
            rw [hmw₀_rank]
            exact hrmin_le (hinv.no_del_stable M hM m w' hMm)
        exact hM.2 m w₀ ⟨I.mem_edgeFinset.1 (hinv.rem_sub hmw₀_rem), hne_M, hm_pref,
          by rw [hMw]; trivial⟩
      · exact hinv.del_woman_matched m₀ w₀ hadj hrem M hM
    · refine Finset.mem_sdiff.2 ⟨hinv.no_del_stable M hM m₀ w₀ hmw₀, fun hdel => ?_⟩
      obtain ⟨-, hmw₀_prop, hlt_m⟩ := Finset.mem_filter.1 hdel
      have hmw₀_rem : (m, w₀) ∈ s.rem := hprops_sub hmw₀_prop
      have hmw₀_rank : I.manRank m w₀ = rmin := (Finset.mem_filter.1 hmw₀_prop).2.2
      have hne_Mm : M m ≠ some w₀ := fun h => by
        have hm_eq : m = m₀ := M.inj h hmw₀
        rw [hm_eq] at hlt_m
        exact Nat.lt_irrefl _ hlt_m
      have hm_pref : I.ManWeakPrefOpt m w₀ (M m) := by
        cases hMm : M m with
        | none => trivial
        | some w' =>
          change I.manRank m w₀ ≤ I.manRank m w'
          rw [hmw₀_rank]
          exact hrmin_le (hinv.no_del_stable M hM m w' hMm)
      have hw_pref : I.WomanWeakPrefOpt w₀ m (M.symm w₀) := by
        rw [M.eq_some_iff.2 hmw₀]
        exact le_of_lt hlt_m
      exact hM.2 m w₀ ⟨I.mem_edgeFinset.1 (hinv.rem_sub hmw₀_rem), hne_Mm, hm_pref, hw_pref⟩
  have hprops_pos : 0 < props.card := Finset.card_pos.2 hprops_ne
  exact ⟨hinv', by omega⟩

private theorem irvingStep_preserves {I : SMTIInstance A B} {s : IrvingState A B}
    (hinv : IrvingInv I s) :
    IrvingInv I (irvingStep I s) ∧
      ((∃ w, IsMultiplyEngaged s w) ∨ (∃ m, IsFreeActive s m) →
        irvingPotential (irvingStep I s) < irvingPotential s) := by
  classical
  unfold irvingStep
  split_ifs with hmul hfree
  · have h := irvingInv_step_mul hinv hmul.choose hmul.choose_spec
    exact ⟨h.1, fun _ => h.2⟩
  · have h := irvingInv_step_free hinv hfree.choose hfree.choose_spec
    exact ⟨h.1, fun _ => h.2⟩
  · exact ⟨hinv, fun h => False.elim (h.elim hmul hfree)⟩

private theorem irvingRun_inv (I : SMTIInstance A B) (k : ℕ) :
    IrvingInv I (irvingRun I k) := by
  induction k with
  | zero => exact irvingInv_init I
  | succ k ih =>
    rw [irvingRun, Function.iterate_succ_apply']
    exact (irvingStep_preserves ih).1

private theorem irvingRun_potential_le (I : SMTIInstance A B) (k : ℕ) :
    irvingPotential (irvingRun I k) + k ≤ 2 * I.numEdges ∨
      ((∀ w, ¬ IsMultiplyEngaged (irvingRun I k) w) ∧
       (∀ m, ¬ IsFreeActive (irvingRun I k) m)) := by
  induction k with
  | zero =>
    left
    classical
    simp only [irvingRun, Function.iterate_zero, id, irvingInit, irvingPotential,
      Finset.sdiff_empty, add_zero, numEdges_eq_card_edgeFinset]
    omega
  | succ k ih =>
    have hstep : irvingRun I (k + 1) = irvingStep I (irvingRun I k) :=
      Function.iterate_succ_apply' (irvingStep I) k (irvingInit I)
    rw [hstep]
    rcases ih with hle | ⟨hmul, hfree⟩
    · by_cases hact : (∃ w, IsMultiplyEngaged (irvingRun I k) w) ∨
        (∃ m, IsFreeActive (irvingRun I k) m)
      · left
        have hlt := (irvingStep_preserves (irvingRun_inv I k)).2 hact
        omega
      · right
        push Not at hact
        have hfix : irvingStep I (irvingRun I k) = irvingRun I k := by
          classical
          unfold irvingStep
          rw [dite_eq_right (by push Not; exact hact.1),
            dite_eq_right (by push Not; exact hact.2)]
        rw [hfix]
        exact hact
    · right
      have hfix : irvingStep I (irvingRun I k) = irvingRun I k := by
        classical
        unfold irvingStep
        rw [dite_eq_right (by push Not; exact hmul),
          dite_eq_right (by push Not; exact hfree)]
      rw [hfix]
      exact ⟨hmul, hfree⟩

/-- At `irvingFinal I`, no woman is multiply engaged and no free man has remaining edges. -/
theorem irvingFinal_stopped (I : SMTIInstance A B) :
    (∀ w, ¬ IsMultiplyEngaged (irvingFinal I) w) ∧
    (∀ m, ¬ IsFreeActive (irvingFinal I) m) := by
  rcases irvingRun_potential_le I (2 * I.numEdges) with hle | hstop
  · have hzero : irvingPotential (irvingFinal I) = 0 := by
      have hle' : irvingPotential (irvingFinal I) + 2 * I.numEdges ≤ 2 * I.numEdges := hle
      omega
    have hrem : (irvingFinal I).rem = ∅ := by
      unfold irvingPotential at hzero
      exact Finset.card_eq_zero.1 (by omega)
    have heng : (irvingFinal I).eng = ∅ :=
      Finset.subset_empty.1 ((irvingRun_inv I (2 * I.numEdges)).eng_sub.trans hrem.subset)
    refine ⟨fun w hw => ?_, fun m hm => ?_⟩
    · unfold IsMultiplyEngaged at hw
      rw [heng] at hw
      simp at hw
    · obtain ⟨-, w, hw⟩ := hm
      rw [hrem] at hw
      exact Finset.notMem_empty _ hw
  · exact hstop

/-- Extract a matching from `s.eng` when every man and woman has engagement degree at most `1`. -/
noncomputable def irvingExtract (I : SMTIInstance A B) (s : IrvingState A B) :
    Option (A ≃. B) := by
  classical
  exact if hdeg : (∀ m w₁ w₂, (m, w₁) ∈ s.eng → (m, w₂) ∈ s.eng → w₁ = w₂) ∧
      (∀ m₁ m₂ w, (m₁, w) ∈ s.eng → (m₂, w) ∈ s.eng → m₁ = m₂) then
    let f : A → Option B := fun m =>
      if hm : ∃ w, (m, w) ∈ s.eng then some hm.choose else none
    have hfinj : ∀ m₁ m₂ w, f m₁ = some w → f m₂ = some w → m₁ = m₂ := by
      intro m₁ m₂ w h₁ h₂
      dsimp only [f] at h₁ h₂
      split_ifs at h₁ with hm₁
      split_ifs at h₂ with hm₂
      have hw₁ : (m₁, w) ∈ s.eng := by rw [← Option.some.inj h₁]; exact hm₁.choose_spec
      have hw₂ : (m₂, w) ∈ s.eng := by rw [← Option.some.inj h₂]; exact hm₂.choose_spec
      exact hdeg.2 m₁ m₂ w hw₁ hw₂
    let M : A ≃. B := pequivOfInjOn f hfinj
    if I.IsSuperStable M then some M else none
  else
    none

/-- The Irving–Manlove algorithm computing the man-optimal super-stable matching of `I`, or
returning `none` when no super-stable matching exists (Section 2, Theorem 1). -/
noncomputable def manOptimalAlg (I : SMTIInstance A B) : Option (A ≃. B) :=
  irvingExtract I (irvingFinal I)

/-- Total atomic edge operations performed by `manOptimalAlg I` (loop operations plus final
stability verification over `I.edgeFinset`). -/
noncomputable def manOptimalCost (I : SMTIInstance A B) : ℕ :=
  (irvingFinal I).ops + I.numEdges

/-- Exact linear operation bound for the Irving–Manlove algorithm: at most `3 * |E|` atomic edge
operations. -/
theorem manOptimalAlg_cost_le (I : SMTIInstance A B) :
    manOptimalCost I ≤ 3 * I.numEdges := by
  have h := (irvingRun_inv I (2 * I.numEdges)).ops_budget
  unfold manOptimalCost irvingFinal
  omega

end IrvingAlgorithm

/-- **Theorem 1 (Running Time)** (Irving 1994; Manlove 2002; Section 2, `main.tex:76-78`):
the Irving–Manlove algorithm runs in `O(m)` atomic edge operations, where `m = |E|`. -/
theorem manOptimalAlg_cost_isBigO (A B : Type*) [Fintype A] [Fintype B] :
    Cslib.CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ))
      (fun I : SMTIInstance A B => I.numEdges) (fun I => manOptimalCost I) :=
  Cslib.CostIsBigO.of_le_add_mul 0 3 (fun I => by simpa using manOptimalAlg_cost_le I)

section IrvingSpec

variable {A B : Type*} [Fintype A] [Fintype B]

private theorem irvingFinal_matched_sets {I : SMTIInstance A B} {M : A ≃. B}
    (hM : I.IsSuperStable M) :
    let _ : DecidableEq A := Classical.decEq A
    let _ : DecidableEq B := Classical.decEq B
    let s := irvingFinal I
    let engMen := s.eng.image Prod.fst
    let engWomen := s.eng.image Prod.snd
    matchedMen M = engMen ∧ matchedWomen M = engWomen ∧
    (∀ m w₁ w₂, (m, w₁) ∈ s.eng → (m, w₂) ∈ s.eng → w₁ = w₂) ∧
    (∀ m₁ m₂ w, (m₁, w) ∈ s.eng → (m₂, w) ∈ s.eng → m₁ = m₂) := by
  classical
  intro _ _ s engMen engWomen
  have hinv := irvingRun_inv I (2 * I.numEdges)
  have ⟨hnomul, hnofree⟩ := irvingFinal_stopped I
  have hwoman_deg : ∀ m₁ m₂ w, (m₁, w) ∈ s.eng → (m₂, w) ∈ s.eng → m₁ = m₂ := by
    intro m₁ m₂ w h₁ h₂
    by_contra hne
    have hcard : 2 ≤ (s.eng.filter fun e => e.2 = w).card := by
      have hsub : ({(m₁, w), (m₂, w)} : Finset (A × B)) ⊆ s.eng.filter fun e => e.2 = w := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.2 ⟨h₁, rfl⟩
        · exact Finset.mem_filter.2 ⟨h₂, rfl⟩
      have hpair : ({(m₁, w), (m₂, w)} : Finset (A × B)).card = 2 :=
        Finset.card_pair (fun h => hne (Prod.mk.inj h).1)
      calc 2 = ({(m₁, w), (m₂, w)} : Finset (A × B)).card := hpair.symm
        _ ≤ (s.eng.filter fun e => e.2 = w).card := Finset.card_le_card hsub
    exact hnomul w (by simpa only [IsMultiplyEngaged] using hcard)
  have hmen_sub : matchedMen M ⊆ engMen := by
    intro m hm
    obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.1 (mem_matchedMen.1 hm)
    have hrem : (m, w) ∈ s.rem := hinv.no_del_stable M hM m w hmw
    by_contra hnot
    exact hnofree m ⟨fun w' hw' => hnot (Finset.mem_image.2 ⟨(m, w'), hw', rfl⟩), w, hrem⟩
  have hwomen_sub : engWomen ⊆ matchedWomen M := by
    intro w hw
    obtain ⟨⟨m, w'⟩, hmw', rfl⟩ := Finset.mem_image.1 hw
    by_contra hnot
    have hMw : M.symm w' = none := Option.not_isSome_iff_eq_none.1 (by simpa using hnot)
    have hne : M m ≠ some w' := fun h => by
      rw [M.eq_some_iff.2 h] at hMw
      cases hMw
    have hm_pref : I.ManWeakPrefOpt m w' (M m) := by
      cases hMm : M m with
      | none => trivial
      | some w'' => exact hinv.eng_top m w' hmw' w'' (hinv.no_del_stable M hM m w'' hMm)
    exact hM.2 m w' ⟨I.mem_edgeFinset.1 (hinv.rem_sub (hinv.eng_sub hmw')), hne, hm_pref,
      by rw [hMw]; trivial⟩
  have hcard_eng_eq_women : s.eng.card = engWomen.card := by
    refine (Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_).symm
    exact Prod.ext (hwoman_deg e₁.1 e₂.1 e₁.2 he₁ (heq ▸ he₂)) heq
  have hcard_men_le_eng : engMen.card ≤ s.eng.card := Finset.card_image_le
  have hcard_eq : (matchedWomen M).card = (matchedMen M).card :=
    card_matchedWomen_eq_card_matchedMen M
  have hchain_men : (matchedMen M).card ≤ engMen.card := Finset.card_le_card hmen_sub
  have hchain_women : engWomen.card ≤ (matchedWomen M).card := Finset.card_le_card hwomen_sub
  have hmen_eq : matchedMen M = engMen :=
    Finset.eq_of_subset_of_card_le hmen_sub (by omega)
  have hwomen_eq : matchedWomen M = engWomen :=
    (Finset.eq_of_subset_of_card_le hwomen_sub (by omega)).symm
  have heng_card_eq_men : engMen.card = s.eng.card := by omega
  have hman_deg : ∀ m w₁ w₂, (m, w₁) ∈ s.eng → (m, w₂) ∈ s.eng → w₁ = w₂ := by
    have hinj := (Finset.card_image_iff (f := Prod.fst) (s := s.eng)).1 heng_card_eq_men
    intro m w₁ w₂ h₁ h₂
    exact (Prod.mk.inj (hinj h₁ h₂ rfl)).2
  exact ⟨hmen_eq, hwomen_eq, hman_deg, hwoman_deg⟩

/-- **Theorem 1 (Correctness)** (Irving 1994; Manlove 2002; Section 2, `main.tex:76-78`):
`manOptimalAlg I` returns `some M₀` with `I.IsManOptimal M₀` whenever a super-stable matching
exists, and returns `none` otherwise. -/
theorem manOptimalAlg_spec (I : SMTIInstance A B) :
    (∀ M₀, manOptimalAlg I = some M₀ → I.IsManOptimal M₀) ∧
    (manOptimalAlg I = none → ∀ M, ¬ I.IsSuperStable M) := by
  classical
  set s := irvingFinal I
  have hinv := irvingRun_inv I (2 * I.numEdges)
  have ⟨hnomul, hnofree⟩ := irvingFinal_stopped I
  have hexists_eq : ∀ M : A ≃. B, I.IsSuperStable M →
      ∃ M₀, manOptimalAlg I = some M₀ ∧ I.IsSuperStable M₀ ∧ I.Dominates M₀ M := by
    intro M hM
    obtain ⟨hmen_eq, hwomen_eq, hman_deg, hwoman_deg⟩ := irvingFinal_matched_sets hM
    have hdeg : (∀ m w₁ w₂, (m, w₁) ∈ s.eng → (m, w₂) ∈ s.eng → w₁ = w₂) ∧
        (∀ m₁ m₂ w, (m₁, w) ∈ s.eng → (m₂, w) ∈ s.eng → m₁ = m₂) :=
      ⟨hman_deg, hwoman_deg⟩
    let f : A → Option B := fun m =>
      if hm : ∃ w, (m, w) ∈ s.eng then some hm.choose else none
    have hfinj : ∀ m₁ m₂ w, f m₁ = some w → f m₂ = some w → m₁ = m₂ := by
      intro m₁ m₂ w h₁ h₂
      dsimp only [f] at h₁ h₂
      split_ifs at h₁ with hm₁
      split_ifs at h₂ with hm₂
      have hw₁ : (m₁, w) ∈ s.eng := by rw [← Option.some.inj h₁]; exact hm₁.choose_spec
      have hw₂ : (m₂, w) ∈ s.eng := by rw [← Option.some.inj h₂]; exact hm₂.choose_spec
      exact hwoman_deg m₁ m₂ w hw₁ hw₂
    let M₀ : A ≃. B := pequivOfInjOn f hfinj
    have hM₀_iff : ∀ m w, M₀ m = some w ↔ (m, w) ∈ s.eng := by
      intro m w
      simp only [M₀, pequivOfInjOn_apply, f]
      constructor
      · intro h
        split_ifs at h with hm
        rw [← Option.some.inj h]
        exact hm.choose_spec
      · intro h
        have hm : ∃ w', (m, w') ∈ s.eng := ⟨w, h⟩
        simp only [dite_eq_left hm, Option.some.injEq]
        exact hman_deg m hm.choose w hm.choose_spec h
    have hM₀_valid : I.IsValidMatching M₀ := fun m w hmw =>
      I.mem_edgeFinset.1 (hinv.rem_sub (hinv.eng_sub ((hM₀_iff m w).1 hmw)))
    have hM₀_stable : I.IsSuperStable M₀ := by
      refine ⟨hM₀_valid, fun m w ⟨hadj, hne, hm_pref, hw_pref⟩ => ?_⟩
      by_cases hrem : (m, w) ∈ s.rem
      · have hm_eng : ∃ w₀, (m, w₀) ∈ s.eng := by
          by_contra hno
          push Not at hno
          exact hnofree m ⟨hno, w, hrem⟩
        obtain ⟨w₀, hw₀⟩ := hm_eng
        have hMm₀ : M₀ m = some w₀ := (hM₀_iff m w₀).2 hw₀
        rw [hMm₀] at hm_pref
        have htop : I.manRank m w₀ ≤ I.manRank m w := hinv.eng_top m w₀ hw₀ w hrem
        have heq_rank : I.manRank m w = I.manRank m w₀ := le_antisymm hm_pref htop
        have hmw_eng : (m, w) ∈ s.eng := hinv.eng_tie_closed m w₀ hw₀ w hrem heq_rank
        exact hne ((hM₀_iff m w).2 hmw_eng)
      · have hw_matched : w ∈ matchedWomen M :=
          mem_matchedWomen.2 (hinv.del_woman_matched m w hadj hrem M hM)
        rw [hwomen_eq] at hw_matched
        obtain ⟨⟨m₀, w'⟩, hm₀_eng, rfl⟩ := Finset.mem_image.1 hw_matched
        have hM₀w : M₀.symm w' = some m₀ := M₀.eq_some_iff.2 ((hM₀_iff m₀ w').2 hm₀_eng)
        rw [hM₀w] at hw_pref
        have hlt := hinv.del_strict_dom m w' hadj hrem m₀ (hinv.eng_sub hm₀_eng)
        exact Nat.not_lt_of_ge hw_pref hlt
    have hM₀_dom : I.Dominates M₀ M := by
      intro m
      cases hMm : M m with
      | none =>
        cases M₀ m <;> trivial
      | some w =>
        have hm_mem : m ∈ matchedMen M := mem_matchedMen.2 (by simp [hMm])
        rw [hmen_eq] at hm_mem
        obtain ⟨⟨m', w₀⟩, hm'_eng, rfl⟩ := Finset.mem_image.1 hm_mem
        rw [(hM₀_iff m' w₀).2 hm'_eng]
        exact hinv.eng_top m' w₀ hm'_eng w (hinv.no_del_stable M hM m' w hMm)
    have halg : manOptimalAlg I = some M₀ := by
      unfold manOptimalAlg irvingExtract
      rw [dite_eq_left hdeg]
      have heq_M : pequivOfInjOn
          (fun m => if hm : ∃ w, (m, w) ∈ s.eng then some hm.choose else none)
          (fun m₁ m₂ w h₁ h₂ => by
            split_ifs at h₁ with hm₁
            split_ifs at h₂ with hm₂
            have hw₁ : (m₁, w) ∈ s.eng := by rw [← Option.some.inj h₁]; exact hm₁.choose_spec
            have hw₂ : (m₂, w) ∈ s.eng := by rw [← Option.some.inj h₂]; exact hm₂.choose_spec
            exact hdeg.2 m₁ m₂ w hw₁ hw₂) = M₀ := by
        ext m; simp [M₀, f]
      rw [ite_eq_left (heq_M.symm ▸ hM₀_stable), heq_M]
    exact ⟨M₀, halg, hM₀_stable, hM₀_dom⟩
  constructor
  · intro M₀ halg
    have hM₀_stable : I.IsSuperStable M₀ := by
      unfold manOptimalAlg irvingExtract at halg
      by_cases hdeg : (∀ m w₁ w₂, (m, w₁) ∈ s.eng → (m, w₂) ∈ s.eng → w₁ = w₂) ∧
          (∀ m₁ m₂ w, (m₁, w) ∈ s.eng → (m₂, w) ∈ s.eng → m₁ = m₂)
      · rw [dite_eq_left hdeg] at halg
        dsimp only at halg
        split_ifs at halg with hstab
        exact (Option.some.inj halg) ▸ hstab
      · rw [dite_eq_right hdeg] at halg
        cases halg
    refine ⟨hM₀_stable, fun N hN => ?_⟩
    obtain ⟨M₁, halg₁, -, hdom⟩ := hexists_eq N hN
    rw [halg] at halg₁
    cases Option.some.inj halg₁
    exact hdom
  · intro hnone M hM
    obtain ⟨M₀, halg₀, -, -⟩ := hexists_eq M hM
    rw [hnone] at halg₀
    cases halg₀

end IrvingSpec

/-- **Theorem 2 (`thm: super-stable-vertex`, men)** (Manlove 2002; Section 2, `main.tex:80-82`):
the same set of men are matched in all super-stable matchings of `I`. -/
theorem same_matchedMen_of_isSuperStable {A B : Type*} [Fintype A] [Finite B]
    {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    matchedMen M = matchedMen N := by
  have := Fintype.ofFinite B
  have h1 := (irvingFinal_matched_sets hM).1
  have h2 := (irvingFinal_matched_sets hN).1
  exact h1.trans h2.symm

/-- **Theorem 2 (`thm: super-stable-vertex`, women)** (Manlove 2002; Section 2, `main.tex:80-82`):
the same set of women are matched in all super-stable matchings of `I`. -/
theorem same_matchedWomen_of_isSuperStable {A B : Type*} [Finite A] [Fintype B]
    {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    matchedWomen M = matchedWomen N := by
  have := Fintype.ofFinite A
  have h1 := (irvingFinal_matched_sets hM).2.1
  have h2 := (irvingFinal_matched_sets hN).2.1
  exact h1.trans h2.symm

section WomanOptimal

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Dual Irving–Manlove algorithm returning the woman-optimal super-stable matching of `I`, or
`none` when no super-stable matching exists. -/
noncomputable def womanOptimalAlg (I : SMTIInstance A B) : Option (A ≃. B) :=
  (manOptimalAlg I.swap).map PEquiv.symm

/-- `womanOptimalAlg I` computes the woman-optimal super-stable matching of `I` or determines
that none exists. -/
theorem womanOptimalAlg_spec (I : SMTIInstance A B) :
    (∀ Mz, womanOptimalAlg I = some Mz → I.IsWomanOptimal Mz) ∧
    (womanOptimalAlg I = none → ∀ M, ¬ I.IsSuperStable M) := by
  have ⟨hsome, hnone⟩ := manOptimalAlg_spec I.swap
  constructor
  · intro Mz h
    unfold womanOptimalAlg at h
    cases hswap : manOptimalAlg I.swap with
    | none => simp [hswap] at h
    | some M' =>
      simp only [hswap, Option.map_some, Option.some.injEq] at h
      subst h
      rw [isWomanOptimal_iff_isManOptimal_swap, PEquiv.symm_symm]
      exact hsome M' hswap
  · intro h M hM
    unfold womanOptimalAlg at h
    cases hswap : manOptimalAlg I.swap with
    | none => exact hnone hswap M.symm ((I.isSuperStable_swap_iff M).2 hM)
    | some M' => simp [hswap] at h

end WomanOptimal

section Structural

variable {A B : Type*} [Finite A] [Finite B]

omit [Finite B] in
/-- **Lemma 3 (`lem:super-stable-diff`, men)** (Manlove 2002; Section 2, `main.tex:84-86`):
if a man `m` is matched to `w` in `M` and to `w'` in `N` for two super-stable matchings `M, N`
and `m` is indifferent between `w` and `w'`, then `w = w'`. -/
theorem eq_of_manIndiff_isSuperStable {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N)
    {m : A} {w w' : B} (hMw : M m = some w) (hNw' : N m = some w')
    (hind : I.ManIndiff m w w') : w = w' := by
  classical
  have := Fintype.ofFinite A
  by_contra hne
  let S : Finset A := Finset.univ.filter fun u =>
    ∃ b₁ b₂, M u = some b₁ ∧ N u = some b₂ ∧ b₁ ≠ b₂ ∧ I.ManWeakPref u b₂ b₁
  have hmS : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ m, w, w', hMw, hNw', hne,
    le_of_eq hind.symm⟩
  have hstep : ∀ u ∈ S, ∃ u' ∈ S, ∃ b₂ b₂',
      N u = some b₂ ∧ M u' = some b₂ ∧ N u' = some b₂' ∧ I.ManPref u' b₂' b₂ := by
    intro u hu
    obtain ⟨b₁, b₂, hMu, hNu, hne12, hpref⟩ := (Finset.mem_filter.1 hu).2
    have hnbM : ¬ I.IsSuperBlocking M u b₂ := hM.2 u b₂
    have hM_ne : M u ≠ some b₂ := fun h => hne12 (Option.some.inj (hMu.symm.trans h))
    have hM_w_strict : ∃ u', M.symm b₂ = some u' ∧ I.WomanPref b₂ u' u := by
      cases hMb₂ : M.symm b₂ with
      | none =>
        exact False.elim (hnbM ⟨hN.1 u b₂ hNu, hM_ne, by rw [hMu]; exact hpref,
          by rw [hMb₂]; trivial⟩)
      | some u' =>
        by_cases hlt : I.WomanPref b₂ u' u
        · exact ⟨u', rfl, hlt⟩
        · exact False.elim (hnbM ⟨hN.1 u b₂ hNu, hM_ne, by rw [hMu]; exact hpref,
            by rw [hMb₂]; exact Nat.le_of_not_lt hlt⟩)
    obtain ⟨u', hMu'_symm, hu'_pref⟩ := hM_w_strict
    have hMu' : M u' = some b₂ := M.eq_some_iff.1 hMu'_symm
    have hu'_ne : u' ≠ u := fun h => by
      subst h
      exact Nat.lt_irrefl _ hu'_pref
    have hN_ne : N u' ≠ some b₂ := fun h => hu'_ne (N.inj h hNu)
    have hnbN : ¬ I.IsSuperBlocking N u' b₂ := hN.2 u' b₂
    have hN_u'_strict : ∃ b₂', N u' = some b₂' ∧ I.ManPref u' b₂' b₂ := by
      cases hNu' : N u' with
      | none =>
        exact False.elim (hnbN ⟨hM.1 u' b₂ hMu', hN_ne, by rw [hNu']; trivial,
          by rw [N.eq_some_iff.2 hNu]; exact le_of_lt hu'_pref⟩)
      | some b₂' =>
        by_cases hlt : I.ManPref u' b₂' b₂
        · exact ⟨b₂', rfl, hlt⟩
        · exact False.elim (hnbN ⟨hM.1 u' b₂ hMu', hN_ne,
            by rw [hNu']; exact Nat.le_of_not_lt hlt,
            by rw [N.eq_some_iff.2 hNu]; exact le_of_lt hu'_pref⟩)
    obtain ⟨b₂', hNu', hb₂'_pref⟩ := hN_u'_strict
    have hb₂'_ne : b₂ ≠ b₂' := fun h => by
      subst h
      exact Nat.lt_irrefl _ hb₂'_pref
    have hu'S : u' ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_univ u', b₂, b₂', hMu', hNu', hb₂'_ne, le_of_lt hb₂'_pref⟩
    exact ⟨u', hu'S, b₂, b₂', hNu, hMu', hNu', hb₂'_pref⟩
  let f : {u // u ∈ S} → {u // u ∈ S} := fun u =>
    ⟨(hstep u.1 u.2).choose, (hstep u.1 u.2).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    obtain ⟨b₁, -, hNu₁, hMu₁', -, -⟩ := (hstep u₁ hu₁).choose_spec.2
    obtain ⟨b₂, -, hNu₂, hMu₂', -, -⟩ := (hstep u₂ hu₂).choose_spec.2
    have hval : (hstep u₁ hu₁).choose = (hstep u₂ hu₂).choose := congrArg Subtype.val heq
    rw [hval] at hMu₁'
    have hb : b₁ = b₂ := Option.some.inj (hMu₁'.symm.trans hMu₂')
    rw [hb] at hNu₁
    exact Subtype.ext (N.inj hNu₁ hNu₂)
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.1 hf_inj
  obtain ⟨⟨u, hu⟩, hfu⟩ := hf_surj ⟨m, hmS⟩
  have hm_eq : (hstep u hu).choose = m := congrArg Subtype.val hfu
  obtain ⟨b₂, b₂', -, hMm, hNm, hstrict⟩ := (hstep u hu).choose_spec.2
  rw [hm_eq] at hMm hNm hstrict
  have hw_eq : w = b₂ := Option.some.inj (hMw.symm.trans hMm)
  have hw'_eq : w' = b₂' := Option.some.inj (hNw'.symm.trans hNm)
  rw [← hw_eq, ← hw'_eq] at hstrict
  rw [manPref_iff] at hstrict
  rw [manIndiff_iff] at hind
  omega

omit [Finite A] in
/-- **Lemma 3 (`lem:super-stable-diff`, women)** (Manlove 2002; Section 2, `main.tex:84-86`):
dual statement for women. -/
theorem eq_of_womanIndiff_isSuperStable {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N)
    {w : B} {m m' : A} (hMm : M.symm w = some m) (hNm' : N.symm w = some m')
    (hind : I.WomanIndiff w m m') : m = m' :=
  eq_of_manIndiff_isSuperStable ((I.isSuperStable_swap_iff M).2 hM)
    ((I.isSuperStable_swap_iff N).2 hN) hMm hNm' hind

omit [Finite B] in
/-- Dominance on super-stable matchings is antisymmetric (by Lemma 3). -/
theorem eq_of_dominates_antisymm {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N)
    (hMN : I.Dominates M N) (hNM : I.Dominates N M) : M = N := by
  ext m
  cases hMm : M m with
  | none =>
    cases hNm : N m with
    | none => rfl
    | some w =>
      have h := hMN m
      rw [hMm, hNm] at h
      exact False.elim h
  | some w =>
    cases hNm : N m with
    | none =>
      have h := hNM m
      rw [hMm, hNm] at h
      exact False.elim h
    | some w' =>
      have h1 := hMN m
      have h2 := hNM m
      rw [hMm, hNm] at h1 h2
      have hind : I.ManIndiff m w w' := le_antisymm h1 h2
      rw [eq_of_manIndiff_isSuperStable hM hN hMm hNm hind]

omit [Finite B] in
/-- As noted in Section 2 (`main.tex:91`), for distinct super-stable matchings `M` and `N`,
`M ⪰ N` implies `M ≻ N`. -/
theorem strictDominates_of_dominates_ne {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N)
    (hMN : I.Dominates M N) (hne : M ≠ N) : I.StrictDominates M N := by
  refine ⟨hMN, ?_⟩
  by_contra hall
  push Not at hall
  have hNM : I.Dominates N M := by
    intro m
    have hm1 := hMN m
    have hm2 := hall m
    cases hMm : M m with
    | none =>
      cases hNm : N m with
      | none => trivial
      | some w => rw [hMm, hNm] at hm1; exact False.elim hm1
    | some w =>
      cases hNm : N m with
      | none => rw [hMm, hNm] at hm2; exact False.elim (hm2 trivial)
      | some w' =>
        rw [hMm, hNm] at hm1 hm2
        exact Nat.le_of_not_lt hm2
  exact hne (eq_of_dominates_antisymm hM hN hMN hNM)

/-- Opposing interests for super-stable matchings: if `M` dominates `N` from the men's point of
view, then every woman weakly prefers `N` to `M`. -/
theorem womanOptWeakPref_of_dominates {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N)
    (hMN : I.Dominates M N) (w : B) :
    I.WomanOptWeakPref w (N.symm w) (M.symm w) := by
  have := Fintype.ofFinite B
  have hsame := same_matchedWomen_of_isSuperStable hM hN
  cases hMw : M.symm w with
  | none =>
    cases N.symm w <;> trivial
  | some m =>
    have hwN : w ∈ matchedWomen N := by
      rw [← hsame]
      exact mem_matchedWomen.2 (by simp [hMw])
    obtain ⟨m', hNw⟩ := Option.isSome_iff_exists.1 (mem_matchedWomen.1 hwN)
    rw [hNw]
    change I.womanRank w m' ≤ I.womanRank w m
    by_contra hlt
    push Not at hlt
    have hMm : M m = some w := M.eq_some_iff.1 hMw
    have hne : N m ≠ some w := fun h => by
      have heq : m = m' := Option.some.inj ((N.eq_some_iff.2 h).symm.trans hNw)
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    have hm_pref : I.ManWeakPrefOpt m w (N m) := by
      have hd := hMN m
      rw [hMm] at hd
      cases hNm : N m with
      | none => trivial
      | some w' => rw [hNm] at hd; exact hd
    exact hN.2 m w ⟨hM.1 m w hMm, hne, hm_pref, by rw [hNw]; exact le_of_lt hlt⟩

/-- Woman-optimality implies being dominated by every super-stable matching. -/
theorem dominates_of_isWomanOptimal {I : SMTIInstance A B} {M Mz : A ≃. B}
    (hM : I.IsSuperStable M) (hMz : I.IsWomanOptimal Mz) : I.Dominates M Mz := by
  have hdom_swap : I.swap.Dominates Mz.symm M.symm :=
    ((I.isWomanOptimal_iff_isManOptimal_swap Mz).1 hMz).2 M.symm ((I.isSuperStable_swap_iff M).2 hM)
  intro m
  have h := womanOptWeakPref_of_dominates ((I.isSuperStable_swap_iff Mz).2 hMz.1)
    ((I.isSuperStable_swap_iff M).2 hM) hdom_swap m
  simpa only [PEquiv.symm_symm, womanOptWeakPref_swap_iff] using h

omit [Finite B] in
/-- Man-optimality implies uniqueness. -/
theorem IsManOptimal.unique {I : SMTIInstance A B} {M₁ M₂ : A ≃. B}
    (h₁ : I.IsManOptimal M₁) (h₂ : I.IsManOptimal M₂) : M₁ = M₂ :=
  eq_of_dominates_antisymm h₁.1 h₂.1 (h₁.2 M₂ h₂.1) (h₂.2 M₁ h₁.1)

/-- Woman-optimality implies uniqueness. -/
theorem IsWomanOptimal.unique {I : SMTIInstance A B} {M₁ M₂ : A ≃. B}
    (h₁ : I.IsWomanOptimal M₁) (h₂ : I.IsWomanOptimal M₂) : M₁ = M₂ :=
  eq_of_dominates_antisymm h₁.1 h₂.1 (dominates_of_isWomanOptimal h₁.1 h₂)
    (dominates_of_isWomanOptimal h₂.1 h₁)

/-! ### Distributive Lattice Structure and `P`-Sets of Super-Stable Matchings -/

/-- Man-wise better outcome of two matchings `M` and `N`. -/
def manBest (I : SMTIInstance A B) (M N : A ≃. B) (m : A) : Option B :=
  match M m, N m with
  | some w₁, some w₂ => if I.manRank m w₁ ≤ I.manRank m w₂ then some w₁ else some w₂
  | some w₁, none => some w₁
  | none, some w₂ => some w₂
  | none, none => none

private theorem manBest_injOn {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    ∀ m₁ m₂ w, I.manBest M N m₁ = some w → I.manBest M N m₂ = some w → m₁ = m₂ := by
  have := Fintype.ofFinite A
  have hsame := same_matchedMen_of_isSuperStable hM hN
  intro m₁ m₂ w h₁ h₂
  have hcross : ∀ a b, M a = some w → N b = some w →
      (∀ w', N a = some w' → I.manRank a w ≤ I.manRank a w') →
      (∀ w', M b = some w' → I.manRank b w ≤ I.manRank b w') → a = b := by
    intro a b hMa hNb ha hb
    by_contra hab
    have hNa_ne : N a ≠ some w := fun h => hab (N.inj h hNb)
    have hMb_ne : M b ≠ some w := fun h => hab (M.inj hMa h)
    have hMa_w : M.symm w = some a := M.eq_some_iff.2 hMa
    have hNb_w : N.symm w = some b := N.eq_some_iff.2 hNb
    rcases lt_trichotomy (I.womanRank w a) (I.womanRank w b) with hlt | heq | hgt
    · have ha_pref : I.ManWeakPrefOpt a w (N a) := by
        cases hNa : N a with
        | none => trivial
        | some w' => exact ha w' hNa
      exact hN.2 a w ⟨hM.1 a w hMa, hNa_ne, ha_pref, by rw [hNb_w]; exact le_of_lt hlt⟩
    · exact hab (eq_of_womanIndiff_isSuperStable hM hN hMa_w hNb_w heq)
    · have hb_pref : I.ManWeakPrefOpt b w (M b) := by
        cases hMb : M b with
        | none => trivial
        | some w' => exact hb w' hMb
      exact hM.2 b w ⟨hN.1 b w hNb, hMb_ne, hb_pref, by rw [hMa_w]; exact le_of_lt hgt⟩
  unfold manBest at h₁ h₂
  cases hM₁ : M m₁ <;> cases hN₁ : N m₁ <;> cases hM₂ : M m₂ <;> cases hN₂ : N m₂ <;>
    simp only [hM₁, hN₁, hM₂, hN₂] at h₁ h₂
  all_goals try exact False.elim (Option.some_ne_none _ h₁.symm)
  all_goals try exact False.elim (Option.some_ne_none _ h₂.symm)
  all_goals
    try
      have hbad : m₁ ∈ matchedMen M ↔ m₁ ∈ matchedMen N := by rw [hsame]
      simp [hM₁, hN₁] at hbad
      done
  all_goals
    try
      have hbad : m₂ ∈ matchedMen M ↔ m₂ ∈ matchedMen N := by rw [hsame]
      simp [hM₂, hN₂] at hbad
      done
  split_ifs at h₁ with c₁ <;> split_ifs at h₂ with c₂
  · exact M.inj (hM₁.trans h₁) (hM₂.trans h₂)
  · exact hcross m₁ m₂ (hM₁.trans h₁) (hN₂.trans h₂)
      (fun _ h => by cases Option.some.inj (hN₁.symm.trans h); cases Option.some.inj h₁; exact c₁)
      (fun _ h => by cases Option.some.inj (hM₂.symm.trans h); cases Option.some.inj h₂; omega)
  · exact (hcross m₂ m₁ (hM₂.trans h₂) (hN₁.trans h₁)
      (fun _ h => by cases Option.some.inj (hN₂.symm.trans h); cases Option.some.inj h₂; exact c₂)
      (fun _ h => by
        cases Option.some.inj (hM₁.symm.trans h); cases Option.some.inj h₁; omega)).symm
  · exact N.inj (hN₁.trans h₁) (hN₂.trans h₂)

/-- Man-wise better (man-join / lattice infimum in `P`-set inclusion) of two super-stable
matchings `M` and `N`. -/
noncomputable def manJoin {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) : A ≃. B :=
  pequivOfInjOn (I.manBest M N) (manBest_injOn hM hN)

/-- Man-wise worse (man-meet / lattice supremum in `P`-set inclusion) of two super-stable
matchings `M` and `N`, constructed via swap duality. -/
noncomputable def manMeet {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) : A ≃. B :=
  (manJoin ((I.isSuperStable_swap_iff M).2 hM) ((I.isSuperStable_swap_iff N).2 hN)).symm

/-- `manJoin hM hN` is super-stable, matches the same vertices, and gives each man the better
of his partners in `M` and `N`. -/
theorem isSuperStable_manJoin {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    I.IsSuperStable (manJoin hM hN) := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hsameM := same_matchedMen_of_isSuperStable hM hN
  have hsameW := same_matchedWomen_of_isSuperStable hM hN
  set J := manJoin hM hN
  have hJ_app : ∀ m, J m = I.manBest M N m := fun m => pequivOfInjOn_apply _ _ m
  have hJ_mem : ∀ m, J m = M m ∨ J m = N m := by
    intro m
    rw [hJ_app m]
    unfold manBest
    cases M m <;> cases N m <;> dsimp only
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hJ_valid : I.IsValidMatching J := by
    intro m w hmw
    rcases hJ_mem m with h | h
    · exact hM.1 m w (h.symm.trans hmw)
    · exact hN.1 m w (h.symm.trans hmw)
  have hJ_men : matchedMen J = matchedMen M := by
    ext m
    simp only [mem_matchedMen]
    rcases hJ_mem m with h | h
    · rw [h]
    · rw [h]
      have := Finset.ext_iff.1 hsameM m
      simpa using this.symm
  have hJ_women : matchedWomen J = matchedWomen M := by
    have hsub : matchedWomen J ⊆ matchedWomen M := by
      intro w hw
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (mem_matchedWomen.1 hw)
      have hJm : J m = some w := J.eq_some_iff.1 hm
      rcases hJ_mem m with h | h
      · exact mem_matchedWomen.2 (by rw [M.eq_some_iff.2 (h.symm.trans hJm)]; rfl)
      · rw [hsameW]
        exact mem_matchedWomen.2 (by rw [N.eq_some_iff.2 (h.symm.trans hJm)]; rfl)
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [card_matchedWomen_eq_card_matchedMen, card_matchedWomen_eq_card_matchedMen, hJ_men]
  refine ⟨hJ_valid, fun m w ⟨hadj, hne, hm_pref, hw_pref⟩ => ?_⟩
  have hm_pref_M : I.ManWeakPrefOpt m w (M m) := by
    rw [hJ_app m] at hm_pref
    unfold manBest at hm_pref
    cases hMm : M m <;> cases hNm : N m <;> simp only [hMm, hNm] at hm_pref ⊢
    · trivial
    · trivial
    · exact hm_pref
    · split_ifs at hm_pref with hle
      · exact hm_pref
      · exact le_trans hm_pref (le_of_lt (Nat.lt_of_not_ge hle))
  have hm_pref_N : I.ManWeakPrefOpt m w (N m) := by
    rw [hJ_app m] at hm_pref
    unfold manBest at hm_pref
    cases hMm : M m <;> cases hNm : N m <;> simp only [hMm, hNm] at hm_pref ⊢
    · trivial
    · exact hm_pref
    · trivial
    · split_ifs at hm_pref with hle
      · exact le_trans hm_pref hle
      · exact hm_pref
  cases hJw : J.symm w with
  | none =>
    have hw_notM : M.symm w = none := by
      have hnot : w ∉ matchedWomen J := by simp [hJw]
      rw [hJ_women] at hnot
      exact Option.not_isSome_iff_eq_none.1 (by simpa using hnot)
    have hM_ne : M m ≠ some w := fun h => by rw [M.eq_some_iff.2 h] at hw_notM; cases hw_notM
    exact hM.2 m w ⟨hadj, hM_ne, hm_pref_M, by rw [hw_notM]; trivial⟩
  | some m' =>
    rw [hJw] at hw_pref
    have hJm' : J m' = some w := J.eq_some_iff.1 hJw
    have hne_mm' : m ≠ m' := fun h => hne (h ▸ hJm')
    rcases hJ_mem m' with h | h
    · have hMm' : M m' = some w := h.symm.trans hJm'
      exact hM.2 m w ⟨hadj, fun hm => hne_mm' (M.inj hm hMm'), hm_pref_M,
        by rw [M.eq_some_iff.2 hMm']; exact hw_pref⟩
    · have hNm' : N m' = some w := h.symm.trans hJm'
      exact hN.2 m w ⟨hadj, fun hm => hne_mm' (N.inj hm hNm'), hm_pref_N,
        by rw [N.eq_some_iff.2 hNm']; exact hw_pref⟩

/-- `manMeet hM hN` is super-stable. -/
theorem isSuperStable_manMeet {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    I.IsSuperStable (manMeet hM hN) := by
  rw [← I.isSuperStable_swap_iff]
  simpa [manMeet] using isSuperStable_manJoin ((I.isSuperStable_swap_iff M).2 hM)
    ((I.isSuperStable_swap_iff N).2 hN)

/-- `manJoin hM hN` dominates `M` and `N`, and is dominated by every super-stable matching that
dominates both `M` and `N`. -/
theorem manJoin_spec {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    I.Dominates (manJoin hM hN) M ∧ I.Dominates (manJoin hM hN) N ∧
    ∀ K, I.IsSuperStable K → I.Dominates K M → I.Dominates K N → I.Dominates K (manJoin hM hN) := by
  refine ⟨fun m => ?_, fun m => ?_, fun K _ hKM hKN m => ?_⟩
  · rw [manJoin, pequivOfInjOn_apply]
    unfold manBest
    cases M m <;> cases N m
    · simp only [manOptWeakPref_none_right]
    · simp only [manOptWeakPref_none_right]
    · simp only [manOptWeakPref_some_some]; exact le_rfl
    · dsimp only; split_ifs with hle <;> simp only [manOptWeakPref_some_some]
      · exact le_rfl
      · omega
  · rw [manJoin, pequivOfInjOn_apply]
    unfold manBest
    cases M m <;> cases N m
    · simp only [manOptWeakPref_none_right]
    · simp only [manOptWeakPref_some_some]; exact le_rfl
    · simp only [manOptWeakPref_none_right]
    · dsimp only; split_ifs with hle <;> simp only [manOptWeakPref_some_some]
      · exact hle
      · exact le_rfl
  · rw [manJoin, pequivOfInjOn_apply]
    have h1 := hKM m
    have h2 := hKN m
    unfold manBest
    cases hMm : M m <;> cases hNm : N m <;> simp only [hMm, hNm] at h1 h2 ⊢
    · cases K m <;> trivial
    · exact h2
    · exact h1
    · split_ifs
      · exact h1
      · exact h2

/-- `manMeet hM hN` is dominated by both `M` and `N`, and dominates every super-stable matching
dominated by both `M` and `N`. -/
theorem manMeet_spec {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    I.Dominates M (manMeet hM hN) ∧ I.Dominates N (manMeet hM hN) ∧
    ∀ K, I.IsSuperStable K → I.Dominates M K → I.Dominates N K → I.Dominates (manMeet hM hN) K := by
  have hM' := (I.isSuperStable_swap_iff M).2 hM
  have hN' := (I.isSuperStable_swap_iff N).2 hN
  obtain ⟨hJM, hJN, hJlub⟩ := manJoin_spec hM' hN'
  have hto : ∀ {X Y : A ≃. B}, I.IsSuperStable X → I.IsSuperStable Y →
      I.swap.Dominates Y.symm X.symm → I.Dominates X Y := by
    intro X Y hX hY hdom m
    have h := womanOptWeakPref_of_dominates ((I.isSuperStable_swap_iff Y).2 hY)
      ((I.isSuperStable_swap_iff X).2 hX) hdom m
    simpa only [PEquiv.symm_symm, womanOptWeakPref_swap_iff] using h
  refine ⟨hto hM (isSuperStable_manMeet hM hN) (by simpa [manMeet] using hJM),
    hto hN (isSuperStable_manMeet hM hN) (by simpa [manMeet] using hJN),
    fun K hK hMK hNK => ?_⟩
  have hK' := (I.isSuperStable_swap_iff K).2 hK
  have hKM' : I.swap.Dominates K.symm M.symm := fun w =>
    (I.manOptWeakPref_swap_iff w _ _).2 (womanOptWeakPref_of_dominates hM hK hMK w)
  have hKN' : I.swap.Dominates K.symm N.symm := fun w =>
    (I.manOptWeakPref_swap_iff w _ _).2 (womanOptWeakPref_of_dominates hN hK hNK w)
  exact hto (isSuperStable_manMeet hM hN) hK (by simpa [manMeet] using hJlub K.symm hK' hKM' hKN')

end Structural

section PSetAndLattice

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The `P`-set of a matching `M` (Section 3, `main.tex:121`): all edges `(m, w) ∈ E` where `m`
weakly prefers `w` to his outcome `M m` (with unmatched `m` weakly preferring every neighbor). -/
def pSet (I : SMTIInstance A B) (M : A ≃. B) : Finset (A × B) :=
  I.edgeFinset.filter fun e => I.ManWeakPrefOpt e.1 e.2 (M e.1)

/-- Membership characterization for `pSet`. -/
@[simp] theorem mem_pSet {I : SMTIInstance A B} {M : A ≃. B} {e : A × B} :
    e ∈ I.pSet M ↔ I.adj e.1 e.2 ∧ I.ManWeakPrefOpt e.1 e.2 (M e.1) := by
  simp [pSet]

/-- `pSet M ⊆ pSet N` iff `M` dominates `N`, for super-stable matchings `M, N`. -/
theorem pSet_subset_iff_dominates {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    I.pSet M ⊆ I.pSet N ↔ I.Dominates M N := by
  have hsame := same_matchedMen_of_isSuperStable hM hN
  constructor
  · intro hsub m
    cases hMm : M m with
    | none =>
      have hNm : N m = none := by
        have hnot : m ∉ matchedMen M := by simp [hMm]
        rw [hsame] at hnot
        exact Option.not_isSome_iff_eq_none.1 (by simpa using hnot)
      rw [hNm]; trivial
    | some w =>
      have hmem : (m, w) ∈ I.pSet M := mem_pSet.2 ⟨hM.1 m w hMm, by rw [hMm]; exact le_rfl⟩
      have hmemN := (mem_pSet.1 (hsub hmem)).2
      cases hNm : N m with
      | none => trivial
      | some w' => rw [hNm] at hmemN; exact hmemN
  · intro hdom e he
    obtain ⟨hadj, hm⟩ := mem_pSet.1 he
    refine mem_pSet.2 ⟨hadj, ?_⟩
    have hd := hdom e.1
    cases hMm : M e.1 <;> cases hNm : N e.1 <;>
      simp only [hMm, hNm, manWeakPrefOpt_none, manWeakPrefOpt_some, manOptWeakPref_none_right,
        manOptWeakPref_none_some, manOptWeakPref_some_some] at hm hd ⊢
    exact le_trans hm hd

/-- `pSet` is injective on super-stable matchings. -/
theorem pSet_injective {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) (heq : I.pSet M = I.pSet N) : M = N :=
  eq_of_dominates_antisymm hM hN
    ((pSet_subset_iff_dominates hM hN).1 heq.subset)
    ((pSet_subset_iff_dominates hN hM).1 heq.symm.subset)

/-- `pSet (manJoin hM hN) = pSet M ∩ pSet N`. -/
theorem pSet_manJoin [DecidableEq A] [DecidableEq B] {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    I.pSet (manJoin hM hN) = I.pSet M ∩ I.pSet N := by
  ext ⟨m, w⟩
  simp only [mem_pSet, Finset.mem_inter]
  have hsame := same_matchedMen_of_isSuperStable hM hN
  rw [manJoin, pequivOfInjOn_apply]
  unfold manBest
  cases hMm : M m <;> cases hNm : N m <;>
    simp only [manWeakPrefOpt_none, manWeakPrefOpt_some]
  · tauto
  · have hbad : m ∈ matchedMen M ↔ m ∈ matchedMen N := by rw [hsame]
    simp [hMm, hNm] at hbad
  · have hbad : m ∈ matchedMen M ↔ m ∈ matchedMen N := by rw [hsame]
    simp [hMm, hNm] at hbad
  · split_ifs with hle <;> constructor <;> intro h
    · exact ⟨⟨h.1, h.2⟩, ⟨h.1, le_trans h.2 hle⟩⟩
    · exact ⟨h.1.1, h.1.2⟩
    · exact ⟨⟨h.1, le_trans h.2 (by omega)⟩, ⟨h.1, h.2⟩⟩
    · exact ⟨h.2.1, h.2.2⟩

/-- `pSet (manMeet hM hN) = pSet M ∪ pSet N`. -/
theorem pSet_manMeet [DecidableEq A] [DecidableEq B] {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) :
    I.pSet (manMeet hM hN) = I.pSet M ∪ I.pSet N := by
  have hmeet_st := isSuperStable_manMeet hM hN
  obtain ⟨hM_dom, hN_dom, -⟩ := manMeet_spec hM hN
  have hsameM := same_matchedMen_of_isSuperStable hM hmeet_st
  have hmeet_eq : ∀ m, manMeet hM hN m = M m ∨ manMeet hM hN m = N m := by
    intro m
    cases hKm : manMeet hM hN m with
    | none =>
      have hnot : m ∉ matchedMen (manMeet hM hN) := by simp [hKm]
      rw [← hsameM] at hnot
      exact Or.inl (Option.not_isSome_iff_eq_none.1 (by simpa using hnot)).symm
    | some w =>
      have hKw : (manMeet hM hN).symm w = some m := (manMeet hM hN).eq_some_iff.2 hKm
      have hswap : manJoin ((I.isSuperStable_swap_iff M).2 hM)
          ((I.isSuperStable_swap_iff N).2 hN) w = some m := by
        simpa [manMeet] using hKw
      rw [manJoin, pequivOfInjOn_apply] at hswap
      unfold manBest at hswap
      cases hMw : M.symm w <;> cases hNw : N.symm w <;> simp only [hMw, hNw] at hswap
      · cases hswap
      · exact Or.inr (N.eq_some_iff.1 (hNw.trans hswap)).symm
      · exact Or.inl (M.eq_some_iff.1 (hMw.trans hswap)).symm
      · split_ifs at hswap
        · exact Or.inl (M.eq_some_iff.1 (hMw.trans hswap)).symm
        · exact Or.inr (N.eq_some_iff.1 (hNw.trans hswap)).symm
  ext ⟨m, w⟩
  simp only [mem_pSet, Finset.mem_union]
  constructor
  · intro ⟨hadj, hm⟩
    rcases hmeet_eq m with heq | heq
    · left; exact ⟨hadj, heq ▸ hm⟩
    · right; exact ⟨hadj, heq ▸ hm⟩
  · rintro (⟨hadj, hm⟩ | ⟨hadj, hm⟩)
    · exact (mem_pSet (e := (m, w))).1
        (((pSet_subset_iff_dominates hM hmeet_st).2 hM_dom)
          ((mem_pSet (e := (m, w))).2 ⟨hadj, hm⟩))
    · exact (mem_pSet (e := (m, w))).1
        (((pSet_subset_iff_dominates hN hmeet_st).2 hN_dom)
          ((mem_pSet (e := (m, w))).2 ⟨hadj, hm⟩))

end PSetAndLattice

/-- The subtype of super-stable matchings of `I`, ordered by `M ≤ N ↔ I.pSet M ⊆ I.pSet N`
(equivalently, `M` dominates `N`, so `⊥` is the man-optimal matching and `⊤` is the woman-optimal
matching, matching Section 3 of `arXiv:2105.09602`). -/
@[ext]
structure SuperStableMatching {A B : Type*} (I : SMTIInstance A B) where
  /-- Underlying partial matching `A ≃. B`. -/
  matching : A ≃. B
  /-- Proof of super-stability. -/
  isSuperStable : I.IsSuperStable matching

/-- Distributive lattice structure on `SuperStableMatching I`, ordered by `P`-set inclusion
(`M ≤ N ↔ M ⪰ N`). -/
noncomputable instance instDistribLatticeSuperStableMatching {A B : Type*} [Finite A] [Finite B]
    (I : SMTIInstance A B) : DistribLattice (SuperStableMatching I) where
  le M N := I.Dominates M.matching N.matching
  le_refl M := I.dominates_refl M.matching
  le_trans _ _ _ h₁ h₂ := I.dominates_trans h₁ h₂
  le_antisymm M N h₁ h₂ :=
    SuperStableMatching.ext (eq_of_dominates_antisymm M.isSuperStable N.isSuperStable h₁ h₂)
  sup M N := ⟨manMeet M.isSuperStable N.isSuperStable,
    isSuperStable_manMeet M.isSuperStable N.isSuperStable⟩
  le_sup_left M N := (manMeet_spec M.isSuperStable N.isSuperStable).1
  le_sup_right M N := (manMeet_spec M.isSuperStable N.isSuperStable).2.1
  sup_le M N K h₁ h₂ := (manMeet_spec M.isSuperStable N.isSuperStable).2.2 K.matching
    K.isSuperStable h₁ h₂
  inf M N := ⟨manJoin M.isSuperStable N.isSuperStable,
    isSuperStable_manJoin M.isSuperStable N.isSuperStable⟩
  inf_le_left M N := (manJoin_spec M.isSuperStable N.isSuperStable).1
  inf_le_right M N := (manJoin_spec M.isSuperStable N.isSuperStable).2.1
  le_inf K M N h₁ h₂ := (manJoin_spec M.isSuperStable N.isSuperStable).2.2 K.matching
    K.isSuperStable h₁ h₂
  le_sup_inf M N K := by
    classical
    have := Fintype.ofFinite A
    have := Fintype.ofFinite B
    have hMN := isSuperStable_manMeet M.isSuperStable N.isSuperStable
    have hMK := isSuperStable_manMeet M.isSuperStable K.isSuperStable
    have hNK := isSuperStable_manJoin N.isSuperStable K.isSuperStable
    have hL := isSuperStable_manJoin hMN hMK
    have hR := isSuperStable_manMeet M.isSuperStable hNK
    change I.Dominates (manJoin hMN hMK) (manMeet M.isSuperStable hNK)
    rw [← pSet_subset_iff_dominates hL hR, pSet_manJoin, pSet_manMeet, pSet_manMeet,
      pSet_manMeet, pSet_manJoin, Finset.union_inter_distrib_left]

end SMTIInstance

end Papers.arxiv_2105_09602

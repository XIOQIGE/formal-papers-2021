module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13175.GlushkovAutomaton

import Mathlib.Data.List.Chain

/-!
# Language Equivalence of the Glushkov Automaton

This module proves that the Glushkov automaton `glushkovAutomaton r` constructed in
`GlushkovAutomaton.lean` on `Cslib.Automata.NA.FinAcc` accepts the exact language `r.matches'`
for every standard regular expression `r`, and that the inductively defined position sets
`glushkovFirst`, `glushkovLast`, and `glushkovFollow` coincide with their language-theoretic
definitions (`main.tex:696-707`, `arXiv:2103.13175`).

## Main results

* `glushkovAutomaton_language` — `Cslib.Automata.Acceptor.language (glushkovAutomaton r) =
  r.matches'` for every standard regular expression `r`.
* `mem_glushkovFirst_iff`, `mem_glushkovLast_iff`, `mem_glushkovFollow_iff` — exact language
  characterizations of `First(r)`, `Last(r)`, and `Follow(r)` via `markPositions r`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2103_13175

private lemma getLast_map_cons {α β : Type*} (f : α → β) (a : α) (v : List α) :
    (f a :: v.map f).getLast (List.cons_ne_nil _ _) =
      f ((a :: v).getLast (List.cons_ne_nil a v)) := by
  induction v generalizing a with
  | nil => rfl
  | cons b v ih => simpa only [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _)] using ih b

private lemma mem_matches'_markPositions_plus {α : Type*} (r s : RegularExpression α)
    (u : List (Fin (alphaSize r + alphaSize s))) :
    u ∈ (markPositions (.plus r s)).matches' ↔
      (∃ v ∈ (markPositions r).matches', v.map (Fin.castAdd (alphaSize s)) = u) ∨
      (∃ v ∈ (markPositions s).matches', v.map (Fin.natAdd (alphaSize r)) = u) := by
  let L : Language (Fin (alphaSize r + alphaSize s)) := (markPositions (.plus r s)).matches'
  have h : (markPositions (.plus r s) : RegularExpression (Fin (alphaSize r + alphaSize s))) =
      (markPositions r).map (Fin.castAdd (alphaSize s)) +
        (markPositions s).map (Fin.natAdd (alphaSize r)) := markPositions_plus r s
  have hm : ((markPositions r).map (Fin.castAdd (alphaSize s)) +
        (markPositions s).map (Fin.natAdd (alphaSize r))).matches' =
      Language.map (Fin.castAdd (alphaSize s)) (markPositions r).matches' +
        Language.map (Fin.natAdd (alphaSize r)) (markPositions s).matches' := by
    rw [RegularExpression.matches'_add, RegularExpression.matches'_map,
      RegularExpression.matches'_map]
  have hL : L = Language.map (Fin.castAdd (alphaSize s)) (markPositions r).matches' +
      Language.map (Fin.natAdd (alphaSize r)) (markPositions s).matches' :=
    (congr_arg RegularExpression.matches' h).trans hm
  exact (show u ∈ (markPositions (.plus r s)).matches' ↔ u ∈ L from Iff.rfl).trans
    (by rw [hL]; rfl)

private lemma mem_matches'_markPositions_comp {α : Type*} (r s : RegularExpression α)
    (u : List (Fin (alphaSize r + alphaSize s))) :
    u ∈ (markPositions (.comp r s)).matches' ↔
      u ∈ Language.map (Fin.castAdd (alphaSize s)) (markPositions r).matches' *
        Language.map (Fin.natAdd (alphaSize r)) (markPositions s).matches' := by
  let L : Language (Fin (alphaSize r + alphaSize s)) := (markPositions (.comp r s)).matches'
  have h : (markPositions (.comp r s) : RegularExpression (Fin (alphaSize r + alphaSize s))) =
      (markPositions r).map (Fin.castAdd (alphaSize s)) *
        (markPositions s).map (Fin.natAdd (alphaSize r)) := markPositions_comp r s
  have hm : ((markPositions r).map (Fin.castAdd (alphaSize s)) *
        (markPositions s).map (Fin.natAdd (alphaSize r))).matches' =
      Language.map (Fin.castAdd (alphaSize s)) (markPositions r).matches' *
        Language.map (Fin.natAdd (alphaSize r)) (markPositions s).matches' := by
    rw [RegularExpression.matches'_mul, RegularExpression.matches'_map,
      RegularExpression.matches'_map]
  have hL : L = Language.map (Fin.castAdd (alphaSize s)) (markPositions r).matches' *
      Language.map (Fin.natAdd (alphaSize r)) (markPositions s).matches' :=
    (congr_arg RegularExpression.matches' h).trans hm
  exact (show u ∈ (markPositions (.comp r s)).matches' ↔ u ∈ L from Iff.rfl).trans
    (by rw [hL])

private lemma mem_matches'_markPositions_star {α : Type*} (r : RegularExpression α)
    (u : List (Fin (alphaSize r))) :
    u ∈ (markPositions (.star r)).matches' ↔
      ∃ S : List (List (Fin (alphaSize r))), u = S.flatten ∧
        ∀ t ∈ S, t ∈ (markPositions r).matches' ∧ t ≠ [] := by
  let L : Language (Fin (alphaSize r)) := (markPositions (.star r)).matches'
  have h : (markPositions (.star r) : RegularExpression (Fin (alphaSize r))) =
      (markPositions r).star := markPositions_star r
  have hL : L = (markPositions r).matches'∗ :=
    (congr_arg RegularExpression.matches' h).trans (RegularExpression.matches'_star _)
  exact (show u ∈ (markPositions (.star r)).matches' ↔ u ∈ L from Iff.rfl).trans
    (by rw [hL, Language.mem_kstar_iff_exists_nonempty])

private lemma isGlushkovWord_plus_nil {α : Type*} (r s : RegularExpression α) :
    isGlushkovWord (.plus r s) ([] : List (Fin (alphaSize r + alphaSize s))) ↔
      r.matchEpsilon = true ∨ s.matchEpsilon = true :=
  (isGlushkovWord_nil (.plus r s)).trans (by simp [RegularExpression.matchEpsilon])

private lemma isGlushkovWord_plus_cons {α : Type*} (r s : RegularExpression α)
    (i : Fin (alphaSize r + alphaSize s)) (u : List (Fin (alphaSize r + alphaSize s))) :
    isGlushkovWord (.plus r s) (i :: u) ↔
      i ∈ glushkovFirst (.plus r s) ∧
      List.IsChain (fun a b : Fin (alphaSize r + alphaSize s) ↦
        (a, b) ∈ glushkovFollow (.plus r s)) (i :: u) ∧
      (i :: u).getLast (List.cons_ne_nil i u) ∈ glushkovLast (.plus r s) :=
  isGlushkovWord_cons (.plus r s) i u

private lemma isGlushkovWord_comp_nil {α : Type*} (r s : RegularExpression α) :
    isGlushkovWord (.comp r s) ([] : List (Fin (alphaSize r + alphaSize s))) ↔
      r.matchEpsilon = true ∧ s.matchEpsilon = true :=
  (isGlushkovWord_nil (.comp r s)).trans (by simp [RegularExpression.matchEpsilon])

private lemma isGlushkovWord_comp_cons {α : Type*} (r s : RegularExpression α)
    (i : Fin (alphaSize r + alphaSize s)) (u : List (Fin (alphaSize r + alphaSize s))) :
    isGlushkovWord (.comp r s) (i :: u) ↔
      i ∈ glushkovFirst (.comp r s) ∧
      List.IsChain (fun a b : Fin (alphaSize r + alphaSize s) ↦
        (a, b) ∈ glushkovFollow (.comp r s)) (i :: u) ∧
      (i :: u).getLast (List.cons_ne_nil i u) ∈ glushkovLast (.comp r s) :=
  isGlushkovWord_cons (.comp r s) i u

private lemma isGlushkovWord_star_cons {α : Type*} (r : RegularExpression α)
    (i : Fin (alphaSize r)) (u : List (Fin (alphaSize r))) :
    isGlushkovWord (.star r) (i :: u) ↔
      i ∈ glushkovFirst r ∧
      List.IsChain (fun a b : Fin (alphaSize r) ↦
        (a, b) ∈ glushkovFollow (.star r)) (i :: u) ∧
      (i :: u).getLast (List.cons_ne_nil i u) ∈ glushkovLast r := by
  refine (isGlushkovWord_cons (.star r) i u).trans ?_
  simp only [glushkovFirst_star, glushkovLast_star]
  exact Iff.rfl

/-- Core Glushkov theorem on marked expressions: `u ∈ (markPositions r).matches' ↔
isGlushkovWord r u` for every standard regular expression `r`. -/
private theorem mem_matches'_markPositions_iff {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) (u : List (Fin (alphaSize r))) :
    u ∈ (markPositions r).matches' ↔ isGlushkovWord r u := by
  induction r with
  | zero => simp at hr
  | epsilon =>
      cases u with
      | nil => simp [RegularExpression.matchEpsilon]
      | cons i _ => exact i.elim0
  | char a =>
      cases u with
      | nil => simp [RegularExpression.matchEpsilon]
      | cons i u =>
          cases u with
          | nil =>
              have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
                have hlt : i.1 < 1 := i.2; change i.1 = 0; omega)
              subst hi
              simp [isGlushkovWord_cons]
          | cons j u =>
              simp [isGlushkovWord_cons]
  | plus r s ihr ihs =>
      revert u
      change ∀ u : List (Fin (alphaSize r + alphaSize s)), _
      intro u
      simp only [RegularExpression.plus_def, isStandardRE_plus, Bool.and_eq_true] at hr
      refine (mem_matches'_markPositions_plus r s u).trans ?_
      cases u with
      | nil =>
          rw [isGlushkovWord_plus_nil]
          constructor
          · rintro (⟨v, hv, hmv⟩ | ⟨v, hv, hmv⟩)
            · cases v with
              | nil => exact Or.inl ((isGlushkovWord_nil r).mp ((ihr hr.1 []).mp hv))
              | cons _ _ => simp at hmv
            · cases v with
              | nil => exact Or.inr ((isGlushkovWord_nil s).mp ((ihs hr.2 []).mp hv))
              | cons _ _ => simp at hmv
          · rintro (hr0 | hs0)
            · exact Or.inl ⟨[], (ihr hr.1 []).mpr ((isGlushkovWord_nil r).mpr hr0), rfl⟩
            · exact Or.inr ⟨[], (ihs hr.2 []).mpr ((isGlushkovWord_nil s).mpr hs0), rfl⟩
      | cons i u =>
          refine Iff.trans ?_ (isGlushkovWord_plus_cons r s i u).symm
          constructor
          · rintro (⟨v, hv, hmv⟩ | ⟨v, hv, hmv⟩)
            · cases v with
              | nil => simp at hmv
              | cons a v =>
                  have hgw := (isGlushkovWord_cons r a v).mp ((ihr hr.1 (a :: v)).mp hv)
                  rcases hgw with ⟨ha, hch, hlast⟩
                  simp only [List.map_cons, List.cons.injEq] at hmv
                  rcases hmv with ⟨rfl, rfl⟩
                  refine ⟨(mem_glushkovFirst_plus_left r s a).mpr ha, ?_, ?_⟩
                  · rw [← List.map_cons, isChain_map_iff]
                    exact hch.imp fun x y hxy ↦ (mem_glushkovFollow_plus_left r s x y).mpr hxy
                  · rw [getLast_map_cons]
                    exact (mem_glushkovLast_plus_left r s _).mpr hlast
            · cases v with
              | nil => simp at hmv
              | cons a v =>
                  have hgw := (isGlushkovWord_cons s a v).mp ((ihs hr.2 (a :: v)).mp hv)
                  rcases hgw with ⟨ha, hch, hlast⟩
                  simp only [List.map_cons, List.cons.injEq] at hmv
                  rcases hmv with ⟨rfl, rfl⟩
                  refine ⟨(mem_glushkovFirst_plus_right r s a).mpr ha, ?_, ?_⟩
                  · rw [← List.map_cons, isChain_map_iff]
                    exact hch.imp fun x y hxy ↦ (mem_glushkovFollow_plus_right r s x y).mpr hxy
                  · rw [getLast_map_cons]
                    exact (mem_glushkovLast_plus_right r s _).mpr hlast
          · rintro ⟨hi, hch, hlast⟩
            have hno : List.IsChain
                (fun x y : Fin (alphaSize r + alphaSize s) ↦
                  (x.1 < alphaSize r ∧ y.1 < alphaSize r) ∨
                    (alphaSize r ≤ x.1 ∧ alphaSize r ≤ y.1)) (i :: u) := by
              refine hch.imp fun x y hxy ↦ ?_
              rcases mem_glushkovFollow_plus_cases r s hxy with
                ⟨a, b, _, rfl, rfl⟩ | ⟨a, b, _, rfl, rfl⟩
              · exact Or.inl ⟨a.2, b.2⟩
              · exact Or.inr ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
            rcases list_all_left_or_right (i :: u) hno with ⟨v, hv⟩ | ⟨v, hv⟩
            · cases v with
              | nil => simp at hv
              | cons a v =>
                  left
                  refine ⟨a :: v, (ihr hr.1 (a :: v)).mpr ((isGlushkovWord_cons r a v).mpr
                    ⟨?_, ?_, ?_⟩), hv.symm⟩
                  · simp only [List.map_cons, List.cons.injEq] at hv
                    exact (mem_glushkovFirst_plus_left r s a).mp (hv.1 ▸ hi)
                  · rw [hv, isChain_map_iff] at hch
                    exact hch.imp fun x y hxy ↦ (mem_glushkovFollow_plus_left r s x y).mp hxy
                  · have hgl : (i :: u).getLast (List.cons_ne_nil i u) =
                        Fin.castAdd (alphaSize s) ((a :: v).getLast (List.cons_ne_nil a v)) := by
                      simp [hv, getLast_map_cons]
                    exact (mem_glushkovLast_plus_left r s _).mp (hgl ▸ hlast)
            · cases v with
              | nil => simp at hv
              | cons a v =>
                  right
                  refine ⟨a :: v, (ihs hr.2 (a :: v)).mpr ((isGlushkovWord_cons s a v).mpr
                    ⟨?_, ?_, ?_⟩), hv.symm⟩
                  · simp only [List.map_cons, List.cons.injEq] at hv
                    exact (mem_glushkovFirst_plus_right r s a).mp (hv.1 ▸ hi)
                  · rw [hv, isChain_map_iff] at hch
                    exact hch.imp fun x y hxy ↦ (mem_glushkovFollow_plus_right r s x y).mp hxy
                  · have hgl : (i :: u).getLast (List.cons_ne_nil i u) =
                        Fin.natAdd (alphaSize r) ((a :: v).getLast (List.cons_ne_nil a v)) := by
                      simp [hv, getLast_map_cons]
                    exact (mem_glushkovLast_plus_right r s _).mp (hgl ▸ hlast)
  | comp r s ihr ihs =>
      revert u
      change ∀ u : List (Fin (alphaSize r + alphaSize s)), _
      intro u
      simp only [RegularExpression.comp_def, isStandardRE_comp, Bool.and_eq_true] at hr
      refine (mem_matches'_markPositions_comp r s u).trans ?_
      rw [Language.mem_mul]
      cases u with
      | nil =>
          rw [isGlushkovWord_comp_nil]
          constructor
          · rintro ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, hnil⟩
            obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hnil
            have hv1 := List.map_eq_nil_iff.mp h1
            have hv2 := List.map_eq_nil_iff.mp h2
            subst hv1; subst hv2
            exact ⟨(isGlushkovWord_nil r).mp ((ihr hr.1 []).mp hv₁),
              (isGlushkovWord_nil s).mp ((ihs hr.2 []).mp hv₂)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨[], ⟨[], (ihr hr.1 []).mpr ((isGlushkovWord_nil r).mpr h1), rfl⟩,
              [], ⟨[], (ihs hr.2 []).mpr ((isGlushkovWord_nil s).mpr h2), rfl⟩, rfl⟩
      | cons i u =>
          refine Iff.trans ?_ (isGlushkovWord_comp_cons r s i u).symm
          constructor
          · rintro ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, happ⟩
            have h1 := (ihr hr.1 v₁).mp hv₁
            have h2 := (ihs hr.2 v₂).mp hv₂
            cases v₁ with
            | nil =>
                cases v₂ with
                | nil => simp at happ
                | cons b v₂ =>
                    simp only [List.map_nil, List.nil_append, List.map_cons,
                      List.cons.injEq] at happ
                    rcases happ with ⟨rfl, rfl⟩
                    rcases (isGlushkovWord_cons s b v₂).mp h2 with ⟨hb, hch2, hlast2⟩
                    refine ⟨(mem_glushkovFirst_comp_right r s b).mpr
                      ⟨(isGlushkovWord_nil r).mp h1, hb⟩, ?_, ?_⟩
                    · rw [← List.map_cons, isChain_map_iff]
                      exact hch2.imp fun x y hxy ↦ (mem_glushkovFollow_comp_right r s x y).mpr hxy
                    · rw [getLast_map_cons]
                      exact (mem_glushkovLast_comp_right r s _).mpr hlast2
            | cons a v₁ =>
                cases v₂ with
                | nil =>
                    simp only [List.map_nil, List.append_nil, List.map_cons,
                      List.cons.injEq] at happ
                    rcases happ with ⟨rfl, rfl⟩
                    rcases (isGlushkovWord_cons r a v₁).mp h1 with ⟨ha, hch1, hlast1⟩
                    refine ⟨(mem_glushkovFirst_comp_left r s a).mpr ha, ?_, ?_⟩
                    · rw [← List.map_cons, isChain_map_iff]
                      exact hch1.imp fun x y hxy ↦ (mem_glushkovFollow_comp_left r s x y).mpr hxy
                    · rw [getLast_map_cons]
                      exact (mem_glushkovLast_comp_left r s _).mpr
                        ⟨(isGlushkovWord_nil s).mp h2, hlast1⟩
                | cons b v₂ =>
                    rcases (isGlushkovWord_cons r a v₁).mp h1 with ⟨ha, hch1, hlast1⟩
                    rcases (isGlushkovWord_cons s b v₂).mp h2 with ⟨hb, hch2, hlast2⟩
                    have hi_eq : i = Fin.castAdd (alphaSize s) a := by
                      have := congr_arg List.head? happ; simpa using this.symm
                    refine ⟨hi_eq ▸ (mem_glushkovFirst_comp_left r s a).mpr ha, ?_, ?_⟩
                    · rw [← happ, isChain_append_iff (by simp) (by simp)]
                      refine ⟨(isChain_map_iff _ _).mpr
                          (hch1.imp fun x y hxy ↦ (mem_glushkovFollow_comp_left r s x y).mpr hxy),
                        (isChain_map_iff _ _).mpr
                          (hch2.imp fun x y hxy ↦ (mem_glushkovFollow_comp_right r s x y).mpr hxy),
                        ?_⟩
                      rw [List.getLast_map (by simp)]
                      exact (mem_glushkovFollow_comp_cross r s _ b).mpr ⟨hlast1, hb⟩
                    · have hgl : (i :: u).getLast (List.cons_ne_nil i u) =
                          Fin.natAdd (alphaSize r) ((b :: v₂).getLast (List.cons_ne_nil b v₂)) := by
                        simp [← happ, List.getLast_append_of_ne_nil, getLast_map_cons]
                      exact hgl ▸ (mem_glushkovLast_comp_right r s _).mpr hlast2
          · rintro ⟨hi, hch, hlast⟩
            have hno : List.IsChain
                (fun x y : Fin (alphaSize r + alphaSize s) ↦
                  ¬(alphaSize r ≤ x.1 ∧ y.1 < alphaSize r)) (i :: u) := by
              refine hch.imp fun x y hxy ↦ ?_
              rcases mem_glushkovFollow_comp_cases r s hxy with
                ⟨a, _, _, rfl, _⟩ | ⟨_, b, _, _, rfl⟩ | ⟨a, _, _, _, rfl, _⟩
              · exact fun h ↦ Nat.not_le.mpr a.2 h.1
              · exact fun h ↦ Nat.not_lt.mpr (Nat.le_add_right (alphaSize r) b.1) h.2
              · exact fun h ↦ Nat.not_le.mpr a.2 h.1
            obtain ⟨v₁, v₂, hv⟩ := list_split_castAdd_natAdd (i :: u) hno
            refine ⟨v₁.map (Fin.castAdd (alphaSize s)), ⟨v₁, ?_, rfl⟩,
              v₂.map (Fin.natAdd (alphaSize r)), ⟨v₂, ?_, rfl⟩, hv.symm⟩
            · refine (ihr hr.1 v₁).mpr ?_
              cases v₁ with
              | nil =>
                  cases v₂ with
                  | nil => simp at hv
                  | cons b v₂ =>
                      have hi_eq : i = Fin.natAdd (alphaSize r) b := by
                        have := congr_arg List.head? hv; simpa using this
                      exact (isGlushkovWord_nil r).mpr
                        ((mem_glushkovFirst_comp_right r s b).mp (hi_eq ▸ hi)).1
              | cons a v₁ =>
                  rw [isGlushkovWord_cons]
                  refine ⟨?_, ?_, ?_⟩
                  · have hi_eq : i = Fin.castAdd (alphaSize s) a := by
                      have := congr_arg List.head? hv; simpa using this
                    exact (mem_glushkovFirst_comp_left r s a).mp (hi_eq ▸ hi)
                  · have hch1 : List.IsChain
                        (fun x y : Fin (alphaSize r + alphaSize s) ↦
                          (x, y) ∈ glushkovFollow (.comp r s))
                        ((a :: v₁).map (Fin.castAdd (alphaSize s))) := by
                      rw [hv] at hch
                      cases v₂ with
                      | nil => simpa using hch
                      | cons _ _ => exact ((isChain_append_iff (by simp) (by simp)).mp hch).1
                    exact ((isChain_map_iff _ _).mp hch1).imp fun x y hxy ↦
                      (mem_glushkovFollow_comp_left r s x y).mp hxy
                  · cases v₂ with
                    | nil =>
                        have hgl : (i :: u).getLast (List.cons_ne_nil i u) =
                            Fin.castAdd (alphaSize s)
                              ((a :: v₁).getLast (List.cons_ne_nil a v₁)) := by
                          simp [hv, getLast_map_cons]
                        exact ((mem_glushkovLast_comp_left r s _).mp (hgl ▸ hlast)).2
                    | cons b v₂ =>
                        rw [hv, isChain_append_iff (by simp) (by simp)] at hch
                        have hbd := hch.2.2
                        rw [List.getLast_map (by simp)] at hbd
                        exact ((mem_glushkovFollow_comp_cross r s _ b).mp hbd).1
            · refine (ihs hr.2 v₂).mpr ?_
              cases v₂ with
              | nil =>
                  cases v₁ with
                  | nil => simp at hv
                  | cons a v₁ =>
                      have hgl : (i :: u).getLast (List.cons_ne_nil i u) =
                          Fin.castAdd (alphaSize s)
                            ((a :: v₁).getLast (List.cons_ne_nil a v₁)) := by
                        simp [hv, getLast_map_cons]
                      exact (isGlushkovWord_nil s).mpr
                        ((mem_glushkovLast_comp_left r s _).mp (hgl ▸ hlast)).1
              | cons b v₂ =>
                  rw [isGlushkovWord_cons]
                  refine ⟨?_, ?_, ?_⟩
                  · cases v₁ with
                    | nil =>
                        have hi_eq : i = Fin.natAdd (alphaSize r) b := by
                          have := congr_arg List.head? hv; simpa using this
                        exact ((mem_glushkovFirst_comp_right r s b).mp (hi_eq ▸ hi)).2
                    | cons a v₁ =>
                        rw [hv, isChain_append_iff (by simp) (by simp)] at hch
                        have hbd := hch.2.2
                        rw [List.getLast_map (by simp)] at hbd
                        exact ((mem_glushkovFollow_comp_cross r s _ b).mp hbd).2
                  · have hch2 : List.IsChain
                        (fun x y : Fin (alphaSize r + alphaSize s) ↦
                          (x, y) ∈ glushkovFollow (.comp r s))
                        ((b :: v₂).map (Fin.natAdd (alphaSize r))) := by
                      rw [hv] at hch
                      cases v₁ with
                      | nil => simpa using hch
                      | cons _ _ => exact ((isChain_append_iff (by simp) (by simp)).mp hch).2.1
                    exact ((isChain_map_iff _ _).mp hch2).imp fun x y hxy ↦
                      (mem_glushkovFollow_comp_right r s x y).mp hxy
                  · have hgl : (i :: u).getLast (List.cons_ne_nil i u) =
                        Fin.natAdd (alphaSize r) ((b :: v₂).getLast (List.cons_ne_nil b v₂)) := by
                      simp [hv, List.getLast_append_of_ne_nil, getLast_map_cons]
                    exact (mem_glushkovLast_comp_right r s _).mp (hgl ▸ hlast)
  | star r ihr =>
      revert u
      change ∀ u : List (Fin (alphaSize r)), _
      intro u
      simp only [isStandardRE_star] at hr
      refine (mem_matches'_markPositions_star r u).trans ?_
      have hfstar : glushkovFollow (.star r) =
          glushkovFollow r ∪ (glushkovLast r ×ˢ glushkovFirst r) := by
        rw [glushkovFollow_star, glushkovFollowStar_eq_union]
      constructor
      · rintro ⟨S, hu, hS⟩
        subst hu
        induction S with
        | nil => exact (isGlushkovWord_nil (.star r)).mpr rfl
        | cons w S ihS =>
            have hw := hS w (List.mem_cons_self ..)
            cases w with
            | nil => exact absurd rfl hw.2
            | cons a w =>
                rcases (isGlushkovWord_cons r a w).mp ((ihr hr (a :: w)).mp hw.1) with
                  ⟨ha, hch, hlast⟩
                cases S with
                | nil =>
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                    exact (isGlushkovWord_star_cons r a w).mpr
                      ⟨ha, hch.imp fun _ _ hxy ↦ hfstar ▸ Finset.mem_union_left _ hxy, hlast⟩
                | cons w' S =>
                    have hrest := ihS fun t ht ↦ hS t (List.mem_cons_of_mem _ ht)
                    have hw' := hS w' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                    cases w' with
                    | nil => exact absurd rfl hw'.2
                    | cons b w' =>
                        simp only [List.flatten_cons, List.cons_append] at hrest ⊢
                        rcases (isGlushkovWord_star_cons r b (w' ++ S.flatten)).mp hrest with
                          ⟨hb, hch', hlast'⟩
                        refine (isGlushkovWord_star_cons r a (w ++ b :: (w' ++ S.flatten))).mpr
                          ⟨ha, ?_, ?_⟩
                        · exact (isChain_append_iff
                            (R := fun x y : Fin (alphaSize r) ↦ (x, y) ∈ glushkovFollow (.star r))
                            (List.cons_ne_nil a w) (List.cons_ne_nil b _)).mpr
                              ⟨hch.imp fun _ _ hxy ↦ hfstar ▸ Finset.mem_union_left _ hxy, hch',
                                hfstar ▸ Finset.mem_union_right _
                                  (Finset.mem_product.mpr ⟨hlast, hb⟩)⟩
                        · change ((a :: w) ++ (b :: (w' ++ S.flatten))).getLast _ ∈ glushkovLast r
                          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b _)]
                          exact hlast'
      · intro hgw
        suffices ∀ n : ℕ, ∀ v : List (Fin (alphaSize r)), v.length ≤ n →
            isGlushkovWord (.star r) v →
            ∃ S : List (List (Fin (alphaSize r))),
              v = S.flatten ∧ ∀ t ∈ S, t ∈ (markPositions r).matches' ∧ t ≠ [] by
          exact this u.length u le_rfl hgw
        intro n
        induction n with
        | zero =>
            intro v hv _
            cases v with
            | nil => exact ⟨[], rfl, by simp⟩
            | cons _ _ => simp at hv
        | succ n ihn =>
            intro v hv hgwv
            cases v with
            | nil => exact ⟨[], rfl, by simp⟩
            | cons i v =>
                rcases (isGlushkovWord_star_cons r i v).mp hgwv with ⟨hi, hch, hlast⟩
                have hsplit : ∀ (p q : List (Fin (alphaSize r))) (hp : p ≠ []),
                    List.IsChain (fun x y ↦ (x, y) ∈ glushkovFollow (.star r)) (p ++ q) →
                    List.IsChain (fun x y ↦ (x, y) ∈ glushkovFollow r) p →
                    List.IsChain (fun x y ↦ (x, y) ∈ glushkovFollow r) (p ++ q) ∨
                      ∃ p₁ q₁ : List (Fin (alphaSize r)),
                        ∃ (hp₁ : p₁ ≠ []) (hq₁ : q₁ ≠ []),
                          p ++ q = p₁ ++ q₁ ∧
                          List.IsChain (fun x y ↦ (x, y) ∈ glushkovFollow r) p₁ ∧
                          p₁.getLast hp₁ ∈ glushkovLast r ∧
                          q₁.head hq₁ ∈ glushkovFirst r ∧
                          List.IsChain (fun x y ↦ (x, y) ∈ glushkovFollow (.star r)) q₁ := by
                  intro p q
                  induction q generalizing p with
                  | nil => intro _ _ hpch; exact Or.inl (by simpa using hpch)
                  | cons b q ihq =>
                      intro hp hchpq hpch
                      have hsplit1 := (isChain_append_iff hp (List.cons_ne_nil b q)).mp hchpq
                      by_cases hmem : (p.getLast hp, b) ∈ glushkovFollow r
                      · have hp' : p ++ [b] ≠ [] := by simp
                        have hpch' : List.IsChain (fun x y ↦ (x, y) ∈ glushkovFollow r)
                            (p ++ [b]) := by
                          rw [isChain_append_iff hp (List.cons_ne_nil b [])]
                          exact ⟨hpch, List.IsChain.singleton b, hmem⟩
                        have hchpq' : List.IsChain
                            (fun x y ↦ (x, y) ∈ glushkovFollow (.star r)) ((p ++ [b]) ++ q) := by
                          simpa [List.append_assoc] using hchpq
                        rcases ihq (p ++ [b]) hp' hchpq' hpch' with hall |
                          ⟨p₁, q₁, hp₁, hq₁, heq, hc1, hl1, hf1, hc2⟩
                        · exact Or.inl (by simpa [List.append_assoc] using hall)
                        · exact Or.inr ⟨p₁, q₁, hp₁, hq₁, by simpa [List.append_assoc] using heq,
                            hc1, hl1, hf1, hc2⟩
                      · have hlf : (p.getLast hp, b) ∈ glushkovLast r ×ˢ glushkovFirst r := by
                          have hb' : (p.getLast hp, b) ∈
                              glushkovFollow r ∪ glushkovLast r ×ˢ glushkovFirst r :=
                            hfstar ▸ hsplit1.2.2
                          exact (Finset.mem_union.mp hb').resolve_left hmem
                        rw [Finset.mem_product] at hlf
                        exact Or.inr ⟨p, b :: q, hp, List.cons_ne_nil b q, rfl, hpch,
                          hlf.1, hlf.2, hsplit1.2.1⟩
                rcases hsplit [i] v (List.cons_ne_nil i []) hch (List.IsChain.singleton i) with
                  hall | ⟨p₁, q₁, hp₁, hq₁, heq, hc1, hl1, hf1, hc2⟩
                · refine ⟨[i :: v], by simp, ?_⟩
                  intro t ht
                  simp only [List.mem_singleton] at ht; subst ht
                  exact ⟨(ihr hr (i :: v)).mpr ((isGlushkovWord_cons r i v).mpr ⟨hi, hall, hlast⟩),
                    List.cons_ne_nil i v⟩
                · have hp1_head : p₁.head hp₁ = i := by
                    have h := congr_arg List.head? heq
                    cases p₁ with
                    | nil => exact absurd rfl hp₁
                    | cons a p₁ => simpa using h.symm
                  have hp1_mem : p₁ ∈ (markPositions r).matches' := by
                    cases p₁ with
                    | nil => exact absurd rfl hp₁
                    | cons a p₁ =>
                        simp only [List.head_cons] at hp1_head; subst hp1_head
                        exact (ihr hr (a :: p₁)).mpr ((isGlushkovWord_cons r a p₁).mpr
                          ⟨hi, hc1, hl1⟩)
                  have hq1_len : q₁.length ≤ n := by
                    have hlen := congr_arg List.length heq
                    simp only [List.singleton_append, List.length_cons, List.length_append] at hlen
                    simp only [List.length_cons] at hv
                    have hp1_pos : 0 < p₁.length := List.length_pos_of_ne_nil hp₁
                    omega
                  have hq1_last : q₁.getLast hq₁ ∈ glushkovLast r := by
                    have hgl : (i :: v).getLast (List.cons_ne_nil i v) = q₁.getLast hq₁ := by
                      have : i :: v = p₁ ++ q₁ := heq
                      simp only [this, List.getLast_append_of_ne_nil _ hq₁]
                    exact hgl ▸ hlast
                  have hq1_gw : isGlushkovWord (.star r) q₁ := by
                    cases q₁ with
                    | nil => exact absurd rfl hq₁
                    | cons b q₁ =>
                        exact (isGlushkovWord_star_cons r b q₁).mpr ⟨hf1, hc2, hq1_last⟩
                  obtain ⟨S, hSq, hS⟩ := ihn q₁ hq1_len hq1_gw
                  refine ⟨p₁ :: S, ?_, ?_⟩
                  · rw [List.flatten_cons, ← hSq]; exact heq
                  · intro t ht
                    rcases List.mem_cons.mp ht with rfl | htS
                    · exact ⟨hp1_mem, hp₁⟩
                    · exact hS t htS

/-- Main Glushkov correctness theorem: for every standard regular expression `r`, the Glushkov
automaton `glushkovAutomaton r` accepts the exact language `r.matches'` (`main.tex:691-707`). -/
public theorem glushkovAutomaton_language {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) :
    Cslib.Automata.Acceptor.language (glushkovAutomaton r) = r.matches' := by
  ext w
  rw [accepts_glushkovAutomaton_iff]
  have hmap : r.matches' = Language.map (posLetter r) (markPositions r).matches' := by
    rw [← RegularExpression.matches'_map, map_posLetter_markPositions]
  rw [hmap]
  constructor
  · rintro ⟨u, rfl, hgw⟩
    exact ⟨u, (mem_matches'_markPositions_iff hr u).mpr hgw, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, rfl, (mem_matches'_markPositions_iff hr u).mp hu⟩

private lemma exists_word_starting_glushkovFirst {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) {i : Fin (alphaSize r)} (hi : i ∈ glushkovFirst r) :
    ∃ w : List (Fin (alphaSize r)), i :: w ∈ (markPositions r).matches' := by
  induction r with
  | zero => simp at hr
  | epsilon => simp at hi
  | char a =>
      have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
        have hlt : i.1 < 1 := i.2; change i.1 = 0; omega)
      subst this
      exact ⟨[], by simp⟩
  | plus r s ihr ihs =>
      revert i hi
      change ∀ i : Fin (alphaSize r + alphaSize s), _
      intro i hi
      simp only [RegularExpression.plus_def, isStandardRE_plus, Bool.and_eq_true] at hr
      rcases mem_glushkovFirst_plus_cases r s hi with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨w, hw⟩ := ihr hr.1 ha
        exact ⟨w.map (Fin.castAdd (alphaSize s)),
          (mem_matches'_markPositions_plus r s _).mpr (Or.inl ⟨a :: w, hw, rfl⟩)⟩
      · obtain ⟨w, hw⟩ := ihs hr.2 hb
        exact ⟨w.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_plus r s _).mpr (Or.inr ⟨b :: w, hw, rfl⟩)⟩
  | comp r s ihr ihs =>
      revert i hi
      change ∀ i : Fin (alphaSize r + alphaSize s), _
      intro i hi
      simp only [RegularExpression.comp_def, isStandardRE_comp, Bool.and_eq_true] at hr
      rcases mem_glushkovFirst_comp_cases r s hi with ⟨a, ha, rfl⟩ | ⟨hr_e, b, hb, rfl⟩
      · obtain ⟨w₁, hw₁⟩ := ihr hr.1 ha
        obtain ⟨w₂, hw₂⟩ := exists_mem_matches'_of_isStandardRE
          (by rw [isStandardRE_markPositions]; exact hr.2)
        refine ⟨w₁.map (Fin.castAdd (alphaSize s)) ++ w₂.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_comp r s _).mpr
            (Language.mem_mul.mpr ⟨(a :: w₁).map (Fin.castAdd (alphaSize s)), ⟨a :: w₁, hw₁, rfl⟩,
              w₂.map (Fin.natAdd (alphaSize r)), ⟨w₂, hw₂, rfl⟩, rfl⟩)⟩
      · obtain ⟨w₂, hw₂⟩ := ihs hr.2 hb
        have hnil : [] ∈ (markPositions r).matches' :=
          (mem_matches'_markPositions_iff hr.1 []).mpr ((isGlushkovWord_nil r).mpr hr_e)
        refine ⟨w₂.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_comp r s _).mpr
            (Language.mem_mul.mpr ⟨[], ⟨[], hnil, rfl⟩,
              (b :: w₂).map (Fin.natAdd (alphaSize r)), ⟨b :: w₂, hw₂, rfl⟩, rfl⟩)⟩
  | star r ihr =>
      simp only [isStandardRE_star] at hr
      simp only [glushkovFirst_star] at hi
      obtain ⟨w, hw⟩ := ihr hr hi
      refine ⟨w, ?_⟩
      rw [markPositions_star]
      let i' : Fin (alphaSize r) := i
      change (i' :: w) ∈ (markPositions r).star.matches'
      rw [RegularExpression.matches'_star]
      exact Language.mem_kstar_iff_exists_nonempty.mpr
        ⟨[i' :: w], by simp, fun t ht ↦ by
          simp only [List.mem_singleton] at ht; subst ht; exact ⟨hw, List.cons_ne_nil i' w⟩⟩

private lemma exists_word_ending_glushkovLast {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) {i : Fin (alphaSize r)} (hi : i ∈ glushkovLast r) :
    ∃ w : List (Fin (alphaSize r)), w ++ [i] ∈ (markPositions r).matches' := by
  induction r with
  | zero => simp at hr
  | epsilon => simp at hi
  | char a =>
      have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
        have hlt : i.1 < 1 := i.2; change i.1 = 0; omega)
      subst this
      exact ⟨[], by simp⟩
  | plus r s ihr ihs =>
      revert i hi
      change ∀ i : Fin (alphaSize r + alphaSize s), _
      intro i hi
      simp only [RegularExpression.plus_def, isStandardRE_plus, Bool.and_eq_true] at hr
      rcases mem_glushkovLast_plus_cases r s hi with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨w, hw⟩ := ihr hr.1 ha
        exact ⟨w.map (Fin.castAdd (alphaSize s)),
          (mem_matches'_markPositions_plus r s _).mpr
            (Or.inl ⟨w ++ [a], hw,
              by simp only [List.map_append, List.map_cons, List.map_nil]; rfl⟩)⟩
      · obtain ⟨w, hw⟩ := ihs hr.2 hb
        exact ⟨w.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_plus r s _).mpr
            (Or.inr ⟨w ++ [b], hw,
              by simp only [List.map_append, List.map_cons, List.map_nil]; rfl⟩)⟩
  | comp r s ihr ihs =>
      revert i hi
      change ∀ i : Fin (alphaSize r + alphaSize s), _
      intro i hi
      simp only [RegularExpression.comp_def, isStandardRE_comp, Bool.and_eq_true] at hr
      rcases mem_glushkovLast_comp_cases r s hi with ⟨hs_e, a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨w₁, hw₁⟩ := ihr hr.1 ha
        have hnil : [] ∈ (markPositions s).matches' :=
          (mem_matches'_markPositions_iff hr.2 []).mpr ((isGlushkovWord_nil s).mpr hs_e)
        refine ⟨w₁.map (Fin.castAdd (alphaSize s)),
          (mem_matches'_markPositions_comp r s _).mpr
            (Language.mem_mul.mpr ⟨(w₁ ++ [a]).map (Fin.castAdd (alphaSize s)),
              ⟨w₁ ++ [a], hw₁, rfl⟩, [], ⟨[], hnil, rfl⟩,
              by simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil]; rfl⟩)⟩
      · obtain ⟨w₂, hw₂⟩ := ihs hr.2 hb
        obtain ⟨w₁, hw₁⟩ := exists_mem_matches'_of_isStandardRE
          (by rw [isStandardRE_markPositions]; exact hr.1)
        refine ⟨w₁.map (Fin.castAdd (alphaSize s)) ++ w₂.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_comp r s _).mpr
            (Language.mem_mul.mpr ⟨w₁.map (Fin.castAdd (alphaSize s)), ⟨w₁, hw₁, rfl⟩,
              (w₂ ++ [b]).map (Fin.natAdd (alphaSize r)), ⟨w₂ ++ [b], hw₂, rfl⟩,
              by simp only [List.map_append, List.map_cons, List.map_nil]; exact
                (List.append_assoc _ _ _).symm⟩)⟩
  | star r ihr =>
      simp only [isStandardRE_star] at hr
      simp only [glushkovLast_star] at hi
      obtain ⟨w, hw⟩ := ihr hr hi
      refine ⟨w, ?_⟩
      rw [markPositions_star]
      let i' : Fin (alphaSize r) := i
      change (w ++ [i']) ∈ (markPositions r).star.matches'
      rw [RegularExpression.matches'_star]
      exact Language.mem_kstar_iff_exists_nonempty.mpr
        ⟨[w ++ [i']], by simp, fun t ht ↦ by
          simp only [List.mem_singleton] at ht; subst ht; exact ⟨hw, by simp⟩⟩

private lemma exists_word_containing_glushkovFollow {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) {i j : Fin (alphaSize r)} (hij : (i, j) ∈ glushkovFollow r) :
    ∃ u v : List (Fin (alphaSize r)), u ++ [i, j] ++ v ∈ (markPositions r).matches' := by
  induction r with
  | zero => simp at hr
  | epsilon | char _ => simp at hij
  | plus r s ihr ihs =>
      revert i j hij
      change ∀ i j : Fin (alphaSize r + alphaSize s), _
      intro i j hij
      simp only [RegularExpression.plus_def, isStandardRE_plus, Bool.and_eq_true] at hr
      rcases mem_glushkovFollow_plus_cases r s hij with
        ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · obtain ⟨u, v, huv⟩ := ihr hr.1 hab
        exact ⟨u.map (Fin.castAdd (alphaSize s)), v.map (Fin.castAdd (alphaSize s)),
          (mem_matches'_markPositions_plus r s _).mpr
            (Or.inl ⟨u ++ [a, b] ++ v, huv,
              by simp only [List.map_append, List.map_cons, List.map_nil]; rfl⟩)⟩
      · obtain ⟨u, v, huv⟩ := ihs hr.2 hab
        exact ⟨u.map (Fin.natAdd (alphaSize r)), v.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_plus r s _).mpr
            (Or.inr ⟨u ++ [a, b] ++ v, huv,
              by simp only [List.map_append, List.map_cons, List.map_nil]; rfl⟩)⟩
  | comp r s ihr ihs =>
      revert i j hij
      change ∀ i j : Fin (alphaSize r + alphaSize s), _
      intro i j hij
      simp only [RegularExpression.comp_def, isStandardRE_comp, Bool.and_eq_true] at hr
      rcases mem_glushkovFollow_comp_cases r s hij with
        ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | ⟨a, ha, b, hb, rfl, rfl⟩
      · obtain ⟨u, v, huv⟩ := ihr hr.1 hab
        obtain ⟨w₂, hw₂⟩ := exists_mem_matches'_of_isStandardRE
          (by rw [isStandardRE_markPositions]; exact hr.2)
        refine ⟨u.map (Fin.castAdd (alphaSize s)),
          v.map (Fin.castAdd (alphaSize s)) ++ w₂.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_comp r s _).mpr
            (Language.mem_mul.mpr ⟨(u ++ [a, b] ++ v).map (Fin.castAdd (alphaSize s)),
              ⟨u ++ [a, b] ++ v, huv, rfl⟩, w₂.map (Fin.natAdd (alphaSize r)), ⟨w₂, hw₂, rfl⟩,
              by simp only [List.map_append, List.map_cons, List.map_nil]
                 exact List.append_assoc _ _ _⟩)⟩
      · obtain ⟨u, v, huv⟩ := ihs hr.2 hab
        obtain ⟨w₁, hw₁⟩ := exists_mem_matches'_of_isStandardRE
          (by rw [isStandardRE_markPositions]; exact hr.1)
        refine ⟨w₁.map (Fin.castAdd (alphaSize s)) ++ u.map (Fin.natAdd (alphaSize r)),
          v.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_comp r s _).mpr
            (Language.mem_mul.mpr ⟨w₁.map (Fin.castAdd (alphaSize s)), ⟨w₁, hw₁, rfl⟩,
              (u ++ [a, b] ++ v).map (Fin.natAdd (alphaSize r)), ⟨u ++ [a, b] ++ v, huv, rfl⟩,
              by simp only [List.map_append, List.map_cons, List.map_nil]
                 rw [← List.append_assoc, ← List.append_assoc]; rfl⟩)⟩
      · obtain ⟨u, hu⟩ := exists_word_ending_glushkovLast hr.1 ha
        obtain ⟨v, hv⟩ := exists_word_starting_glushkovFirst hr.2 hb
        refine ⟨u.map (Fin.castAdd (alphaSize s)), v.map (Fin.natAdd (alphaSize r)),
          (mem_matches'_markPositions_comp r s _).mpr
            (Language.mem_mul.mpr ⟨(u ++ [a]).map (Fin.castAdd (alphaSize s)), ⟨u ++ [a], hu, rfl⟩,
              (b :: v).map (Fin.natAdd (alphaSize r)), ⟨b :: v, hv, rfl⟩,
              by simp only [List.map_append, List.map_cons, List.map_nil]
                 exact (List.append_assoc _ _ _).trans (List.append_assoc _ [_, _] _).symm⟩)⟩
  | star r ihr =>
      simp only [isStandardRE_star] at hr
      let i' : Fin (alphaSize r) := i
      let j' : Fin (alphaSize r) := j
      have hij' : (i', j') ∈ glushkovFollow r ∪ (glushkovLast r ×ˢ glushkovFirst r) := by
        rw [← glushkovFollowStar_eq_union]
        exact (glushkovFollow_star r) ▸ hij
      rw [Finset.mem_union, Finset.mem_product] at hij'
      rcases hij' with h1 | ⟨hi, hj⟩
      · obtain ⟨u, v, huv⟩ := ihr hr h1
        refine ⟨u, v, ?_⟩
        rw [markPositions_star]
        change (u ++ [i', j'] ++ v) ∈ (markPositions r).star.matches'
        rw [RegularExpression.matches'_star]
        exact Language.mem_kstar_iff_exists_nonempty.mpr
          ⟨[u ++ [i', j'] ++ v], by simp, fun t ht ↦ by
            simp only [List.mem_singleton] at ht; subst ht; exact ⟨huv, by simp⟩⟩
      · obtain ⟨u, hu⟩ := exists_word_ending_glushkovLast hr hi
        obtain ⟨v, hv⟩ := exists_word_starting_glushkovFirst hr hj
        refine ⟨u, v, ?_⟩
        rw [markPositions_star]
        change (u ++ [i', j'] ++ v) ∈ (markPositions r).star.matches'
        rw [RegularExpression.matches'_star]
        exact Language.mem_kstar_iff_exists_nonempty.mpr
          ⟨[u ++ [i'], j' :: v], by simp [List.append_assoc], fun t ht ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact ⟨hu, by simp⟩
            · exact ⟨hv, List.cons_ne_nil j' v⟩⟩

/-- Language-theoretic characterization of `First(r)` (`main.tex:696-697`). -/
public theorem mem_glushkovFirst_iff {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) (i : Fin (alphaSize r)) :
    i ∈ glushkovFirst r ↔ ∃ w : List (Fin (alphaSize r)), i :: w ∈ (markPositions r).matches' := by
  constructor
  · exact exists_word_starting_glushkovFirst hr
  · rintro ⟨w, hw⟩
    exact ((isGlushkovWord_cons r i w).mp ((mem_matches'_markPositions_iff hr (i :: w)).mp hw)).1

/-- Language-theoretic characterization of `Last(r)` (`main.tex:697-698`). -/
public theorem mem_glushkovLast_iff {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) (i : Fin (alphaSize r)) :
    i ∈ glushkovLast r ↔ ∃ w : List (Fin (alphaSize r)), w ++ [i] ∈ (markPositions r).matches' := by
  constructor
  · exact exists_word_ending_glushkovLast hr
  · rintro ⟨w, hw⟩
    have hgw := (mem_matches'_markPositions_iff hr (w ++ [i])).mp hw
    cases w with
    | nil =>
        have := ((isGlushkovWord_cons r i []).mp hgw).2.2
        simpa using this
    | cons a w =>
        have hlast := ((isGlushkovWord_cons r a (w ++ [i])).mp hgw).2.2
        have hgl : (a :: (w ++ [i])).getLast (List.cons_ne_nil a (w ++ [i])) = i := by
          simp [List.getLast_append_of_ne_nil]
        rwa [hgl] at hlast

/-- Language-theoretic characterization of `Follow(r)` (`main.tex:699-700`). -/
public theorem mem_glushkovFollow_iff {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) (i j : Fin (alphaSize r)) :
    (i, j) ∈ glushkovFollow r ↔
      ∃ u v : List (Fin (alphaSize r)), u ++ [i, j] ++ v ∈ (markPositions r).matches' := by
  constructor
  · exact exists_word_containing_glushkovFollow hr
  · rintro ⟨u, v, huv⟩
    have hgw := (mem_matches'_markPositions_iff hr (u ++ [i, j] ++ v)).mp huv
    have hch : List.IsChain (fun a b ↦ (a, b) ∈ glushkovFollow r) (u ++ [i, j] ++ v) := by
      cases hu : u ++ [i, j] ++ v with
      | nil => simp at hu
      | cons a l => rw [hu] at hgw; exact ((isGlushkovWord_cons r a l).mp hgw).2.1
    rw [List.append_assoc] at hch
    have hch' : List.IsChain (fun a b ↦ (a, b) ∈ glushkovFollow r) (i :: j :: v) := by
      cases u with
      | nil => simpa using hch
      | cons a u =>
          exact ((isChain_append_iff (List.cons_ne_nil a u) (List.cons_ne_nil i _)).mp hch).2.1
    exact List.IsChain.rel hch'

end Papers.arxiv_2103_13175

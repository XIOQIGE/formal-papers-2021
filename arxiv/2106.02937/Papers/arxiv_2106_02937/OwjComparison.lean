module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Linear One-Way Jumping Finite Automata", arXiv:2106.02937,
   https://arxiv.org/abs/2106.02937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02937.DyckExamples

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Comparison of `GLOWJ` and `OWJ` (Section 4)

Formalizes all results of Section 4 (`main.tex:195-239`) of `arXiv:2106.02937`:
- Inclusions `ROWJ ⊆ GRLOWJ` and `LOWJ ⊆ GLLOWJ` (`main.tex:199`).
- Unconditional proof of the cited Beier–Holzer result `nonrowjLang ∉ ROWJ` (`main.tex:204`).
- Lemma `rowgrlow` (`main.tex:206-208`): `∃ L ∈ GRLOWJ \ ROWJ`, hence `ROWJ ⊂ GRLOWJ`.
- Lemma (`main.tex:218-232`): the Dyck language `D` cannot be accepted by any `LOWJFA`.
- Lemma (`main.tex:236-238`): `∃ L ∈ GLLOWJ \ LOWJ`, hence `LOWJ ⊂ GLLOWJ`.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### Inclusions `ROWJ ⊆ GRLOWJ` and `LOWJ ⊆ GLLOWJ` (`main.tex:199`) -/

/-- Embedding a finite-alphabet, finite-state `ROWJFA` into a `GRLOWJFA` with singleton
rule words. -/
def ROWJFA.toGRLOWJFA {α Q : Type*} [Finite α] [Finite Q] (A : ROWJFA α Q) : GRLOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := (fun r : Q × α × Q ↦ (r.1, [r.2.1], r.2.2)) '' A.rules
  rules_finite := (Set.finite_univ.subset (Set.subset_univ A.rules)).image _
  nonempty_word := by
    rintro p w q ⟨⟨p', a', q'⟩, _, h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩
    simp
  det := by
    rintro p w q₁ q₂ ⟨⟨p₁, a₁, r₁⟩, hr₁, h₁⟩ ⟨⟨p₂, a₂, r₂⟩, hr₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩
    rcases h₂ with ⟨rfl, ha, rfl⟩
    injection ha with ha'
    subst ha'
    exact A.det hr₁ hr₂

private lemma ROWJFA.toGRLOWJFA_noActiveSubword_iff {α Q : Type*} [Finite α] [Finite Q]
    (A : ROWJFA α Q) (p : Q) (u : List α) :
    A.toGRLOWJFA.NoActiveSubword p u ↔ ∀ b ∈ u, b ∉ A.activeAlphabet p := by
  rw [GRLOWJFA.noActiveSubword_iff]
  constructor
  · intro h b hb hact
    rw [ROWJFA.mem_activeAlphabet] at hact
    rcases hact with ⟨q, hq⟩
    have hmem : [b] ∈ A.toGRLOWJFA.activeWords p := by
      rw [GRLOWJFA.mem_activeWords]
      exact ⟨q, (p, b, q), hq, rfl⟩
    rcases List.append_of_mem hb with ⟨s, t, rfl⟩
    exact h [b] hmem ⟨s, t, by simp⟩
  · intro h w hw hinf
    rw [GRLOWJFA.mem_activeWords] at hw
    rcases hw with ⟨q, ⟨p', a, q'⟩, hr, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rcases hinf with ⟨s, t, rfl⟩
    exact h a (by simp) (ROWJFA.mem_activeAlphabet.mpr ⟨q', hr⟩)

private lemma ROWJFA.step_rotate_of_skip {α Q : Type*} {A : ROWJFA α Q}
    {p : Q} {t y : List α} {c : Q × List α}
    (hskip : ∀ b ∈ y, b ∉ A.activeAlphabet p)
    (hstep : A.Step (p, t ++ y) c) : A.Step (p, y ++ t) c := by
  generalize hc₁ : (p, t ++ y) = d₁ at hstep
  cases hstep with
  | @jump p' q a x z hr hx =>
    simp only [Prod.mk.injEq] at hc₁
    rcases hc₁ with ⟨rfl, hword⟩
    have hlt : x.length < t.length := by
      by_contra hge
      have hle : t.length ≤ x.length := le_of_not_gt hge
      have ha_mem : a ∈ y := by
        have hdrop := congr_arg (List.drop t.length) hword
        rw [List.drop_left] at hdrop
        rw [hdrop]
        have hlen : x.length - t.length < (List.drop t.length (x ++ a :: z)).length := by
          rw [List.length_drop, List.length_append, List.length_cons]
          omega
        have hget : (List.drop t.length (x ++ a :: z))[x.length - t.length]'hlen = a := by
          rw [List.getElem_drop]
          have heq : t.length + (x.length - t.length) = x.length := by omega
          simp [heq]
        have hmem := List.getElem_mem hlen
        rwa [hget] at hmem
      exact hskip a ha_mem (ROWJFA.mem_activeAlphabet.mpr ⟨q, hr⟩)
    -- Since `x.length < t.length`, `t = x ++ a :: t₂` and `z = t₂ ++ y`.
    have ht_eq : t = x ++ a :: (t.drop (x.length + 1)) := by
      have h1 : t.take x.length = x := by
        have := congr_arg (List.take x.length) hword
        rw [List.take_append_of_le_length (le_of_lt hlt), List.take_left] at this
        exact this
      have h2 : t[x.length]'hlt = a := by
        have hget : (t ++ y)[x.length]'(by simp; omega) =
            (x ++ a :: z)[x.length]'(by simp) := by congr 1
        simp only [List.getElem_append_left hlt, List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_cons_zero] at hget
        exact hget
      conv_lhs => rw [← List.take_append_drop x.length t, List.drop_eq_getElem_cons hlt]
      rw [h1, h2]
    have hz_eq : z = t.drop (x.length + 1) ++ y := by
      rw [ht_eq, List.append_assoc, List.cons_append] at hword
      have h1 := List.append_cancel_left hword
      injection h1 with _ h2
      exact h2.symm
    have hxy_skip : ∀ b ∈ y ++ x, b ∉ A.activeAlphabet p := by
      intro b hb
      rcases List.mem_append.mp hb with hby | hbx
      · exact hskip b hby
      · exact hx b hbx
    have hres := ROWJFA.Step.jump (A := A) (x := y ++ x) (y := t.drop (x.length + 1)) hr hxy_skip
    have hlhs : y ++ t = (y ++ x) ++ a :: t.drop (x.length + 1) := by
      conv_lhs => rw [ht_eq]
      rw [List.append_assoc]
    have hrhs : z ++ x = t.drop (x.length + 1) ++ (y ++ x) := by
      rw [hz_eq, List.append_assoc]
    rwa [hlhs, hrhs]

/-- Embedding a `ROWJFA` as a `GRLOWJFA` preserves its accepted language (`main.tex:199`). -/
theorem ROWJFA.language_toGRLOWJFA {α Q : Type*} [Finite α] [Finite Q] (A : ROWJFA α Q) :
    A.toGRLOWJFA.language = A.language := by
  ext w
  rw [GRLOWJFA.mem_language_iff, ROWJFA.mem_language_iff]
  change (∃ qf ∈ A.accept, A.toGRLOWJFA.Steps ⟨[], A.start, w⟩ ⟨[], qf, []⟩) ↔
    ∃ qf ∈ A.accept, A.Steps (A.start, w) (qf, [])
  constructor
  · rintro ⟨qf, hqf, hsteps⟩
    refine ⟨qf, hqf, ?_⟩
    suffices ∀ c₁ c₂ : JumpConfig α Q, A.toGRLOWJFA.Steps c₁ c₂ →
        c₂ = ⟨[], qf, []⟩ → A.Steps (c₁.state, c₁.right ++ c₁.left) (qf, []) by
      simpa using this ⟨[], A.start, w⟩ ⟨[], qf, []⟩ hsteps rfl
    intro c₁ c₂ hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro rfl
      exact .refl
    | @head d₁ d₂ hstep hrest ih =>
      intro hc₂
      have h2 := ih hc₂
      cases hstep with
      | @jump t u x v p q hr hsub _ =>
        rcases hr with ⟨⟨p', a, q'⟩, hr', heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have hskip := (A.toGRLOWJFA_noActiveSubword_iff p' u).mp hsub
        have hs1 : A.Step (p', (u ++ [a] ++ v) ++ t) (q', v ++ (t ++ u)) := by
          simpa [List.append_assoc] using
            ROWJFA.Step.jump (A := A) (x := u) (y := v ++ t) hr' hskip
        exact Relation.ReflTransGen.head hs1 h2
      | @wrap x y p hx hsub =>
        have hskip := (A.toGRLOWJFA_noActiveSubword_iff p y).mp hsub
        simp only [List.append_nil] at h2
        generalize hw1 : (p, x ++ y) = e₁ at h2
        generalize hw2 : (qf, ([] : List α)) = e₂ at h2
        cases h2 using Relation.ReflTransGen.head_induction_on with
        | refl =>
          have heq := hw1.trans hw2.symm
          simp only [Prod.mk.injEq] at heq
          exact False.elim (hx (List.append_eq_nil_iff.mp heq.2).1)
        | @head _ mid hs1 hrest2 =>
          rw [← hw1] at hs1
          subst hw2
          exact Relation.ReflTransGen.head (ROWJFA.step_rotate_of_skip hskip hs1) hrest2
  · rintro ⟨qf, hqf, hsteps⟩
    refine ⟨qf, hqf, ?_⟩
    suffices ∀ c₁ c₂ : Q × List α, A.Steps c₁ c₂ → c₂ = (qf, []) →
        ∀ t y : List α, y ++ t = c₁.2 → A.toGRLOWJFA.Steps ⟨t, c₁.1, y⟩ ⟨[], qf, []⟩ by
      exact this (A.start, w) (qf, []) hsteps rfl [] w (by simp)
    intro c₁ c₂ hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro rfl t y hyt
      rcases List.append_eq_nil_iff.mp hyt with ⟨rfl, rfl⟩
      exact .refl
    | @head d₁ d₂ hstep hrest ih =>
      intro hc₂ t y hyt
      cases hstep with
      | @jump p q a x z hr hskip =>
        simp only at hyt
        by_cases hlt : x.length < y.length
        · have hy_eq : y = x ++ [a] ++ y.drop (x.length + 1) := by
            have h1 : y.take x.length = x := by
              have := congr_arg (List.take x.length) hyt
              rw [List.take_append_of_le_length (le_of_lt hlt), List.take_left] at this
              exact this
            have h2 : y[x.length]'hlt = a := by
              have hget : (y ++ t)[x.length]'(by simp; omega) =
                  (x ++ a :: z)[x.length]'(by simp) := by congr 1
              simp only [List.getElem_append_left hlt, List.getElem_append_right (le_refl _),
                Nat.sub_self, List.getElem_cons_zero] at hget
              exact hget
            conv_lhs => rw [← List.take_append_drop x.length y, List.drop_eq_getElem_cons hlt]
            rw [h1, h2]
            simp [List.append_assoc]
          have hz_eq : z = y.drop (x.length + 1) ++ t := by
            rw [hy_eq] at hyt
            simp only [List.append_assoc, List.cons_append, List.nil_append] at hyt
            have h1 := List.append_cancel_left hyt
            injection h1 with _ h2
            exact h2.symm
          have hsub := (A.toGRLOWJFA_noActiveSubword_iff p x).mpr hskip
          have hnov : NoRightOverlap x [a] := by
            rw [noRightOverlap_iff]
            intro u₁ u₂ x₁ x₂ _ _ hu₂ hx₁ heq
            have hl := congr_arg List.length heq
            have h1 := List.length_pos_iff.mpr hu₂
            have h2 := List.length_pos_iff.mpr hx₁
            simp only [List.length_append, List.length_singleton] at hl
            omega
          have hstep1 : A.toGRLOWJFA.Step ⟨t, p, y⟩ ⟨t ++ x, q, y.drop (x.length + 1)⟩ := by
            conv_lhs => rw [hy_eq]
            exact .jump (show (p, [a], q) ∈ A.toGRLOWJFA.rules from ⟨(p, a, q), hr, rfl⟩)
              hsub hnov
          exact Relation.ReflTransGen.head hstep1
            (ih hc₂ (t ++ x) (y.drop (x.length + 1)) (by simp [hz_eq, List.append_assoc]))
        · have hle : y.length ≤ x.length := le_of_not_gt hlt
          have hx_eq : x = y ++ x.drop y.length := by
            have h1 : x.take y.length = y := by
              have := congr_arg (List.take y.length) hyt
              rw [List.take_left, List.take_append_of_le_length hle] at this
              exact this.symm
            conv_lhs => rw [← List.take_append_drop y.length x]
            rw [h1]
          have ht_eq : t = x.drop y.length ++ [a] ++ z := by
            rw [hx_eq, List.append_assoc] at hyt
            have h1 := List.append_cancel_left hyt
            simpa [List.append_assoc] using h1
          have ht_ne : t ≠ [] := by rw [ht_eq]; simp
          have hskip_y : ∀ b ∈ y, b ∉ A.activeAlphabet p := fun b hb ↦
            hskip b (by rw [hx_eq]; exact List.mem_append_left _ hb)
          have hskip_d : ∀ b ∈ x.drop y.length, b ∉ A.activeAlphabet p := fun b hb ↦
            hskip b (by rw [hx_eq]; exact List.mem_append_right _ hb)
          have hwrap : A.toGRLOWJFA.Step ⟨t, p, y⟩ ⟨[], p, t ++ y⟩ :=
            .wrap ht_ne ((A.toGRLOWJFA_noActiveSubword_iff p y).mpr hskip_y)
          have hnov : NoRightOverlap (x.drop y.length) [a] := by
            rw [noRightOverlap_iff]
            intro u₁ u₂ x₁ x₂ _ _ hu₂ hx₁ heq
            have hl := congr_arg List.length heq
            have h1 := List.length_pos_iff.mpr hu₂
            have h2 := List.length_pos_iff.mpr hx₁
            simp only [List.length_append, List.length_singleton] at hl
            omega
          have hstep2 : A.toGRLOWJFA.Step ⟨[], p, t ++ y⟩ ⟨x.drop y.length, q, z ++ y⟩ := by
            have hty : t ++ y = x.drop y.length ++ [a] ++ (z ++ y) := by
              rw [ht_eq]; simp [List.append_assoc]
            rw [hty]
            simpa using GRLOWJFA.Step.jump (A := A.toGRLOWJFA) (t := [])
              (u := x.drop y.length) (x := [a]) (v := z ++ y)
              (show (p, [a], q) ∈ A.toGRLOWJFA.rules from ⟨(p, a, q), hr, rfl⟩)
              ((A.toGRLOWJFA_noActiveSubword_iff p _).mpr hskip_d) hnov
          exact Relation.ReflTransGen.head hwrap
            (Relation.ReflTransGen.head hstep2
              (ih hc₂ (x.drop y.length) (z ++ y) (by rw [List.append_assoc, ← hx_eq])))

/-- **Section 4 inclusion (`main.tex:199`)**: `ROWJ ⊆ GRLOWJ`. -/
theorem IsROWJ.isGRLOWJ {α : Type*} [Finite α] {L : Language α} (h : IsROWJ L) :
    IsGRLOWJ L := by
  rw [isROWJ_iff] at h
  rw [isGRLOWJ_iff]
  rcases h with ⟨Q, hfin, A, rfl⟩
  exact ⟨Q, hfin, A.toGRLOWJFA, A.language_toGRLOWJFA⟩

/-- **Section 4 inclusion (`main.tex:199`)**: `LOWJ ⊆ GLLOWJ`. -/
theorem IsLOWJ.isGLLOWJ {α : Type*} [Finite α] {L : Language α} (h : IsLOWJ L) :
    IsGLLOWJ L := by
  rw [isLOWJ_iff_reverse_isROWJ] at h
  rw [isGLLOWJ_iff_reverse_isGRLOWJ]
  exact h.isGRLOWJ

/-! ### Non-membership of `nonrowjLang` in `ROWJ` and Lemma `rowgrlow` (`main.tex:204-208`) -/

private lemma ROWJFA.steps_deterministic_tail {α Q : Type*} {A : ROWJFA α Q}
    {c₁ c₂ c₃ : Q × List α} (h₁₂ : A.Steps c₁ c₂) (h₁₃ : A.Steps c₁ c₃)
    (hlen : c₃.2.length ≤ c₂.2.length) : A.Steps c₂ c₃ := by
  induction h₁₂ using Relation.ReflTransGen.head_induction_on generalizing c₃ with
  | refl => exact h₁₃
  | @head d₁ d₂ hs₁₂ hrest₁₂ ih =>
    have hlt : d₂.2.length < d₁.2.length := by have := hs₁₂.length_eq; omega
    have hle : c₂.2.length ≤ d₂.2.length := by
      clear ih hlen hlt hs₁₂ h₁₃
      induction hrest₁₂ with
      | refl => exact le_rfl
      | tail _ hs ih' => have := hs.length_eq; omega
    cases h₁₃ using Relation.ReflTransGen.head_induction_on with
    | refl => omega
    | @head _ d₃ hs₁₃ hrest =>
      have hd : d₂ = d₃ := hs₁₂.deterministic hs₁₃
      subst hd
      exact ih hrest hlen

/-- Unconditional proof of the Beier–Holzer separation result cited at `main.tex:204`:
`{w ∈ {a, b}* | |w|_a = |w|_b ∨ |w|_b = 0}` is not accepted by any `ROWJFA`. -/
theorem not_isROWJ_nonrowjLang : ¬ IsROWJ nonrowjLang := by
  intro h
  rw [isROWJ_iff] at h
  rcases h with ⟨Q, hfin, A, hlang⟩
  have : Fintype Q := Fintype.ofFinite Q
  -- Every `aⁿ` belongs to `nonrowjLang`, so from `A.start` there is an infinite deterministic
  -- `a`-transition chain `f : ℕ → Q`.
  have hmem_a : ∀ n : ℕ, List.replicate n Alpha2.a ∈ A.language := by
    intro n
    rw [hlang, mem_nonrowjLang_iff]
    right
    simp [List.count_replicate]
  -- Extract the next state on `a` for every reachable state along `aⁿ`.
  have hchain_ex : ∀ n : ℕ, ∃ q : Q, A.Steps (A.start, List.replicate n .a) (q, []) ∧
      ∀ v : List Alpha2, A.Steps (A.start, List.replicate n .a ++ v) (q, v) := by
    intro n
    induction n with
    | zero => exact ⟨A.start, .refl, fun v ↦ .refl⟩
    | succ n ih =>
      rcases ih with ⟨qn, hsteps_n, hpref_n⟩
      rcases (ROWJFA.mem_language_iff.mp (hmem_a (n + 1))) with ⟨qf, _, hrun⟩
      have hpre : A.Steps (A.start, List.replicate (n + 1) .a) (qn, [.a]) := by
        have := hpref_n [.a]
        rwa [← List.replicate_succ'] at this
      have htail : A.Steps (qn, [.a]) (qf, []) :=
        ROWJFA.steps_deterministic_tail hpre hrun (by simp)
      generalize he1 : (qn, [Alpha2.a]) = e₁ at htail
      generalize he2 : (qf, ([] : List Alpha2)) = e₂ at htail
      cases htail using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have heq := he1.trans he2.symm
        simp at heq
      | @head _ mid hs _ =>
        cases hs with
        | @jump p q' sym x y hr _ =>
          simp only [Prod.mk.injEq] at he1
          rcases he1 with ⟨rfl, hword⟩
          have hx : x = [] := by
            have := congr_arg List.length hword
            simp at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hx
          simp only [List.nil_append, List.cons.injEq] at hword
          rcases hword with ⟨hca, rfl⟩
          subst hca
          have hstep_v : ∀ v : List Alpha2, A.Step (qn, .a :: v) (q', v) := fun v ↦ by
            simpa using ROWJFA.Step.jump (A := A) (x := []) (y := v) hr (by simp)
          refine ⟨q', ?_, fun v ↦ ?_⟩
          · exact hpre.tail (hstep_v [])
          · have h1 := hpref_n (.a :: v)
            have hrep : List.replicate (n + 1) Alpha2.a ++ v =
                List.replicate n .a ++ (.a :: v) := by
              rw [List.replicate_succ', List.append_assoc]; rfl
            rw [hrep]
            exact h1.tail (hstep_v v)
  choose f hf_nil hf_pref using hchain_ex
  have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card Q + 1) ↦ f k.1) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hfij, hne⟩
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hfij.symm (Ne.symm hne) (by omega)
  have hj_pos : 1 ≤ j.1 := by omega
  have hmem_jj : List.replicate j.1 Alpha2.a ++ List.replicate j.1 Alpha2.b ∈ A.language := by
    rw [hlang, mem_nonrowjLang_iff]
    left
    have h1 : (List.replicate j.1 Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    have h2 : (List.replicate j.1 Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    simp [List.count_append, h1, h2]
  rcases ROWJFA.mem_language_iff.mp hmem_jj with ⟨qf, hqf, hrun⟩
  have htail : A.Steps (f j.1, List.replicate j.1 .b) (qf, []) :=
    ROWJFA.steps_deterministic_tail (hf_pref j.1 (List.replicate j.1 .b)) hrun (by simp)
  have hmem_ij : List.replicate i.1 Alpha2.a ++ List.replicate j.1 Alpha2.b ∈ A.language := by
    rw [ROWJFA.mem_language_iff]
    refine ⟨qf, hqf, (hf_pref i.1 (List.replicate j.1 .b)).trans ?_⟩
    rw [hfij]
    exact htail
  rw [hlang, mem_nonrowjLang_iff] at hmem_ij
  have h1 : (List.replicate i.1 Alpha2.a).count .b = 0 := by simp [List.count_replicate]
  have h2 : (List.replicate j.1 Alpha2.b).count .a = 0 := by simp [List.count_replicate]
  simp only [List.count_append, List.count_replicate_self, h1, h2, add_zero, zero_add] at hmem_ij
  omega

/-- **Section 4 Lemma `rowgrlow` (`main.tex:206-208`)**: There exists a language accepted by a
`GRLOWJFA` but not by any `ROWJFA`. -/
theorem exists_isGRLOWJ_not_isROWJ :
    ∃ L : Language Alpha2, IsGRLOWJ L ∧ ¬ IsROWJ L :=
  ⟨nonrowjLang, isGRLOWJ_nonrowjLang, not_isROWJ_nonrowjLang⟩

/-- **Section 4 Lemma `rowgrlow` (`main.tex:206-208`)**: Proper inclusion `ROWJ ⊂ GRLOWJ`. -/
theorem rowj_ssubset_grlowj :
    {L : Language Alpha2 | IsROWJ L} ⊂ {L : Language Alpha2 | IsGRLOWJ L} := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun _ h ↦ h.isGRLOWJ, fun heq ↦ ?_⟩
  have : nonrowjLang ∈ {L : Language Alpha2 | IsROWJ L} := by
    rw [heq]; exact isGRLOWJ_nonrowjLang
  exact not_isROWJ_nonrowjLang this

/-! ### Dyck Language Not in `LOWJ` and Proper Inclusion `LOWJ ⊂ GLLOWJ` (`main.tex:218-238`) -/

private lemma LOWJFA.steps_deterministic_tail {α Q : Type*} {A : LOWJFA α Q}
    {c₁ c₂ c₃ : List α × Q} (h₁₂ : A.Steps c₁ c₂) (h₁₃ : A.Steps c₁ c₃)
    (hlen : c₃.1.length ≤ c₂.1.length) : A.Steps c₂ c₃ := by
  induction h₁₂ using Relation.ReflTransGen.head_induction_on generalizing c₃ with
  | refl => exact h₁₃
  | @head d₁ d₂ hs₁₂ hrest₁₂ ih =>
    have hlt : d₂.1.length < d₁.1.length := by have := hs₁₂.length_eq; omega
    have hle : c₂.1.length ≤ d₂.1.length := by
      clear ih hlen hlt hs₁₂ h₁₃
      induction hrest₁₂ with
      | refl => exact le_rfl
      | tail _ hs ih' => have := hs.length_eq; omega
    cases h₁₃ using Relation.ReflTransGen.head_induction_on with
    | refl => omega
    | @head _ d₃ hs₁₃ hrest =>
      have hd : d₂ = d₃ := hs₁₂.deterministic hs₁₃
      subst hd
      exact ih hrest hlen

/-- **Section 4 Lemma (`main.tex:218-232`)**: The Dyck language cannot be accepted by any
`LOWJFA`. -/
theorem not_isLOWJ_dyckLang : ¬ IsLOWJ dyckLang := by
  intro h
  rw [isLOWJ_iff] at h
  rcases h with ⟨Q, hfin, A, hlang⟩
  have : Fintype Q := Fintype.ofFinite Q
  let k : ℕ := Fintype.card Q + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hmem : List.replicate k Alpha2.a ++ List.replicate k Alpha2.b ∈ A.language := by
    rw [hlang]
    exact replicate_a_b_mem_dyckLang k
  rcases LOWJFA.mem_language_iff.mp hmem with ⟨qf, hqf, hrun⟩
  -- Show by induction on `t ≤ k` that the first `t` steps on `(a^k b^k, q₀)` delete `b`'s from
  -- the right end without skipping, reaching `(a^k b^{k-t}, p_t)` along a sequence `p : ℕ → Q`.
  have hdel_b : ∀ t ≤ k, ∃ p : Q,
      A.Steps (List.replicate k .a ++ List.replicate k .b, A.start)
        (List.replicate k .a ++ List.replicate (k - t) .b, p) ∧
      ∀ u : List Alpha2, A.Steps (u ++ List.replicate t .b, A.start) (u, p) := by
    intro t ht
    induction t with
    | zero => exact ⟨A.start, by simp only [tsub_zero]; exact .refl,
        fun u ↦ by simp only [List.replicate_zero, List.append_nil]; exact .refl⟩
    | succ t ih =>
      rcases ih (by omega) with ⟨pt, hsteps_t, hpref_t⟩
      have htail : A.Steps (List.replicate k .a ++ List.replicate (k - t) .b, pt) ([], qf) :=
        LOWJFA.steps_deterministic_tail hsteps_t hrun (by simp)
      have hne : List.replicate k Alpha2.a ++ List.replicate (k - t) Alpha2.b ≠ [] := by
        intro hnil
        have := congr_arg List.length hnil
        simp [k] at this
      generalize he1 :
        (List.replicate k Alpha2.a ++ List.replicate (k - t) Alpha2.b, pt) = e₁ at htail
      generalize he2 : (([] : List Alpha2), qf) = e₂ at htail
      cases htail using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have heq := he1.trans he2.symm
        simp only [Prod.mk.injEq] at heq
        exact (hne heq.1).elim
      | @head _ mid hstep hrest =>
        rw [← he2] at hrest
        cases hstep with
        | @jump p' q' sym x y hr hskip =>
          simp only [Prod.mk.injEq] at he1
          rcases he1 with ⟨hword', rfl⟩
          have hword : y ++ sym :: x = List.replicate k .a ++ List.replicate (k - t) .b :=
            hword'.symm
          cases sym with
          | b =>
            -- Since `b ∈ activeAlphabet pt`, `x` cannot contain `b`; since the word ends in
            -- `b^(k-t)` with `k - t ≥ 1`, `x` must be empty!
            have hx : x = [] := by
              cases x with
              | nil => rfl
              | cons d ds =>
                exfalso
                have hlast_eq : (y ++ Alpha2.b :: d :: ds).getLast (by simp) =
                    (List.replicate k Alpha2.a ++ List.replicate (k - t) Alpha2.b).getLast
                      (by simp) := by congr 1
                have hlast_r : (List.replicate k Alpha2.a ++
                    List.replicate (k - t) Alpha2.b).getLast (by simp) = .b := by
                  rw [List.getLast_append_of_ne_nil _ (by simp; omega), List.getLast_replicate]
                rw [hlast_r] at hlast_eq
                have hb_mem : Alpha2.b ∈ d :: ds := by
                  have hmem_last := List.getLast_mem (l := d :: ds) (by simp)
                  have hlast_l : (y ++ Alpha2.b :: d :: ds).getLast (by simp) =
                      (d :: ds).getLast (by simp) := by
                    rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons (by simp)]
                  rw [← hlast_eq, hlast_l]
                  exact hmem_last
                exact hskip .b hb_mem (LOWJFA.mem_activeAlphabet.mpr ⟨q', hr⟩)
            subst hx
            have hrep_b : List.replicate (k - t) Alpha2.b =
                List.replicate (k - (t + 1)) .b ++ [.b] := by
              rw [← List.replicate_succ']; congr 1; omega
            have hy_eq : y = List.replicate k .a ++ List.replicate (k - (t + 1)) .b := by
              rw [hrep_b, ← List.append_assoc] at hword
              exact List.append_cancel_right (by simpa using hword)
            subst hy_eq
            have hstep_u : ∀ u : List Alpha2, A.Step (u ++ [.b], pt) (u, q') := fun u ↦ by
              simpa using LOWJFA.Step.jump (A := A) (x := []) (y := u) hr (by simp)
            refine ⟨q', hsteps_t.tail (by
              rw [hrep_b, ← List.append_assoc]
              exact hstep_u _), fun u ↦ ?_⟩
            have h1 := hpref_t (u ++ [.b])
            rw [List.append_assoc] at h1
            have hrep_t : [Alpha2.b] ++ List.replicate t Alpha2.b =
                List.replicate (t + 1) Alpha2.b := by
              simp [List.replicate_succ]
            rw [hrep_t] at h1
            exact h1.tail (hstep_u u)
          | a =>
            -- Deleting `a` while `k - t ≥ 1` `b`'s remain: `b ∉ activeAlphabet pt`, so
            -- `x = b^(k - t)` and `y = a^(k - 1)`, and then `b^(k - t) a^k b^t ∈ A.language = D`!
            exfalso
            have hx_all_b : ∀ d ∈ x, d = .b := by
              intro d hd
              cases d with
              | b => rfl
              | a => exact (hskip .a hd (LOWJFA.mem_activeAlphabet.mpr ⟨q', hr⟩)).elim
            have hkt_pos : 1 ≤ k - t := by omega
            have hx_eq : x = List.replicate (k - t) .b := by
              have hcnt_b : x.count .b = k - t := by
                -- All `b`'s must lie in `x` because `a` appears after `y` in `a^k b^(k-t)`.
                have hlen_y : y.length < k := by
                  by_contra hge
                  have hle : k ≤ y.length := le_of_not_gt hge
                  have ha_b : Alpha2.a = Alpha2.b := by
                    have hget : (y ++ Alpha2.a :: x)[y.length]'(by simp) =
                        (List.replicate k Alpha2.a ++
                          List.replicate (k - t) Alpha2.b)[y.length]'(by
                            rw [← hword]; simp) := by congr 1
                    simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_cons_zero] at hget
                    rw [List.getElem_append_right (by simp; omega)] at hget
                    simp [List.getElem_replicate] at hget
                  cases ha_b
                have hy_all_a : ∀ d ∈ y, d = .a := by
                  intro d hd
                  rcases List.mem_iff_getElem.mp hd with ⟨idx, hidx, rfl⟩
                  have hget : (y ++ Alpha2.a :: x)[idx]'(by simp; omega) =
                      (List.replicate k Alpha2.a ++
                        List.replicate (k - t) Alpha2.b)[idx]'(by
                          rw [← hword]; simp; omega) := by congr 1
                  rw [List.getElem_append_left hidx,
                    List.getElem_append_left (by simp; omega)] at hget
                  simpa [List.getElem_replicate] using hget
                have hy_b : y.count .b = 0 := List.count_eq_zero.mpr (fun hm ↦ by
                  have := hy_all_a .b hm; cases this)
                have hcb := congr_arg (List.count Alpha2.b) hword
                have h1 : (List.replicate k Alpha2.a).count .b = 0 := by simp [List.count_replicate]
                have h2 : (Alpha2.a == Alpha2.b) = false := rfl
                simp only [List.count_append, List.count_cons, hy_b, h1, h2,
                  List.count_replicate_self, zero_add] at hcb
                simpa using hcb
              have hx_rep : x = List.replicate x.length .b :=
                List.eq_replicate_iff.mpr ⟨rfl, hx_all_b⟩
              have hx_len : x.length = k - t := by
                rw [hx_rep, List.count_replicate_self] at hcnt_b
                exact hcnt_b
              rw [hx_rep, hx_len]
            have hrep_k : List.replicate k Alpha2.a =
                List.replicate (k - 1) Alpha2.a ++ [Alpha2.a] := by
              rw [← List.replicate_succ']
              rfl
            have hy_eq : y = List.replicate (k - 1) .a := by
              rw [hx_eq, hrep_k] at hword
              have h1 : y ++ [Alpha2.a] ++ List.replicate (k - t) .b =
                  List.replicate (k - 1) .a ++ [Alpha2.a] ++ List.replicate (k - t) .b := by
                simpa [List.append_assoc] using hword
              exact List.append_cancel_right (List.append_cancel_right h1)
            -- Now run `A` on `w' = b^(k - t) ++ a^k ++ b^t`!
            let w' := List.replicate (k - t) Alpha2.b ++ List.replicate k .a ++ List.replicate t .b
            have h1 := hpref_t (List.replicate (k - t) .b ++ List.replicate k .a)
            have h2 : A.Step (List.replicate (k - t) .b ++ List.replicate k .a, pt)
                (x ++ y, q') := by
              have hsplit : List.replicate (k - t) Alpha2.b ++ List.replicate k .a =
                  (List.replicate (k - t) .b ++ List.replicate (k - 1) .a) ++ Alpha2.a :: [] := by
                rw [hrep_k, List.append_assoc]
              rw [hsplit, hx_eq, hy_eq]
              simpa only [List.nil_append] using LOWJFA.Step.jump (A := A) (x := [])
                (y := List.replicate (k - t) .b ++ List.replicate (k - 1) .a) hr (by simp)
            have hw'_acc : w' ∈ A.language := by
              rw [LOWJFA.mem_language_iff]
              exact ⟨qf, hqf, (h1.tail h2).trans hrest⟩
            rw [hlang] at hw'_acc
            have hkt' : ∃ m, k - t = m + 1 := ⟨k - t - 1, by omega⟩
            rcases hkt' with ⟨m, hm⟩
            have hcons : w' = .b :: (List.replicate m .b ++ List.replicate k .a ++
                List.replicate t .b) := by
              simp [w', hm, List.replicate_succ]
            rw [hcons] at hw'_acc
            exact cons_b_not_mem_dyckLang _ hw'_acc
  -- Extract the sequence `p : Fin (k + 1) → Q` of states reached after deleting `t` `b`'s.
  have hdel_b' : ∀ t : Fin (k + 1), ∃ p : Q,
      A.Steps (List.replicate k .a ++ List.replicate k .b, A.start)
        (List.replicate k .a ++ List.replicate (k - t.1) .b, p) ∧
      ∀ u : List Alpha2, A.Steps (u ++ List.replicate t.1 .b, A.start) (u, p) :=
    fun t ↦ hdel_b t.1 (Nat.lt_succ_iff.mp t.2)
  choose p hp_steps hp_pref using hdel_b'
  -- Since `k = |Q| + 1`, `p` visits some state twice: `∃ i < j ≤ k, p i = p j`.
  have hnotinj : ¬ Function.Injective p := by
    intro hinj
    have hcard := Fintype.card_le_of_injective p hinj
    simp only [Fintype.card_fin, k] at hcard
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hpij, hne⟩
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hpij.symm (Ne.symm hne) (by omega)
  -- The transition sequence from `p i` to `p j` deletes `j - i` `b`'s from the right end,
  -- and from `p j` to `p k` deletes `k - j` `b`'s; skipping the cycle `p i → p j` shows
  -- `a^k b^{k - (j - i)} ∈ A.language = D`!
  have htail_j : A.Steps (List.replicate k .a ++ List.replicate (k - j.1) .b, p j) ([], qf) :=
    LOWJFA.steps_deterministic_tail (hp_steps j) hrun (by simp)
  let m : ℕ := k - j.1 + i.1
  have hrun_short : A.Steps (List.replicate k .a ++ List.replicate m .b, A.start) ([], qf) := by
    have h1 := hp_pref i (List.replicate k .a ++ List.replicate (k - j.1) .b)
    rw [List.append_assoc, ← List.replicate_add] at h1
    have h2 : A.Steps (List.replicate k .a ++ List.replicate (k - j.1) .b, p i) ([], qf) := by
      rw [hpij]; exact htail_j
    exact h1.trans h2
  have hmem_short : List.replicate k Alpha2.a ++ List.replicate m Alpha2.b ∈ A.language :=
    LOWJFA.mem_language_iff.mpr ⟨qf, hqf, hrun_short⟩
  rw [hlang, mem_dyckLang_iff] at hmem_short
  have h1 : (List.replicate k Alpha2.a).count .b = 0 := by simp [List.count_replicate]
  have h2 : (List.replicate m Alpha2.b).count .a = 0 := by simp [List.count_replicate]
  have hcnt := hmem_short.1
  simp only [List.count_append, List.count_replicate_self, h1, h2, add_zero, zero_add] at hcnt
  have : m < k := by dsimp [m]; omega
  omega

/-- **Section 4 Lemma (`main.tex:236-238`)**: There exists a language accepted by a `GLLOWJFA`
but not by any `LOWJFA`. -/
theorem exists_isGLLOWJ_not_isLOWJ :
    ∃ L : Language Alpha2, IsGLLOWJ L ∧ ¬ IsLOWJ L :=
  ⟨dyckLang, isGLLOWJ_dyckLang, not_isLOWJ_dyckLang⟩

/-- **Section 4 Lemma (`main.tex:236-238`)**: Proper inclusion `LOWJ ⊂ GLLOWJ`. -/
theorem lowj_ssubset_gllowj :
    {L : Language Alpha2 | IsLOWJ L} ⊂ {L : Language Alpha2 | IsGLLOWJ L} := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun _ h ↦ h.isGLLOWJ, fun heq ↦ ?_⟩
  have : dyckLang ∈ {L : Language Alpha2 | IsLOWJ L} := by
    rw [heq]; exact isGLLOWJ_dyckLang
  exact not_isLOWJ_dyckLang this

end Papers.arxiv_2106_02937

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

public import Papers.arxiv_2106_02937.Defs

import Mathlib.Data.List.Infix

/-!
# Reversal Duality between Right and Left One-Way Jumping Finite Automata

Formalizes the reversal duality of Section 5 (`main.tex:248-275`) of `arXiv:2106.02937`:
- Lemmas `xpyux` and `xpy` (`main.tex:254-266`): 1-to-1 correspondence between jump and wrap steps
  of a `GRLOWJFA` `A` and its reversed `GLLOWJFA` `A.reverse`.
- Proposition (`main.tex:248-271`): `L ∈ GRLOWJ ↔ L^R ∈ GLLOWJ` and vice versa.
- Corollary (`main.tex:273-275`): `GRLOWJ ∩ GLLOWJ` is closed under reversal.
- Analogous reversal duality between `ROWJFA` and `LOWJFA`.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### Reversal of `GRLOWJFA` and `GLLOWJFA` -/

/-- The reversed `GLLOWJFA` associated to a `GRLOWJFA` `A = (Σ, Q, q₀, F, R)` with rule set
`R' = {(q, w^R, p) | (p, w, q) ∈ R}` (`main.tex:252`). -/
def GRLOWJFA.reverse {α Q : Type*} (A : GRLOWJFA α Q) : GLLOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := (fun r : Q × List α × Q ↦ (r.2.2, r.2.1.reverse, r.1)) '' A.rules
  rules_finite := A.rules_finite.image _
  nonempty_word := by
    rintro q w p ⟨⟨p', w', q'⟩, hr, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, _⟩
    exact List.reverse_ne_nil_iff.mpr (A.nonempty_word hr)
  det := by
    rintro p w q₁ q₂ ⟨⟨p₁, w₁, r₁⟩, hr₁, h₁⟩ ⟨⟨p₂, w₂, r₂⟩, hr₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩
    rcases h₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.reverse_injective hw
    subst hw'
    exact A.det hr₁ hr₂

/-- The reversed `GRLOWJFA` associated to a `GLLOWJFA` `A = (Σ, Q, q₀, F, R)` with rule set
`R' = {(p, w^R, q) | (q, w, p) ∈ R}`. -/
def GLLOWJFA.reverse {α Q : Type*} (A : GLLOWJFA α Q) : GRLOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := (fun r : Q × List α × Q ↦ (r.2.2, r.2.1.reverse, r.1)) '' A.rules
  rules_finite := A.rules_finite.image _
  nonempty_word := by
    rintro p w q ⟨⟨q', w', p'⟩, hr, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, _⟩
    exact List.reverse_ne_nil_iff.mpr (A.nonempty_word hr)
  det := by
    rintro p w q₁ q₂ ⟨⟨r₁, w₁, p₁⟩, hr₁, h₁⟩ ⟨⟨r₂, w₂, p₂⟩, hr₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩
    rcases h₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.reverse_injective hw
    subst hw'
    exact A.det hr₁ hr₂

/-- Reversing a `JumpConfig` swaps and reverses its left and right tape segments. -/
@[expose] def JumpConfig.reverse {α Q : Type*} (c : JumpConfig α Q) : JumpConfig α Q :=
  ⟨c.right.reverse, c.state, c.left.reverse⟩

lemma JumpConfig.reverse_reverse {α Q : Type*} (c : JumpConfig α Q) :
    c.reverse.reverse = c := by
  cases c
  simp [JumpConfig.reverse]

lemma GRLOWJFA.reverse_reverse {α Q : Type*} (A : GRLOWJFA α Q) :
    A.reverse.reverse = A := by
  ext
  · rfl
  · rfl
  · rename_i r
    rcases r with ⟨p, w, q⟩
    simp only [GRLOWJFA.reverse, GLLOWJFA.reverse, Set.mem_image]
    constructor
    · rintro ⟨⟨q', w', p'⟩, ⟨⟨p'', w'', q''⟩, hr, h1⟩, h2⟩
      simp only [Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl, rfl⟩
      rcases h2 with ⟨rfl, hw, rfl⟩
      rw [← hw, List.reverse_reverse]
      exact hr
    · intro hr
      exact ⟨(q, w.reverse, p), ⟨(p, w, q), hr, rfl⟩, by simp⟩

lemma GLLOWJFA.reverse_reverse {α Q : Type*} (A : GLLOWJFA α Q) :
    A.reverse.reverse = A := by
  ext
  · rfl
  · rfl
  · rename_i r
    rcases r with ⟨q, w, p⟩
    simp only [GRLOWJFA.reverse, GLLOWJFA.reverse, Set.mem_image]
    constructor
    · rintro ⟨⟨p', w', q'⟩, ⟨⟨q'', w'', p''⟩, hr, h1⟩, h2⟩
      simp only [Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl, rfl⟩
      rcases h2 with ⟨rfl, hw, rfl⟩
      rw [← hw, List.reverse_reverse]
      exact hr
    · intro hr
      exact ⟨(p, w.reverse, q), ⟨(q, w, p), hr, rfl⟩, by simp⟩

lemma GRLOWJFA.mem_reverse_rules_iff {α Q : Type*} {A : GRLOWJFA α Q} {p q : Q} {w : List α} :
    (q, w, p) ∈ A.reverse.rules ↔ (p, w.reverse, q) ∈ A.rules := by
  simp only [GRLOWJFA.reverse, Set.mem_image]
  constructor
  · rintro ⟨⟨p', w', q'⟩, hr, h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simpa using hr
  · intro hr
    exact ⟨(p, w.reverse, q), hr, by simp⟩

lemma GRLOWJFA.reverse_start {α Q : Type*} (A : GRLOWJFA α Q) :
    A.reverse.start = A.start := by rfl

lemma GRLOWJFA.reverse_accept {α Q : Type*} (A : GRLOWJFA α Q) :
    A.reverse.accept = A.accept := by rfl

lemma GRLOWJFA.noActiveSubword_reverse_iff {α Q : Type*} {A : GRLOWJFA α Q} {p : Q} {y : List α} :
    A.reverse.NoActiveSubword p y.reverse ↔ A.NoActiveSubword p y := by
  rw [GLLOWJFA.noActiveSubword_iff, GRLOWJFA.noActiveSubword_iff]
  constructor
  · intro h w hw hinf
    rw [GRLOWJFA.mem_activeWords] at hw
    rcases hw with ⟨q, hq⟩
    refine h w.reverse (GLLOWJFA.mem_activeWords.mpr
      ⟨q, A.mem_reverse_rules_iff.mpr (by simpa using hq)⟩) ?_
    rcases hinf with ⟨s, t, rfl⟩
    exact ⟨t.reverse, s.reverse, by simp [List.reverse_append, List.append_assoc]⟩
  · intro h w' hw' hinf
    rw [GLLOWJFA.mem_activeWords] at hw'
    rcases hw' with ⟨q, hq⟩
    have hq' := A.mem_reverse_rules_iff.mp hq
    refine h w'.reverse (GRLOWJFA.mem_activeWords.mpr ⟨q, hq'⟩) ?_
    rcases hinf with ⟨s, t, hst⟩
    refine ⟨t.reverse, s.reverse, ?_⟩
    have := congr_arg List.reverse hst
    simpa [List.reverse_append, List.append_assoc] using this

lemma noLeftOverlap_reverse_iff {α : Type*} {y u : List α} :
    NoLeftOverlap u.reverse y.reverse ↔ NoRightOverlap y u := by
  rw [noLeftOverlap_iff, noRightOverlap_iff]
  constructor
  · intro h y₁ y₂ u₁ u₂ hy hu hy₂ hu₁ heq
    apply h u₂.reverse u₁.reverse y₂.reverse y₁.reverse
    · rw [hu, List.reverse_append]
    · rw [hy, List.reverse_append]
    · exact List.reverse_ne_nil_iff.mpr hu₁
    · exact List.reverse_ne_nil_iff.mpr hy₂
    · rw [← List.reverse_append, heq]
  · intro h u₁' u₂' y₁' y₂' hu' hy' hu₂' hy₁' heq'
    apply h y₂'.reverse y₁'.reverse u₂'.reverse u₁'.reverse
    · have := congr_arg List.reverse hy'
      simpa [List.reverse_append] using this
    · have := congr_arg List.reverse hu'
      simpa [List.reverse_append] using this
    · exact List.reverse_ne_nil_iff.mpr hy₁'
    · exact List.reverse_ne_nil_iff.mpr hu₂'
    · have := congr_arg List.reverse heq'
      simpa [List.reverse_append] using this

/-- **Lemma `xpyux` (`main.tex:254-259`)**: A jump transition `xpyuz ↷_{A₁} xyqz` holds if and
only if the reversed jump transition `z^R q y^R x^R ↶_{A₂} z^R u^R y^R p x^R` holds. -/
theorem grl_step_jump_iff_gll_reverse {α Q : Type*} (A : GRLOWJFA α Q)
    (x y z u : List α) (hu : u ≠ []) (p q : Q) :
    A.Step ⟨x, p, y ++ u ++ z⟩ ⟨x ++ y, q, z⟩ ↔
      A.reverse.Step ⟨z.reverse ++ u.reverse ++ y.reverse, p, x.reverse⟩
        ⟨z.reverse, q, y.reverse ++ x.reverse⟩ := by
  constructor
  · intro h
    generalize hc₁ : (⟨x, p, y ++ u ++ z⟩ : JumpConfig α Q) = d₁ at h
    generalize hc₂ : (⟨x ++ y, q, z⟩ : JumpConfig α Q) = d₂ at h
    cases h with
    | @jump t' y' u' z' p' q' hrule hsub hov =>
      simp only [JumpConfig.mk.injEq] at hc₁ hc₂
      rcases hc₁ with ⟨rfl, rfl, hright⟩
      rcases hc₂ with ⟨hleft, rfl, rfl⟩
      have hy' : y' = y := List.append_cancel_left hleft.symm
      rw [hy'] at hright hsub hov
      have hu' : u' = u := List.append_cancel_left (List.append_cancel_right hright.symm)
      rw [hu'] at hrule hov
      refine GLLOWJFA.Step.jump (A := A.reverse)
        (v := z.reverse) (x := u.reverse) (u := y.reverse) (t := x.reverse)
        (A.mem_reverse_rules_iff.mpr (by simpa using hrule))
        (A.noActiveSubword_reverse_iff.mpr hsub)
        (noLeftOverlap_reverse_iff.mpr hov)
    | @wrap x' y' p' hx' _ =>
      simp only [JumpConfig.mk.injEq] at hc₁ hc₂
      rcases hc₁ with ⟨rfl, rfl, hright⟩
      rcases hc₂ with ⟨hleft, _, hright2⟩
      have hxy : x ++ y = [] := hleft
      have hlen := congr_arg List.length hright2
      have hlen1 := congr_arg List.length hright
      simp only [List.length_append] at hlen hlen1
      have hx0 : x.length = 0 := by
        have := congr_arg List.length hxy; simp at this; omega
      have hy0 : y.length = 0 := by
        have := congr_arg List.length hxy; simp at this; omega
      have hu0 : u.length = 0 := by omega
      exact (hu (List.eq_nil_of_length_eq_zero hu0)).elim
  · intro h
    generalize hc₁ :
      (⟨z.reverse ++ u.reverse ++ y.reverse, p, x.reverse⟩ : JumpConfig α Q) = d₁ at h
    generalize hc₂ :
      (⟨z.reverse, q, y.reverse ++ x.reverse⟩ : JumpConfig α Q) = d₂ at h
    cases h with
    | @jump v' u' y' t' p' q' hrule hsub hov =>
      simp only [JumpConfig.mk.injEq] at hc₁ hc₂
      rcases hc₁ with ⟨hleft, rfl, rfl⟩
      rcases hc₂ with ⟨rfl, rfl, hright⟩
      have hy' : y' = y.reverse := List.append_cancel_right hright.symm
      subst hy'
      have hu' : u' = u.reverse := List.append_cancel_left (List.append_cancel_right hleft.symm)
      subst hu'
      have hrule' : (p, u, q) ∈ A.rules := by
        simpa using A.mem_reverse_rules_iff.mp hrule
      exact GRLOWJFA.Step.jump hrule'
        (A.noActiveSubword_reverse_iff.mp hsub)
        (noLeftOverlap_reverse_iff.mp hov)
    | @wrap y' x' p' hx' _ =>
      simp only [JumpConfig.mk.injEq] at hc₁ hc₂
      rcases hc₁ with ⟨hleft, rfl, hx⟩
      rcases hc₂ with ⟨hleft2, _, hright2⟩
      have hlen1 := congr_arg List.length hleft
      have hlen2 := congr_arg List.length hleft2
      have hlen3 := congr_arg List.length hright2
      have hlen4 := congr_arg List.length hx
      simp only [List.length_append, List.length_reverse, List.length_nil]
        at hlen1 hlen2 hlen3 hlen4
      have hu0 : u.length = 0 := by omega
      exact (hu (List.eq_nil_of_length_eq_zero hu0)).elim

/-- **Lemma `xpy` (`main.tex:261-266`)**: A wrap-around transition `xpy ↷_{A₁} pxy` holds if and
only if the reversed wrap-around transition `y^R x^R p ↶_{A₂} y^R p x^R` holds. -/
theorem grl_step_wrap_iff_gll_reverse {α Q : Type*} (A : GRLOWJFA α Q)
    (x y : List α) (hx : x ≠ []) (p : Q) :
    A.Step ⟨x, p, y⟩ ⟨[], p, x ++ y⟩ ↔
      A.reverse.Step ⟨y.reverse, p, x.reverse⟩ ⟨y.reverse ++ x.reverse, p, []⟩ := by
  constructor
  · intro h
    generalize hc₁ : (⟨x, p, y⟩ : JumpConfig α Q) = d₁ at h
    generalize hc₂ : (⟨[], p, x ++ y⟩ : JumpConfig α Q) = d₂ at h
    cases h with
    | @jump t' u' x' v' p' q' _ _ _ =>
      simp only [JumpConfig.mk.injEq] at hc₁ hc₂
      rcases hc₁ with ⟨rfl, _, _⟩
      have : x = [] := by
        have := congr_arg List.length hc₂.1; simp at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact (hx this).elim
    | @wrap x' y' p' hx' hsub =>
      simp only [JumpConfig.mk.injEq] at hc₁ hc₂
      rcases hc₁ with ⟨rfl, rfl, rfl⟩
      exact GLLOWJFA.Step.wrap (List.reverse_ne_nil_iff.mpr hx')
        (A.noActiveSubword_reverse_iff.mpr hsub)
  · intro h
    generalize hc₁ : (⟨y.reverse, p, x.reverse⟩ : JumpConfig α Q) = d₁ at h
    generalize hc₂ : (⟨y.reverse ++ x.reverse, p, []⟩ : JumpConfig α Q) = d₂ at h
    cases h with
    | @jump v' x' u' t' p' q' _ _ _ =>
      simp only [JumpConfig.mk.injEq] at hc₁ hc₂
      rcases hc₁ with ⟨_, _, rfl⟩
      have : x.reverse = [] := by
        have hlen := congr_arg List.length hc₂.2.2
        simp only [List.length_append, List.length_reverse, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (by rw [List.length_reverse]; omega)
      exact (hx (List.reverse_eq_nil_iff.mp this)).elim
    | @wrap y' x' p' hx' hsub =>
      simp only [JumpConfig.mk.injEq] at hc₁ hc₂
      rcases hc₁ with ⟨rfl, rfl, rfl⟩
      exact GRLOWJFA.Step.wrap hx (A.noActiveSubword_reverse_iff.mp hsub)

/-- Full single-step equivalence between `A` and `A.reverse`. -/
lemma GRLOWJFA.step_iff_reverse_step {α Q : Type*} (A : GRLOWJFA α Q)
    (c₁ c₂ : JumpConfig α Q) :
    A.Step c₁ c₂ ↔ A.reverse.Step c₁.reverse c₂.reverse := by
  constructor
  · intro h
    cases h with
    | @jump t u x v p q hr hsub hov =>
      have hx : x ≠ [] := A.nonempty_word hr
      have h' := (grl_step_jump_iff_gll_reverse A t u v x hx p q).mp (.jump hr hsub hov)
      simpa [JumpConfig.reverse, List.reverse_append, List.append_assoc] using h'
    | @wrap x y p hx hsub =>
      have h' := (grl_step_wrap_iff_gll_reverse A x y hx p).mp (.wrap hx hsub)
      simpa [JumpConfig.reverse, List.reverse_append] using h'
  · intro h
    generalize hc₁ : c₁.reverse = d₁ at h
    generalize hc₂ : c₂.reverse = d₂ at h
    cases h with
    | @jump v x u t p q hr hsub hov =>
      have hx : x.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (A.reverse.nonempty_word hr)
      have hc₁' : c₁ = ⟨t.reverse, p, u.reverse ++ x.reverse ++ v.reverse⟩ := by
        have h1 := congr_arg JumpConfig.reverse hc₁
        rw [JumpConfig.reverse_reverse] at h1
        rw [h1]
        simp [JumpConfig.reverse, List.reverse_append, List.append_assoc]
      have hc₂' : c₂ = ⟨t.reverse ++ u.reverse, q, v.reverse⟩ := by
        have h2 := congr_arg JumpConfig.reverse hc₂
        rw [JumpConfig.reverse_reverse] at h2
        rw [h2]
        simp [JumpConfig.reverse, List.reverse_append]
      rw [hc₁', hc₂']
      refine (grl_step_jump_iff_gll_reverse A t.reverse u.reverse v.reverse x.reverse hx p q).mpr ?_
      simpa [List.reverse_reverse] using GLLOWJFA.Step.jump hr hsub hov
    | @wrap y x p hx hsub =>
      have hx' : x.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hx
      have hc₁' : c₁ = ⟨x.reverse, p, y.reverse⟩ := by
        have h1 := congr_arg JumpConfig.reverse hc₁
        rw [JumpConfig.reverse_reverse] at h1
        rw [h1]
        rfl
      have hc₂' : c₂ = ⟨[], p, x.reverse ++ y.reverse⟩ := by
        have h2 := congr_arg JumpConfig.reverse hc₂
        rw [JumpConfig.reverse_reverse] at h2
        rw [h2]
        simp [JumpConfig.reverse, List.reverse_append]
      rw [hc₁', hc₂']
      refine (grl_step_wrap_iff_gll_reverse A x.reverse y.reverse hx' p).mpr ?_
      simpa [List.reverse_reverse] using GLLOWJFA.Step.wrap hx hsub

/-- Multi-step equivalence between `A` and `A.reverse`. -/
lemma GRLOWJFA.steps_iff_reverse_steps {α Q : Type*} (A : GRLOWJFA α Q)
    (c₁ c₂ : JumpConfig α Q) :
    A.Steps c₁ c₂ ↔ A.reverse.Steps c₁.reverse c₂.reverse := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail ((A.step_iff_reverse_step _ _).mp hs)
  · intro h
    generalize hc₁ : c₁.reverse = d₁ at h
    generalize hc₂ : c₂.reverse = d₂ at h
    induction h generalizing c₂ with
    | refl =>
      have heq : c₁ = c₂ := by
        have := congr_arg JumpConfig.reverse (hc₁.trans hc₂.symm)
        simpa [JumpConfig.reverse_reverse] using this
      subst heq
      exact .refl
    | @tail d₂ d₃ _ hs ih =>
      have h1 := ih d₂.reverse (JumpConfig.reverse_reverse d₂)
      rw [← hc₂] at hs
      have h2 : A.Step d₂.reverse c₂ := (A.step_iff_reverse_step d₂.reverse c₂).mpr
        (by simpa [JumpConfig.reverse_reverse] using hs)
      exact h1.tail h2

/-- The language of `A.reverse` is the reversal of the language of `A`. -/
theorem GRLOWJFA.language_reverse {α Q : Type*} (A : GRLOWJFA α Q) :
    A.reverse.language = A.language.reverse := by
  ext w
  simp only [GLLOWJFA.mem_language_iff, Language.mem_reverse, GRLOWJFA.mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    refine ⟨qf, hqf, (A.steps_iff_reverse_steps ⟨[], A.start, w.reverse⟩ ⟨[], qf, []⟩).mpr ?_⟩
    simpa [JumpConfig.reverse, GRLOWJFA.reverse] using hs
  · rintro ⟨qf, hqf, hs⟩
    refine ⟨qf, hqf, ?_⟩
    have h' := (A.steps_iff_reverse_steps ⟨[], A.start, w.reverse⟩ ⟨[], qf, []⟩).mp hs
    simpa [JumpConfig.reverse, GRLOWJFA.reverse] using h'

/-- The language of `A.reverse` (for a `GLLOWJFA`) is the reversal of the language of `A`. -/
theorem GLLOWJFA.language_reverse {α Q : Type*} (A : GLLOWJFA α Q) :
    A.reverse.language = A.language.reverse := by
  have h := A.reverse.language_reverse
  rw [A.reverse_reverse] at h
  rw [h, Language.reverse_reverse]

/-- **Section 5 Proposition (`main.tex:248-271`)**: A language `L₁` belongs to `GRLOWJ` if and only
if its reversal `L₁^R` belongs to `GLLOWJ`. -/
theorem isGRLOWJ_iff_reverse_isGLLOWJ {α : Type*} (L : Language α) :
    IsGRLOWJ L ↔ IsGLLOWJ L.reverse := by
  rw [isGRLOWJ_iff, isGLLOWJ_iff]
  constructor
  · rintro ⟨Q, hfin, A, rfl⟩
    exact ⟨Q, hfin, A.reverse, A.language_reverse⟩
  · rintro ⟨Q, hfin, A, hL⟩
    refine ⟨Q, hfin, A.reverse, ?_⟩
    rw [A.language_reverse, hL, Language.reverse_reverse]

/-- Symmetric form of the Section 5 Proposition (`main.tex:248-271`):
`L ∈ GLLOWJ ↔ L^R ∈ GRLOWJ`. -/
theorem isGLLOWJ_iff_reverse_isGRLOWJ {α : Type*} (L : Language α) :
    IsGLLOWJ L ↔ IsGRLOWJ L.reverse := by
  rw [isGRLOWJ_iff_reverse_isGLLOWJ, Language.reverse_reverse]

/-- **Section 5 Corollary (`main.tex:273-275`)**: If `L ∈ GRLOWJ ∩ GLLOWJ`, then
`L^R ∈ GRLOWJ ∩ GLLOWJ`. -/
theorem reverse_mem_grlowj_inter_gllowj {α : Type*} {L : Language α}
    (hR : IsGRLOWJ L) (hL : IsGLLOWJ L) :
    IsGRLOWJ L.reverse ∧ IsGLLOWJ L.reverse :=
  ⟨(isGLLOWJ_iff_reverse_isGRLOWJ L).mp hL, (isGRLOWJ_iff_reverse_isGLLOWJ L).mp hR⟩

/-! ### Reversal Duality for `ROWJFA` and `LOWJFA` -/

/-- The reversed `LOWJFA` associated to a `ROWJFA`. -/
def ROWJFA.reverse {α Q : Type*} (A : ROWJFA α Q) : LOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := (fun r : Q × α × Q ↦ (r.2.2, r.2.1, r.1)) '' A.rules
  det := by
    rintro p a q₁ q₂ ⟨⟨p₁, a₁, r₁⟩, hr₁, h₁⟩ ⟨⟨p₂, a₂, r₂⟩, hr₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl, rfl⟩
    exact A.det hr₁ hr₂

/-- The reversed `ROWJFA` associated to a `LOWJFA`. -/
def LOWJFA.reverse {α Q : Type*} (A : LOWJFA α Q) : ROWJFA α Q where
  start := A.start
  accept := A.accept
  rules := (fun r : Q × α × Q ↦ (r.2.2, r.2.1, r.1)) '' A.rules
  det := by
    rintro p a q₁ q₂ ⟨⟨r₁, a₁, p₁⟩, hr₁, h₁⟩ ⟨⟨r₂, a₂, p₂⟩, hr₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl, rfl⟩
    exact A.det hr₁ hr₂

lemma ROWJFA.language_reverse {α Q : Type*} (A : ROWJFA α Q) :
    A.reverse.language = A.language.reverse := by
  have hact : ∀ p, A.reverse.activeAlphabet p = A.activeAlphabet p := by
    intro p
    ext b
    rw [LOWJFA.mem_activeAlphabet, ROWJFA.mem_activeAlphabet]
    simp only [ROWJFA.reverse, Set.mem_image]
    constructor
    · rintro ⟨q, ⟨p', b', q'⟩, hr, h⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨q', hr⟩
    · rintro ⟨q, hr⟩
      exact ⟨q, (p, b, q), hr, rfl⟩
  have hstep : ∀ p q : Q, ∀ u v : List α,
      A.Step (p, u) (q, v) ↔ A.reverse.Step (u.reverse, p) (v.reverse, q) := by
    intro p q u v
    constructor
    · intro h
      generalize hc₁ : (p, u) = c₁ at h
      generalize hc₂ : (q, v) = c₂ at h
      cases h with
      | @jump p' q' a x y hr hs =>
        simp only [Prod.mk.injEq] at hc₁ hc₂
        rcases hc₁ with ⟨rfl, rfl⟩
        rcases hc₂ with ⟨rfl, rfl⟩
        have hs' : ∀ b ∈ x.reverse, b ∉ A.reverse.activeAlphabet p := by
          intro b hb; rw [hact]; exact hs b (List.mem_reverse.mp hb)
        simpa [List.reverse_append, List.append_assoc] using
          LOWJFA.Step.jump (A := A.reverse) (x := x.reverse) (y := y.reverse)
            ⟨(p, a, q), hr, rfl⟩ hs'
    · intro h
      generalize hc₁ : (u.reverse, p) = c₁ at h
      generalize hc₂ : (v.reverse, q) = c₂ at h
      cases h with
      | @jump p' q' a x y hr hs =>
        simp only [Prod.mk.injEq] at hc₁ hc₂
        rcases hc₁ with ⟨hu, rfl⟩
        rcases hc₂ with ⟨hv, rfl⟩
        rcases hr with ⟨⟨p₁, a₁, q₁⟩, hr₁, hpeq⟩
        simp only [Prod.mk.injEq] at hpeq
        rcases hpeq with ⟨rfl, rfl, rfl⟩
        have hu' : u = x.reverse ++ a₁ :: y.reverse := by
          have := congr_arg List.reverse hu
          simpa [List.reverse_append, List.append_assoc] using this
        have hv' : v = y.reverse ++ x.reverse := by
          have := congr_arg List.reverse hv
          simpa [List.reverse_append] using this
        rw [hu', hv']
        refine ROWJFA.Step.jump hr₁ ?_
        intro b hb; rw [← hact]; exact hs b (List.mem_reverse.mp hb)
  have hsteps : ∀ p q : Q, ∀ u v : List α,
      A.Steps (p, u) (q, v) ↔ A.reverse.Steps (u.reverse, p) (v.reverse, q) := by
    intro p q u v
    constructor
    · intro h
      generalize hc₁ : (p, u) = c₁ at h
      generalize hc₂ : (q, v) = c₂ at h
      induction h generalizing q v with
      | refl =>
        have := hc₁.trans hc₂.symm
        simp only [Prod.mk.injEq] at this
        rcases this with ⟨rfl, rfl⟩
        exact .refl
      | @tail c₂ c₃ _ hs ih =>
        rcases c₂ with ⟨r, w⟩
        rw [← hc₂] at hs
        exact (ih r w rfl).tail ((hstep r q w v).mp hs)
    · intro h
      generalize hc₁ : (u.reverse, p) = c₁ at h
      generalize hc₂ : (v.reverse, q) = c₂ at h
      induction h generalizing q v with
      | refl =>
        have := hc₁.trans hc₂.symm
        simp only [Prod.mk.injEq] at this
        rcases this with ⟨huv, rfl⟩
        rw [List.reverse_injective huv]
      | @tail c₂ c₃ _ hs ih =>
        rcases c₂ with ⟨w, r⟩
        rw [← hc₂] at hs
        have h1 := ih r w.reverse (by simp)
        exact h1.tail ((hstep r q w.reverse v).mpr (by simpa using hs))
  ext w
  simp only [LOWJFA.mem_language_iff, Language.mem_reverse, ROWJFA.mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    exact ⟨qf, hqf, (hsteps A.start qf w.reverse []).mpr (by simpa [ROWJFA.reverse] using hs)⟩
  · rintro ⟨qf, hqf, hs⟩
    exact ⟨qf, hqf, by simpa [ROWJFA.reverse] using (hsteps A.start qf w.reverse []).mp hs⟩

/-- Reversal duality between `ROWJ` and `LOWJ`. -/
theorem isROWJ_iff_reverse_isLOWJ {α : Type*} (L : Language α) :
    IsROWJ L ↔ IsLOWJ L.reverse := by
  rw [isROWJ_iff, isLOWJ_iff]
  constructor
  · rintro ⟨Q, hfin, A, rfl⟩
    exact ⟨Q, hfin, A.reverse, A.language_reverse⟩
  · rintro ⟨Q, hfin, A, hL⟩
    refine ⟨Q, hfin, A.reverse, ?_⟩
    have hrev : A.reverse.reverse = A := by
      ext
      · rfl
      · rfl
      · rename_i r
        rcases r with ⟨q, a, p⟩
        simp only [ROWJFA.reverse, LOWJFA.reverse, Set.mem_image]
        constructor
        · rintro ⟨⟨p', a', q'⟩, ⟨⟨q'', a'', p''⟩, hr, h1⟩, h2⟩
          simp only [Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨rfl, rfl, rfl⟩
          rcases h2 with ⟨rfl, rfl, rfl⟩
          exact hr
        · intro hr
          exact ⟨(p, a, q), ⟨(q, a, p), hr, rfl⟩, rfl⟩
    have h := A.reverse.language_reverse
    rw [hrev, hL] at h
    simpa [Language.reverse_reverse] using congr_arg Language.reverse h.symm

/-- Symmetric reversal duality between `LOWJ` and `ROWJ`. -/
theorem isLOWJ_iff_reverse_isROWJ {α : Type*} (L : Language α) :
    IsLOWJ L ↔ IsROWJ L.reverse := by
  rw [isROWJ_iff_reverse_isLOWJ, Language.reverse_reverse]

end Papers.arxiv_2106_02937

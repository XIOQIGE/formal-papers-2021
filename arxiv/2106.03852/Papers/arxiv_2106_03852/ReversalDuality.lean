module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Circular One-Way Jumping Finite Automata", arXiv:2106.03852,
   https://arxiv.org/abs/2106.03852. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03852.Defs
import Mathlib.Data.Finset.Image

/-!
# Reversal Duality and Single-Letter Embeddings

This module formalizes the reversal-duality theorems from Section 5 (``) and the
single-letter inclusions from Section 4 (``) for `arXiv:2106.03852`.

## Main results

- `GRCOWJFA.step_iff_reverse_step` and `GRCOWJFA.step_factored_iff_reverse_step`
  (Lemma 4, ``).
- `isGRCOWJ_reverse_iff`, `isGLCOWJ_reverse_iff`, `exists_GLCOWJ_eq_reverse`,
  `exists_GRCOWJ_eq_reverse` (Proposition 2).
- `mem_GRCOWJ_inter_GLCOWJ_reverse` (Corollary 1).
- `isGRLOWJ_reverse_iff`, `isGLLOWJ_reverse_iff` (Lemma 3).
- `isROWJ_reverse_iff`, `isLOWJ_reverse_iff`: reversal duality for `ROWJ` and `LOWJ`.
- `ROWJ_subset_GRCOWJ_inter_GRLOWJ` and `LOWJ_subset_GLCOWJ_inter_GLLOWJ` (Section 4).
-/

public section

namespace Papers.arxiv_2106_03852

universe u v w

/-! ### Reversal Duality for GRCOWJFA and GLCOWJFA (Proposition 2, Lemma 4, Corollary 1) -/

/-- Reverse a `GRCOWJFA` into a `GLCOWJFA` by replacing each rule `(p, w, q)` with `(q, w^R, p)`. -/
noncomputable def GRCOWJFA.reverse {α : Type u} {Q : Type v}
    (A : GRCOWJFA α Q) : GLCOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image JumpingRule.reverse
  nonempty_word := by
    classical
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    simpa only [JumpingRule.reverse_word, ne_eq, List.reverse_eq_nil_iff] using
      A.nonempty_word r' hr'
  deterministic := by
    classical
    intro p x q₁ q₂ h₁ h₂
    obtain ⟨r₁, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨r₂, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    cases r₁ with | mk l₁ w₁ t₁ =>
    cases r₂ with | mk l₂ w₂ t₂ =>
    simp only [JumpingRule.reverse_mk, JumpingRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.reverse_injective hw
    subst hw'
    exact A.deterministic _ _ t₁ t₂ hr₁ hr₂

/-- Reverse a `GLCOWJFA` into a `GRCOWJFA` by replacing each rule `(q, w, p)` with `(p, w^R, q)`. -/
noncomputable def GLCOWJFA.reverse {α : Type u} {Q : Type v}
    (A : GLCOWJFA α Q) : GRCOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image JumpingRule.reverse
  nonempty_word := by
    classical
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    simpa only [JumpingRule.reverse_word, ne_eq, List.reverse_eq_nil_iff] using
      A.nonempty_word r' hr'
  deterministic := by
    classical
    intro p x q₁ q₂ h₁ h₂
    obtain ⟨r₁, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨r₂, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    cases r₁ with | mk l₁ w₁ t₁ =>
    cases r₂ with | mk l₂ w₂ t₂ =>
    simp only [JumpingRule.reverse_mk, JumpingRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.reverse_injective hw
    subst hw'
    exact A.deterministic _ _ l₁ l₂ hr₁ hr₂

/-- The reversed `GRCOWJFA` has the same start state. -/
@[simp] theorem GRCOWJFA.reverse_start {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) :
    A.reverse.start = A.start := by cases A; rfl

/-- The reversed `GRCOWJFA` has the same accepting states. -/
@[simp] theorem GRCOWJFA.reverse_accept {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) :
    A.reverse.accept = A.accept := by cases A; rfl

/-- Rule membership in `GRCOWJFA.reverse`. -/
theorem GRCOWJFA.mem_reverse_rules_iff {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p q : Q} {x : List α} :
    JumpingRule.mk q x.reverse p ∈ A.reverse.rules ↔ JumpingRule.mk p x q ∈ A.rules := by
  classical
  simp only [GRCOWJFA.reverse, Finset.mem_image]
  constructor
  · rintro ⟨⟨p', x', q'⟩, hr, hEq⟩
    simp only [JumpingRule.reverse_mk, JumpingRule.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hx', rfl⟩
    have : x' = x := List.reverse_injective hx'
    subst this
    exact hr
  · intro hr
    exact ⟨⟨p, x, q⟩, hr, rfl⟩

private lemma GRCOWJFA.reverse_activeWords {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) (p : Q) :
    A.reverse.activeWords p = List.reverse '' A.activeWords p := by
  ext w
  rw [GLCOWJFA.mem_activeWords_iff]
  constructor
  · rintro ⟨q, hr⟩
    have hr' : JumpingRule.mk q w.reverse.reverse p ∈ A.reverse.rules := by
      simpa only [List.reverse_reverse] using hr
    refine ⟨w.reverse, ?_, List.reverse_reverse w⟩
    rw [GRCOWJFA.mem_activeWords_iff]
    exact ⟨q, (A.mem_reverse_rules_iff).mp hr'⟩
  · rintro ⟨w', hw', rfl⟩
    rw [GRCOWJFA.mem_activeWords_iff] at hw'
    obtain ⟨q, hr⟩ := hw'
    exact ⟨q, (A.mem_reverse_rules_iff).mpr hr⟩

/-- **Lemma 4 (``)**: One-step reversal equivalence between a `GRCOWJFA` `A` and its
reversed `GLCOWJFA` `A.reverse`: `p w₁ ∘learrowright_A q w₂ ↔ w₂^R q ∘learrowleft_{A^R} w₁^R p`. -/
theorem GRCOWJFA.step_iff_reverse_step {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p q : Q} {w₁ w₂ : List α} :
    A.Step (p, w₁) (q, w₂) ↔ A.reverse.Step (w₂.reverse, q) (w₁.reverse, p) := by
  constructor
  · intro h
    cases h with
    | @jump p q u x v hr hnear =>
      have hnear' : LeftNearest (A.reverse.activeWords p) u.reverse x.reverse := by
        rw [A.reverse_activeWords p]
        exact rightNearest_iff_leftNearest_reverse.mp hnear
      have hstep := GLCOWJFA.Step.jump (A := A.reverse) (v := v.reverse) (x := x.reverse)
        (u := u.reverse) ((A.mem_reverse_rules_iff).mpr hr) hnear'
      simpa only [List.reverse_append, List.append_assoc] using hstep
  · intro h
    generalize hc₁ : (w₂.reverse, q) = c₁ at h
    generalize hc₂ : (w₁.reverse, p) = c₂ at h
    cases h with
    | @jump p' q' v x u hr hnear =>
      rcases Prod.mk.inj hc₁ with ⟨hw₂, rfl⟩
      rcases Prod.mk.inj hc₂ with ⟨hw₁, rfl⟩
      have hw₁' : w₁ = u.reverse ++ x.reverse ++ v.reverse := by
        have := congrArg List.reverse hw₁
        simpa only [List.reverse_reverse, List.reverse_append, List.append_assoc] using this
      have hw₂' : w₂ = v.reverse ++ u.reverse := by
        have := congrArg List.reverse hw₂
        simpa only [List.reverse_reverse, List.reverse_append] using this
      have hr' : JumpingRule.mk p x.reverse q ∈ A.rules := by
        rw [← A.mem_reverse_rules_iff, List.reverse_reverse]
        exact hr
      have hnear' : RightNearest (A.activeWords p) u.reverse x.reverse := by
        rw [rightNearest_iff_leftNearest_reverse, List.reverse_reverse, List.reverse_reverse,
          ← A.reverse_activeWords p]
        exact hnear
      rw [hw₁', hw₂']
      exact GRCOWJFA.Step.jump hr' hnear'

/-- Exact factored form of **Lemma 4 (``)**:
`p x u y ∘learrowright_A q y x ↔ x^R y^R q ∘learrowleft_{A^R} y^R u^R x^R p`. -/
theorem GRCOWJFA.step_factored_iff_reverse_step {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p q : Q} {x u y : List α} :
    A.Step (p, x ++ u ++ y) (q, y ++ x) ↔
      A.reverse.Step (x.reverse ++ y.reverse, q) (y.reverse ++ u.reverse ++ x.reverse, p) := by
  simpa only [List.reverse_append, List.append_assoc] using
    A.step_iff_reverse_step (p := p) (q := q) (w₁ := x ++ u ++ y) (w₂ := y ++ x)

/-- Reversing a `GRCOWJFA` accepts the reversed language: `L_{GLC}(A^R) = (L_{GRC}(A))^R`. -/
theorem GRCOWJFA.accepts_reverse {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) :
    A.reverse.accepts = A.accepts.reverse := by
  have hfwd : ∀ c₁ c₂ : Q × List α, A.StepStar c₁ c₂ →
      A.reverse.StepStar (c₂.2.reverse, c₂.1) (c₁.2.reverse, c₁.1) := by
    intro c₁ c₂ hs
    induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      exact Relation.ReflTransGen.head (A.step_iff_reverse_step.mp hstep) ih
  have hbwd : ∀ c₁ c₂ : List α × Q, A.reverse.StepStar c₁ c₂ →
      A.StepStar (c₂.2, c₂.1.reverse) (c₁.2, c₁.1.reverse) := by
    intro c₁ c₂ hs
    induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      have hst : A.Step (c.2, c.1.reverse) (b.2, b.1.reverse) := by
        rw [A.step_iff_reverse_step, List.reverse_reverse, List.reverse_reverse]
        exact hstep
      exact Relation.ReflTransGen.head hst ih
  ext w
  rw [Language.mem_reverse, GRCOWJFA.mem_accepts_iff, GLCOWJFA.mem_accepts_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    have h' := hbwd _ _ hs
    simp only [List.reverse_nil, GRCOWJFA.reverse_start] at h'
    exact ⟨qf, hqf, h'⟩
  · rintro ⟨qf, hqf, hs⟩
    have h' := hfwd _ _ hs
    simp only [List.reverse_nil, List.reverse_reverse] at h'
    exact ⟨qf, hqf, h'⟩

/-- Reversing a `GLCOWJFA` twice recovers the original automaton. -/
theorem GLCOWJFA.reverse_reverse {α : Type u} {Q : Type v} (A : GLCOWJFA α Q) :
    A.reverse.reverse = A := by
  classical
  ext
  · rfl
  · rfl
  · simp only [GRCOWJFA.reverse, GLCOWJFA.reverse, Finset.image_image]
    have hcomp : JumpingRule.reverse ∘ JumpingRule.reverse =
        (id : JumpingRule α Q → JumpingRule α Q) := by
      funext r; exact JumpingRule.reverse_reverse r
    rw [hcomp, Finset.image_id]

/-- Reversing a `GLCOWJFA` accepts the reversed language: `L_{GRC}(A^R) = (L_{GLC}(A))^R`. -/
theorem GLCOWJFA.accepts_reverse {α : Type u} {Q : Type v} (A : GLCOWJFA α Q) :
    A.reverse.accepts = A.accepts.reverse := by
  have h := A.reverse.accepts_reverse
  rw [A.reverse_reverse] at h
  rw [h, Language.reverse_reverse]

/-- **Proposition 2 (equivalence form)**: `L^R ∈ GRCOWJ ↔ L ∈ GLCOWJ`. -/
theorem isGRCOWJ_reverse_iff {α : Type u} {L : Language α} :
    IsGRCOWJ L.reverse ↔ IsGLCOWJ L := by
  rw [isGRCOWJ_iff, isGLCOWJ_iff]
  constructor
  · rintro ⟨Q, hfin, A, hA⟩
    refine ⟨Q, hfin, A.reverse, ?_⟩
    rw [A.accepts_reverse, hA, Language.reverse_reverse]
  · rintro ⟨Q, hfin, A, hA⟩
    refine ⟨Q, hfin, A.reverse, ?_⟩
    rw [A.accepts_reverse, hA]

/-- **Proposition 2 (dual equivalence form)**: `L^R ∈ GLCOWJ ↔ L ∈ GRCOWJ`. -/
theorem isGLCOWJ_reverse_iff {α : Type u} {L : Language α} :
    IsGLCOWJ L.reverse ↔ IsGRCOWJ L := by
  simpa only [Language.reverse_reverse] using (isGRCOWJ_reverse_iff (L := L.reverse)).symm

/-- **Proposition 2 (forward existential statement)**: for `L₁ ∈ GRCOWJ`, there exists
`L₂ ∈ GLCOWJ` with `L₁^R = L₂`. -/
theorem exists_GLCOWJ_eq_reverse {α : Type u} {L₁ : Language α} (h : L₁ ∈ GRCOWJ α) :
    ∃ L₂ ∈ GLCOWJ α, L₁.reverse = L₂ :=
  ⟨L₁.reverse, mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp h)), rfl⟩

/-- **Proposition 2 (reverse existential statement)**: for `L₁ ∈ GLCOWJ`, there exists
`L₂ ∈ GRCOWJ` with `L₁^R = L₂`. -/
theorem exists_GRCOWJ_eq_reverse {α : Type u} {L₁ : Language α} (h : L₁ ∈ GLCOWJ α) :
    ∃ L₂ ∈ GRCOWJ α, L₁.reverse = L₂ :=
  ⟨L₁.reverse, mem_GRCOWJ.mpr (isGRCOWJ_reverse_iff.mpr (mem_GLCOWJ.mp h)), rfl⟩

/-- **Corollary 1**: If `L ∈ GRCOWJ ∩ GLCOWJ`, then `L^R ∈ GRCOWJ ∩ GLCOWJ`. -/
theorem mem_GRCOWJ_inter_GLCOWJ_reverse {α : Type u} {L : Language α}
    (h : L ∈ GRCOWJ α ∩ GLCOWJ α) :
    L.reverse ∈ GRCOWJ α ∩ GLCOWJ α :=
  ⟨mem_GRCOWJ.mpr (isGRCOWJ_reverse_iff.mpr (mem_GLCOWJ.mp h.2)),
   mem_GLCOWJ.mpr (isGLCOWJ_reverse_iff.mpr (mem_GRCOWJ.mp h.1))⟩

/-! ### Reversal Duality for GRLOWJFA/GLLOWJFA (Lemma 3) and ROWJFA/LOWJFA -/

/-- Reverse a `GRLOWJFA` into a `GLLOWJFA`. -/
noncomputable def GRLOWJFA.reverse {α : Type u} {Q : Type v}
    (A : GRLOWJFA α Q) : GLLOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image JumpingRule.reverse
  nonempty_word := by
    classical
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    simpa only [JumpingRule.reverse_word, ne_eq, List.reverse_eq_nil_iff] using
      A.nonempty_word r' hr'
  deterministic := by
    classical
    intro p x q₁ q₂ h₁ h₂
    obtain ⟨r₁, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨r₂, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    cases r₁ with | mk l₁ w₁ t₁ =>
    cases r₂ with | mk l₂ w₂ t₂ =>
    simp only [JumpingRule.reverse_mk, JumpingRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.reverse_injective hw
    subst hw'
    exact A.deterministic _ _ t₁ t₂ hr₁ hr₂

/-- Reverse a `GLLOWJFA` into a `GRLOWJFA`. -/
noncomputable def GLLOWJFA.reverse {α : Type u} {Q : Type v}
    (A : GLLOWJFA α Q) : GRLOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image JumpingRule.reverse
  nonempty_word := by
    classical
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    simpa only [JumpingRule.reverse_word, ne_eq, List.reverse_eq_nil_iff] using
      A.nonempty_word r' hr'
  deterministic := by
    classical
    intro p x q₁ q₂ h₁ h₂
    obtain ⟨r₁, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨r₂, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    cases r₁ with | mk l₁ w₁ t₁ =>
    cases r₂ with | mk l₂ w₂ t₂ =>
    simp only [JumpingRule.reverse_mk, JumpingRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.reverse_injective hw
    subst hw'
    exact A.deterministic _ _ l₁ l₂ hr₁ hr₂

/-- The reversed `GRLOWJFA` has the same start state. -/
@[simp] theorem GRLOWJFA.reverse_start {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) :
    A.reverse.start = A.start := by cases A; rfl

/-- The reversed `GRLOWJFA` has the same accepting states. -/
@[simp] theorem GRLOWJFA.reverse_accept {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) :
    A.reverse.accept = A.accept := by cases A; rfl

/-- Rule membership in `GRLOWJFA.reverse`. -/
theorem GRLOWJFA.mem_reverse_rules_iff {α : Type u} {Q : Type v} (A : GRLOWJFA α Q)
    {p q : Q} {x : List α} :
    JumpingRule.mk q x.reverse p ∈ A.reverse.rules ↔ JumpingRule.mk p x q ∈ A.rules := by
  classical
  simp only [GRLOWJFA.reverse, Finset.mem_image]
  constructor
  · rintro ⟨⟨p', x', q'⟩, hr, hEq⟩
    simp only [JumpingRule.reverse_mk, JumpingRule.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hx', rfl⟩
    have : x' = x := List.reverse_injective hx'
    subst this
    exact hr
  · intro hr
    exact ⟨⟨p, x, q⟩, hr, rfl⟩

private lemma GRLOWJFA.reverse_activeWords {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) (p : Q) :
    A.reverse.activeWords p = List.reverse '' A.activeWords p := by
  ext w
  rw [GLLOWJFA.mem_activeWords_iff]
  constructor
  · rintro ⟨q, hr⟩
    have hr' : JumpingRule.mk q w.reverse.reverse p ∈ A.reverse.rules := by
      simpa only [List.reverse_reverse] using hr
    refine ⟨w.reverse, ?_, List.reverse_reverse w⟩
    rw [GRLOWJFA.mem_activeWords_iff]
    exact ⟨q, (A.mem_reverse_rules_iff).mp hr'⟩
  · rintro ⟨w', hw', rfl⟩
    rw [GRLOWJFA.mem_activeWords_iff] at hw'
    obtain ⟨q, hr⟩ := hw'
    exact ⟨q, (A.mem_reverse_rules_iff).mpr hr⟩

/-- One-step reversal equivalence between a `GRLOWJFA` `A` and its reversed `GLLOWJFA`. -/
theorem GRLOWJFA.step_iff_reverse_step {α : Type u} {Q : Type v} (A : GRLOWJFA α Q)
    {l₁ r₁ l₂ r₂ : List α} {p q : Q} :
    A.Step (l₁, p, r₁) (l₂, q, r₂) ↔
      A.reverse.Step (r₂.reverse, q, l₂.reverse) (r₁.reverse, p, l₁.reverse) := by
  constructor
  · intro h
    cases h with
    | delete hr hnear =>
      rename_i u x
      have hnear' : LeftNearest (A.reverse.activeWords p) u.reverse x.reverse := by
        rw [A.reverse_activeWords p]
        exact rightNearest_iff_leftNearest_reverse.mp hnear
      have hstep := GLLOWJFA.Step.delete (A := A.reverse) (v := r₂.reverse) (x := x.reverse)
        (u := u.reverse) (t := l₁.reverse) ((A.mem_reverse_rules_iff).mpr hr) hnear'
      simpa only [List.reverse_append, List.append_assoc] using hstep
    | wrap hx hno =>
      have hno' : ∀ w ∈ A.reverse.activeWords p, ¬ w <:+: r₁.reverse := by
        rw [A.reverse_activeWords p]
        rintro w ⟨w', hw', rfl⟩ hinf
        exact hno w' hw' (by simpa only [List.reverse_reverse] using hinf.reverse)
      have hstep := GLLOWJFA.Step.wrap (A := A.reverse) (x := l₁.reverse) (y := r₁.reverse)
        (by simpa only [ne_eq, List.reverse_eq_nil_iff] using hx) hno'
      simpa only [List.reverse_nil, List.reverse_append] using hstep
  · intro h
    generalize hc₁ : (r₂.reverse, q, l₂.reverse) = c₁ at h
    generalize hc₂ : (r₁.reverse, p, l₁.reverse) = c₂ at h
    cases h with
    | @delete p' q' v x u t hr hnear =>
      rcases Prod.mk.inj hc₁ with ⟨hr₂, hq₁⟩
      rcases Prod.mk.inj hq₁ with ⟨rfl, hl₂⟩
      rcases Prod.mk.inj hc₂ with ⟨hr₁, hp₁⟩
      rcases Prod.mk.inj hp₁ with ⟨rfl, hl₁⟩
      have hl₁' : l₁ = t.reverse := by
        have := congrArg List.reverse hl₁; simpa only [List.reverse_reverse] using this
      have hl₂' : l₂ = t.reverse ++ u.reverse := by
        have := congrArg List.reverse hl₂
        simpa only [List.reverse_reverse, List.reverse_append] using this
      have hr₁' : r₁ = u.reverse ++ x.reverse ++ v.reverse := by
        have := congrArg List.reverse hr₁
        simpa only [List.reverse_reverse, List.reverse_append, List.append_assoc] using this
      have hr₂' : r₂ = v.reverse := by
        have := congrArg List.reverse hr₂; simpa only [List.reverse_reverse] using this
      have hr' : JumpingRule.mk p x.reverse q ∈ A.rules := by
        rw [← A.mem_reverse_rules_iff, List.reverse_reverse]; exact hr
      have hnear' : RightNearest (A.activeWords p) u.reverse x.reverse := by
        rw [rightNearest_iff_leftNearest_reverse, List.reverse_reverse, List.reverse_reverse,
          ← A.reverse_activeWords p]
        exact hnear
      rw [hl₁', hl₂', hr₁', hr₂']
      exact GRLOWJFA.Step.delete hr' hnear'
    | @wrap p' x y hx hno =>
      rcases Prod.mk.inj hc₁ with ⟨hr₂, hq₁⟩
      rcases Prod.mk.inj hq₁ with ⟨rfl, hl₂⟩
      rcases Prod.mk.inj hc₂ with ⟨hr₁, hp₁⟩
      rcases Prod.mk.inj hp₁ with ⟨rfl, hl₁⟩
      have hl₁' : l₁ = x.reverse := by
        have := congrArg List.reverse hl₁; simpa only [List.reverse_reverse] using this
      have hl₂' : l₂ = [] := by
        have := congrArg List.reverse hl₂
        simpa only [List.reverse_reverse, List.reverse_nil] using this
      have hr₁' : r₁ = y.reverse := by
        have := congrArg List.reverse hr₁; simpa only [List.reverse_reverse] using this
      have hr₂' : r₂ = x.reverse ++ y.reverse := by
        have := congrArg List.reverse hr₂
        simpa only [List.reverse_reverse, List.reverse_append] using this
      have hno' : ∀ w ∈ A.activeWords p, ¬ w <:+: y.reverse := by
        intro w hw hinf
        apply hno w.reverse
        · rw [A.reverse_activeWords p]; exact ⟨w, hw, rfl⟩
        · simpa only [List.reverse_reverse] using hinf.reverse
      rw [hl₁', hl₂', hr₁', hr₂']
      exact GRLOWJFA.Step.wrap (by simpa only [ne_eq, List.reverse_eq_nil_iff] using hx) hno'

/-- Reversing a `GRLOWJFA` accepts the reversed language. -/
theorem GRLOWJFA.accepts_reverse {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) :
    A.reverse.accepts = A.accepts.reverse := by
  have hfwd : ∀ c₁ c₂ : List α × Q × List α, A.StepStar c₁ c₂ →
      A.reverse.StepStar (c₂.2.2.reverse, c₂.2.1, c₂.1.reverse)
        (c₁.2.2.reverse, c₁.2.1, c₁.1.reverse) := by
    intro c₁ c₂ hs
    induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      exact Relation.ReflTransGen.head (A.step_iff_reverse_step.mp hstep) ih
  have hbwd : ∀ c₁ c₂ : List α × Q × List α, A.reverse.StepStar c₁ c₂ →
      A.StepStar (c₂.2.2.reverse, c₂.2.1, c₂.1.reverse)
        (c₁.2.2.reverse, c₁.2.1, c₁.1.reverse) := by
    intro c₁ c₂ hs
    induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      have hst : A.Step (c.2.2.reverse, c.2.1, c.1.reverse)
          (b.2.2.reverse, b.2.1, b.1.reverse) := by
        rw [A.step_iff_reverse_step, List.reverse_reverse, List.reverse_reverse,
          List.reverse_reverse, List.reverse_reverse]
        exact hstep
      exact Relation.ReflTransGen.head hst ih
  ext w
  rw [Language.mem_reverse, GRLOWJFA.mem_accepts_iff, GLLOWJFA.mem_accepts_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    have h' := hbwd _ _ hs
    simp only [List.reverse_nil, GRLOWJFA.reverse_start] at h'
    exact ⟨qf, hqf, h'⟩
  · rintro ⟨qf, hqf, hs⟩
    have h' := hfwd _ _ hs
    simp only [List.reverse_nil, List.reverse_reverse] at h'
    exact ⟨qf, hqf, h'⟩

/-- Reversing a `GLLOWJFA` twice recovers the original automaton. -/
theorem GLLOWJFA.reverse_reverse {α : Type u} {Q : Type v} (A : GLLOWJFA α Q) :
    A.reverse.reverse = A := by
  classical
  ext
  · rfl
  · rfl
  · simp only [GRLOWJFA.reverse, GLLOWJFA.reverse, Finset.image_image]
    have hcomp : JumpingRule.reverse ∘ JumpingRule.reverse =
        (id : JumpingRule α Q → JumpingRule α Q) := by
      funext r; exact JumpingRule.reverse_reverse r
    rw [hcomp, Finset.image_id]

/-- Reversing a `GLLOWJFA` accepts the reversed language. -/
theorem GLLOWJFA.accepts_reverse {α : Type u} {Q : Type v} (A : GLLOWJFA α Q) :
    A.reverse.accepts = A.accepts.reverse := by
  have h := A.reverse.accepts_reverse
  rw [A.reverse_reverse] at h
  rw [h, Language.reverse_reverse]

/-- **Lemma 3 (Section 5)**: `L^R ∈ GRLOWJ ↔ L ∈ GLLOWJ`. -/
theorem isGRLOWJ_reverse_iff {α : Type u} {L : Language α} :
    IsGRLOWJ L.reverse ↔ IsGLLOWJ L := by
  rw [isGRLOWJ_iff, isGLLOWJ_iff]
  constructor
  · rintro ⟨Q, hfin, A, hA⟩
    refine ⟨Q, hfin, A.reverse, ?_⟩
    rw [A.accepts_reverse, hA, Language.reverse_reverse]
  · rintro ⟨Q, hfin, A, hA⟩
    refine ⟨Q, hfin, A.reverse, ?_⟩
    rw [A.accepts_reverse, hA]

/-- **Lemma 3 (dual form)**: `L^R ∈ GLLOWJ ↔ L ∈ GRLOWJ`. -/
theorem isGLLOWJ_reverse_iff {α : Type u} {L : Language α} :
    IsGLLOWJ L.reverse ↔ IsGRLOWJ L := by
  simpa only [Language.reverse_reverse] using (isGRLOWJ_reverse_iff (L := L.reverse)).symm

/-- Reverse a `ROWJFA` into a `LOWJFA`. -/
noncomputable def ROWJFA.reverse {α : Type u} {Q : Type v}
    (A : ROWJFA α Q) : LOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image LetterRule.reverse
  deterministic := by
    classical
    intro p a q₁ q₂ h₁ h₂
    obtain ⟨⟨l₁, a₁, t₁⟩, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨l₂, a₂, t₂⟩, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    simp only [LetterRule.reverse_mk, LetterRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, rfl, rfl⟩
    exact A.deterministic _ _ t₁ t₂ hr₁ hr₂

/-- Reverse a `LOWJFA` into a `ROWJFA`. -/
noncomputable def LOWJFA.reverse {α : Type u} {Q : Type v}
    (A : LOWJFA α Q) : ROWJFA α Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image LetterRule.reverse
  deterministic := by
    classical
    intro p a q₁ q₂ h₁ h₂
    obtain ⟨⟨l₁, a₁, t₁⟩, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨l₂, a₂, t₂⟩, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    simp only [LetterRule.reverse_mk, LetterRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, rfl, rfl⟩
    exact A.deterministic _ _ l₁ l₂ hr₁ hr₂

/-- The reversed `ROWJFA` has the same start state. -/
@[simp] theorem ROWJFA.reverse_start {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.reverse.start = A.start := by cases A; rfl

/-- The reversed `ROWJFA` has the same accepting states. -/
@[simp] theorem ROWJFA.reverse_accept {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.reverse.accept = A.accept := by cases A; rfl

private lemma ROWJFA.mem_reverse_rules_iff {α : Type u} {Q : Type v} (A : ROWJFA α Q)
    {p q : Q} {a : α} :
    LetterRule.mk q a p ∈ A.reverse.rules ↔ LetterRule.mk p a q ∈ A.rules := by
  classical
  simp only [ROWJFA.reverse, Finset.mem_image]
  constructor
  · rintro ⟨⟨p', a', q'⟩, hr, hEq⟩
    simp only [LetterRule.reverse_mk, LetterRule.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact hr
  · intro hr
    exact ⟨⟨p, a, q⟩, hr, rfl⟩

/-- Reversing a `ROWJFA` accepts the reversed language. -/
theorem ROWJFA.accepts_reverse {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.reverse.accepts = A.accepts.reverse := by
  have hact : ∀ p : Q, A.reverse.activeLetters p = A.activeLetters p := by
    intro p; ext b
    simp only [ROWJFA.mem_activeLetters_iff, LOWJFA.mem_activeLetters_iff,
      A.mem_reverse_rules_iff]
  have hstep : ∀ {p q : Q} {w₁ w₂ : List α},
      A.Step (p, w₁) (q, w₂) ↔ A.reverse.Step (w₂.reverse, q) (w₁.reverse, p) := by
    intro p q w₁ w₂
    constructor
    · intro h
      cases h with
      | @jump p q a x y hr hs =>
        have hst := LOWJFA.Step.jump (A := A.reverse) (x := x.reverse) (y := y.reverse)
          ((A.mem_reverse_rules_iff).mpr hr)
          (fun b hb => by rw [hact p]; exact hs b (List.mem_reverse.mp hb))
        simpa only [List.reverse_append, List.reverse_singleton, List.append_assoc] using hst
    · intro h
      generalize hc₁ : (w₂.reverse, q) = c₁ at h
      generalize hc₂ : (w₁.reverse, p) = c₂ at h
      cases h with
      | @jump p' q' a x y hr hs =>
        rcases Prod.mk.inj hc₁ with ⟨hw₂, rfl⟩
        rcases Prod.mk.inj hc₂ with ⟨hw₁, rfl⟩
        have hw₁' : w₁ = x.reverse ++ [a] ++ y.reverse := by
          have := congrArg List.reverse hw₁
          simpa only [List.reverse_reverse, List.reverse_append, List.reverse_singleton,
            List.append_assoc] using this
        have hw₂' : w₂ = y.reverse ++ x.reverse := by
          have := congrArg List.reverse hw₂
          simpa only [List.reverse_reverse, List.reverse_append] using this
        rw [hw₁', hw₂']
        exact ROWJFA.Step.jump ((A.mem_reverse_rules_iff).mp hr)
          (fun b hb => by rw [← hact p]; exact hs b (List.mem_reverse.mp hb))
  have hfwd : ∀ c₁ c₂ : Q × List α, A.StepStar c₁ c₂ →
      A.reverse.StepStar (c₂.2.reverse, c₂.1) (c₁.2.reverse, c₁.1) := by
    intro c₁ c₂ hs
    induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hst ih => exact Relation.ReflTransGen.head (hstep.mp hst) ih
  have hbwd : ∀ c₁ c₂ : List α × Q, A.reverse.StepStar c₁ c₂ →
      A.StepStar (c₂.2, c₂.1.reverse) (c₁.2, c₁.1.reverse) := by
    intro c₁ c₂ hs
    induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hst ih =>
      have h' : A.Step (c.2, c.1.reverse) (b.2, b.1.reverse) := by
        rw [hstep, List.reverse_reverse, List.reverse_reverse]; exact hst
      exact Relation.ReflTransGen.head h' ih
  ext w
  rw [Language.mem_reverse, ROWJFA.mem_accepts_iff, LOWJFA.mem_accepts_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    have h' := hbwd _ _ hs
    simp only [List.reverse_nil, ROWJFA.reverse_start] at h'
    exact ⟨qf, hqf, h'⟩
  · rintro ⟨qf, hqf, hs⟩
    have h' := hfwd _ _ hs
    simp only [List.reverse_nil, List.reverse_reverse] at h'
    exact ⟨qf, hqf, h'⟩

/-- Reversing a `LOWJFA` twice recovers the original automaton. -/
theorem LOWJFA.reverse_reverse {α : Type u} {Q : Type v} (A : LOWJFA α Q) :
    A.reverse.reverse = A := by
  classical
  ext
  · rfl
  · rfl
  · simp only [ROWJFA.reverse, LOWJFA.reverse, Finset.image_image]
    have hcomp : LetterRule.reverse ∘ LetterRule.reverse =
        (id : LetterRule α Q → LetterRule α Q) := by
      funext r; exact LetterRule.reverse_reverse r
    rw [hcomp, Finset.image_id]

/-- Reversal equivalence `L^R ∈ ROWJ ↔ L ∈ LOWJ`. -/
theorem isROWJ_reverse_iff {α : Type u} {L : Language α} :
    IsROWJ L.reverse ↔ IsLOWJ L := by
  rw [isROWJ_iff, isLOWJ_iff]
  constructor
  · rintro ⟨Q, hfin, A, hA⟩
    refine ⟨Q, hfin, A.reverse, ?_⟩
    rw [A.accepts_reverse, hA, Language.reverse_reverse]
  · rintro ⟨Q, hfin, A, hA⟩
    refine ⟨Q, hfin, A.reverse, ?_⟩
    have h := A.reverse.accepts_reverse
    rw [A.reverse_reverse] at h
    rw [← hA, h, Language.reverse_reverse]

/-- Reversal equivalence `L^R ∈ LOWJ ↔ L ∈ ROWJ`. -/
theorem isLOWJ_reverse_iff {α : Type u} {L : Language α} :
    IsLOWJ L.reverse ↔ IsROWJ L := by
  simpa only [Language.reverse_reverse] using (isROWJ_reverse_iff (L := L.reverse)).symm

/-! ### Single-Letter Embeddings: ROWJ ⊆ GRCOWJ ∩ GRLOWJ and LOWJ ⊆ GLCOWJ ∩ GLLOWJ -/

/-- View a `ROWJFA` as a `GRCOWJFA` whose rules all have length `1`. -/
noncomputable def ROWJFA.toGRCOWJFA {α : Type u} {Q : Type v}
    (A : ROWJFA α Q) : GRCOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image fun r => JumpingRule.mk r.left [r.letter] r.right
  nonempty_word := by
    classical
    intro r hr
    obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hr
    simp
  deterministic := by
    classical
    intro p x q₁ q₂ h₁ h₂
    obtain ⟨⟨p₁, a₁, q₁'⟩, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨p₂, a₂, q₂'⟩, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    simp only [JumpingRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, ha, rfl⟩
    simp only [List.cons.injEq, and_true] at ha
    subst ha
    exact A.deterministic _ _ q₁' q₂' hr₁ hr₂

private lemma singleton_infix_iff {α : Type*} {a : α} {u : List α} : [a] <:+: u ↔ a ∈ u := by
  constructor
  · rintro ⟨s, t, rfl⟩; simp
  · intro h; obtain ⟨s, t, rfl⟩ := List.append_of_mem h; exact ⟨s, t, by simp⟩

/-- The embedded `GRCOWJFA` has the same start state. -/
@[simp] theorem ROWJFA.toGRCOWJFA_start {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.toGRCOWJFA.start = A.start := by cases A; rfl

/-- The embedded `GRCOWJFA` has the same accepting states. -/
@[simp] theorem ROWJFA.toGRCOWJFA_accept {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.toGRCOWJFA.accept = A.accept := by cases A; rfl

/-- A `ROWJFA` and its embedded `GRCOWJFA` accept the exact same language. -/
theorem ROWJFA.accepts_toGRCOWJFA {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.toGRCOWJFA.accepts = A.accepts := by
  classical
  have hrule_iff : ∀ p x q, JumpingRule.mk p x q ∈ A.toGRCOWJFA.rules ↔
      ∃ a : α, x = [a] ∧ LetterRule.mk p a q ∈ A.rules := by
    intro p x q
    simp only [ROWJFA.toGRCOWJFA, Finset.mem_image]
    constructor
    · rintro ⟨⟨p', a, q'⟩, hr, hEq⟩
      simp only [JumpingRule.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact ⟨a, rfl, hr⟩
    · rintro ⟨a, rfl, hr⟩
      exact ⟨⟨p, a, q⟩, hr, rfl⟩
  have hstep_iff : ∀ c₁ c₂ : Q × List α, A.toGRCOWJFA.Step c₁ c₂ ↔ A.Step c₁ c₂ := by
    intro c₁ c₂
    constructor
    · intro h
      cases h with
      | @jump p q u x v hr hnear =>
        obtain ⟨a, rfl, hr'⟩ := (hrule_iff p x q).mp hr
        apply ROWJFA.Step.jump hr'
        intro b hb hact
        rw [ROWJFA.mem_activeLetters_iff] at hact
        obtain ⟨q', hrb⟩ := hact
        apply (rightNearest_iff.mp hnear).1 [b]
        · rw [GRCOWJFA.mem_activeWords_iff]
          exact ⟨q', (hrule_iff p [b] q').mpr ⟨b, rfl, hrb⟩⟩
        · exact singleton_infix_iff.mpr hb
    · intro h
      cases h with
      | @jump p q a u v hr hs =>
        apply GRCOWJFA.Step.jump ((hrule_iff p [a] q).mpr ⟨a, rfl, hr⟩)
        rw [rightNearest_singleton_iff]
        intro w hw hinf
        rw [GRCOWJFA.mem_activeWords_iff] at hw
        obtain ⟨q', hr'⟩ := hw
        obtain ⟨b, rfl, hrb⟩ := (hrule_iff p w q').mp hr'
        exact hs b (singleton_infix_iff.mp hinf) ((A.mem_activeLetters_iff).mpr ⟨q', hrb⟩)
  have hstar_iff : ∀ c₁ c₂ : Q × List α, A.toGRCOWJFA.StepStar c₁ c₂ ↔ A.StepStar c₁ c₂ := by
    intro c₁ c₂
    constructor
    · intro hs
      induction hs with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact ih.tail ((hstep_iff _ _).mp hst)
    · intro hs
      induction hs with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact ih.tail ((hstep_iff _ _).mpr hst)
  ext w
  simp only [GRCOWJFA.mem_accepts_iff, ROWJFA.mem_accepts_iff, hstar_iff,
    ROWJFA.toGRCOWJFA_start, ROWJFA.toGRCOWJFA_accept]

/-- View a `ROWJFA` as a `GRLOWJFA` whose rules all have length `1`. -/
noncomputable def ROWJFA.toGRLOWJFA {α : Type u} {Q : Type v}
    (A : ROWJFA α Q) : GRLOWJFA α Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image fun r => JumpingRule.mk r.left [r.letter] r.right
  nonempty_word := by
    classical
    intro r hr
    obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hr
    simp
  deterministic := by
    classical
    intro p x q₁ q₂ h₁ h₂
    obtain ⟨⟨p₁, a₁, q₁'⟩, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨p₂, a₂, q₂'⟩, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    simp only [JumpingRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, ha, rfl⟩
    simp only [List.cons.injEq, and_true] at ha
    subst ha
    exact A.deterministic _ _ q₁' q₂' hr₁ hr₂

/-- The embedded `GRLOWJFA` has the same start state. -/
@[simp] theorem ROWJFA.toGRLOWJFA_start {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.toGRLOWJFA.start = A.start := by cases A; rfl

/-- The embedded `GRLOWJFA` has the same accepting states. -/
@[simp] theorem ROWJFA.toGRLOWJFA_accept {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.toGRLOWJFA.accept = A.accept := by cases A; rfl

/-- A `ROWJFA` and its embedded `GRLOWJFA` accept the exact same language. -/
theorem ROWJFA.accepts_toGRLOWJFA {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    A.toGRLOWJFA.accepts = A.accepts := by
  classical
  have hrule_iff : ∀ p x q, JumpingRule.mk p x q ∈ A.toGRLOWJFA.rules ↔
      ∃ a : α, x = [a] ∧ LetterRule.mk p a q ∈ A.rules := by
    intro p x q
    simp only [ROWJFA.toGRLOWJFA, Finset.mem_image]
    constructor
    · rintro ⟨⟨p', a, q'⟩, hr, hEq⟩
      simp only [JumpingRule.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact ⟨a, rfl, hr⟩
    · rintro ⟨a, rfl, hr⟩
      exact ⟨⟨p, a, q⟩, hr, rfl⟩
  have hno_iff : ∀ p y, (∀ w ∈ A.toGRLOWJFA.activeWords p, ¬ w <:+: y) ↔
      ∀ b ∈ y, b ∉ A.activeLetters p := by
    intro p y
    constructor
    · intro h b hb hact
      rw [ROWJFA.mem_activeLetters_iff] at hact
      obtain ⟨q, hrb⟩ := hact
      exact h [b] ((A.toGRLOWJFA.mem_activeWords_iff).mpr
        ⟨q, (hrule_iff p [b] q).mpr ⟨b, rfl, hrb⟩⟩) (singleton_infix_iff.mpr hb)
    · intro h w hw hinf
      rw [GRLOWJFA.mem_activeWords_iff] at hw
      obtain ⟨q, hrw⟩ := hw
      obtain ⟨b, rfl, hrb⟩ := (hrule_iff p w q).mp hrw
      exact h b (singleton_infix_iff.mp hinf) ((A.mem_activeLetters_iff).mpr ⟨q, hrb⟩)
  have hbwd : ∀ c₁ c₂ : List α × Q × List α, A.toGRLOWJFA.StepStar c₁ c₂ →
      ∀ qf : Q, c₂ = ([], qf, []) → A.StepStar (c₁.2.1, c₁.2.2 ++ c₁.1) (qf, []) := by
    intro c₁ c₂ hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro qf hEq
      subst hEq
      exact Relation.ReflTransGen.refl
    | @head c₁ c₂ hstep hrest ih =>
      intro qf hEq
      have ih' := ih qf hEq
      cases hstep with
      | @delete p q t u x v hr hnear =>
        obtain ⟨a, rfl, hr'⟩ := (hrule_iff p x q).mp hr
        have hskip : ∀ b ∈ u, b ∉ A.activeLetters p :=
          (hno_iff p u).mp (rightNearest_iff.mp hnear).1
        have hst : A.Step (p, u ++ [a] ++ (v ++ t)) (q, (v ++ t) ++ u) :=
          ROWJFA.Step.jump hr' hskip
        simp only [List.append_assoc] at hst ih' ⊢
        exact Relation.ReflTransGen.head hst ih'
      | @wrap p x y hx hno =>
        have hskip_y : ∀ b ∈ y, b ∉ A.activeLetters p := (hno_iff p y).mp hno
        simp only [List.append_nil] at ih'
        generalize hc0 : (p, x ++ y) = c₀ at ih'
        cases ih' using Relation.ReflTransGen.head_induction_on with
        | refl =>
          rcases Prod.mk.inj hc0 with ⟨_, hnil⟩
          have : x = [] := (List.append_eq_nil_iff.mp hnil).1
          exact absurd this hx
        | @head _ c' hstep_xy hrest_xy =>
          rw [← hc0] at hstep_xy
          generalize hc_xy : (p, x ++ y) = c_xy at hstep_xy
          cases hstep_xy with
          | @jump p' q a u v hr' hskip_u =>
            rcases Prod.mk.inj hc_xy with ⟨rfl, heq_xy⟩
            have ha_act : a ∈ A.activeLetters p := (A.mem_activeLetters_iff).mpr ⟨q, hr'⟩
            have hu_lt : u.length < x.length := by
              by_contra hge
              push Not at hge
              have ha_in_y : a ∈ y := by
                have hget : (u ++ [a] ++ v)[u.length]? = (x ++ y)[u.length]? := by rw [heq_xy]
                have hl : (u ++ [a] ++ v)[u.length]? = some a := by
                  rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
                  simp
                rw [hl, List.getElem?_append_right hge] at hget
                have hlen : u.length - x.length < y.length := by
                  have := congrArg List.length heq_xy
                  simp only [List.length_append, List.length_singleton] at this
                  omega
                rw [List.getElem?_eq_getElem hlen] at hget
                cases hget
                exact List.getElem_mem hlen
              exact hskip_y a ha_in_y ha_act
            let x₂ := x.drop (u.length + 1)
            have hx_eq : x = u ++ [a] ++ x₂ := by
              have htake : x.take (u.length + 1) = u ++ [a] := by
                have h1 : (u ++ [a] ++ v).take (u.length + 1) = (x ++ y).take (u.length + 1) :=
                  congrArg (List.take (u.length + 1)) heq_xy.symm
                rw [List.take_left' (by simp), List.take_append_of_le_length (by omega)] at h1
                exact h1.symm
              simpa only [x₂, htake] using (List.take_append_drop (u.length + 1) x).symm
            have hv_eq : v = x₂ ++ y := by
              have h1 : (u ++ [a] ++ v).drop (u.length + 1) = (x ++ y).drop (u.length + 1) :=
                congrArg (List.drop (u.length + 1)) heq_xy.symm
              rw [List.drop_left' (by simp), List.drop_append_of_le_length (by omega)] at h1
              exact h1
            have hst_yx : A.Step (p, (y ++ u) ++ [a] ++ x₂) (q, x₂ ++ (y ++ u)) := by
              apply ROWJFA.Step.jump hr'
              intro b hb
              rcases List.mem_append.mp hb with hby | hbu
              · exact hskip_y b hby
              · exact hskip_u b hbu
            have hst_eq : (y ++ u) ++ [a] ++ x₂ = y ++ x := by
              rw [hx_eq]; simp only [List.append_assoc]
            have hdst_eq : x₂ ++ (y ++ u) = v ++ u := by
              rw [hv_eq]; simp only [List.append_assoc]
            rw [hst_eq, hdst_eq] at hst_yx
            exact Relation.ReflTransGen.head hst_yx hrest_xy
  have hfwd : ∀ (c₁ c₂ : Q × List α), A.StepStar c₁ c₂ →
      ∀ qf : Q, c₂ = (qf, []) →
        ∀ l r : List α, c₁.2 = r ++ l → A.toGRLOWJFA.StepStar (l, c₁.1, r) ([], qf, []) := by
    intro c₁ c₂ hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro qf hEq l r hrl
      rcases Prod.mk.inj hEq with ⟨rfl, hnil⟩
      rw [hnil] at hrl
      have hr : r = [] := (List.append_eq_nil_iff.mp hrl.symm).1
      have hl : l = [] := (List.append_eq_nil_iff.mp hrl.symm).2
      subst hr; subst hl
      exact Relation.ReflTransGen.refl
    | @head c₁ c₂ hstep hrest ih =>
      intro qf hEq l r hrl
      cases hstep with
      | @jump p q a u v hr' hskip =>
        by_cases hlt : u.length < r.length
        · let r₂ := r.drop (u.length + 1)
          have hr_eq : r = u ++ [a] ++ r₂ := by
            have h1 := congrArg (List.take (u.length + 1)) hrl
            rw [List.take_left' (by simp), List.take_append_of_le_length (by omega)] at h1
            simpa only [r₂, h1] using (List.take_append_drop (u.length + 1) r).symm
          have hv_eq : v = r₂ ++ l := by
            have h1 := congrArg (List.drop (u.length + 1)) hrl
            rw [List.drop_left' (by simp), List.drop_append_of_le_length (by omega)] at h1
            exact h1
          have hdel : A.toGRLOWJFA.Step (l, p, r) (l ++ u, q, r₂) := by
            rw [hr_eq]
            apply GRLOWJFA.Step.delete ((hrule_iff p [a] q).mpr ⟨a, rfl, hr'⟩)
            rw [rightNearest_singleton_iff]
            exact (hno_iff p u).mpr hskip
          have hih := ih qf hEq (l ++ u) r₂ (by rw [hv_eq]; simp only [List.append_assoc])
          exact Relation.ReflTransGen.head hdel hih
        · push Not at hlt
          let u₂ := u.drop r.length
          have hu_eq : u = r ++ u₂ := by
            have h1 := congrArg (List.take r.length) hrl
            rw [List.take_left] at h1
            rw [List.append_assoc, List.take_append_of_le_length hlt] at h1
            simpa only [u₂, h1] using (List.take_append_drop r.length u).symm
          have hl_eq : l = u₂ ++ [a] ++ v := by
            have h1 := congrArg (List.drop r.length) hrl
            rw [List.drop_left] at h1
            rw [List.append_assoc, List.drop_append_of_le_length hlt] at h1
            simpa only [u₂, List.append_assoc] using h1.symm
          have hl_ne : l ≠ [] := by rw [hl_eq]; simp
          have hskip_r : ∀ b ∈ r, b ∉ A.activeLetters p := by
            intro b hb
            exact hskip b (by rw [hu_eq]; exact List.mem_append_left _ hb)
          have hskip_u₂ : ∀ b ∈ u₂, b ∉ A.activeLetters p := by
            intro b hb
            exact hskip b (by rw [hu_eq]; exact List.mem_append_right _ hb)
          have hwrap : A.toGRLOWJFA.Step (l, p, r) ([], p, l ++ r) :=
            GRLOWJFA.Step.wrap hl_ne ((hno_iff p r).mpr hskip_r)
          have hdel : A.toGRLOWJFA.Step ([], p, l ++ r) (u₂, q, v ++ r) := by
            have hlr : l ++ r = u₂ ++ [a] ++ (v ++ r) := by
              rw [hl_eq]; simp only [List.append_assoc]
            rw [hlr]
            simpa only [List.nil_append] using GRLOWJFA.Step.delete (A := A.toGRLOWJFA)
              (t := []) (u := u₂) (x := [a]) (v := v ++ r)
              ((hrule_iff p [a] q).mpr ⟨a, rfl, hr'⟩)
              (rightNearest_singleton_iff.mpr ((hno_iff p u₂).mpr hskip_u₂))
          have hih := ih qf hEq u₂ (v ++ r) (by rw [hu_eq]; simp only [List.append_assoc])
          exact Relation.ReflTransGen.head hwrap (Relation.ReflTransGen.head hdel hih)
  ext w
  simp only [GRLOWJFA.mem_accepts_iff, ROWJFA.mem_accepts_iff,
    ROWJFA.toGRLOWJFA_start, ROWJFA.toGRLOWJFA_accept]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    exact ⟨qf, hqf, by simpa only [List.append_nil] using hbwd _ _ hs qf rfl⟩
  · rintro ⟨qf, hqf, hs⟩
    exact ⟨qf, hqf, hfwd _ _ hs qf rfl [] w (by simp)⟩

/-- `ROWJ ⊆ GRCOWJ` (Section 4). -/
theorem ROWJ_subset_GRCOWJ {α : Type u} : ROWJ α ⊆ GRCOWJ α := by
  intro L hL
  rw [mem_ROWJ, isROWJ_iff] at hL
  rw [mem_GRCOWJ, isGRCOWJ_iff]
  obtain ⟨Q, hfin, A, rfl⟩ := hL
  exact ⟨Q, hfin, A.toGRCOWJFA, A.accepts_toGRCOWJFA⟩

/-- `ROWJ ⊆ GRLOWJ` (Section 4). -/
theorem ROWJ_subset_GRLOWJ {α : Type u} : ROWJ α ⊆ GRLOWJ α := by
  intro L hL
  rw [mem_ROWJ, isROWJ_iff] at hL
  rw [mem_GRLOWJ, isGRLOWJ_iff]
  obtain ⟨Q, hfin, A, rfl⟩ := hL
  exact ⟨Q, hfin, A.toGRLOWJFA, A.accepts_toGRLOWJFA⟩

/-- `ROWJ ⊆ GRCOWJ ∩ GRLOWJ` (Section 4). -/
theorem ROWJ_subset_GRCOWJ_inter_GRLOWJ {α : Type u} : ROWJ α ⊆ GRCOWJ α ∩ GRLOWJ α :=
  fun _ h => ⟨ROWJ_subset_GRCOWJ h, ROWJ_subset_GRLOWJ h⟩

/-- `LOWJ ⊆ GLCOWJ` (Section 4). -/
theorem LOWJ_subset_GLCOWJ {α : Type u} : LOWJ α ⊆ GLCOWJ α := by
  intro L hL
  rw [mem_GLCOWJ, ← isGRCOWJ_reverse_iff]
  exact mem_GRCOWJ.mp (ROWJ_subset_GRCOWJ (mem_ROWJ.mpr (isROWJ_reverse_iff.mpr (mem_LOWJ.mp hL))))

/-- `LOWJ ⊆ GLLOWJ` (Section 4). -/
theorem LOWJ_subset_GLLOWJ {α : Type u} : LOWJ α ⊆ GLLOWJ α := by
  intro L hL
  rw [mem_GLLOWJ, ← isGRLOWJ_reverse_iff]
  exact mem_GRLOWJ.mp (ROWJ_subset_GRLOWJ (mem_ROWJ.mpr (isROWJ_reverse_iff.mpr (mem_LOWJ.mp hL))))

/-- `LOWJ ⊆ GLCOWJ ∩ GLLOWJ` (Section 4). -/
theorem LOWJ_subset_GLCOWJ_inter_GLLOWJ {α : Type u} : LOWJ α ⊆ GLCOWJ α ∩ GLLOWJ α :=
  fun _ h => ⟨LOWJ_subset_GLCOWJ h, LOWJ_subset_GLLOWJ h⟩

end Papers.arxiv_2106_03852

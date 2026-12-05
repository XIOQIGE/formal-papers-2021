module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, Luisa Montanari, "A Game
   Characterization for Contrasimilarity", arXiv:2108.10492, https://arxiv.org/abs/2108.10492,
   DOI: https://doi.org/10.4204/EPTCS.339.5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.HasTau

/-!
# Transition Relations and Word Successors for Contrasimilarity

This module formalizes Definitions 1, 2, and 9 and Lemma 6 of Bisping & Montanari,
*A Game Characterization for Contrasimilarity* (`arXiv:2108.10492`).

We reuse `Cslib.LTS`, `Cslib.HasTau`, `Cslib.LTS.τSTr`, `Cslib.LTS.STr`, `Cslib.LTS.SMTr`,
`Cslib.LTS.setImage`, and `Cslib.LTS.τClosure` directly as the canonical labeled transition
system carriers.

## Main definitions

- `VisibleAction`: the subtype of non-internal actions `Act = Act_τ \ {τ}`.
- `DelayStep`: the delay transition relation `p =α=>▷ p'` (Definition 2).
- `WeakWordStep`: weak word transitions `p =w=> p'` for visible action words `w ∈ Act*`
  (Definition 2), directly wrapping `Cslib.LTS.SMTr`.
- `IsStable`: absence of outgoing internal `τ`-transitions (Definition 2).
- `delayImage` and `SetDelayStep`: lifting delay transitions to sets of states (Definition 2).
- `wordSuccs`: the deterministic word successor function `succs(w, Q)` (Definition 9).

## Main results

- `sTr_iff_delayStep_τSTr`: weak steps decompose into a delay step followed by internal steps.
- `weakWordStep_imp_mem_τClosure_wordSuccs` and `mem_wordSuccs_imp_weakWordStep`:
  Lemma `\label{in succs iff word-reachable}` relating weak word reachability to `wordSuccs`.
-/

public section

namespace Papers.arxiv_2108_10492

open Cslib Cslib.LTS

universe u v

/-- Visible actions `Act = Act_τ \ {τ}` of a label type equipped with an internal action `τ`
(Definition 1). -/
abbrev VisibleAction (Label : Type v) [HasTau Label] : Type v :=
  { a : Label // a ≠ HasTau.τ }

section Transitions

variable {State : Type u} {Label : Type v} [HasTau Label]

/-- Delay steps `p =α=>▷ p'` (Definition 2): either `α = τ` and
`p ⇒ p'`, or `α ≠ τ` and `p ⇒ p₁ →α p'` for some intermediate state `p₁`. -/
def DelayStep (lts : LTS State Label) (p : State) (α : Label) (p' : State) : Prop :=
  (α = HasTau.τ ∧ lts.τSTr p p') ∨ (α ≠ HasTau.τ ∧ ∃ p₁, lts.τSTr p p₁ ∧ lts.Tr p₁ α p')

/-- A state `p` is stable if it admits no outgoing `τ`-transition
(Definition 2). -/
def IsStable (lts : LTS State Label) (p : State) : Prop :=
  ∀ p', ¬lts.Tr p HasTau.τ p'

/-- Weak word steps `p =w=> p'` for a word `w ∈ Act*` of visible actions
(Definition 2), expressed via `Cslib.LTS.SMTr`. -/
def WeakWordStep (lts : LTS State Label) (p : State) (w : List (VisibleAction Label))
    (p' : State) : Prop :=
  lts.SMTr p (w.map Subtype.val) p'

/-- The set of states reachable from a set `Q` by a single delay step labeled `α`
(Definition 2). -/
def delayImage (lts : LTS State Label) (Q : Set State) (α : Label) : Set State :=
  { q' | ∃ q ∈ Q, DelayStep lts q α q' }

/-- The deterministic set-lifted delay transition `Q =α=>▷ Q'`
(Definition 2). -/
def SetDelayStep (lts : LTS State Label) (Q : Set State) (α : Label) (Q' : Set State) : Prop :=
  Q' = delayImage lts Q α

/-- The word successor function `succs(w, Q)` (Definition 9):
`succs(ε, Q) = Q` and `succs(w · a, Q) = { q' | succs(w, Q) =a=>▷ q' }`. -/
def wordSuccs (lts : LTS State Label) (w : List (VisibleAction Label)) (Q : Set State) :
    Set State :=
  w.foldl (fun S a ↦ delayImage lts S a.1) Q

/-! ### Semantic API for `DelayStep` -/

/-- A `τ`-labeled delay step is precisely a saturated `τ`-transition `p ⇒ p'`. -/
@[simp]
theorem delayStep_tau_iff {lts : LTS State Label} {p p' : State} :
    DelayStep lts p HasTau.τ p' ↔ lts.τSTr p p' := by
  constructor
  · rintro (⟨_, h⟩ | ⟨hne, _⟩)
    · exact h
    · exact absurd rfl hne
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- For a visible action `α ≠ τ`, a delay step `p =α=>▷ p'` consists of internal steps followed by
a single `α`-step. -/
theorem delayStep_of_ne_tau_iff {lts : LTS State Label} {p p' : State} {α : Label}
    (hα : α ≠ HasTau.τ) :
    DelayStep lts p α p' ↔ ∃ p₁, lts.τSTr p p₁ ∧ lts.Tr p₁ α p' := by
  constructor
  · rintro (⟨hτ, _⟩ | ⟨_, h⟩)
    · exact absurd hτ hα
    · exact h
  · intro h
    exact Or.inr ⟨hα, h⟩

/-- Delay steps are closed under prepending internal transitions. -/
theorem DelayStep.of_τSTr_left {lts : LTS State Label} {p p₁ p' : State} {α : Label}
    (hτ : lts.τSTr p p₁) (hd : DelayStep lts p₁ α p') : DelayStep lts p α p' := by
  rcases hd with ⟨rfl, h⟩ | ⟨hα, p₂, h₁, htr⟩
  · exact Or.inl ⟨rfl, hτ.trans h⟩
  · exact Or.inr ⟨hα, p₂, hτ.trans h₁, htr⟩

/-- Every strong transition is a delay step. -/
theorem DelayStep.of_tr {lts : LTS State Label} {p p' : State} {α : Label}
    (htr : lts.Tr p α p') : DelayStep lts p α p' := by
  by_cases hα : α = HasTau.τ
  · subst hα
    exact Or.inl ⟨rfl, Relation.ReflTransGen.single htr⟩
  · exact Or.inr ⟨hα, p, .refl, htr⟩

/-- Every delay step is a weak step `p =α̂=> p'`. -/
theorem DelayStep.to_sTr {lts : LTS State Label} {p p' : State} {α : Label}
    (hd : DelayStep lts p α p') : lts.STr p α p' := by
  rcases hd with ⟨rfl, h⟩ | ⟨_, p₁, hτ, htr⟩
  · exact (lts.sTr_τSTr_iff).mpr h
  · exact .tr hτ htr .refl

/-- A weak step `p =α̂=> p'` is equivalent to a delay step `p =α=>▷ p₁` followed by internal steps
`p₁ ⇒ p'` (Definition 2). -/
theorem sTr_iff_delayStep_τSTr {lts : LTS State Label} {p p' : State} {α : Label} :
    lts.STr p α p' ↔ ∃ p₁, DelayStep lts p α p₁ ∧ lts.τSTr p₁ p' := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨p, Or.inl ⟨rfl, .refl⟩, .refl⟩
    | @tr _ s₂ s₃ _ h₁ htr h₂ =>
      exact ⟨s₃, DelayStep.of_τSTr_left h₁ (DelayStep.of_tr htr), h₂⟩
  · rintro ⟨p₁, hd, hτ⟩
    exact STr.comp .refl hd.to_sTr ((lts.sTr_τSTr_iff).mpr hτ)

/-- A stable state has only reflexive `τ`-reachability. -/
theorem IsStable.τSTr_eq {lts : LTS State Label} {p p' : State} (hs : IsStable lts p)
    (h : lts.τSTr p p') : p' = p := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq.symm
  | inr hstep =>
    obtain ⟨_, htr, _⟩ := hstep
    exact absurd htr (hs _)

/-! ### Semantic API for `WeakWordStep` -/

/-- A weak word transition along the empty word is an internal transition `p ⇒ p'`. -/
@[simp]
theorem weakWordStep_nil_iff {lts : LTS State Label} {p p' : State} :
    WeakWordStep lts p [] p' ↔ lts.τSTr p p' := by
  simp only [WeakWordStep, List.map_nil, ← sMTr_τSTr_iff]

/-- Reflexivity of empty-word weak transitions. -/
theorem WeakWordStep.refl (lts : LTS State Label) (p : State) : WeakWordStep lts p [] p :=
  weakWordStep_nil_iff.mpr .refl

/-- Weak word transitions compose by list concatenation. -/
theorem WeakWordStep.comp {lts : LTS State Label} {p p₁ p₂ : State}
    {w₁ w₂ : List (VisibleAction Label)}
    (h₁ : WeakWordStep lts p w₁ p₁) (h₂ : WeakWordStep lts p₁ w₂ p₂) :
    WeakWordStep lts p (w₁ ++ w₂) p₂ := by
  simpa only [WeakWordStep, List.map_append] using SMTr.comp h₁ h₂

/-- Prepending internal transitions preserves a weak word step. -/
theorem WeakWordStep.of_τSTr_left {lts : LTS State Label} {p p₁ p₂ : State}
    {w : List (VisibleAction Label)} (hτ : lts.τSTr p p₁) (hw : WeakWordStep lts p₁ w p₂) :
    WeakWordStep lts p w p₂ := by
  simpa only [List.nil_append] using (weakWordStep_nil_iff.mpr hτ).comp hw

/-- Appending internal transitions preserves a weak word step. -/
theorem WeakWordStep.of_τSTr_right {lts : LTS State Label} {p p₁ p₂ : State}
    {w : List (VisibleAction Label)} (hw : WeakWordStep lts p w p₁) (hτ : lts.τSTr p₁ p₂) :
    WeakWordStep lts p w p₂ := by
  simpa only [List.append_nil] using hw.comp (weakWordStep_nil_iff.mpr hτ)

/-- A single-action weak word step `p =[a]=> p'` is precisely a weak step `p =â=> p'`. -/
@[simp]
theorem weakWordStep_singleton_iff {lts : LTS State Label} {p p' : State}
    {a : VisibleAction Label} :
    WeakWordStep lts p [a] p' ↔ lts.STr p a.1 p' := by
  constructor
  · intro h
    cases h with
    | stepL htr hrest =>
      cases hrest with
      | τ hτ => exact STr.comp .refl htr hτ
  · intro h
    exact SMTr.stepL h (.τ .refl)

/-- Decomposition of a weak word step along a cons word `a :: w`. -/
theorem weakWordStep_cons_iff {lts : LTS State Label} {p p' : State}
    {a : VisibleAction Label} {w : List (VisibleAction Label)} :
    WeakWordStep lts p (a :: w) p' ↔
      ∃ p₁, lts.STr p a.1 p₁ ∧ WeakWordStep lts p₁ w p' := by
  constructor
  · intro h
    cases h with
    | stepL htr hrest => exact ⟨_, htr, hrest⟩
  · rintro ⟨p₁, htr, hrest⟩
    exact SMTr.stepL htr hrest

/-- Decomposition of a weak word step along an appended word `w₁ ++ w₂`. -/
theorem weakWordStep_append_iff {lts : LTS State Label} {p p' : State}
    {w₁ w₂ : List (VisibleAction Label)} :
    WeakWordStep lts p (w₁ ++ w₂) p' ↔
      ∃ p₁, WeakWordStep lts p w₁ p₁ ∧ WeakWordStep lts p₁ w₂ p' := by
  constructor
  · intro h
    induction w₁ generalizing p with
    | nil =>
      exact ⟨p, WeakWordStep.refl lts p, h⟩
    | cons a w₁ ih =>
      rw [List.cons_append, weakWordStep_cons_iff] at h
      obtain ⟨pmid, htr, hrest⟩ := h
      obtain ⟨p₁, hw₁, hw₂⟩ := ih hrest
      exact ⟨p₁, weakWordStep_cons_iff.mpr ⟨pmid, htr, hw₁⟩, hw₂⟩
  · rintro ⟨p₁, h₁, h₂⟩
    exact h₁.comp h₂

/-- Decomposition of a weak word step along `w ++ [a]`. -/
theorem weakWordStep_concat_iff {lts : LTS State Label} {p p' : State}
    {w : List (VisibleAction Label)} {a : VisibleAction Label} :
    WeakWordStep lts p (w ++ [a]) p' ↔
      ∃ p₁, WeakWordStep lts p w p₁ ∧ lts.STr p₁ a.1 p' := by
  rw [weakWordStep_append_iff]
  simp only [weakWordStep_singleton_iff]

/-! ### Semantic API for `delayImage`, `SetDelayStep`, and `wordSuccs` -/

/-- Membership characterization for `delayImage`. -/
theorem mem_delayImage_iff {lts : LTS State Label} {Q : Set State} {α : Label} {q' : State} :
    q' ∈ delayImage lts Q α ↔ ∃ q ∈ Q, DelayStep lts q α q' :=
  Iff.rfl

/-- `delayImage` of the empty set is empty. -/
@[simp]
theorem delayImage_empty (lts : LTS State Label) (α : Label) :
    delayImage lts ∅ α = ∅ := by
  ext q'
  simp only [mem_delayImage_iff, Set.mem_empty_iff_false, false_and, exists_false]

/-- The `τ`-delay image of a set `Q` is its `τ`-closure. -/
@[simp]
theorem delayImage_tau (lts : LTS State Label) (Q : Set State) :
    delayImage lts Q HasTau.τ = lts.τClosure Q := by
  ext q'
  simp only [mem_delayImage_iff, delayStep_tau_iff, mem_τClosure_iff]

/-- Monotonicity of `delayImage` in the state set. -/
@[gcongr]
theorem delayImage_mono {lts : LTS State Label} {Q₁ Q₂ : Set State} (h : Q₁ ⊆ Q₂) (α : Label) :
    delayImage lts Q₁ α ⊆ delayImage lts Q₂ α := by
  intro q' ⟨q, hq, hd⟩
  exact ⟨q, h hq, hd⟩

/-- Reflexive constructor for `SetDelayStep`. -/
theorem SetDelayStep.refl (lts : LTS State Label) (Q : Set State) (α : Label) :
    SetDelayStep lts Q α (delayImage lts Q α) := by rfl

/-- Extracting the defining set equality from `SetDelayStep`. -/
theorem SetDelayStep.eq {lts : LTS State Label} {Q Q' : Set State} {α : Label}
    (h : SetDelayStep lts Q α Q') : Q' = delayImage lts Q α := h

/-- `SetDelayStep` holds iff `Q' = delayImage lts Q α`. -/
theorem setDelayStep_iff {lts : LTS State Label} {Q Q' : Set State} {α : Label} :
    SetDelayStep lts Q α Q' ↔ Q' = delayImage lts Q α := Iff.rfl

/-- `SetDelayStep` is deterministic in its target set. -/
theorem SetDelayStep.unique {lts : LTS State Label} {Q Q₁ Q₂ : Set State} {α : Label}
    (h₁ : SetDelayStep lts Q α Q₁) (h₂ : SetDelayStep lts Q α Q₂) : Q₁ = Q₂ :=
  h₁.trans h₂.symm

/-- `wordSuccs` on the empty word returns `Q` (Definition 9). -/
@[simp]
theorem wordSuccs_nil (lts : LTS State Label) (Q : Set State) :
    wordSuccs lts [] Q = Q := by rfl

/-- `wordSuccs` on `w ++ [a]` applies a single `a`-delay image to `wordSuccs lts w Q`
(Definition 9). -/
@[simp]
theorem wordSuccs_concat (lts : LTS State Label) (w : List (VisibleAction Label))
    (a : VisibleAction Label) (Q : Set State) :
    wordSuccs lts (w ++ [a]) Q = delayImage lts (wordSuccs lts w Q) a.1 := by
  simp only [wordSuccs, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `wordSuccs` distributes over word concatenation. -/
theorem wordSuccs_append (lts : LTS State Label) (w₁ w₂ : List (VisibleAction Label))
    (Q : Set State) :
    wordSuccs lts (w₁ ++ w₂) Q = wordSuccs lts w₂ (wordSuccs lts w₁ Q) := by
  simp only [wordSuccs, List.foldl_append]

/-- Monotonicity of `wordSuccs` in the starting state set. -/
@[gcongr]
theorem wordSuccs_mono {lts : LTS State Label} (w : List (VisibleAction Label))
    {Q₁ Q₂ : Set State} (h : Q₁ ⊆ Q₂) :
    wordSuccs lts w Q₁ ⊆ wordSuccs lts w Q₂ := by
  induction w using List.reverseRecOn with
  | nil => exact h
  | append_singleton w a ih =>
    simp only [wordSuccs_concat]
    exact delayImage_mono ih a.1

/-! ### Lemma `\label{in succs iff word-reachable}` -/

/-- First part of Lemma `\label{in succs iff word-reachable}`: if `q =w=> q'`, then
`succs(w, {q}) ⇒ q'`, i.e., `q' ∈ lts.τClosure (wordSuccs lts w {q})`. -/
theorem weakWordStep_imp_mem_τClosure_wordSuccs {lts : LTS State Label}
    {w : List (VisibleAction Label)} {q q' : State}
    (h : WeakWordStep lts q w q') :
    q' ∈ lts.τClosure (wordSuccs lts w {q}) := by
  induction w using List.reverseRecOn generalizing q' with
  | nil =>
    rw [wordSuccs_nil, mem_τClosure_iff]
    exact ⟨q, Set.mem_singleton q, weakWordStep_nil_iff.mp h⟩
  | append_singleton w a ih =>
    obtain ⟨q₀, hw, hstr⟩ := weakWordStep_concat_iff.mp h
    obtain ⟨q₁, hd, hτ₂⟩ := sTr_iff_delayStep_τSTr.mp hstr
    obtain ⟨s, hs, hτs⟩ := mem_τClosure_iff.mp (ih hw)
    rw [wordSuccs_concat, mem_τClosure_iff]
    exact ⟨q₁, ⟨s, hs, DelayStep.of_τSTr_left hτs hd⟩, hτ₂⟩

/-- Second part of Lemma `\label{in succs iff word-reachable}`: if `q' ∈ succs(w, {q})`,
then `q =w=> q'`. -/
theorem mem_wordSuccs_imp_weakWordStep {lts : LTS State Label}
    {w : List (VisibleAction Label)} {q q' : State}
    (h : q' ∈ wordSuccs lts w {q}) :
    WeakWordStep lts q w q' := by
  induction w using List.reverseRecOn generalizing q' with
  | nil =>
    rw [wordSuccs_nil, Set.mem_singleton_iff] at h
    rw [h]
    exact WeakWordStep.refl lts q
  | append_singleton w a ih =>
    rw [wordSuccs_concat, mem_delayImage_iff] at h
    obtain ⟨s, hs, hd⟩ := h
    exact weakWordStep_concat_iff.mpr ⟨s, ih hs, hd.to_sTr⟩

/-- Combined equivalence for Lemma `\label{in succs iff word-reachable}`:
`q =w=> q'` holds if and only if `succs(w, {q}) ⇒ q'`. -/
theorem weakWordStep_iff_mem_τClosure_wordSuccs {lts : LTS State Label}
    {w : List (VisibleAction Label)} {q q' : State} :
    WeakWordStep lts q w q' ↔ q' ∈ lts.τClosure (wordSuccs lts w {q}) := by
  constructor
  · exact weakWordStep_imp_mem_τClosure_wordSuccs
  · intro h
    obtain ⟨q₁, hq₁, hτ⟩ := mem_τClosure_iff.mp h
    exact (mem_wordSuccs_imp_weakWordStep hq₁).of_τSTr_right hτ

end Transitions

end Papers.arxiv_2108_10492

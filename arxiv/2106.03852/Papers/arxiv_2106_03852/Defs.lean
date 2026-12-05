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

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix

/-!
# Core Definitions for Generalized Circular One-Way Jumping Finite Automata

This module formalizes the automata models, stepping relations, accepted languages, language
classes, and foundational lemmas from Sections 2 and 3 of:

- Ujjwal Kumar Mishra, Kalpana Mahalingam, Rama Raghavan,
  *Generalized Circular One-Way Jumping Finite Automata*, `arXiv:2106.03852`.

## Main definitions

- `LetterRule` and `JumpingRule`: transition rule structures for single-letter and subword-deleting
  jumping finite automata.
- `ROWJFA`, `LOWJFA`: right and left one-way jumping finite automata (Section 2, ``).
- `GRLOWJFA`, `GLLOWJFA`: generalized right and left linear one-way jumping finite automata
  (Definitions 1 and 2, `` and ``).
- `GRCOWJFA`, `GLCOWJFA`: generalized right and left circular one-way jumping finite automata
  (Definitions 3 and 4, `` and ``).
- `IsROWJ`, `IsLOWJ`, `IsGRLOWJ`, `IsGLLOWJ`, `IsGRCOWJ`, `IsGLCOWJ` and the corresponding
  language classes `REG`, `CF`, `ROWJ`, `LOWJ`, `GRLOWJ`, `GLLOWJ`, `GRCOWJ`, `GLCOWJ`.
- `BinSym`, `TriSym`, and `dyckLang`: canonical finite alphabets and the Dyck language connected
  to Mathlib's `DyckWord`.

## Main results

- `GRCOWJFA.step_prepend_append` (Lemma 1, ``): for `(p, x, q) ∈ R`,
  `p x w₂ w₁ ∘learrowright q w₂ w₁`.
- `GRCOWJFA.exists_prefix_stepStar`: iterated prepending-rule lemma derived from Lemma 1.
- `GLCOWJFA.step_append_append`: left-circular analogue of Lemma 1.
- Alphabet-embedding transfer theorems lifting separations across injective alphabet maps.
-/

public section

namespace Papers.arxiv_2106_03852

universe u v w

/-! ### Transition Rules -/

/-- A single-letter transition rule for a right or left one-way jumping finite automaton.
In `ROWJFA`, `⟨p, a, q⟩` moves from `p` to `q` by deleting `a`;
in `LOWJFA`, `⟨q, a, p⟩` moves from `p` to `q` by deleting `a`. -/
@[ext]
structure LetterRule (α : Type u) (Q : Type v) where
  /-- Left state component of the rule triple. -/
  left : Q
  /-- Single alphabet symbol deleted by the rule. -/
  letter : α
  /-- Right state component of the rule triple. -/
  right : Q
  deriving DecidableEq, Repr

/-- A subword transition rule for a generalized linear or circular one-way jumping finite
automaton. In right variants (`GRLOWJFA`, `GRCOWJFA`), `⟨p, x, q⟩` moves from `p` to `q` by
deleting the nonempty word `x`; in left variants (`GLLOWJFA`, `GLCOWJFA`), `⟨q, x, p⟩` moves from
`p` to `q` by deleting `x`. -/
@[ext]
structure JumpingRule (α : Type u) (Q : Type v) where
  /-- Left state component of the rule triple. -/
  left : Q
  /-- Subword label deleted by the rule. -/
  word : List α
  /-- Right state component of the rule triple. -/
  right : Q
  deriving DecidableEq, Repr

/-- Map the state type of a `LetterRule`. -/
@[expose] def LetterRule.mapState {α : Type u} {Q : Type v} {Q' : Type w}
    (f : Q → Q') (r : LetterRule α Q) : LetterRule α Q' :=
  ⟨f r.left, r.letter, f r.right⟩

/-- Map the alphabet type of a `LetterRule`. -/
@[expose] def LetterRule.mapSym {α : Type u} {β : Type w} {Q : Type v}
    (f : α → β) (r : LetterRule α Q) : LetterRule β Q :=
  ⟨r.left, f r.letter, r.right⟩

/-- Action of `LetterRule.mapSym` on a constructor rule. -/
theorem LetterRule.mapSym_mk {α : Type u} {β : Type w} {Q : Type v}
    (f : α → β) (p : Q) (a : α) (q : Q) :
    (LetterRule.mk p a q).mapSym f = ⟨p, f a, q⟩ :=
  rfl

/-- Map the state type of a `JumpingRule`. -/
@[expose] def JumpingRule.mapState {α : Type u} {Q : Type v} {Q' : Type w}
    (f : Q → Q') (r : JumpingRule α Q) : JumpingRule α Q' :=
  ⟨f r.left, r.word, f r.right⟩

/-- Map the alphabet type of a `JumpingRule`. -/
@[expose] def JumpingRule.mapSym {α : Type u} {β : Type w} {Q : Type v}
    (f : α → β) (r : JumpingRule α Q) : JumpingRule β Q :=
  ⟨r.left, r.word.map f, r.right⟩

/-- Action of `JumpingRule.mapSym` on a constructor rule. -/
theorem JumpingRule.mapSym_mk {α : Type u} {β : Type w} {Q : Type v}
    (f : α → β) (p : Q) (w : List α) (q : Q) :
    (JumpingRule.mk p w q).mapSym f = ⟨p, w.map f, q⟩ :=
  rfl

/-- Word projection of `JumpingRule.mapSym`. -/
theorem JumpingRule.mapSym_word {α : Type u} {β : Type w} {Q : Type v}
    (f : α → β) (r : JumpingRule α Q) : (r.mapSym f).word = r.word.map f :=
  rfl

/-- Reverse a `JumpingRule`, mapping `(p, w, q)` to `(q, w^R, p)`. -/
@[expose] def JumpingRule.reverse {α : Type u} {Q : Type v}
    (r : JumpingRule α Q) : JumpingRule α Q :=
  ⟨r.right, r.word.reverse, r.left⟩

/-- Action of `JumpingRule.reverse` on a constructor rule. -/
theorem JumpingRule.reverse_mk {α : Type u} {Q : Type v} (p : Q) (w : List α) (q : Q) :
    (JumpingRule.mk p w q).reverse = ⟨q, w.reverse, p⟩ :=
  rfl

/-- Word projection of `JumpingRule.reverse`. -/
theorem JumpingRule.reverse_word {α : Type u} {Q : Type v} (r : JumpingRule α Q) :
    r.reverse.word = r.word.reverse :=
  rfl

/-- Reversing a `JumpingRule` twice recovers the original rule. -/
@[simp] theorem JumpingRule.reverse_reverse {α : Type u} {Q : Type v}
    (r : JumpingRule α Q) : r.reverse.reverse = r := by
  cases r
  simp [JumpingRule.reverse]

/-- Reversing a `JumpingRule` is injective. -/
theorem JumpingRule.reverse_injective {α : Type u} {Q : Type v} :
    Function.Injective (JumpingRule.reverse (α := α) (Q := Q)) :=
  Function.LeftInverse.injective JumpingRule.reverse_reverse

/-- Reverse a `LetterRule`, mapping `(p, a, q)` to `(q, a, p)`. -/
@[expose] def LetterRule.reverse {α : Type u} {Q : Type v}
    (r : LetterRule α Q) : LetterRule α Q :=
  ⟨r.right, r.letter, r.left⟩

/-- Action of `LetterRule.reverse` on a constructor rule. -/
theorem LetterRule.reverse_mk {α : Type u} {Q : Type v} (p : Q) (a : α) (q : Q) :
    (LetterRule.mk p a q).reverse = ⟨q, a, p⟩ :=
  rfl

/-- Reversing a `LetterRule` twice recovers the original rule. -/
@[simp] theorem LetterRule.reverse_reverse {α : Type u} {Q : Type v}
    (r : LetterRule α Q) : r.reverse.reverse = r := by
  cases r
  simp [LetterRule.reverse]

/-- Reversing a `LetterRule` is injective. -/
theorem LetterRule.reverse_injective {α : Type u} {Q : Type v} :
    Function.Injective (LetterRule.reverse (α := α) (Q := Q)) :=
  Function.LeftInverse.injective LetterRule.reverse_reverse

/-! ### Nearest-Subword Boundary Predicates -/

/-- Right-jumping nearest-subword condition (Definitions 1 and 3): the skipped prefix `u` contains
no active word from `S` as a subword, and no nonempty suffix `u₂` of `u` overlaps a nonempty
prefix `x₁` of `x` to form `x`. -/
def RightNearest {α : Type u} (S : Set (List α)) (u x : List α) : Prop :=
  (∀ w ∈ S, ¬ w <:+: u) ∧
    ∀ u₁ u₂ x₁ x₂ : List α, u₂ ≠ [] → x₁ ≠ [] → u = u₁ ++ u₂ → x = x₁ ++ x₂ → u₂ ++ x₁ ≠ x

/-- Left-jumping nearest-subword condition (Definitions 2 and 4): the skipped suffix `u` contains
no active word from `S` as a subword, and no nonempty suffix `x₂` of `x` overlaps a nonempty
prefix `u₁` of `u` to form `x`. -/
def LeftNearest {α : Type u} (S : Set (List α)) (u x : List α) : Prop :=
  (∀ w ∈ S, ¬ w <:+: u) ∧
    ∀ u₁ u₂ x₁ x₂ : List α, u₁ ≠ [] → x₂ ≠ [] → u = u₁ ++ u₂ → x = x₁ ++ x₂ → x₂ ++ u₁ ≠ x

/-- Characterization of `RightNearest`. -/
theorem rightNearest_iff {α : Type u} {S : Set (List α)} {u x : List α} :
    RightNearest S u x ↔
      (∀ w ∈ S, ¬ w <:+: u) ∧
        ∀ u₁ u₂ x₁ x₂ : List α,
          u₂ ≠ [] → x₁ ≠ [] → u = u₁ ++ u₂ → x = x₁ ++ x₂ → u₂ ++ x₁ ≠ x :=
  Iff.rfl

/-- Characterization of `LeftNearest`. -/
theorem leftNearest_iff {α : Type u} {S : Set (List α)} {u x : List α} :
    LeftNearest S u x ↔
      (∀ w ∈ S, ¬ w <:+: u) ∧
        ∀ u₁ u₂ x₁ x₂ : List α,
          u₁ ≠ [] → x₂ ≠ [] → u = u₁ ++ u₂ → x = x₁ ++ x₂ → x₂ ++ u₁ ≠ x :=
  Iff.rfl

/-- The empty prefix trivially satisfies `RightNearest` when all active words are nonempty. -/
theorem rightNearest_nil {α : Type u} {S : Set (List α)} (hS : ∀ w ∈ S, w ≠ []) (x : List α) :
    RightNearest S [] x := by
  refine ⟨?_, ?_⟩
  · intro w hw hinf
    obtain ⟨s, t, hst⟩ := hinf
    have hwnil : w = [] := by
      have := congrArg List.length hst
      simp only [List.length_append, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact hS w hw hwnil
  · intro u₁ u₂ _ _ hu₂ _ hu _
    have hnil : u₂ = [] := by
      have := congrArg List.length hu
      simp only [List.length_append, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact absurd hnil hu₂

/-- The empty suffix trivially satisfies `LeftNearest` when all active words are nonempty. -/
theorem leftNearest_nil {α : Type u} {S : Set (List α)} (hS : ∀ w ∈ S, w ≠ []) (x : List α) :
    LeftNearest S [] x := by
  refine ⟨?_, ?_⟩
  · intro w hw hinf
    obtain ⟨s, t, hst⟩ := hinf
    have hwnil : w = [] := by
      have := congrArg List.length hst
      simp only [List.length_append, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact hS w hw hwnil
  · intro u₁ u₂ _ _ hu₁ _ hu _
    have hnil : u₁ = [] := by
      have := congrArg List.length hu
      simp only [List.length_append, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact absurd hnil hu₁

/-- Reversal duality between `RightNearest` and `LeftNearest`. -/
theorem rightNearest_iff_leftNearest_reverse {α : Type u} {S : Set (List α)} {u x : List α} :
    RightNearest S u x ↔ LeftNearest (List.reverse '' S) u.reverse x.reverse := by
  constructor
  · rintro ⟨hno, hov⟩
    refine ⟨?_, ?_⟩
    · rintro w ⟨w', hw', rfl⟩ hinf
      apply hno w' hw'
      simpa only [List.reverse_reverse] using hinf.reverse
    · intro u₁ u₂ x₁ x₂ hu₁ hx₂ hu hx heq
      have hu' : u = u₂.reverse ++ u₁.reverse := by
        have := congrArg List.reverse hu
        simpa only [List.reverse_reverse, List.reverse_append] using this
      have hx' : x = x₂.reverse ++ x₁.reverse := by
        have := congrArg List.reverse hx
        simpa only [List.reverse_reverse, List.reverse_append] using this
      have heq' : u₁.reverse ++ x₂.reverse = x := by
        have := congrArg List.reverse heq
        simpa only [List.reverse_reverse, List.reverse_append] using this
      exact hov u₂.reverse u₁.reverse x₂.reverse x₁.reverse
        (by simpa only [ne_eq, List.reverse_eq_nil_iff] using hu₁)
        (by simpa only [ne_eq, List.reverse_eq_nil_iff] using hx₂) hu' hx' heq'
  · rintro ⟨hno, hov⟩
    refine ⟨?_, ?_⟩
    · intro w hw hinf
      exact hno w.reverse ⟨w, hw, rfl⟩ hinf.reverse
    · intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq
      have hu' : u.reverse = u₂.reverse ++ u₁.reverse := by
        rw [hu, List.reverse_append]
      have hx' : x.reverse = x₂.reverse ++ x₁.reverse := by
        rw [hx, List.reverse_append]
      have heq' : x₁.reverse ++ u₂.reverse = x.reverse := by
        rw [← List.reverse_append, heq]
      exact hov u₂.reverse u₁.reverse x₂.reverse x₁.reverse
        (by simpa only [ne_eq, List.reverse_eq_nil_iff] using hu₂)
        (by simpa only [ne_eq, List.reverse_eq_nil_iff] using hx₁) hu' hx' heq'

/-- For a single-letter word `[a]`, `RightNearest` reduces to no active word occurring in `u`. -/
theorem rightNearest_singleton_iff {α : Type u} {S : Set (List α)} {u : List α} {a : α} :
    RightNearest S u [a] ↔ ∀ w ∈ S, ¬ w <:+: u := by
  constructor
  · exact And.left
  · intro hno
    refine ⟨hno, ?_⟩
    intro u₁ u₂ x₁ x₂ hu₂ hx₁ _ _ heq
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_singleton] at hlen
    have hu₂pos : 0 < u₂.length := List.length_pos_of_ne_nil hu₂
    have hx₁pos : 0 < x₁.length := List.length_pos_of_ne_nil hx₁
    omega

/-- For a single-letter word `[a]`, `LeftNearest` reduces to no active word occurring in `u`. -/
theorem leftNearest_singleton_iff {α : Type u} {S : Set (List α)} {u : List α} {a : α} :
    LeftNearest S u [a] ↔ ∀ w ∈ S, ¬ w <:+: u := by
  constructor
  · exact And.left
  · intro hno
    refine ⟨hno, ?_⟩
    intro u₁ u₂ x₁ x₂ hu₁ hx₂ _ _ heq
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_singleton] at hlen
    have hu₁pos : 0 < u₁.length := List.length_pos_of_ne_nil hu₁
    have hx₂pos : 0 < x₂.length := List.length_pos_of_ne_nil hx₂
    omega

/-! ### ROWJFA and LOWJFA (Section 2) -/

/-- A right one-way jumping finite automaton (`ROWJFA`, Section 2). -/
@[ext]
structure ROWJFA (α : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q
  /-- Finite set of transition rules `R ⊆ Q × Σ × Q`. -/
  rules : Finset (LetterRule α Q)
  /-- Determinism: at most one target state for each `(p, a)`. -/
  deterministic : ∀ p a q₁ q₂,
    LetterRule.mk p a q₁ ∈ rules → LetterRule.mk p a q₂ ∈ rules → q₁ = q₂

/-- Active letters `Σ_p` available from state `p` in a `ROWJFA`. -/
def ROWJFA.activeLetters {α : Type u} {Q : Type v} (A : ROWJFA α Q) (p : Q) : Set α :=
  {b : α | ∃ q : Q, LetterRule.mk p b q ∈ A.rules}

/-- Membership in `ROWJFA.activeLetters`. -/
theorem ROWJFA.mem_activeLetters_iff {α : Type u} {Q : Type v} (A : ROWJFA α Q) {p : Q} {b : α} :
    b ∈ A.activeLetters p ↔ ∃ q : Q, LetterRule.mk p b q ∈ A.rules :=
  Iff.rfl

/-- Single right one-way jumping step `p x a y ∘learrowright q y x` on configurations
`Q × List α`. -/
inductive ROWJFA.Step {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    Q × List α → Q × List α → Prop
  | jump {p q : Q} {a : α} {x y : List α}
      (hrule : LetterRule.mk p a q ∈ A.rules)
      (hskip : ∀ b ∈ x, b ∉ A.activeLetters p) :
      ROWJFA.Step A (p, x ++ [a] ++ y) (q, y ++ x)

/-- Reflexive-transitive closure `∘learrowright*` for a `ROWJFA`. -/
abbrev ROWJFA.StepStar {α : Type u} {Q : Type v} (A : ROWJFA α Q) :
    Q × List α → Q × List α → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L_R(A)` accepted by a `ROWJFA`. -/
def ROWJFA.accepts {α : Type u} {Q : Type v} (A : ROWJFA α Q) : Language α :=
  {w : List α | ∃ qf ∈ A.accept, A.StepStar (A.start, w) (qf, [])}

/-- Membership in `ROWJFA.accepts`. -/
theorem ROWJFA.mem_accepts_iff {α : Type u} {Q : Type v} (A : ROWJFA α Q) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.StepStar (A.start, w) (qf, []) :=
  Iff.rfl

/-- A `ROWJFA` step strictly decreases the remaining word length by `1`. -/
theorem ROWJFA.Step.length_eq {α : Type u} {Q : Type v} {A : ROWJFA α Q}
    {c₁ c₂ : Q × List α} (h : A.Step c₁ c₂) : c₁.2.length = c₂.2.length + 1 := by
  cases h with
  | jump _ _ =>
    simp only [List.length_append, List.length_singleton]
    omega

/-- A `ROWJFA` step is deterministic on configurations. -/
theorem ROWJFA.Step.unique {α : Type u} {Q : Type v} {A : ROWJFA α Q}
    {c c₁ c₂ : Q × List α} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  cases h₁ with
  | @jump p q₁ a₁ x₁ y₁ hr₁ hs₁ =>
    generalize hc : (p, x₁ ++ [a₁] ++ y₁) = c' at h₂
    cases h₂ with
    | @jump p₂ q₂ a₂ x₂ y₂ hr₂ hs₂ =>
      rcases Prod.mk.inj hc with ⟨rfl, heq⟩
      have ha₁ : a₁ ∈ A.activeLetters p := ⟨q₁, hr₁⟩
      have ha₂ : a₂ ∈ A.activeLetters p := ⟨q₂, hr₂⟩
      have hlen : x₁.length = x₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : a₁ ∈ x₂ := by
            have hget : (x₁ ++ [a₁] ++ y₁)[x₁.length]? = (x₂ ++ [a₂] ++ y₂)[x₁.length]? := by
              rw [heq]
            have hl : (x₁ ++ [a₁] ++ y₁)[x₁.length]? = some a₁ := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
              simp
            have hr : (x₂ ++ [a₂] ++ y₂)[x₁.length]? = some (x₂[x₁.length]'hlt) := by
              rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
            rw [hl, hr] at hget
            cases hget
            exact List.getElem_mem hlt
          exact hs₂ a₁ this ha₁
        · have : a₂ ∈ x₁ := by
            have hget : (x₁ ++ [a₁] ++ y₁)[x₂.length]? = (x₂ ++ [a₂] ++ y₂)[x₂.length]? := by
              rw [heq]
            have hl : (x₁ ++ [a₁] ++ y₁)[x₂.length]? = some (x₁[x₂.length]'hgt) := by
              rw [List.append_assoc, List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt]
            have hr : (x₂ ++ [a₂] ++ y₂)[x₂.length]? = some a₂ := by
              rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
              simp
            rw [hl, hr] at hget
            cases hget
            exact List.getElem_mem hgt
          exact hs₁ a₂ this ha₂
      have hsplit : x₁ = x₂ ∧ [a₁] ++ y₁ = [a₂] ++ y₂ := by
        rw [List.append_assoc, List.append_assoc] at heq
        exact List.append_inj heq hlen
      rcases hsplit with ⟨rfl, htail⟩
      simp only [List.singleton_append, List.cons.injEq] at htail
      rcases htail with ⟨rfl, rfl⟩
      have hq : q₁ = q₂ := A.deterministic p a₁ q₁ q₂ hr₁ hr₂
      subst hq
      rfl

/-- A left one-way jumping finite automaton (`LOWJFA`, Section 2). -/
@[ext]
structure LOWJFA (α : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q
  /-- Finite set of transition rules `R ⊆ Q × Σ × Q`, where `(q, a, p)` goes from `p` to `q`. -/
  rules : Finset (LetterRule α Q)
  /-- Determinism: at most one target state `q` for each `(p, a)`. -/
  deterministic : ∀ p a q₁ q₂,
    LetterRule.mk q₁ a p ∈ rules → LetterRule.mk q₂ a p ∈ rules → q₁ = q₂

/-- Active letters `Σ_p` available from state `p` in a `LOWJFA`. -/
def LOWJFA.activeLetters {α : Type u} {Q : Type v} (A : LOWJFA α Q) (p : Q) : Set α :=
  {b : α | ∃ q : Q, LetterRule.mk q b p ∈ A.rules}

/-- Membership in `LOWJFA.activeLetters`. -/
theorem LOWJFA.mem_activeLetters_iff {α : Type u} {Q : Type v} (A : LOWJFA α Q) {p : Q} {b : α} :
    b ∈ A.activeLetters p ↔ ∃ q : Q, LetterRule.mk q b p ∈ A.rules :=
  Iff.rfl

/-- Single left one-way jumping step `x y q ∘learrowleft y a x p` on configurations `List α × Q`.
`A.Step next prev` means the automaton jumps from `prev` to `next`. -/
inductive LOWJFA.Step {α : Type u} {Q : Type v} (A : LOWJFA α Q) :
    List α × Q → List α × Q → Prop
  | jump {p q : Q} {a : α} {x y : List α}
      (hrule : LetterRule.mk q a p ∈ A.rules)
      (hskip : ∀ b ∈ x, b ∉ A.activeLetters p) :
      LOWJFA.Step A (x ++ y, q) (y ++ [a] ++ x, p)

/-- Reflexive-transitive closure `∘learrowleft*` for a `LOWJFA`. -/
abbrev LOWJFA.StepStar {α : Type u} {Q : Type v} (A : LOWJFA α Q) :
    List α × Q → List α × Q → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L_L(A)` accepted by a `LOWJFA`. -/
def LOWJFA.accepts {α : Type u} {Q : Type v} (A : LOWJFA α Q) : Language α :=
  {w : List α | ∃ qf ∈ A.accept, A.StepStar ([], qf) (w, A.start)}

/-- Membership in `LOWJFA.accepts`. -/
theorem LOWJFA.mem_accepts_iff {α : Type u} {Q : Type v} (A : LOWJFA α Q) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.StepStar ([], qf) (w, A.start) :=
  Iff.rfl

/-! ### GRLOWJFA and GLLOWJFA (Definitions 1 and 2) -/

/-- A generalized right linear one-way jumping finite automaton (`GRLOWJFA`,
Definition 1, ``). -/
@[ext]
structure GRLOWJFA (α : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q
  /-- Finite set of rules `R ⊆ Q × Σ⁺ × Q`. -/
  rules : Finset (JumpingRule α Q)
  /-- Every rule deletes a nonempty subword (`w ∈ Σ⁺`). -/
  nonempty_word : ∀ r ∈ rules, r.word ≠ []
  /-- Determinism: at most one target state for each `(p, w)`. -/
  deterministic : ∀ p x q₁ q₂,
    JumpingRule.mk p x q₁ ∈ rules → JumpingRule.mk p x q₂ ∈ rules → q₁ = q₂

/-- Active subwords `Σ_p` available from state `p` in a `GRLOWJFA`. -/
def GRLOWJFA.activeWords {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) (p : Q) : Set (List α) :=
  {w : List α | ∃ q : Q, JumpingRule.mk p w q ∈ A.rules}

/-- Membership in `GRLOWJFA.activeWords`. -/
theorem GRLOWJFA.mem_activeWords_iff {α : Type u} {Q : Type v} (A : GRLOWJFA α Q)
    {p : Q} {w : List α} :
    w ∈ A.activeWords p ↔ ∃ q : Q, JumpingRule.mk p w q ∈ A.rules :=
  Iff.rfl

/-- Every active word of a `GRLOWJFA` is nonempty. -/
theorem GRLOWJFA.ne_nil_of_mem_activeWords {α : Type u} {Q : Type v} (A : GRLOWJFA α Q)
    {p : Q} {w : List α} (hw : w ∈ A.activeWords p) : w ≠ [] := by
  obtain ⟨q, hr⟩ := hw
  exact A.nonempty_word _ hr

/-- Single generalized right linear one-way jumping step `↷` on configurations
`List α × Q × List α` (Definition 1, ``). -/
inductive GRLOWJFA.Step {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) :
    List α × Q × List α → List α × Q × List α → Prop
  | delete {p q : Q} {t u x v : List α}
      (hrule : JumpingRule.mk p x q ∈ A.rules)
      (hnear : RightNearest (A.activeWords p) u x) :
      GRLOWJFA.Step A (t, p, u ++ x ++ v) (t ++ u, q, v)
  | wrap {p : Q} {x y : List α}
      (hx : x ≠ [])
      (hno : ∀ w ∈ A.activeWords p, ¬ w <:+: y) :
      GRLOWJFA.Step A (x, p, y) ([], p, x ++ y)

/-- Reflexive-transitive closure `↷*` for a `GRLOWJFA`. -/
abbrev GRLOWJFA.StepStar {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) :
    List α × Q × List α → List α × Q × List α → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L_{GRL}(A)` accepted by a `GRLOWJFA`. -/
def GRLOWJFA.accepts {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) : Language α :=
  {w : List α | ∃ qf ∈ A.accept, A.StepStar ([], A.start, w) ([], qf, [])}

/-- Membership in `GRLOWJFA.accepts`. -/
theorem GRLOWJFA.mem_accepts_iff {α : Type u} {Q : Type v} (A : GRLOWJFA α Q) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.StepStar ([], A.start, w) ([], qf, []) :=
  Iff.rfl

/-- A generalized left linear one-way jumping finite automaton (`GLLOWJFA`,
Definition 2, ``). -/
@[ext]
structure GLLOWJFA (α : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q
  /-- Finite set of rules `R ⊆ Q × Σ⁺ × Q`, where `(q, w, p)` goes from `p` to `q`. -/
  rules : Finset (JumpingRule α Q)
  /-- Every rule deletes a nonempty subword (`w ∈ Σ⁺`). -/
  nonempty_word : ∀ r ∈ rules, r.word ≠ []
  /-- Determinism: at most one target state `q` for each `(p, w)`. -/
  deterministic : ∀ p x q₁ q₂,
    JumpingRule.mk q₁ x p ∈ rules → JumpingRule.mk q₂ x p ∈ rules → q₁ = q₂

/-- Active subwords `Σ_p` available from state `p` in a `GLLOWJFA`. -/
def GLLOWJFA.activeWords {α : Type u} {Q : Type v} (A : GLLOWJFA α Q) (p : Q) : Set (List α) :=
  {w : List α | ∃ q : Q, JumpingRule.mk q w p ∈ A.rules}

/-- Membership in `GLLOWJFA.activeWords`. -/
theorem GLLOWJFA.mem_activeWords_iff {α : Type u} {Q : Type v} (A : GLLOWJFA α Q)
    {p : Q} {w : List α} :
    w ∈ A.activeWords p ↔ ∃ q : Q, JumpingRule.mk q w p ∈ A.rules :=
  Iff.rfl

/-- Every active word of a `GLLOWJFA` is nonempty. -/
theorem GLLOWJFA.ne_nil_of_mem_activeWords {α : Type u} {Q : Type v} (A : GLLOWJFA α Q)
    {p : Q} {w : List α} (hw : w ∈ A.activeWords p) : w ≠ [] := by
  obtain ⟨q, hr⟩ := hw
  exact A.nonempty_word _ hr

/-- Single generalized left linear one-way jumping step `↶` on configurations
`List α × Q × List α` (Definition 2, ``). `A.Step next prev` means the automaton
moves from `prev` to `next`. -/
inductive GLLOWJFA.Step {α : Type u} {Q : Type v} (A : GLLOWJFA α Q) :
    List α × Q × List α → List α × Q × List α → Prop
  | delete {p q : Q} {v x u t : List α}
      (hrule : JumpingRule.mk q x p ∈ A.rules)
      (hnear : LeftNearest (A.activeWords p) u x) :
      GLLOWJFA.Step A (v, q, u ++ t) (v ++ x ++ u, p, t)
  | wrap {p : Q} {x y : List α}
      (hx : x ≠ [])
      (hno : ∀ w ∈ A.activeWords p, ¬ w <:+: y) :
      GLLOWJFA.Step A (y ++ x, p, []) (y, p, x)

/-- Reflexive-transitive closure `↶*` for a `GLLOWJFA`. -/
abbrev GLLOWJFA.StepStar {α : Type u} {Q : Type v} (A : GLLOWJFA α Q) :
    List α × Q × List α → List α × Q × List α → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L_{GLL}(A)` accepted by a `GLLOWJFA`. -/
def GLLOWJFA.accepts {α : Type u} {Q : Type v} (A : GLLOWJFA α Q) : Language α :=
  {w : List α | ∃ qf ∈ A.accept, A.StepStar ([], qf, []) (w, A.start, [])}

/-- Membership in `GLLOWJFA.accepts`. -/
theorem GLLOWJFA.mem_accepts_iff {α : Type u} {Q : Type v} (A : GLLOWJFA α Q) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.StepStar ([], qf, []) (w, A.start, []) :=
  Iff.rfl

/-! ### GRCOWJFA and GLCOWJFA (Definitions 3 and 4) -/

/-- A generalized right circular one-way jumping finite automaton (`GRCOWJFA`,
Definition 3, ``). -/
@[ext]
structure GRCOWJFA (α : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q
  /-- Finite set of rules `R ⊆ Q × Σ⁺ × Q`. -/
  rules : Finset (JumpingRule α Q)
  /-- Every rule deletes a nonempty subword (`w ∈ Σ⁺`). -/
  nonempty_word : ∀ r ∈ rules, r.word ≠ []
  /-- Determinism: at most one target state for each `(p, w)`. -/
  deterministic : ∀ p x q₁ q₂,
    JumpingRule.mk p x q₁ ∈ rules → JumpingRule.mk p x q₂ ∈ rules → q₁ = q₂

/-- Active subwords `Σ_p` available from state `p` in a `GRCOWJFA`. -/
def GRCOWJFA.activeWords {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) (p : Q) : Set (List α) :=
  {w : List α | ∃ q : Q, JumpingRule.mk p w q ∈ A.rules}

/-- Membership in `GRCOWJFA.activeWords`. -/
theorem GRCOWJFA.mem_activeWords_iff {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p : Q} {w : List α} :
    w ∈ A.activeWords p ↔ ∃ q : Q, JumpingRule.mk p w q ∈ A.rules :=
  Iff.rfl

/-- Every active word of a `GRCOWJFA` is nonempty. -/
theorem GRCOWJFA.ne_nil_of_mem_activeWords {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p : Q} {w : List α} (hw : w ∈ A.activeWords p) : w ≠ [] := by
  obtain ⟨q, hr⟩ := hw
  exact A.nonempty_word _ hr

/-- Single generalized right circular one-way jumping step `p u x v ∘learrowright q v u` on
configurations `Q × List α` (Definition 3, ``). -/
inductive GRCOWJFA.Step {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) :
    Q × List α → Q × List α → Prop
  | jump {p q : Q} {u x v : List α}
      (hrule : JumpingRule.mk p x q ∈ A.rules)
      (hnear : RightNearest (A.activeWords p) u x) :
      GRCOWJFA.Step A (p, u ++ x ++ v) (q, v ++ u)

/-- Reflexive-transitive closure `∘learrowright*` for a `GRCOWJFA`. -/
abbrev GRCOWJFA.StepStar {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) :
    Q × List α → Q × List α → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L_{GRC}(A)` accepted by a `GRCOWJFA`. -/
def GRCOWJFA.accepts {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) : Language α :=
  {w : List α | ∃ qf ∈ A.accept, A.StepStar (A.start, w) (qf, [])}

/-- Membership in `GRCOWJFA.accepts`. -/
theorem GRCOWJFA.mem_accepts_iff {α : Type u} {Q : Type v} (A : GRCOWJFA α Q) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.StepStar (A.start, w) (qf, []) :=
  Iff.rfl

/-- A `GRCOWJFA` step strictly decreases the remaining word length. -/
theorem GRCOWJFA.Step.length_lt {α : Type u} {Q : Type v} {A : GRCOWJFA α Q}
    {c₁ c₂ : Q × List α} (h : A.Step c₁ c₂) : c₂.2.length < c₁.2.length := by
  cases h with
  | @jump p q u x v hr _ =>
    have hx : x ≠ [] := A.nonempty_word _ hr
    have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
    simp only [List.length_append]
    omega

/-- A generalized left circular one-way jumping finite automaton (`GLCOWJFA`,
Definition 4, ``). -/
@[ext]
structure GLCOWJFA (α : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q
  /-- Finite set of rules `R ⊆ Q × Σ⁺ × Q`, where `(q, w, p)` goes from `p` to `q`. -/
  rules : Finset (JumpingRule α Q)
  /-- Every rule deletes a nonempty subword (`w ∈ Σ⁺`). -/
  nonempty_word : ∀ r ∈ rules, r.word ≠ []
  /-- Determinism: at most one target state `q` for each `(p, w)`. -/
  deterministic : ∀ p x q₁ q₂,
    JumpingRule.mk q₁ x p ∈ rules → JumpingRule.mk q₂ x p ∈ rules → q₁ = q₂

/-- Active subwords `Σ_p` available from state `p` in a `GLCOWJFA`. -/
def GLCOWJFA.activeWords {α : Type u} {Q : Type v} (A : GLCOWJFA α Q) (p : Q) : Set (List α) :=
  {w : List α | ∃ q : Q, JumpingRule.mk q w p ∈ A.rules}

/-- Membership in `GLCOWJFA.activeWords`. -/
theorem GLCOWJFA.mem_activeWords_iff {α : Type u} {Q : Type v} (A : GLCOWJFA α Q)
    {p : Q} {w : List α} :
    w ∈ A.activeWords p ↔ ∃ q : Q, JumpingRule.mk q w p ∈ A.rules :=
  Iff.rfl

/-- Every active word of a `GLCOWJFA` is nonempty. -/
theorem GLCOWJFA.ne_nil_of_mem_activeWords {α : Type u} {Q : Type v} (A : GLCOWJFA α Q)
    {p : Q} {w : List α} (hw : w ∈ A.activeWords p) : w ≠ [] := by
  obtain ⟨q, hr⟩ := hw
  exact A.nonempty_word _ hr

/-- Single generalized left circular one-way jumping step `u v q ∘learrowleft v x u p` on
configurations `List α × Q` (Definition 4, ``). `A.Step next prev` means the automaton
moves from `prev` to `next`. -/
inductive GLCOWJFA.Step {α : Type u} {Q : Type v} (A : GLCOWJFA α Q) :
    List α × Q → List α × Q → Prop
  | jump {p q : Q} {v x u : List α}
      (hrule : JumpingRule.mk q x p ∈ A.rules)
      (hnear : LeftNearest (A.activeWords p) u x) :
      GLCOWJFA.Step A (u ++ v, q) (v ++ x ++ u, p)

/-- Reflexive-transitive closure `∘learrowleft*` for a `GLCOWJFA`. -/
abbrev GLCOWJFA.StepStar {α : Type u} {Q : Type v} (A : GLCOWJFA α Q) :
    List α × Q → List α × Q → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L_{GLC}(A)` accepted by a `GLCOWJFA`. -/
def GLCOWJFA.accepts {α : Type u} {Q : Type v} (A : GLCOWJFA α Q) : Language α :=
  {w : List α | ∃ qf ∈ A.accept, A.StepStar ([], qf) (w, A.start)}

/-- Membership in `GLCOWJFA.accepts`. -/
theorem GLCOWJFA.mem_accepts_iff {α : Type u} {Q : Type v} (A : GLCOWJFA α Q) {w : List α} :
    w ∈ A.accepts ↔ ∃ qf ∈ A.accept, A.StepStar ([], qf) (w, A.start) :=
  Iff.rfl

/-! ### Lemma 1 (``) and Prepending-Rule Lemmas -/

/-- Any rule `(p, x, q) ∈ R` can be fired immediately at the front of `x ++ y` without skipping. -/
theorem GRCOWJFA.step_prepend {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p q : Q} {x y : List α} (hrule : JumpingRule.mk p x q ∈ A.rules) :
    A.Step (p, x ++ y) (q, y) := by
  have h := GRCOWJFA.Step.jump (A := A) (u := []) (x := x) (v := y) hrule
    (rightNearest_nil (fun _ hw => A.ne_nil_of_mem_activeWords hw) x)
  simpa only [List.nil_append, List.append_nil] using h

/-- **Lemma 1 (``)**: For any rule `(p, x, q) ∈ R` and words `w₁, w₂`, the
`GRCOWJFA` transitions `p x w₂ w₁ ∘learrowright q w₂ w₁` (generalizing the paper's statement
that if `p w₁ x w₂ ∘learrowright q w₂ w₁` via `(p, x, q) ∈ R`, then
`p x w₂ w₁ ∘learrowright q w₂ w₁`). -/
theorem GRCOWJFA.step_prepend_append {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p q : Q} {w₁ x w₂ : List α}
    (hrule : JumpingRule.mk p x q ∈ A.rules) :
    A.Step (p, x ++ w₂ ++ w₁) (q, w₂ ++ w₁) := by
  simpa only [List.append_assoc] using A.step_prepend (y := w₂ ++ w₁) hrule

/-- Iterated prepending-rule lemma for `GRCOWJFA`: if `(p, w₀) ∘learrowright* (q, z)`, then there
exists a word `s` (the concatenation of deleted rule labels) such that `(p, s ++ y) ∘learrowright*
(q, y)` for every suffix `y`. -/
theorem GRCOWJFA.exists_prefix_stepStar {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p q : Q} {w₀ z : List α} (h : A.StepStar (p, w₀) (q, z)) :
    ∃ s : List α, ∀ y : List α, A.StepStar (p, s ++ y) (q, y) := by
  suffices ∀ c₁ c₂ : Q × List α, A.StepStar c₁ c₂ →
      ∃ s : List α, ∀ y : List α, A.StepStar (c₁.1, s ++ y) (c₂.1, y) from
    this (p, w₀) (q, z) h
  intro c₁ c₂ hstar
  induction hstar with
  | refl =>
    exact ⟨[], fun y => Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨s, hs⟩ := ih
    cases hstep with
    | @jump pb qc u x v hrule _ =>
      refine ⟨s ++ x, fun y => ?_⟩
      rw [List.append_assoc]
      exact (hs (x ++ y)).tail (A.step_prepend hrule)

/-- Direct corollary of `GRCOWJFA.exists_prefix_stepStar`: if `(p, w₀) ∘learrowright* (q, z)`,
then `∃ s, (p, s ++ z) ∘learrowright* (q, z)`. -/
theorem GRCOWJFA.exists_prepend_stepStar {α : Type u} {Q : Type v} (A : GRCOWJFA α Q)
    {p q : Q} {w₀ z : List α} (h : A.StepStar (p, w₀) (q, z)) :
    ∃ s : List α, A.StepStar (p, s ++ z) (q, z) := by
  obtain ⟨s, hs⟩ := A.exists_prefix_stepStar h
  exact ⟨s, hs z⟩

/-- Left-circular analogue of `GRCOWJFA.step_prepend`: any rule `(q, x, p) ∈ R` can be fired
immediately at the right end of `y ++ x`. -/
theorem GLCOWJFA.step_append {α : Type u} {Q : Type v} (A : GLCOWJFA α Q)
    {p q : Q} {x y : List α} (hrule : JumpingRule.mk q x p ∈ A.rules) :
    A.Step (y, q) (y ++ x, p) := by
  have h := GLCOWJFA.Step.jump (A := A) (v := y) (x := x) (u := []) hrule
    (leftNearest_nil (fun _ hw => A.ne_nil_of_mem_activeWords hw) x)
  simpa only [List.nil_append, List.append_nil] using h

/-- Left-circular analogue of Lemma 1 (``): for any `(q, x, p) ∈ R` and words
`w₁, w₂`, the `GLCOWJFA` transitions `w₁ w₂ q ∘learrowleft w₁ w₂ x p`. -/
theorem GLCOWJFA.step_append_append {α : Type u} {Q : Type v} (A : GLCOWJFA α Q)
    {p q : Q} {w₁ x w₂ : List α}
    (hrule : JumpingRule.mk q x p ∈ A.rules) :
    A.Step (w₁ ++ w₂, q) (w₁ ++ w₂ ++ x, p) :=
  A.step_append (y := w₁ ++ w₂) hrule

/-! ### Language Predicates and Language Classes -/

/-- A language is accepted by some finite-state `ROWJFA`. -/
def IsROWJ {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : ROWJFA α Q), A.accepts = L

/-- A language is accepted by some finite-state `LOWJFA`. -/
def IsLOWJ {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : LOWJFA α Q), A.accepts = L

/-- A language is accepted by some finite-state `GRLOWJFA`. -/
def IsGRLOWJ {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : GRLOWJFA α Q), A.accepts = L

/-- A language is accepted by some finite-state `GLLOWJFA`. -/
def IsGLLOWJ {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : GLLOWJFA α Q), A.accepts = L

/-- A language is accepted by some finite-state `GRCOWJFA`. -/
def IsGRCOWJ {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : GRCOWJFA α Q), A.accepts = L

/-- A language is accepted by some finite-state `GLCOWJFA`. -/
def IsGLCOWJ {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : GLCOWJFA α Q), A.accepts = L

/-- Characterization of `IsROWJ`. -/
theorem isROWJ_iff {α : Type u} {L : Language α} :
    IsROWJ L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : ROWJFA α Q), A.accepts = L := Iff.rfl

/-- Characterization of `IsLOWJ`. -/
theorem isLOWJ_iff {α : Type u} {L : Language α} :
    IsLOWJ L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : LOWJFA α Q), A.accepts = L := Iff.rfl

/-- Characterization of `IsGRLOWJ`. -/
theorem isGRLOWJ_iff {α : Type u} {L : Language α} :
    IsGRLOWJ L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : GRLOWJFA α Q), A.accepts = L := Iff.rfl

/-- Characterization of `IsGLLOWJ`. -/
theorem isGLLOWJ_iff {α : Type u} {L : Language α} :
    IsGLLOWJ L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : GLLOWJFA α Q), A.accepts = L := Iff.rfl

/-- Characterization of `IsGRCOWJ`. -/
theorem isGRCOWJ_iff {α : Type u} {L : Language α} :
    IsGRCOWJ L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : GRCOWJFA α Q), A.accepts = L := Iff.rfl

/-- Characterization of `IsGLCOWJ`. -/
theorem isGLCOWJ_iff {α : Type u} {L : Language α} :
    IsGLCOWJ L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : GLCOWJFA α Q), A.accepts = L := Iff.rfl

/-- The class `REG` of regular languages over `α` (from Mathlib's `Language.IsRegular`). -/
def REG (α : Type u) : Set (Language α) := {L | L.IsRegular}

/-- The class `CF` of context-free languages over `α` (from Mathlib's `Language.IsContextFree`). -/
def CF (α : Type u) : Set (Language α) := {L | L.IsContextFree}

/-- The class `ROWJ` of languages accepted by `ROWJFA`s over `α`. -/
def ROWJ (α : Type u) : Set (Language α) := {L | IsROWJ L}

/-- The class `LOWJ` of languages accepted by `LOWJFA`s over `α`. -/
def LOWJ (α : Type u) : Set (Language α) := {L | IsLOWJ L}

/-- The class `GRLOWJ` of languages accepted by `GRLOWJFA`s over `α`. -/
def GRLOWJ (α : Type u) : Set (Language α) := {L | IsGRLOWJ L}

/-- The class `GLLOWJ` of languages accepted by `GLLOWJFA`s over `α`. -/
def GLLOWJ (α : Type u) : Set (Language α) := {L | IsGLLOWJ L}

/-- The class `GRCOWJ` of languages accepted by `GRCOWJFA`s over `α`. -/
def GRCOWJ (α : Type u) : Set (Language α) := {L | IsGRCOWJ L}

/-- The class `GLCOWJ` of languages accepted by `GLCOWJFA`s over `α`. -/
def GLCOWJ (α : Type u) : Set (Language α) := {L | IsGLCOWJ L}

@[simp] theorem mem_REG {α : Type u} {L : Language α} : L ∈ REG α ↔ L.IsRegular := Iff.rfl
@[simp] theorem mem_CF {α : Type u} {L : Language α} : L ∈ CF α ↔ L.IsContextFree := Iff.rfl
@[simp] theorem mem_ROWJ {α : Type u} {L : Language α} : L ∈ ROWJ α ↔ IsROWJ L := Iff.rfl
@[simp] theorem mem_LOWJ {α : Type u} {L : Language α} : L ∈ LOWJ α ↔ IsLOWJ L := Iff.rfl
@[simp] theorem mem_GRLOWJ {α : Type u} {L : Language α} : L ∈ GRLOWJ α ↔ IsGRLOWJ L := Iff.rfl
@[simp] theorem mem_GLLOWJ {α : Type u} {L : Language α} : L ∈ GLLOWJ α ↔ IsGLLOWJ L := Iff.rfl
@[simp] theorem mem_GRCOWJ {α : Type u} {L : Language α} : L ∈ GRCOWJ α ↔ IsGRCOWJ L := Iff.rfl
@[simp] theorem mem_GLCOWJ {α : Type u} {L : Language α} : L ∈ GLCOWJ α ↔ IsGLCOWJ L := Iff.rfl

/-! ### Canonical Binary and Ternary Alphabets and Dyck Language -/

/-- Binary alphabet `{a, b}` used in Examples 4, 5, 7 and Lemmas 2, 8. -/
inductive BinSym
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  deriving DecidableEq, Repr

/-- `Fintype` instance for `BinSym`. -/
instance : Fintype BinSym where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- Ternary alphabet `{a, b, c}` used in Examples 1, 2, 3, 6 and Sections 5–7. -/
inductive TriSym
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
  deriving DecidableEq, Repr

/-- `Fintype` instance for `TriSym`. -/
instance : Fintype TriSym where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- Canonical embedding of `BinSym` into `TriSym`. -/
@[expose] def binToTri : BinSym ↪ TriSym where
  toFun
    | .a => .a
    | .b => .b
  inj' x y h := by cases x <;> cases y <;> simp_all

/-- Canonical bijection from Mathlib's `DyckStep` (`U`/`D`) to `BinSym` (`a`/`b`). -/
@[expose] def dyckStepToBinSym : DyckStep ≃ BinSym where
  toFun
    | .U => .a
    | .D => .b
  invFun
    | .a => .U
    | .b => .D
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- `dyckStepToBinSym` sends `DyckStep.U` to `BinSym.a`. -/
theorem dyckStepToBinSym_U : dyckStepToBinSym DyckStep.U = BinSym.a := rfl

/-- `dyckStepToBinSym` sends `DyckStep.D` to `BinSym.b`. -/
theorem dyckStepToBinSym_D : dyckStepToBinSym DyckStep.D = BinSym.b := rfl

/-- The Dyck language `D` over `{a, b}`, defined as the image of Mathlib's `DyckWord.toList`
under `dyckStepToBinSym`. -/
def dyckLang : Language BinSym :=
  Language.map dyckStepToBinSym (Set.range DyckWord.toList)

/-- Characterization of `dyckLang` via balanced counts and non-negative prefix balance. -/
theorem mem_dyckLang_iff {w : List BinSym} :
    w ∈ dyckLang ↔
      w.count BinSym.a = w.count BinSym.b ∧
        ∀ i : ℕ, (w.take i).count BinSym.b ≤ (w.take i).count BinSym.a := by
  constructor
  · rintro ⟨u, ⟨d, rfl⟩, rfl⟩
    have hcountU : (d.toList.map dyckStepToBinSym).count BinSym.a = d.toList.count DyckStep.U :=
      List.count_map_of_injective d.toList dyckStepToBinSym dyckStepToBinSym.injective DyckStep.U
    have hcountD : (d.toList.map dyckStepToBinSym).count BinSym.b = d.toList.count DyckStep.D :=
      List.count_map_of_injective d.toList dyckStepToBinSym dyckStepToBinSym.injective DyckStep.D
    refine ⟨?_, ?_⟩
    · rw [hcountU, hcountD]
      exact d.count_U_eq_count_D
    · intro i
      rw [← List.map_take]
      have hU : ((d.toList.take i).map dyckStepToBinSym).count BinSym.a =
          (d.toList.take i).count DyckStep.U :=
        List.count_map_of_injective (d.toList.take i) dyckStepToBinSym
          dyckStepToBinSym.injective DyckStep.U
      have hD : ((d.toList.take i).map dyckStepToBinSym).count BinSym.b =
          (d.toList.take i).count DyckStep.D :=
        List.count_map_of_injective (d.toList.take i) dyckStepToBinSym
          dyckStepToBinSym.injective DyckStep.D
      rw [hU, hD]
      exact d.count_D_le_count_U i
  · rintro ⟨heq, hpref⟩
    let u := w.map dyckStepToBinSym.symm
    have hcountU : u.count DyckStep.U = w.count BinSym.a :=
      List.count_map_of_injective w dyckStepToBinSym.symm
        dyckStepToBinSym.symm.injective BinSym.a
    have hcountD : u.count DyckStep.D = w.count BinSym.b :=
      List.count_map_of_injective w dyckStepToBinSym.symm
        dyckStepToBinSym.symm.injective BinSym.b
    let d : DyckWord := ⟨u, by rw [hcountU, hcountD, heq], fun i => by
      have hU : (u.take i).count DyckStep.U = (w.take i).count BinSym.a := by
        rw [show u.take i = (w.take i).map dyckStepToBinSym.symm from (List.map_take ..).symm]
        exact List.count_map_of_injective (w.take i) dyckStepToBinSym.symm
          dyckStepToBinSym.symm.injective BinSym.a
      have hD : (u.take i).count DyckStep.D = (w.take i).count BinSym.b := by
        rw [show u.take i = (w.take i).map dyckStepToBinSym.symm from (List.map_take ..).symm]
        exact List.count_map_of_injective (w.take i) dyckStepToBinSym.symm
          dyckStepToBinSym.symm.injective BinSym.b
      rw [hU, hD]
      exact hpref i⟩
    refine ⟨u, ⟨d, rfl⟩, ?_⟩
    simp [u]

/-- Every word `aⁿ bⁿ` belongs to `dyckLang`. -/
theorem replicate_ab_mem_dyckLang (n : ℕ) :
    List.replicate n BinSym.a ++ List.replicate n BinSym.b ∈ dyckLang := by
  rw [mem_dyckLang_iff]
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  refine ⟨?_, ?_⟩
  · simp [List.count_replicate, hab, hba]
  · intro i
    rw [List.take_append, List.count_append, List.count_append]
    simp only [List.take_replicate, List.length_replicate, List.count_replicate,
      beq_self_eq_true, ↓reduceIte, hab, hba, Bool.false_eq_true]
    omega

/-- No word in `dyckLang` ends with `a`. -/
theorem not_append_a_mem_dyckLang (w : List BinSym) : w ++ [BinSym.a] ∉ dyckLang := by
  intro h
  rw [mem_dyckLang_iff] at h
  rcases h with ⟨heq, hpref⟩
  have hi := hpref w.length
  have hab : (BinSym.a == BinSym.b) = false := rfl
  simp only [List.take_left', List.count_append, List.count_singleton, beq_self_eq_true,
    ↓reduceIte, hab, Bool.false_eq_true] at heq hi
  omega

/-- The empty word belongs to `dyckLang`. -/
theorem nil_mem_dyckLang : ([] : List BinSym) ∈ dyckLang := by
  rw [mem_dyckLang_iff]
  simp

/-! ### Alphabet-Embedding Transfer Lemmas -/

private lemma list_map_eq_append_iff {α β : Type*} (f : α → β) {w : List α} {x y : List β} :
    w.map f = x ++ y ↔ ∃ u v : List α, w = u ++ v ∧ u.map f = x ∧ v.map f = y := by
  constructor
  · intro h
    refine ⟨w.take x.length, w.drop x.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
    · rw [List.map_take, h, List.take_left]
    · rw [List.map_drop, h, List.drop_left]
  · rintro ⟨u, v, rfl, rfl, rfl⟩
    rw [List.map_append]

private lemma list_map_eq_append3_iff {α β : Type*} (f : α → β) {w : List α} {x y z : List β} :
    w.map f = x ++ y ++ z ↔
      ∃ u v t : List α, w = u ++ v ++ t ∧ u.map f = x ∧ v.map f = y ∧ t.map f = z := by
  constructor
  · intro h
    obtain ⟨uv, t, rfl, huv, rfl⟩ := (list_map_eq_append_iff f).mp h
    obtain ⟨u, v, rfl, rfl, rfl⟩ := (list_map_eq_append_iff f).mp huv
    exact ⟨u, v, t, rfl, rfl, rfl, rfl⟩
  · rintro ⟨u, v, t, rfl, rfl, rfl, rfl⟩
    simp [List.map_append]

private lemma infix_map_iff_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {u v : List α} : u.map f <:+: v.map f ↔ u <:+: v := by
  constructor
  · rintro ⟨s, t, h⟩
    obtain ⟨s', u', t', rfl, _, hu', _⟩ := (list_map_eq_append3_iff f).mp h.symm
    have : u' = u := List.map_injective_iff.mpr hf hu'
    subst this
    exact ⟨s', t', rfl⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨s.map f, t.map f, by simp [List.map_append]⟩

/-- Embed a `GRCOWJFA` along an injective alphabet map `f : α ↪ β`. -/
noncomputable def GRCOWJFA.mapSym {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRCOWJFA α Q) : GRCOWJFA β Q where
  start := A.start
  accept := A.accept
  rules := by
    classical
    exact A.rules.image (JumpingRule.mapSym f)
  nonempty_word := by
    classical
    intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
    simpa only [JumpingRule.mapSym, ne_eq, List.map_eq_nil_iff] using A.nonempty_word r' hr'
  deterministic := by
    classical
    intro p x q₁ q₂ h₁ h₂
    obtain ⟨r₁, hr₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨r₂, hr₂, hEq₂⟩ := Finset.mem_image.mp h₂
    cases r₁ with | mk l₁ w₁ t₁ =>
    cases r₂ with | mk l₂ w₂ t₂ =>
    simp only [JumpingRule.mapSym, JumpingRule.mk.injEq] at hEq₁ hEq₂
    rcases hEq₁ with ⟨rfl, rfl, rfl⟩
    rcases hEq₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.map_injective_iff.mpr f.injective hw
    subst hw'
    exact A.deterministic _ _ t₁ t₂ hr₁ hr₂

/-- The mapped `GRCOWJFA` has the same start state. -/
@[simp] theorem GRCOWJFA.mapSym_start {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRCOWJFA α Q) : (A.mapSym f).start = A.start := by cases A; rfl

/-- The mapped `GRCOWJFA` has the same accepting states. -/
@[simp] theorem GRCOWJFA.mapSym_accept {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRCOWJFA α Q) : (A.mapSym f).accept = A.accept := by cases A; rfl

/-- Rule membership in `GRCOWJFA.mapSym`. -/
theorem GRCOWJFA.mem_mapSym_rules_iff {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRCOWJFA α Q) {p q : Q} {x : List β} :
    JumpingRule.mk p x q ∈ (A.mapSym f).rules ↔
      ∃ x₀, x₀.map f = x ∧ JumpingRule.mk p x₀ q ∈ A.rules := by
  classical
  simp only [GRCOWJFA.mapSym, Finset.mem_image]
  constructor
  · rintro ⟨⟨p', x₀, q'⟩, hr, hEq⟩
    simp only [JumpingRule.mapSym, JumpingRule.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨x₀, rfl, hr⟩
  · rintro ⟨x₀, rfl, hr⟩
    exact ⟨⟨p, x₀, q⟩, hr, rfl⟩

/-- The mapped `GRCOWJFA` accepts precisely `Language.map f A.accepts`. -/
theorem GRCOWJFA.accepts_mapSym {α : Type u} {β : Type w} {Q : Type v}
    (f : α ↪ β) (A : GRCOWJFA α Q) :
    (A.mapSym f).accepts = Language.map f A.accepts := by
  classical
  have hrule_iff : ∀ p x q, JumpingRule.mk p x q ∈ (A.mapSym f).rules ↔
      ∃ x₀, x₀.map f = x ∧ JumpingRule.mk p x₀ q ∈ A.rules := by
    intro p x q
    simp only [GRCOWJFA.mapSym, Finset.mem_image]
    constructor
    · rintro ⟨⟨p', x₀, q'⟩, hr, hEq⟩
      simp only [JumpingRule.mapSym, JumpingRule.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact ⟨x₀, rfl, hr⟩
    · rintro ⟨x₀, rfl, hr⟩
      exact ⟨⟨p, x₀, q⟩, hr, rfl⟩
  have hstep_fwd : ∀ {p q : Q} {w₁ w₂ : List α},
      A.Step (p, w₁) (q, w₂) → (A.mapSym f).Step (p, w₁.map f) (q, w₂.map f) := by
    intro p q w₁ w₂ h
    cases h with
    | @jump p q u x v hr hnear =>
      rw [List.map_append, List.map_append, List.map_append]
      apply GRCOWJFA.Step.jump ((hrule_iff p (x.map f) q).mpr ⟨x, rfl, hr⟩)
      refine ⟨?_, ?_⟩
      · intro w' hw' hinf
        obtain ⟨q', hr'⟩ := hw'
        obtain ⟨w₀, rfl, hr₀⟩ := (hrule_iff p w' q').mp hr'
        exact hnear.1 w₀ ⟨q', hr₀⟩ ((infix_map_iff_of_injective f.injective).mp hinf)
      · intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq
        obtain ⟨u₁', u₂', rfl, rfl, rfl⟩ := (list_map_eq_append_iff f).mp hu
        obtain ⟨x₁', x₂', rfl, rfl, rfl⟩ := (list_map_eq_append_iff f).mp hx
        have heq' : u₂' ++ x₁' = x₁' ++ x₂' := by
          apply List.map_injective_iff.mpr f.injective
          simpa only [List.map_append] using heq
        exact hnear.2 u₁' u₂' x₁' x₂'
          (by simpa only [ne_eq, List.map_eq_nil_iff] using hu₂)
          (by simpa only [ne_eq, List.map_eq_nil_iff] using hx₁) rfl rfl heq'
  have hstep_bwd : ∀ {p q : Q} {w₁ : List α} {z : List β},
      (A.mapSym f).Step (p, w₁.map f) (q, z) →
        ∃ w₂ : List α, z = w₂.map f ∧ A.Step (p, w₁) (q, w₂) := by
    intro p q w₁ z h
    generalize hc : (p, w₁.map f) = c₁ at h
    cases h with
    | @jump p' q' u x v hr hnear =>
      rcases Prod.mk.inj hc with ⟨rfl, heq⟩
      obtain ⟨u', x', v', rfl, rfl, rfl, rfl⟩ := (list_map_eq_append3_iff f).mp heq
      obtain ⟨x₀, hx₀, hr₀⟩ := (hrule_iff p (x'.map f) q).mp hr
      have hx' : x₀ = x' := List.map_injective_iff.mpr f.injective hx₀
      subst hx'
      refine ⟨v' ++ u', by rw [List.map_append], ?_⟩
      apply GRCOWJFA.Step.jump hr₀
      refine ⟨?_, ?_⟩
      · intro w₀ hw₀ hinf
        obtain ⟨q'', hr'⟩ := hw₀
        exact hnear.1 (w₀.map f) ⟨q'', (hrule_iff p (w₀.map f) q'').mpr ⟨w₀, rfl, hr'⟩⟩
          ((infix_map_iff_of_injective f.injective).mpr hinf)
      · intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq'
        exact hnear.2 (u₁.map f) (u₂.map f) (x₁.map f) (x₂.map f)
          (by simpa only [ne_eq, List.map_eq_nil_iff] using hu₂)
          (by simpa only [ne_eq, List.map_eq_nil_iff] using hx₁)
          (by rw [hu, List.map_append]) (by rw [hx, List.map_append])
          (by rw [← List.map_append, heq'])
  have hall_range : ∀ {c₁ c₂ : Q × List β},
      (A.mapSym f).StepStar c₁ c₂ → (∀ a ∈ c₂.2, a ∈ Set.range f) →
        ∀ a ∈ c₁.2, a ∈ Set.range f := by
    intro c₁ c₂ hstar
    induction hstar with
    | refl => exact id
    | @tail b c _ hstep ih =>
      intro hc
      apply ih
      cases hstep with
      | @jump pb qc u x v hr _ =>
        obtain ⟨x₀, rfl, _⟩ := (hrule_iff pb x qc).mp hr
        intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact hc a (List.mem_append_right _ ha)
        · obtain ⟨a₀, _, rfl⟩ := List.mem_map.mp ha
          exact ⟨a₀, rfl⟩
        · exact hc a (List.mem_append_left _ ha)
  ext w
  constructor
  · rintro ⟨qf, hqf, hstar⟩
    have hw_range : ∀ a ∈ w, a ∈ Set.range f := hall_range hstar (by simp)
    have hex : ∃ w₀ : List α, w₀.map f = w := by
      clear hstar
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons a t ih =>
        obtain ⟨a₀, rfl⟩ := hw_range a List.mem_cons_self
        obtain ⟨t₀, rfl⟩ := ih (fun b hb => hw_range b (List.mem_cons_of_mem _ hb))
        exact ⟨a₀ :: t₀, rfl⟩
    obtain ⟨w₀, rfl⟩ := hex
    refine ⟨w₀, ?_, rfl⟩
    have hlift : ∀ {c₁ c₂ : Q × List β}, (A.mapSym f).StepStar c₁ c₂ →
        ∀ w₁ : List α, c₁.2 = w₁.map f →
          ∃ w₂ : List α, c₂.2 = w₂.map f ∧ A.StepStar (c₁.1, w₁) (c₂.1, w₂) := by
      intro c₁ c₂ hs
      induction hs with
      | refl =>
        intro w₁ hw₁
        exact ⟨w₁, hw₁, Relation.ReflTransGen.refl⟩
      | @tail b c _ hstep ih =>
        intro w₁ hw₁
        obtain ⟨wb, hwb, hsb⟩ := ih w₁ hw₁
        have hstep' : (A.mapSym f).Step (b.1, wb.map f) (c.1, c.2) := by
          simpa only [← hwb] using hstep
        obtain ⟨wc, hwc, hsc⟩ := hstep_bwd hstep'
        exact ⟨wc, hwc, hsb.tail hsc⟩
    obtain ⟨w₂, hw₂, hs₂⟩ := hlift hstar w₀ rfl
    have hw₂nil : w₂ = [] := List.map_eq_nil_iff.mp hw₂.symm
    subst hw₂nil
    exact ⟨qf, hqf, hs₂⟩
  · rintro ⟨w₀, ⟨qf, hqf, hstar⟩, rfl⟩
    refine ⟨qf, hqf, ?_⟩
    have hpush : ∀ {c₁ c₂ : Q × List α}, A.StepStar c₁ c₂ →
        (A.mapSym f).StepStar (c₁.1, c₁.2.map f) (c₂.1, c₂.2.map f) := by
      intro c₁ c₂ hs
      induction hs with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih => exact ih.tail (hstep_fwd hstep)
    simpa only [List.map_nil, GRCOWJFA.mapSym] using hpush hstar

/-- Mapping a language along an injective alphabet map `f : α ↪ β` preserves and reflects
membership in `GRCOWJ`. -/
theorem isGRCOWJ_map_iff {α : Type u} {β : Type w} (f : α ↪ β) {L : Language α} :
    IsGRCOWJ (Language.map f L) ↔ IsGRCOWJ L := by
  classical
  constructor
  · rintro ⟨Q, hfin, A, hA⟩
    let filtRules : Finset (JumpingRule α Q) :=
      A.rules.biUnion fun r =>
        if h : ∃ w₀ : List α, w₀.map f = r.word then
          {JumpingRule.mk r.left h.choose r.right}
        else ∅
    have hmem_filt : ∀ p x₀ q, JumpingRule.mk p x₀ q ∈ filtRules ↔
        JumpingRule.mk p (x₀.map f) q ∈ A.rules := by
      intro p x₀ q
      simp only [filtRules, Finset.mem_biUnion]
      constructor
      · rintro ⟨r, hr, hmem⟩
        split_ifs at hmem with hex
        · simp only [Finset.mem_singleton, JumpingRule.mk.injEq] at hmem
          rcases hmem with ⟨rfl, hx₀, rfl⟩
          have : x₀.map f = r.word := by rw [hx₀, hex.choose_spec]
          simpa only [this] using hr
        · simp at hmem
      · intro hr
        refine ⟨JumpingRule.mk p (x₀.map f) q, hr, ?_⟩
        have hex : ∃ w₀ : List α, w₀.map f = x₀.map f := ⟨x₀, rfl⟩
        simp only [hex, ↓reduceDIte, Finset.mem_singleton, JumpingRule.mk.injEq, true_and, and_true]
        exact (List.map_injective_iff.mpr f.injective hex.choose_spec).symm
    let B : GRCOWJFA α Q :=
      { start := A.start
        accept := A.accept
        rules := filtRules
        nonempty_word := by
          intro r hr
          cases r with | mk p x₀ q =>
          have hr' := (hmem_filt p x₀ q).mp hr
          have hne := A.nonempty_word _ hr'
          intro hx₀
          subst hx₀
          exact hne rfl
        deterministic := by
          intro p x₀ q₁ q₂ h₁ h₂
          exact A.deterministic p (x₀.map f) q₁ q₂
            ((hmem_filt p x₀ q₁).mp h₁) ((hmem_filt p x₀ q₂).mp h₂) }
    refine ⟨Q, hfin, B, ?_⟩
    have hstep_iff : ∀ {p q : Q} {w₁ : List α} {z : List β},
        A.Step (p, w₁.map f) (q, z) ↔ ∃ w₂ : List α, z = w₂.map f ∧ B.Step (p, w₁) (q, w₂) := by
      intro p q w₁ z
      constructor
      · intro h
        generalize hc : (p, w₁.map f) = c₁ at h
        cases h with
        | @jump p' q' u x v hr hnear =>
          rcases Prod.mk.inj hc with ⟨rfl, heq⟩
          obtain ⟨u', x', v', rfl, rfl, rfl, rfl⟩ := (list_map_eq_append3_iff f).mp heq
          refine ⟨v' ++ u', by rw [List.map_append], ?_⟩
          apply GRCOWJFA.Step.jump ((hmem_filt p x' q).mpr hr)
          refine ⟨?_, ?_⟩
          · intro w₀ hw₀ hinf
            obtain ⟨q'', hr'⟩ := hw₀
            exact hnear.1 (w₀.map f) ⟨q'', (hmem_filt p w₀ q'').mp hr'⟩
              ((infix_map_iff_of_injective f.injective).mpr hinf)
          · intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq'
            exact hnear.2 (u₁.map f) (u₂.map f) (x₁.map f) (x₂.map f)
              (by simpa only [ne_eq, List.map_eq_nil_iff] using hu₂)
              (by simpa only [ne_eq, List.map_eq_nil_iff] using hx₁)
              (by rw [hu, List.map_append]) (by rw [hx, List.map_append])
              (by rw [← List.map_append, heq'])
      · rintro ⟨w₂, rfl, h⟩
        cases h with
        | @jump p q u x v hr hnear =>
          rw [List.map_append, List.map_append, List.map_append]
          apply GRCOWJFA.Step.jump ((hmem_filt p x q).mp hr)
          refine ⟨?_, ?_⟩
          · intro w' hw' hinf
            obtain ⟨s, t, hst⟩ := hinf
            obtain ⟨s', w₀, t', rfl, _, rfl, _⟩ := (list_map_eq_append3_iff f).mp hst.symm
            obtain ⟨q', hr'⟩ := hw'
            exact hnear.1 w₀ ⟨q', (hmem_filt p w₀ q').mpr hr'⟩ ⟨s', t', rfl⟩
          · intro u₁ u₂ x₁ x₂ hu₂ hx₁ hu hx heq'
            obtain ⟨u₁', u₂', rfl, rfl, rfl⟩ := (list_map_eq_append_iff f).mp hu
            obtain ⟨x₁', x₂', rfl, rfl, rfl⟩ := (list_map_eq_append_iff f).mp hx
            have heq'' : u₂' ++ x₁' = x₁' ++ x₂' := by
              apply List.map_injective_iff.mpr f.injective
              simpa only [List.map_append] using heq'
            exact hnear.2 u₁' u₂' x₁' x₂'
              (by simpa only [ne_eq, List.map_eq_nil_iff] using hu₂)
              (by simpa only [ne_eq, List.map_eq_nil_iff] using hx₁) rfl rfl heq''
    ext w
    have hmem : w ∈ L ↔ w.map f ∈ Language.map f L := by
      constructor
      · intro hw; exact ⟨w, hw, rfl⟩
      · rintro ⟨w', hw', hEq⟩
        have := List.map_injective_iff.mpr f.injective hEq
        rwa [← this]
    rw [hmem, ← hA]
    constructor
    · rintro ⟨qf, hqf, hstar⟩
      refine ⟨qf, hqf, ?_⟩
      have hpush : ∀ {c₁ c₂ : Q × List α}, B.StepStar c₁ c₂ →
          A.StepStar (c₁.1, c₁.2.map f) (c₂.1, c₂.2.map f) := by
        intro c₁ c₂ hs
        induction hs with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hstep ih =>
          exact ih.tail ((hstep_iff (w₁ := b.2)).mpr ⟨c.2, rfl, hstep⟩)
      simpa only [List.map_nil] using hpush hstar
    · rintro ⟨qf, hqf, hstar⟩
      have hpull : ∀ {c₁ c₂ : Q × List β}, A.StepStar c₁ c₂ →
          ∀ w₁ : List α, c₁.2 = w₁.map f →
            ∃ w₂ : List α, c₂.2 = w₂.map f ∧ B.StepStar (c₁.1, w₁) (c₂.1, w₂) := by
        intro c₁ c₂ hs
        induction hs with
        | refl =>
          intro w₁ hw₁
          exact ⟨w₁, hw₁, Relation.ReflTransGen.refl⟩
        | @tail b c _ hstep ih =>
          intro w₁ hw₁
          obtain ⟨wb, hwb, hsb⟩ := ih w₁ hw₁
          have hstep' : A.Step (b.1, wb.map f) (c.1, c.2) := by
            simpa only [← hwb] using hstep
          obtain ⟨wc, hwc, hsc⟩ := (hstep_iff (w₁ := wb)).mp hstep'
          exact ⟨wc, hwc, hsb.tail hsc⟩
      obtain ⟨w₂, hw₂, hs₂⟩ := hpull hstar w rfl
      have hw₂nil : w₂ = [] := List.map_eq_nil_iff.mp hw₂.symm
      subst hw₂nil
      exact ⟨qf, hqf, hs₂⟩
  · rintro ⟨Q, hfin, A, rfl⟩
    exact ⟨Q, hfin, A.mapSym f, A.accepts_mapSym f⟩

/-- Any finite alphabet with `2 ≤ Fintype.card α` admits an embedding of `BinSym`. -/
theorem exists_embedding_binSym {α : Type u} [Fintype α] (h : 2 ≤ Fintype.card α) :
    Nonempty (BinSym ↪ α) := by
  have hcard : Fintype.card BinSym = 2 := rfl
  exact Function.Embedding.nonempty_of_card_le (hcard ▸ h)

/-- Any finite alphabet with `3 ≤ Fintype.card α` admits an embedding of `TriSym`. -/
theorem exists_embedding_triSym {α : Type u} [Fintype α] (h : 3 ≤ Fintype.card α) :
    Nonempty (TriSym ↪ α) := by
  have hcard : Fintype.card TriSym = 3 := rfl
  exact Function.Embedding.nonempty_of_card_le (hcard ▸ h)

end Papers.arxiv_2106_03852

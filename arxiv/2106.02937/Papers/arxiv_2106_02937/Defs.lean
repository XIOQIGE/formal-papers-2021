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

public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Linear One-Way Jumping Finite Automata: Core Definitions

Core definitions and basic API for `arXiv:2106.02937` ("Generalized Linear One-Way Jumping Finite
Automata" by Ujjwal Kumar Mishra, Kalpana Mahalingam, and Rama Raghavan), covering Section 2
(`ROWJFA`, `LOWJFA`) and Section 3 (`GRLOWJFA`, `GLLOWJFA`), together with the standard witness
alphabets (`Alpha2`, `Alpha3`) and languages (`dyckLang`, `dyckC`, `anbnLang`, `nonrowjLang`,
`equalABC`).

## Main definitions

- `Papers.arxiv_2106_02937.ROWJFA`, `LOWJFA`, `IsROWJ`, `IsLOWJ`: right and left one-way
  jumping finite automata and their language classes (`main.tex:66-70`).
- `Papers.arxiv_2106_02937.JumpConfig`, `GRLOWJFA`, `GLLOWJFA`, `IsGRLOWJ`, `IsGLLOWJ`:
  generalized right and left linear one-way jumping finite automata and their language classes
  (Definitions `grld` and `glld`, `main.tex:107-135`).
- `Papers.arxiv_2106_02937.Alpha2`, `Alpha3`, `dyckLang`, `dyckC`, `anbnLang`, `nonrowjLang`,
  `equalABC`: concrete alphabets and witness languages used across Sections 2–7.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### Standard Binary and Ternary Alphabets -/

/-- Binary alphabet `{a, b}` used in examples and separation results. -/
inductive Alpha2 : Type
  | a
  | b
  deriving DecidableEq, Repr

instance : Fintype Alpha2 where
  elems := {.a, .b}
  complete x := by cases x <;> simp

instance : Nonempty Alpha2 := ⟨.a⟩

/-- Ternary alphabet `{a, b, c}` used in the `Dc` and Chomsky-hierarchy separation results. -/
inductive Alpha3 : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

instance : Fintype Alpha3 where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

instance : Nonempty Alpha3 := ⟨.a⟩

/-- Canonical embedding `{a, b} ↪ {a, b, c}`. -/
@[expose] def Alpha2.toAlpha3 : Alpha2 → Alpha3
  | .a => .a
  | .b => .b

lemma Alpha2.toAlpha3_injective : Function.Injective Alpha2.toAlpha3 := by
  intro x y h
  cases x <;> cases y <;> simp [Alpha2.toAlpha3] at h ⊢

/-- Involution swapping `a` and `b` on `Alpha2`. -/
@[expose] def Alpha2.swap : Alpha2 ≃ Alpha2 where
  toFun
    | .a => .b
    | .b => .a
  invFun
    | .a => .b
    | .b => .a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Involution swapping `a` and `b` while fixing `c` on `Alpha3`. -/
@[expose] def Alpha3.swapAB : Alpha3 ≃ Alpha3 where
  toFun
    | .a => .b
    | .b => .a
    | .c => .c
  invFun
    | .a => .b
    | .b => .a
    | .c => .c
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-! ### Section 2: Right and Left One-Way Jumping Finite Automata (`ROWJFA`, `LOWJFA`) -/

/-- A right one-way jumping finite automaton (`ROWJFA`, Section 2, `main.tex:66-67`):
a tuple `(Σ, Q, q₀, F, R)` with deterministic single-symbol rules `R ⊆ Q × α × Q`. -/
@[ext] structure ROWJFA (α : Type*) (Q : Type*) where
  /-- The starting state `q₀`. -/
  start : Q
  /-- The set of final states `F ⊆ Q`. -/
  accept : Set Q
  /-- The set of transition rules `R ⊆ Q × α × Q`. -/
  rules : Set (Q × α × Q)
  /-- Determinism: for each `p ∈ Q` and `a ∈ Σ`, there is at most one `q` with `(p, a, q) ∈ R`. -/
  det : ∀ {p a q₁ q₂}, (p, a, q₁) ∈ rules → (p, a, q₂) ∈ rules → q₁ = q₂

/-- The set `Σ_{R, p}` of symbols readable from state `p` in a `ROWJFA`. -/
def ROWJFA.activeAlphabet {α Q : Type*} (A : ROWJFA α Q) (p : Q) : Set α :=
  {b | ∃ q, (p, b, q) ∈ A.rules}

/-- One-step right one-way jumping relation `pxay ↻ qyx` (`main.tex:67`). -/
inductive ROWJFA.Step {α Q : Type*} (A : ROWJFA α Q) : Q × List α → Q × List α → Prop
  | jump {p q : Q} {a : α} {x y : List α}
      (hrule : (p, a, q) ∈ A.rules)
      (hskip : ∀ b ∈ x, b ∉ A.activeAlphabet p) :
      ROWJFA.Step A (p, x ++ a :: y) (q, y ++ x)

/-- Reflexive-transitive closure `↻*` of the `ROWJFA` step relation. -/
abbrev ROWJFA.Steps {α Q : Type*} (A : ROWJFA α Q) : Q × List α → Q × List α → Prop :=
  Relation.ReflTransGen A.Step

/-- The language `L_R(A)` accepted by a `ROWJFA` (`main.tex:67`). -/
def ROWJFA.language {α Q : Type*} (A : ROWJFA α Q) : Language α :=
  {w | ∃ qf ∈ A.accept, A.Steps (A.start, w) (qf, [])}

/-- The class `ROWJ` of languages accepted by some finite-state `ROWJFA`. -/
def IsROWJ {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : ROWJFA α Q), A.language = L

/-- A left one-way jumping finite automaton (`LOWJFA`, Section 2, `main.tex:69`):
a tuple `(Σ, Q, q₀, F, R)` with deterministic single-symbol rules `(q, a, p) ∈ R` taking state `p`
to state `q` after deleting `a`. -/
@[ext] structure LOWJFA (α : Type*) (Q : Type*) where
  /-- The starting state `q₀`. -/
  start : Q
  /-- The set of final states `F ⊆ Q`. -/
  accept : Set Q
  /-- The set of transition rules `(q, a, p) ∈ R`. -/
  rules : Set (Q × α × Q)
  /-- Determinism: for each `p ∈ Q` and `a ∈ Σ`, there is at most one `q` with `(q, a, p) ∈ R`. -/
  det : ∀ {p a q₁ q₂}, (q₁, a, p) ∈ rules → (q₂, a, p) ∈ rules → q₁ = q₂

/-- The set `Σ_{R, p}` of symbols readable from state `p` in a `LOWJFA`. -/
def LOWJFA.activeAlphabet {α Q : Type*} (A : LOWJFA α Q) (p : Q) : Set α :=
  {b | ∃ q, (q, b, p) ∈ A.rules}

/-- One-step left one-way jumping relation `xyq ↺ yaxp` (`main.tex:69`), oriented from source
configuration `(yax, p)` to target configuration `(xy, q)`. -/
inductive LOWJFA.Step {α Q : Type*} (A : LOWJFA α Q) : List α × Q → List α × Q → Prop
  | jump {p q : Q} {a : α} {x y : List α}
      (hrule : (q, a, p) ∈ A.rules)
      (hskip : ∀ b ∈ x, b ∉ A.activeAlphabet p) :
      LOWJFA.Step A (y ++ a :: x, p) (x ++ y, q)

/-- Reflexive-transitive closure of the `LOWJFA` step relation. -/
abbrev LOWJFA.Steps {α Q : Type*} (A : LOWJFA α Q) : List α × Q → List α × Q → Prop :=
  Relation.ReflTransGen A.Step

/-- The language `L_L(A)` accepted by a `LOWJFA` (`main.tex:69`). -/
def LOWJFA.language {α Q : Type*} (A : LOWJFA α Q) : Language α :=
  {w | ∃ qf ∈ A.accept, A.Steps (w, A.start) ([], qf)}

/-- The class `LOWJ` of languages accepted by some finite-state `LOWJFA`. -/
def IsLOWJ {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : LOWJFA α Q), A.language = L

/-! ### Section 3: Generalized Linear One-Way Jumping Finite Automata (`GRLOWJFA`, `GLLOWJFA`) -/

/-- A configuration `t p y ∈ Σ* Q Σ*` of a generalized linear one-way jumping finite automaton
(Definitions `grld` and `glld`, `main.tex:108, 124`). -/
@[ext] structure JumpConfig (α : Type*) (Q : Type*) where
  /-- The tape prefix to the left of the reading head. -/
  left : List α
  /-- The current control state. -/
  state : Q
  /-- The tape suffix to the right of the reading head. -/
  right : List α
  deriving DecidableEq

/-- The right-overlap prohibition `u₂ x₁ ≠ x` for nonempty suffix `u₂` of `u` and nonempty prefix
`x₁` of `x` (Definition `grld` item 1, `main.tex:115`). -/
def NoRightOverlap {α : Type*} (u x : List α) : Prop :=
  ∀ u₁ u₂ x₁ x₂, u = u₁ ++ u₂ → x = x₁ ++ x₂ → u₂ ≠ [] → x₁ ≠ [] → u₂ ++ x₁ ≠ x

/-- The left-overlap prohibition `x₂ u₁ ≠ x` for nonempty suffix `x₂` of `x` and nonempty prefix
`u₁` of `u` (Definition `glld` item 1, `main.tex:129`). -/
def NoLeftOverlap {α : Type*} (x u : List α) : Prop :=
  ∀ x₁ x₂ u₁ u₂, x = x₁ ++ x₂ → u = u₁ ++ u₂ → x₂ ≠ [] → u₁ ≠ [] → x₂ ++ u₁ ≠ x

/-- A generalized right linear one-way jumping finite automaton (`GRLOWJFA`, Definition `grld`,
`main.tex:107-120`). -/
@[ext] structure GRLOWJFA (α : Type*) (Q : Type*) where
  /-- The starting state `q₀`. -/
  start : Q
  /-- The set of final states `F ⊆ Q`. -/
  accept : Set Q
  /-- The finite set of transition rules `R ⊆ Q × Σ⁺ × Q`. -/
  rules : Set (Q × List α × Q)
  /-- Finiteness of `R`. -/
  rules_finite : rules.Finite
  /-- Every rule word belongs to `Σ⁺`. -/
  nonempty_word : ∀ {p w q}, (p, w, q) ∈ rules → w ≠ []
  /-- Determinism: for each `p ∈ Q` and `w ∈ Σ⁺`, at most one `q` satisfies `(p, w, q) ∈ R`. -/
  det : ∀ {p w q₁ q₂}, (p, w, q₁) ∈ rules → (p, w, q₂) ∈ rules → q₁ = q₂

/-- The set `Σ_{R, p} = {w ∈ Σ⁺ | ∃ q, (p, w, q) ∈ R}` for a `GRLOWJFA` (`main.tex:108-109`). -/
def GRLOWJFA.activeWords {α Q : Type*} (A : GRLOWJFA α Q) (p : Q) : Set (List α) :=
  {w | ∃ q, (p, w, q) ∈ A.rules}

/-- Predicate stating that `u` contains no word from `Σ_{R, p}` as a subword (`main.tex:114`). -/
def GRLOWJFA.NoActiveSubword {α Q : Type*} (A : GRLOWJFA α Q) (p : Q) (u : List α) : Prop :=
  ∀ w ∈ A.activeWords p, ¬ (w <:+: u)

/-- One-step generalized right linear one-way jumping relation `↷_A` (Definition `grld`,
`main.tex:112-117`). -/
inductive GRLOWJFA.Step {α Q : Type*} (A : GRLOWJFA α Q) :
    JumpConfig α Q → JumpConfig α Q → Prop
  | jump {t u x v : List α} {p q : Q}
      (hrule : (p, x, q) ∈ A.rules)
      (hsub : A.NoActiveSubword p u)
      (hov : NoRightOverlap u x) :
      GRLOWJFA.Step A ⟨t, p, u ++ x ++ v⟩ ⟨t ++ u, q, v⟩
  | wrap {x y : List α} {p : Q}
      (hx : x ≠ [])
      (hsub : A.NoActiveSubword p y) :
      GRLOWJFA.Step A ⟨x, p, y⟩ ⟨[], p, x ++ y⟩

/-- Reflexive-transitive closure `↷*` of the `GRLOWJFA` step relation. -/
abbrev GRLOWJFA.Steps {α Q : Type*} (A : GRLOWJFA α Q) :
    JumpConfig α Q → JumpConfig α Q → Prop :=
  Relation.ReflTransGen A.Step

/-- The language `L_GRL(A)` accepted by a `GRLOWJFA` (`main.tex:119`). -/
def GRLOWJFA.language {α Q : Type*} (A : GRLOWJFA α Q) : Language α :=
  {w | ∃ qf ∈ A.accept, A.Steps ⟨[], A.start, w⟩ ⟨[], qf, []⟩}

/-- The class `GRLOWJ` of languages accepted by some finite-state `GRLOWJFA`. -/
def IsGRLOWJ {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : GRLOWJFA α Q), A.language = L

/-- A generalized left linear one-way jumping finite automaton (`GLLOWJFA`, Definition `glld`,
`main.tex:123-135`). -/
@[ext] structure GLLOWJFA (α : Type*) (Q : Type*) where
  /-- The starting state `q₀`. -/
  start : Q
  /-- The set of final states `F ⊆ Q`. -/
  accept : Set Q
  /-- The finite set of transition rules `R ⊆ Q × Σ⁺ × Q` (`(q, w, p)` transitions `p → q`). -/
  rules : Set (Q × List α × Q)
  /-- Finiteness of `R`. -/
  rules_finite : rules.Finite
  /-- Every rule word belongs to `Σ⁺`. -/
  nonempty_word : ∀ {q w p}, (q, w, p) ∈ rules → w ≠ []
  /-- Determinism: for each `p ∈ Q` and `w ∈ Σ⁺`, at most one `q` satisfies `(q, w, p) ∈ R`. -/
  det : ∀ {p w q₁ q₂}, (q₁, w, p) ∈ rules → (q₂, w, p) ∈ rules → q₁ = q₂

/-- The set `Σ_{R, p} = {w ∈ Σ⁺ | ∃ q, (q, w, p) ∈ R}` for a `GLLOWJFA` (`main.tex:124-125`). -/
def GLLOWJFA.activeWords {α Q : Type*} (A : GLLOWJFA α Q) (p : Q) : Set (List α) :=
  {w | ∃ q, (q, w, p) ∈ A.rules}

/-- Predicate stating that `u` contains no word from `Σ_{R, p}` as a subword (`main.tex:128`). -/
def GLLOWJFA.NoActiveSubword {α Q : Type*} (A : GLLOWJFA α Q) (p : Q) (u : List α) : Prop :=
  ∀ w ∈ A.activeWords p, ¬ (w <:+: u)

/-- One-step generalized left linear one-way jumping relation `↶_A` (Definition `glld`,
`main.tex:126-132`), oriented from source configuration `vxupt` to target configuration `vqut`. -/
inductive GLLOWJFA.Step {α Q : Type*} (A : GLLOWJFA α Q) :
    JumpConfig α Q → JumpConfig α Q → Prop
  | jump {v x u t : List α} {p q : Q}
      (hrule : (q, x, p) ∈ A.rules)
      (hsub : A.NoActiveSubword p u)
      (hov : NoLeftOverlap x u) :
      GLLOWJFA.Step A ⟨v ++ x ++ u, p, t⟩ ⟨v, q, u ++ t⟩
  | wrap {y x : List α} {p : Q}
      (hx : x ≠ [])
      (hsub : A.NoActiveSubword p y) :
      GLLOWJFA.Step A ⟨y, p, x⟩ ⟨y ++ x, p, []⟩

/-- Reflexive-transitive closure of the `GLLOWJFA` step relation. -/
abbrev GLLOWJFA.Steps {α Q : Type*} (A : GLLOWJFA α Q) :
    JumpConfig α Q → JumpConfig α Q → Prop :=
  Relation.ReflTransGen A.Step

/-- The language `L_GLL(A)` accepted by a `GLLOWJFA` (`main.tex:133`). -/
def GLLOWJFA.language {α Q : Type*} (A : GLLOWJFA α Q) : Language α :=
  {w | ∃ qf ∈ A.accept, A.Steps ⟨w, A.start, []⟩ ⟨[], qf, []⟩}

/-- The class `GLLOWJ` of languages accepted by some finite-state `GLLOWJFA`. -/
def IsGLLOWJ {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : GLLOWJFA α Q), A.language = L

/-! ### Basic Semantic API for `ROWJFA`, `LOWJFA`, `GRLOWJFA`, and `GLLOWJFA` -/

lemma ROWJFA.mem_activeAlphabet {α Q : Type*} {A : ROWJFA α Q} {p : Q} {b : α} :
    b ∈ A.activeAlphabet p ↔ ∃ q, (p, b, q) ∈ A.rules := Iff.rfl

lemma LOWJFA.mem_activeAlphabet {α Q : Type*} {A : LOWJFA α Q} {p : Q} {b : α} :
    b ∈ A.activeAlphabet p ↔ ∃ q, (q, b, p) ∈ A.rules := Iff.rfl

lemma GRLOWJFA.mem_activeWords {α Q : Type*} {A : GRLOWJFA α Q} {p : Q} {w : List α} :
    w ∈ A.activeWords p ↔ ∃ q, (p, w, q) ∈ A.rules := Iff.rfl

lemma GLLOWJFA.mem_activeWords {α Q : Type*} {A : GLLOWJFA α Q} {p : Q} {w : List α} :
    w ∈ A.activeWords p ↔ ∃ q, (q, w, p) ∈ A.rules := Iff.rfl

lemma ROWJFA.mem_language_iff {α Q : Type*} {A : ROWJFA α Q} {w : List α} :
    w ∈ A.language ↔ ∃ qf ∈ A.accept, A.Steps (A.start, w) (qf, []) := Iff.rfl

lemma LOWJFA.mem_language_iff {α Q : Type*} {A : LOWJFA α Q} {w : List α} :
    w ∈ A.language ↔ ∃ qf ∈ A.accept, A.Steps (w, A.start) ([], qf) := Iff.rfl

lemma GRLOWJFA.mem_language_iff {α Q : Type*} {A : GRLOWJFA α Q} {w : List α} :
    w ∈ A.language ↔ ∃ qf ∈ A.accept, A.Steps ⟨[], A.start, w⟩ ⟨[], qf, []⟩ := Iff.rfl

lemma GLLOWJFA.mem_language_iff {α Q : Type*} {A : GLLOWJFA α Q} {w : List α} :
    w ∈ A.language ↔ ∃ qf ∈ A.accept, A.Steps ⟨w, A.start, []⟩ ⟨[], qf, []⟩ := Iff.rfl

lemma isROWJ_iff {α : Type*} {L : Language α} :
    IsROWJ L ↔ ∃ (Q : Type) (_ : Finite Q) (A : ROWJFA α Q), A.language = L := Iff.rfl

lemma isLOWJ_iff {α : Type*} {L : Language α} :
    IsLOWJ L ↔ ∃ (Q : Type) (_ : Finite Q) (A : LOWJFA α Q), A.language = L := Iff.rfl

lemma isGRLOWJ_iff {α : Type*} {L : Language α} :
    IsGRLOWJ L ↔ ∃ (Q : Type) (_ : Finite Q) (A : GRLOWJFA α Q), A.language = L := Iff.rfl

lemma isGLLOWJ_iff {α : Type*} {L : Language α} :
    IsGLLOWJ L ↔ ∃ (Q : Type) (_ : Finite Q) (A : GLLOWJFA α Q), A.language = L := Iff.rfl

lemma noRightOverlap_iff {α : Type*} {u x : List α} :
    NoRightOverlap u x ↔
      ∀ u₁ u₂ x₁ x₂, u = u₁ ++ u₂ → x = x₁ ++ x₂ → u₂ ≠ [] → x₁ ≠ [] → u₂ ++ x₁ ≠ x := Iff.rfl

lemma noLeftOverlap_iff {α : Type*} {x u : List α} :
    NoLeftOverlap x u ↔
      ∀ x₁ x₂ u₁ u₂, x = x₁ ++ x₂ → u = u₁ ++ u₂ → x₂ ≠ [] → u₁ ≠ [] → x₂ ++ u₁ ≠ x := Iff.rfl

lemma GRLOWJFA.noActiveSubword_iff {α Q : Type*} {A : GRLOWJFA α Q} {p : Q} {u : List α} :
    A.NoActiveSubword p u ↔ ∀ w ∈ A.activeWords p, ¬ (w <:+: u) := Iff.rfl

lemma GLLOWJFA.noActiveSubword_iff {α Q : Type*} {A : GLLOWJFA α Q} {p : Q} {u : List α} :
    A.NoActiveSubword p u ↔ ∀ w ∈ A.activeWords p, ¬ (w <:+: u) := Iff.rfl

/-- Determinism of the `ROWJFA` one-step relation. -/
lemma ROWJFA.Step.deterministic {α Q : Type*} {A : ROWJFA α Q}
    {c c₁ c₂ : Q × List α} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  cases h₁ with
  | @jump p q₁ a₁ x₁ y₁ hr₁ hs₁ =>
    generalize hc : (p, x₁ ++ a₁ :: y₁) = c' at h₂
    cases h₂ with
    | @jump p₂ q₂ a₂ x₂ y₂ hr₂ hs₂ =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, hword⟩
      have hlen : x₁.length = x₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : a₁ ∈ x₂ := by
            have hget : (x₁ ++ a₁ :: y₁)[x₁.length]'(by simp) =
                (x₂ ++ a₂ :: y₂)[x₁.length]'(by simp; omega) := by congr 1
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
              List.getElem_append_left hlt] at hget
            rw [hget]
            exact List.getElem_mem hlt
          exact hs₂ a₁ hmem ⟨q₁, hr₁⟩
        · have hmem : a₂ ∈ x₁ := by
            have hget : (x₁ ++ a₁ :: y₁)[x₂.length]'(by simp; omega) =
                (x₂ ++ a₂ :: y₂)[x₂.length]'(by simp) := by congr 1
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
              List.getElem_append_left hgt] at hget
            rw [← hget]
            exact List.getElem_mem hgt
          exact hs₁ a₂ hmem ⟨q₂, hr₂⟩
      have hx : x₁ = x₂ := by
        rcases List.append_eq_append_iff.mp hword with ⟨l, hl, _⟩ | ⟨l, hl, _⟩
        · rw [hl, List.length_append] at hlen
          have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [hl, hl0]
        · rw [hl, List.length_append] at hlen
          have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [hl, hl0]
      subst hx
      have hcons : a₁ :: y₁ = a₂ :: y₂ := List.append_cancel_left hword
      injection hcons with ha hy
      subst ha hy
      have hq : q₁ = q₂ := A.det hr₁ hr₂
      subst hq
      rfl

/-- Determinism of the `LOWJFA` one-step relation. -/
lemma LOWJFA.Step.deterministic {α Q : Type*} {A : LOWJFA α Q}
    {c c₁ c₂ : List α × Q} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  cases h₁ with
  | @jump p q₁ a₁ x₁ y₁ hr₁ hs₁ =>
    generalize hc : (y₁ ++ a₁ :: x₁, p) = c' at h₂
    cases h₂ with
    | @jump p₂ q₂ a₂ x₂ y₂ hr₂ hs₂ =>
      simp only [Prod.mk.injEq] at hc
      rcases hc with ⟨hword, rfl⟩
      have hrev : x₁.reverse ++ a₁ :: y₁.reverse = x₂.reverse ++ a₂ :: y₂.reverse := by
        have h := congr_arg List.reverse hword
        simpa [List.reverse_append, List.append_assoc] using h
      have hlen : x₁.reverse.length = x₂.reverse.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : a₁ ∈ x₂.reverse := by
            have hlt' : x₁.reverse.length < (x₂.reverse ++ a₂ :: y₂.reverse).length := by
              simp only [List.length_append, List.length_cons]; omega
            have hget : (x₁.reverse ++ a₁ :: y₁.reverse)[x₁.reverse.length]'(by simp) =
                (x₂.reverse ++ a₂ :: y₂.reverse)[x₁.reverse.length]'hlt' := by congr 1
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
              List.getElem_append_left hlt] at hget
            rw [hget]
            exact List.getElem_mem hlt
          exact hs₂ a₁ (List.mem_reverse.mp hmem) ⟨q₁, hr₁⟩
        · have hmem : a₂ ∈ x₁.reverse := by
            have hgt' : x₂.reverse.length < (x₁.reverse ++ a₁ :: y₁.reverse).length := by
              simp only [List.length_append, List.length_cons]; omega
            have hget : (x₁.reverse ++ a₁ :: y₁.reverse)[x₂.reverse.length]'hgt' =
                (x₂.reverse ++ a₂ :: y₂.reverse)[x₂.reverse.length]'(by simp) := by congr 1
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
              List.getElem_append_left hgt] at hget
            rw [← hget]
            exact List.getElem_mem hgt
          exact hs₁ a₂ (List.mem_reverse.mp hmem) ⟨q₂, hr₂⟩
      have hx : x₁.reverse = x₂.reverse := by
        rcases List.append_eq_append_iff.mp hrev with ⟨l, hl, _⟩ | ⟨l, hl, _⟩
        · rw [hl, List.length_append] at hlen
          have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [hl, hl0]
        · rw [hl, List.length_append] at hlen
          have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [hl, hl0]
      have hx' : x₁ = x₂ := List.reverse_injective hx
      subst hx'
      rw [hx] at hrev
      have hcons : a₁ :: y₁.reverse = a₂ :: y₂.reverse := List.append_cancel_left hrev
      injection hcons with ha hy
      subst ha
      have hy' : y₁ = y₂ := List.reverse_injective hy
      subst hy'
      have hq : q₁ = q₂ := A.det hr₁ hr₂
      subst hq
      rfl

/-- Every `ROWJFA` step strictly decreases tape length by `1`. -/
lemma ROWJFA.Step.length_eq {α Q : Type*} {A : ROWJFA α Q}
    {c₁ c₂ : Q × List α} (h : A.Step c₁ c₂) : c₁.2.length = c₂.2.length + 1 := by
  cases h
  simp only [List.length_append, List.length_cons]
  omega

/-- Every `LOWJFA` step strictly decreases tape length by `1`. -/
lemma LOWJFA.Step.length_eq {α Q : Type*} {A : LOWJFA α Q}
    {c₁ c₂ : List α × Q} (h : A.Step c₁ c₂) : c₁.1.length = c₂.1.length + 1 := by
  cases h
  simp only [List.length_append, List.length_cons]
  omega

/-- No `ROWJFA` step can leave a configuration with empty tape. -/
lemma ROWJFA.not_step_nil {α Q : Type*} {A : ROWJFA α Q} {p : Q} {c : Q × List α} :
    ¬ A.Step (p, []) c := by
  intro h
  have := h.length_eq
  simp at this

/-- No `LOWJFA` step can leave a configuration with empty tape. -/
lemma LOWJFA.not_step_nil {α Q : Type*} {A : LOWJFA α Q} {p : Q} {c : List α × Q} :
    ¬ A.Step ([], p) c := by
  intro h
  have := h.length_eq
  simp at this

/-- From an empty tape in a `ROWJFA`, only the same configuration is reachable. -/
lemma ROWJFA.steps_nil_iff {α Q : Type*} {A : ROWJFA α Q} {p : Q} {c : Q × List α} :
    A.Steps (p, []) c ↔ c = (p, []) := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact False.elim (A.not_step_nil hstep)
  · rintro rfl; exact .refl

/-- From an empty tape in a `LOWJFA`, only the same configuration is reachable. -/
lemma LOWJFA.steps_nil_iff {α Q : Type*} {A : LOWJFA α Q} {p : Q} {c : List α × Q} :
    A.Steps ([], p) c ↔ c = ([], p) := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact False.elim (A.not_step_nil hstep)
  · rintro rfl; exact .refl

/-- A `GRLOWJFA` step never increases total tape length `left.length + right.length`. -/
lemma GRLOWJFA.Step.length_le {α Q : Type*} {A : GRLOWJFA α Q}
    {c₁ c₂ : JumpConfig α Q} (h : A.Step c₁ c₂) :
    c₂.left.length + c₂.right.length ≤ c₁.left.length + c₁.right.length := by
  cases h <;> simp only [List.length_append, List.length_nil] <;> omega

/-- A `GRLOWJFA` reachability chain never increases total tape length. -/
lemma GRLOWJFA.Steps.length_le {α Q : Type*} {A : GRLOWJFA α Q}
    {c₁ c₂ : JumpConfig α Q} (h : A.Steps c₁ c₂) :
    c₂.left.length + c₂.right.length ≤ c₁.left.length + c₁.right.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans hstep.length_le ih

/-- An empty skipped prefix `u = []` always satisfies `NoActiveSubword`. -/
lemma GRLOWJFA.noActiveSubword_nil {α Q : Type*} (A : GRLOWJFA α Q) (p : Q) :
    A.NoActiveSubword p [] := by
  intro w hw hinf
  rcases hinf with ⟨s, t, hst⟩
  have hwne : w ≠ [] := by
    rcases hw with ⟨q, hq⟩
    exact A.nonempty_word hq
  have : w = [] := by
    have hlen := congr_arg List.length hst
    simp only [List.length_append, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact hwne this

/-- An empty skipped prefix `u = []` always satisfies `NoActiveSubword` in a `GLLOWJFA`. -/
lemma GLLOWJFA.noActiveSubword_nil {α Q : Type*} (A : GLLOWJFA α Q) (p : Q) :
    A.NoActiveSubword p [] := by
  intro w hw hinf
  rcases hinf with ⟨s, t, hst⟩
  have hwne : w ≠ [] := by
    rcases hw with ⟨q, hq⟩
    exact A.nonempty_word hq
  have : w = [] := by
    have hlen := congr_arg List.length hst
    simp only [List.length_append, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact hwne this

/-- `NoRightOverlap [] x` always holds. -/
lemma noRightOverlap_nil {α : Type*} (x : List α) : NoRightOverlap [] x := by
  intro u₁ u₂ x₁ x₂ hu _ hu₂
  have : u₂ = [] := by
    have := congr_arg List.length hu
    simp only [List.length_nil, List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact (hu₂ this).elim

/-- `NoLeftOverlap x []` always holds. -/
lemma noLeftOverlap_nil {α : Type*} (x : List α) : NoLeftOverlap x [] := by
  intro x₁ x₂ u₁ u₂ _ hu _ hu₁
  have : u₁ = [] := by
    have := congr_arg List.length hu
    simp only [List.length_nil, List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact (hu₁ this).elim

/-- Monotonicity of `NoActiveSubword` under subwords (infixes). -/
lemma GRLOWJFA.NoActiveSubword.of_infix {α Q : Type*} {A : GRLOWJFA α Q} {p : Q}
    {u u' : List α} (h : A.NoActiveSubword p u) (hinf : u' <:+: u) :
    A.NoActiveSubword p u' := by
  intro w hw hw'
  exact h w hw (hw'.trans hinf)

/-- Direct zero-skip rule application in a `GRLOWJFA`: whenever `(p, x, q) ∈ R`, the automaton
can always delete `x` immediately at the reading head. -/
lemma GRLOWJFA.step_head {α Q : Type*} {A : GRLOWJFA α Q}
    {t x v : List α} {p q : Q} (hrule : (p, x, q) ∈ A.rules) :
    A.Step ⟨t, p, x ++ v⟩ ⟨t, q, v⟩ := by
  have h := GRLOWJFA.Step.jump (A := A) (t := t) (u := []) (x := x) (v := v)
    hrule (A.noActiveSubword_nil p) (noRightOverlap_nil x)
  simpa using h

/-- Direct zero-skip rule application in a `GLLOWJFA`: whenever `(q, x, p) ∈ R`, the automaton
can always delete `x` immediately to the left of the reading head. -/
lemma GLLOWJFA.step_head {α Q : Type*} {A : GLLOWJFA α Q}
    {v x t : List α} {p q : Q} (hrule : (q, x, p) ∈ A.rules) :
    A.Step ⟨v ++ x, p, t⟩ ⟨v, q, t⟩ := by
  have h := GLLOWJFA.Step.jump (A := A) (v := v) (x := x) (u := []) (t := t)
    hrule (A.noActiveSubword_nil p) (noLeftOverlap_nil x)
  simpa using h

/-- Reindexing the state space of a `GRLOWJFA` along an equivalence preserves its language. -/
def GRLOWJFA.reindex {α Q Q' : Type*} (A : GRLOWJFA α Q) (e : Q ≃ Q') : GRLOWJFA α Q' where
  start := e A.start
  accept := e '' A.accept
  rules := (fun r : Q × List α × Q ↦ (e r.1, r.2.1, e r.2.2)) '' A.rules
  rules_finite := A.rules_finite.image _
  nonempty_word := by
    rintro p w q ⟨⟨p', w', q'⟩, hr, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, _⟩
    exact A.nonempty_word hr
  det := by
    rintro p w q₁ q₂ ⟨⟨p₁, w₁, r₁⟩, hr₁, h₁⟩ ⟨⟨p₂, w₂, r₂⟩, hr₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩
    rcases h₂ with ⟨hp, hw, rfl⟩
    have hp' : p₂ = p₁ := e.injective hp
    subst hp' hw
    exact congr_arg e (A.det hr₁ hr₂)

lemma GRLOWJFA.language_reindex {α Q Q' : Type*} (A : GRLOWJFA α Q) (e : Q ≃ Q') :
    (A.reindex e).language = A.language := by
  ext w
  have hact : ∀ p, (A.reindex e).activeWords (e p) = A.activeWords p := by
    intro p
    ext x
    simp only [activeWords, Set.mem_ofPred_eq, reindex, Set.mem_image]
    constructor
    · rintro ⟨q', ⟨p', x', q⟩, hr, h⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hp, rfl, rfl⟩
      rw [e.injective hp] at hr
      exact ⟨q, hr⟩
    · rintro ⟨q, hr⟩
      exact ⟨e q, (p, x, q), hr, rfl⟩
  have hstep : ∀ c₁ c₂ : JumpConfig α Q,
      A.Step c₁ c₂ ↔
        (A.reindex e).Step ⟨c₁.left, e c₁.state, c₁.right⟩ ⟨c₂.left, e c₂.state, c₂.right⟩ := by
    intro c₁ c₂
    constructor
    · intro h
      cases h with
      | @jump t u x v p q hr hsub hov =>
        refine .jump ⟨(p, x, q), hr, rfl⟩ ?_ hov
        intro z hz; rw [hact] at hz; exact hsub z hz
      | @wrap x y p hx hsub =>
        refine .wrap hx ?_
        intro z hz; rw [hact] at hz; exact hsub z hz
    · intro h
      generalize hc₁ : (⟨c₁.left, e c₁.state, c₁.right⟩ : JumpConfig α Q') = d₁ at h
      generalize hc₂ : (⟨c₂.left, e c₂.state, c₂.right⟩ : JumpConfig α Q') = d₂ at h
      cases h with
      | @jump t u x v p' q' hr hsub hov =>
        cases c₁; cases c₂
        simp only [JumpConfig.mk.injEq] at hc₁ hc₂
        rcases hc₁ with ⟨rfl, hp', rfl⟩
        rcases hc₂ with ⟨rfl, hq', rfl⟩
        rcases hr with ⟨⟨p₁, x₁, q₁⟩, hr₁, hpeq⟩
        simp only [Prod.mk.injEq] at hpeq
        rcases hpeq with ⟨hp₁, rfl, hq₁⟩
        have hp₂ : p₁ = _ := e.injective (hp₁.trans hp'.symm)
        have hq₂ : q₁ = _ := e.injective (hq₁.trans hq'.symm)
        subst hp₂ hq₂
        refine .jump hr₁ ?_ hov
        intro z hz; rw [← hact, hp'] at hz; exact hsub z hz
      | @wrap x y p' hx hsub =>
        cases c₁; cases c₂
        simp only [JumpConfig.mk.injEq] at hc₁ hc₂
        rcases hc₁ with ⟨rfl, hp', rfl⟩
        rcases hc₂ with ⟨rfl, hq', rfl⟩
        have hst : _ = _ := e.injective (hp'.trans hq'.symm)
        subst hst
        refine .wrap hx ?_
        intro z hz; rw [← hact, hp'] at hz; exact hsub z hz
  have hsteps : ∀ c₁ c₂ : JumpConfig α Q,
      A.Steps c₁ c₂ ↔
        (A.reindex e).Steps ⟨c₁.left, e c₁.state, c₁.right⟩ ⟨c₂.left, e c₂.state, c₂.right⟩ := by
    intro c₁ c₂
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ((hstep _ _).mp hs)
    · intro h
      generalize hc₁ : (⟨c₁.left, e c₁.state, c₁.right⟩ : JumpConfig α Q') = d₁ at h
      generalize hc₂ : (⟨c₂.left, e c₂.state, c₂.right⟩ : JumpConfig α Q') = d₂ at h
      induction h generalizing c₂ with
      | refl =>
        have heq := hc₁.trans hc₂.symm
        cases c₁; cases c₂
        simp only [JumpConfig.mk.injEq] at heq
        have h1 := heq.1
        have h2 := e.injective heq.2.1
        have h3 := heq.2.2
        subst h1 h2 h3
        exact .refl
      | @tail d₂ d₃ _ hs ih =>
        let mid : JumpConfig α Q := ⟨d₂.left, e.symm d₂.state, d₂.right⟩
        have hmid : (⟨mid.left, e mid.state, mid.right⟩ : JumpConfig α Q') = d₂ := by
          cases d₂; simp [mid]
        have h1 := ih mid hmid
        rw [← hmid, ← hc₂] at hs
        exact h1.tail ((hstep mid c₂).mpr hs)
  simp only [GRLOWJFA.mem_language_iff, reindex, Set.mem_image]
  constructor
  · rintro ⟨qf', ⟨qf, hqf, rfl⟩, hs⟩
    exact ⟨qf, hqf, (hsteps _ _).mpr hs⟩
  · rintro ⟨qf, hqf, hs⟩
    exact ⟨e qf, ⟨qf, hqf, rfl⟩, (hsteps _ _).mp hs⟩

/-- Relabeling the alphabet of a `GRLOWJFA` along an equivalence `e : Σ ≃ α'`. -/
def GRLOWJFA.mapAlphabet {α α' Q : Type*} (A : GRLOWJFA α Q) (e : α ≃ α') : GRLOWJFA α' Q where
  start := A.start
  accept := A.accept
  rules := (fun r : Q × List α × Q ↦ (r.1, r.2.1.map e, r.2.2)) '' A.rules
  rules_finite := A.rules_finite.image _
  nonempty_word := by
    rintro p w q ⟨⟨p', w', q'⟩, hr, h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩
    exact mt List.map_eq_nil_iff.mp (A.nonempty_word hr)
  det := by
    rintro p w q₁ q₂ ⟨⟨p₁, w₁, r₁⟩, hr₁, h₁⟩ ⟨⟨p₂, w₂, r₂⟩, hr₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩
    rcases h₂ with ⟨rfl, hw, rfl⟩
    have hw' : w₂ = w₁ := List.map_injective_iff.mpr e.injective hw
    subst hw'
    exact A.det hr₁ hr₂

lemma GRLOWJFA.language_mapAlphabet {α α' Q : Type*} (A : GRLOWJFA α Q) (e : α ≃ α') :
    (A.mapAlphabet e).language = Language.map e A.language := by
  have hact : ∀ p w, w.map e ∈ (A.mapAlphabet e).activeWords p ↔ w ∈ A.activeWords p := by
    intro p w
    simp only [activeWords, mapAlphabet, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨q, ⟨p', w', q'⟩, hr, h⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hw, rfl⟩
      have hw' : w' = w := List.map_injective_iff.mpr e.injective hw
      subst hw'
      exact ⟨q', hr⟩
    · rintro ⟨q, hr⟩
      exact ⟨q, (p, w, q), hr, rfl⟩
  have hsub : ∀ p u, (A.mapAlphabet e).NoActiveSubword p (u.map e) ↔ A.NoActiveSubword p u := by
    intro p u
    constructor
    · intro h w hw hinf
      refine h (w.map e) ((hact p w).mpr hw) ?_
      rcases hinf with ⟨s, t, rfl⟩
      exact ⟨s.map e, t.map e, by simp⟩
    · intro h w' hw' hinf
      let w := w'.map e.symm
      have hww' : w.map e = w' := by simp [w, List.map_map]
      rw [← hww'] at hw' hinf
      refine h w ((hact p w).mp hw') ?_
      rcases hinf with ⟨s', t', hst⟩
      refine ⟨s'.map e.symm, t'.map e.symm, ?_⟩
      have := congr_arg (List.map e.symm) hst
      simpa [w, List.map_map] using this
  have hov : ∀ u x, NoRightOverlap (u.map e) (x.map e) ↔ NoRightOverlap u x := by
    intro u x
    constructor
    · intro h u₁ u₂ x₁ x₂ hu hx hu₂ hx₁ heq
      apply h (u₁.map e) (u₂.map e) (x₁.map e) (x₂.map e)
      · rw [hu, List.map_append]
      · rw [hx, List.map_append]
      · exact mt List.map_eq_nil_iff.mp hu₂
      · exact mt List.map_eq_nil_iff.mp hx₁
      · rw [← List.map_append, heq]
    · intro h u₁' u₂' x₁' x₂' hu' hx' hu₂' hx₁' heq'
      apply h (u₁'.map e.symm) (u₂'.map e.symm) (x₁'.map e.symm) (x₂'.map e.symm)
      · have := congr_arg (List.map e.symm) hu'
        simpa [List.map_map] using this
      · have := congr_arg (List.map e.symm) hx'
        simpa [List.map_map] using this
      · exact mt List.map_eq_nil_iff.mp hu₂'
      · exact mt List.map_eq_nil_iff.mp hx₁'
      · have := congr_arg (List.map e.symm) heq'
        simpa [List.map_map] using this
  have hstep : ∀ c₁ c₂ : JumpConfig α Q,
      A.Step c₁ c₂ ↔
        (A.mapAlphabet e).Step ⟨c₁.left.map e, c₁.state, c₁.right.map e⟩
          ⟨c₂.left.map e, c₂.state, c₂.right.map e⟩ := by
    intro c₁ c₂
    constructor
    · intro h
      cases h with
      | @jump t u x v p q hr hs ho =>
        simpa [List.map_append] using GRLOWJFA.Step.jump (A := A.mapAlphabet e)
          (t := t.map e) (u := u.map e) (x := x.map e) (v := v.map e)
          ⟨(p, x, q), hr, rfl⟩ ((hsub p u).mpr hs) ((hov u x).mpr ho)
      | @wrap x y p hx hs =>
        simpa [List.map_append] using GRLOWJFA.Step.wrap (A := A.mapAlphabet e)
          (x := x.map e) (y := y.map e) (mt List.map_eq_nil_iff.mp hx) ((hsub p y).mpr hs)
    · intro h
      generalize hc₁ : (⟨c₁.left.map e, c₁.state, c₁.right.map e⟩ : JumpConfig α' Q) = d₁ at h
      generalize hc₂ : (⟨c₂.left.map e, c₂.state, c₂.right.map e⟩ : JumpConfig α' Q) = d₂ at h
      cases h with
      | @jump t' u' x' v' p q hr hs ho =>
        cases c₁; cases c₂
        simp only [JumpConfig.mk.injEq] at hc₁ hc₂
        rcases hc₁ with ⟨ht, rfl, hright⟩
        rcases hc₂ with ⟨hleft, rfl, hv⟩
        rcases hr with ⟨⟨p₁, x, q₁⟩, hr₁, hpeq⟩
        simp only [Prod.mk.injEq] at hpeq
        rcases hpeq with ⟨rfl, rfl, rfl⟩
        let t := t'.map e.symm
        let u := u'.map e.symm
        let v := v'.map e.symm
        have ht' : t.map e = t' := by simp [t, List.map_map]
        have hu' : u.map e = u' := by simp [u, List.map_map]
        have hv' : v.map e = v' := by simp [v, List.map_map]
        have h1 : _ = t := List.map_injective_iff.mpr e.injective (ht.trans ht'.symm)
        have h2 : _ = u ++ x ++ v := List.map_injective_iff.mpr e.injective
          (by rw [hright, ← hu', ← hv']; simp)
        have h3 : _ = t ++ u := List.map_injective_iff.mpr e.injective
          (by rw [hleft, ← ht', ← hu']; simp)
        have h4 : _ = v := List.map_injective_iff.mpr e.injective (hv.trans hv'.symm)
        rw [h1, h2, h3, h4]
        rw [← hu'] at hs ho
        exact .jump hr₁ ((hsub p₁ u).mp hs) ((hov u x).mp ho)
      | @wrap x' y' p hx hs =>
        cases c₁; cases c₂
        simp only [JumpConfig.mk.injEq] at hc₁ hc₂
        rcases hc₁ with ⟨hx', rfl, hy'⟩
        rcases hc₂ with ⟨hleft, rfl, hright⟩
        let x := x'.map e.symm
        let y := y'.map e.symm
        have hx1 : x.map e = x' := by simp [x, List.map_map]
        have hy1 : y.map e = y' := by simp [y, List.map_map]
        have h1 : _ = x := List.map_injective_iff.mpr e.injective (hx'.trans hx1.symm)
        have h2 : _ = y := List.map_injective_iff.mpr e.injective (hy'.trans hy1.symm)
        have h3 : _ = [] := (List.map_eq_nil_iff).mp hleft
        have h4 : _ = x ++ y := List.map_injective_iff.mpr e.injective
          (by rw [hright, ← hx1, ← hy1]; simp)
        rw [h1, h2, h3, h4]
        rw [← hy1] at hs
        exact .wrap (mt List.map_eq_nil_iff.mp hx) ((hsub _ y).mp hs)
  have hsteps : ∀ c₁ c₂ : JumpConfig α Q,
      A.Steps c₁ c₂ ↔
        (A.mapAlphabet e).Steps ⟨c₁.left.map e, c₁.state, c₁.right.map e⟩
          ⟨c₂.left.map e, c₂.state, c₂.right.map e⟩ := by
    intro c₁ c₂
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ((hstep _ _).mp hs)
    · intro h
      generalize hc₁ : (⟨c₁.left.map e, c₁.state, c₁.right.map e⟩ : JumpConfig α' Q) = d₁ at h
      generalize hc₂ : (⟨c₂.left.map e, c₂.state, c₂.right.map e⟩ : JumpConfig α' Q) = d₂ at h
      induction h generalizing c₂ with
      | refl =>
        have heq := hc₁.trans hc₂.symm
        cases c₁; cases c₂
        simp only [JumpConfig.mk.injEq] at heq
        have h1 := List.map_injective_iff.mpr e.injective heq.1
        have h2 := heq.2.1
        have h3 := List.map_injective_iff.mpr e.injective heq.2.2
        subst h1 h2 h3
        exact .refl
      | @tail d₂ d₃ _ hs ih =>
        let mid : JumpConfig α Q := ⟨d₂.left.map e.symm, d₂.state, d₂.right.map e.symm⟩
        have hmid : (⟨mid.left.map e, mid.state, mid.right.map e⟩ : JumpConfig α' Q) = d₂ := by
          cases d₂; simp [mid, List.map_map]
        have h1 := ih mid hmid
        rw [← hmid, ← hc₂] at hs
        exact h1.tail ((hstep mid c₂).mpr hs)
  ext w'
  let w := w'.map e.symm
  have hww' : w.map e = w' := by simp [w, List.map_map]
  rw [← hww']
  change (w.map e ∈ (A.mapAlphabet e).language) ↔
    w.map e ∈ List.map e '' (A.language : Set (List α))
  simp only [GRLOWJFA.mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, hs⟩
    refine ⟨w, ⟨qf, hqf, ?_⟩, rfl⟩
    exact (hsteps ⟨[], A.start, w⟩ ⟨[], qf, []⟩).mpr (by simpa [mapAlphabet] using hs)
  · rintro ⟨v, ⟨qf, hqf, hs⟩, hv⟩
    have hvw : v = w := List.map_injective_iff.mpr e.injective hv
    subst hvw
    refine ⟨qf, hqf, ?_⟩
    simpa [mapAlphabet] using (hsteps ⟨[], A.start, w⟩ ⟨[], qf, []⟩).mp hs

/-- `GRLOWJ` is closed under alphabet bijections. -/
theorem IsGRLOWJ.mapEquiv {α α' : Type*} (e : α ≃ α') {L : Language α} (h : IsGRLOWJ L) :
    IsGRLOWJ (Language.map e L) := by
  rcases h with ⟨Q, hfin, A, rfl⟩
  exact ⟨Q, hfin, A.mapAlphabet e, A.language_mapAlphabet e⟩

lemma GRLOWJFA.mapAlphabet_start {α α' Q : Type*} (A : GRLOWJFA α Q) (e : α ≃ α') :
    (A.mapAlphabet e).start = A.start := by rfl

lemma GRLOWJFA.mapAlphabet_accept {α α' Q : Type*} (A : GRLOWJFA α Q) (e : α ≃ α') :
    (A.mapAlphabet e).accept = A.accept := by rfl

lemma GRLOWJFA.mem_mapAlphabet_rules_iff {α α' Q : Type*} (A : GRLOWJFA α Q) (e : α ≃ α')
    {p q : Q} {w : List α'} :
    (p, w, q) ∈ (A.mapAlphabet e).rules ↔ ∃ w', (p, w', q) ∈ A.rules ∧ w'.map e = w := by
  simp only [mapAlphabet, Set.mem_image]
  constructor
  · rintro ⟨⟨p', w', q'⟩, hr, h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨w', hr, rfl⟩
  · rintro ⟨w', hr, rfl⟩
    exact ⟨(p, w', q), hr, rfl⟩

/-! ### Witness Languages Used Across Sections 2–7 -/

/-- The Dyck language `D` over `{a, b}`: words with equal counts of `a` and `b` whose every prefix
has at least as many `a`'s as `b`'s. -/
def dyckLang : Language Alpha2 :=
  {w | w.count .a = w.count .b ∧ ∀ u, u <+: w → u.count .b ≤ u.count .a}

/-- The Dyck language embedded into the ternary alphabet `{a, b, c}`. -/
def dyckLang3 : Language Alpha3 :=
  Language.map Alpha2.toAlpha3 dyckLang

/-- The language `Dc` over `{a, b, c}` (Example `Dc`, Lemma `dyckcon`, `main.tex:280-319`). -/
def dyckC : Language Alpha3 :=
  dyckLang3 * {[.c]}

/-- The language `{aⁿ bⁿ | n ≥ 0}` over `{a, b}` (Lemma `a^nb^n`, `main.tex:459-476`). -/
def anbnLang : Language Alpha2 :=
  {w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b}

/-- The separation language `{w ∈ {a, b}* | |w|_a = |w|_b ∨ |w|_b = 0}` (Example `nonrowj`,
`main.tex:200-208`). -/
def nonrowjLang : Language Alpha2 :=
  {w | w.count .a = w.count .b ∨ w.count .b = 0}

/-- The language `{w ∈ {a, b, c}* | |w|_a = |w|_b = |w|_c}` used to witness `ROWJ ⊈ CF`
(Lemma `cfrowj` and Proposition `cfgrl`, `main.tex:337-351`). -/
def equalABC : Language Alpha3 :=
  {w | w.count .a = w.count .b ∧ w.count .b = w.count .c}

lemma mem_dyckLang_iff {w : List Alpha2} :
    w ∈ dyckLang ↔ w.count .a = w.count .b ∧ ∀ u, u <+: w → u.count .b ≤ u.count .a := Iff.rfl

lemma mem_anbnLang_iff {w : List Alpha2} :
    w ∈ anbnLang ↔ ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b := Iff.rfl

lemma mem_nonrowjLang_iff {w : List Alpha2} :
    w ∈ nonrowjLang ↔ w.count .a = w.count .b ∨ w.count .b = 0 := Iff.rfl

lemma mem_equalABC_iff {w : List Alpha3} :
    w ∈ equalABC ↔ w.count .a = w.count .b ∧ w.count .b = w.count .c := Iff.rfl

/-! ### Basic Properties of the Dyck Language `D` -/

lemma nil_mem_dyckLang : ([] : List Alpha2) ∈ dyckLang := by
  refine ⟨rfl, fun u hu ↦ ?_⟩
  rw [List.prefix_nil.mp hu]
  simp

lemma replicate_a_b_mem_dyckLang (n : ℕ) :
    List.replicate n Alpha2.a ++ List.replicate n Alpha2.b ∈ dyckLang := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · have h1 : (List.replicate n Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    have h2 : (List.replicate n Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    simp [List.count_append, h1, h2]
  · rcases hu with ⟨v, huv⟩
    by_cases hle : u.length ≤ n
    · have hu_eq : u = List.replicate u.length Alpha2.a := by
        have ht := congr_arg (List.take u.length) huv
        rw [List.take_left, List.take_append_of_le_length (by simp [hle]), List.take_replicate,
          min_eq_left hle] at ht
        exact ht
      rw [hu_eq]
      have h1 : (List.replicate u.length Alpha2.a).count .b = 0 := by simp [List.count_replicate]
      simp [h1]
    · have hge : n ≤ u.length := le_of_not_ge hle
      have hu_eq : u = List.replicate n Alpha2.a ++ List.replicate (u.length - n) Alpha2.b := by
        have ht := congr_arg (List.take u.length) huv
        rw [List.take_left, List.take_append, List.take_replicate, List.length_replicate,
          min_eq_right hge, List.take_replicate] at ht
        have hsub : u.length - n ≤ n := by
          have hlen := congr_arg List.length huv
          simp only [List.length_append, List.length_replicate] at hlen
          omega
        rw [min_eq_left hsub] at ht
        exact ht
      rw [hu_eq]
      have hsub : u.length - n ≤ n := by
        have hlen := congr_arg List.length huv
        simp only [List.length_append, List.length_replicate] at hlen
        omega
      have h1 : (List.replicate n Alpha2.a).count .b = 0 := by simp [List.count_replicate]
      have h2 : (List.replicate (u.length - n) Alpha2.b).count .a = 0 := by
        simp [List.count_replicate]
      simp [List.count_append, h1, h2, hsub]

/-- Inserting `ab` anywhere in a Dyck word yields a Dyck word. -/
lemma insert_ab_mem_dyckLang {u v : List Alpha2} (h : u ++ v ∈ dyckLang) :
    u ++ [.a, .b] ++ v ∈ dyckLang := by
  rcases h with ⟨hcnt, hpref⟩
  have hca : ([Alpha2.a, .b] : List Alpha2).count .a = 1 := by decide
  have hcb : ([Alpha2.a, .b] : List Alpha2).count .b = 1 := by decide
  constructor
  · simp only [List.count_append, hca, hcb] at hcnt ⊢
    omega
  · intro p hp
    rcases hp with ⟨r, hr⟩
    by_cases h1 : p.length ≤ u.length
    · have hp_pref : p <+: u := by
        have ht := congr_arg (List.take p.length) hr
        rw [List.take_left, List.append_assoc,
          List.take_append_of_le_length h1] at ht
        exact ht ▸ List.take_prefix p.length u
      exact hpref p (hp_pref.trans (List.prefix_append u v))
    · by_cases h2 : p.length = u.length + 1
      · have hp_eq : p = u ++ [.a] := by
          have ht := congr_arg (List.take (u.length + 1)) hr
          rw [← h2, List.take_left, List.append_assoc, List.take_append] at ht
          have hsub : u.length + 1 - u.length = 1 := by omega
          rw [h2, hsub, List.take_of_length_le (by omega)] at ht
          simpa using ht
        have hu_pref := hpref u (List.prefix_append u v)
        have h1a : ([Alpha2.a] : List Alpha2).count .a = 1 := by decide
        have h1b : ([Alpha2.a] : List Alpha2).count .b = 0 := by decide
        rw [hp_eq]
        simp only [List.count_append, h1a, h1b]
        omega
      · have hge : u.length + 2 ≤ p.length := by omega
        have hp_eq : p = u ++ [.a, .b] ++ v.take (p.length - (u.length + 2)) := by
          have ht := congr_arg (List.take p.length) hr
          rw [List.take_left, List.take_append,
            List.take_of_length_le (by simp; omega)] at ht
          simpa [List.length_append] using ht
        have hvpref : u ++ v.take (p.length - (u.length + 2)) <+: u ++ v := by
          rcases List.take_prefix (p.length - (u.length + 2)) v with ⟨r, hr⟩
          exact ⟨r, by rw [List.append_assoc, hr]⟩
        have hpref' := hpref _ hvpref
        rw [hp_eq]
        simp only [List.count_append, hca, hcb] at hpref' ⊢
        omega

/-- Deleting `ab` anywhere from a Dyck word yields a Dyck word. -/
lemma delete_ab_mem_dyckLang {u v : List Alpha2} (h : u ++ [.a, .b] ++ v ∈ dyckLang) :
    u ++ v ∈ dyckLang := by
  rcases h with ⟨hcnt, hpref⟩
  have hca : ([Alpha2.a, .b] : List Alpha2).count .a = 1 := by decide
  have hcb : ([Alpha2.a, .b] : List Alpha2).count .b = 1 := by decide
  constructor
  · simp only [List.count_append, hca, hcb] at hcnt ⊢
    omega
  · intro p hp
    rcases hp with ⟨r, hr⟩
    by_cases h1 : p.length ≤ u.length
    · have hp_pref : p <+: u := by
        have ht := congr_arg (List.take p.length) hr
        rw [List.take_left, List.take_append_of_le_length h1] at ht
        exact ht ▸ List.take_prefix p.length u
      exact hpref p (hp_pref.trans ((List.prefix_append u [.a, .b]).trans
        (List.prefix_append (u ++ [.a, .b]) v)))
    · have hge : u.length ≤ p.length := le_of_not_ge h1
      have hp_eq : p = u ++ v.take (p.length - u.length) := by
        have ht := congr_arg (List.take p.length) hr
        rw [List.take_left, List.take_append, List.take_of_length_le hge] at ht
        exact ht
      have hvpref : u ++ [.a, .b] ++ v.take (p.length - u.length) <+: u ++ [.a, .b] ++ v := by
        rcases List.take_prefix (p.length - u.length) v with ⟨r, hr⟩
        exact ⟨r, by rw [List.append_assoc, hr]⟩
      have hpref' := hpref _ hvpref
      rw [hp_eq]
      simp only [List.count_append, hca, hcb] at hpref' ⊢
      omega

/-- Every nonempty Dyck word contains `ab` as a contiguous subword. -/
lemma exists_ab_infix_of_mem_dyckLang {w : List Alpha2} (hw : w ∈ dyckLang) (hne : w ≠ []) :
    ∃ u v : List Alpha2, w = u ++ [.a, .b] ++ v := by
  rcases hw with ⟨hcnt, hpref⟩
  have ha_pos : 0 < w.count .a := by
    cases w with
    | nil => exact (hne rfl).elim
    | cons c cs =>
      cases c with
      | a => simp
      | b =>
        have h1 := hpref [.b] ⟨cs, rfl⟩
        simp at h1
  have hb_pos : 0 < w.count .b := hcnt ▸ ha_pos
  have hb_mem : Alpha2.b ∈ w := List.count_pos_iff.mp hb_pos
  -- Take the first occurrence of `b` in `w`.
  induction w with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    cases c with
    | b =>
      have h1 := hpref [.b] ⟨cs, rfl⟩
      simp at h1
    | a =>
      cases cs with
      | nil => simp at hb_mem
      | cons c₂ cs₂ =>
        cases c₂ with
        | b => exact ⟨[], cs₂, rfl⟩
        | a =>
          -- Find the first `b` in `a :: a :: cs₂`: the symbol immediately preceding it is `a`.
          have hmem : Alpha2.b ∈ Alpha2.a :: cs₂ := by
            simpa using hb_mem
          clear ih hcnt hpref ha_pos hb_pos hb_mem hne
          suffices ∀ l : List Alpha2, Alpha2.b ∈ l →
              ∃ u v, Alpha2.a :: l = u ++ [.a, .b] ++ v from
            this (.a :: cs₂) hmem
          intro l
          induction l with
          | nil => intro h; simp at h
          | cons d ds ihl =>
            intro h
            cases d with
            | b => exact ⟨[], ds, rfl⟩
            | a =>
              have hds : Alpha2.b ∈ ds := by simpa using h
              rcases ihl hds with ⟨u, v, huv⟩
              exact ⟨.a :: u, v, by simpa [List.cons_append] using congr_arg (.a :: ·) huv⟩

/-- No Dyck word begins with `b`. -/
lemma cons_b_not_mem_dyckLang (w : List Alpha2) : Alpha2.b :: w ∉ dyckLang := by
  intro h
  have h1 := h.2 [.b] ⟨w, rfl⟩
  simp at h1

lemma mem_dyckLang3_iff {w : List Alpha3} :
    w ∈ dyckLang3 ↔ ∃ u ∈ dyckLang, u.map Alpha2.toAlpha3 = w := by
  change w ∈ List.map Alpha2.toAlpha3 '' (dyckLang : Set (List Alpha2)) ↔ _
  rfl

lemma mem_dyckC_iff {w : List Alpha3} :
    w ∈ dyckC ↔ ∃ u ∈ dyckLang, w = u.map Alpha2.toAlpha3 ++ [.c] := by
  simp only [dyckC, Language.mem_mul, mem_dyckLang3_iff]
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, y, hy, rfl⟩
    have hy' : y = [.c] := hy
    exact ⟨u, hu, by rw [hy']⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.map Alpha2.toAlpha3, ⟨u, hu, rfl⟩, [.c], rfl, rfl⟩

lemma replicate_a_b_c_mem_dyckC (n : ℕ) :
    List.replicate n Alpha3.a ++ List.replicate n Alpha3.b ++ [.c] ∈ dyckC := by
  rw [mem_dyckC_iff]
  refine ⟨List.replicate n .a ++ List.replicate n .b, replicate_a_b_mem_dyckLang n, ?_⟩
  simp [Alpha2.toAlpha3]

private lemma count_toAlpha3_a (u : List Alpha2) :
    (u.map Alpha2.toAlpha3).count .a = u.count .a := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | a => simp [Alpha2.toAlpha3, ih]
    | b => simp [Alpha2.toAlpha3, ih]

private lemma count_toAlpha3_b (u : List Alpha2) :
    (u.map Alpha2.toAlpha3).count .b = u.count .b := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | b => simp [Alpha2.toAlpha3, ih]
    | a => simp [Alpha2.toAlpha3, ih]

/-- Every word in `Dc` has equal numbers of `a`'s and `b`'s, exactly one `c`, and ends with `c`. -/
lemma mem_dyckC_props {w : List Alpha3} (hw : w ∈ dyckC) :
    w.count .a = w.count .b ∧ w.count .c = 1 ∧ ∃ u, w = u ++ [.c] ∧ Alpha3.c ∉ u := by
  rw [mem_dyckC_iff] at hw
  rcases hw with ⟨u, hu, rfl⟩
  have hc_not : Alpha3.c ∉ u.map Alpha2.toAlpha3 := by
    intro hm
    rcases List.mem_map.mp hm with ⟨x, _, hx⟩
    cases x <;> simp [Alpha2.toAlpha3] at hx
  have hca := count_toAlpha3_a u
  have hcb := count_toAlpha3_b u
  have hca_c : ([Alpha3.c] : List Alpha3).count .a = 0 := by decide
  have hcb_c : ([Alpha3.c] : List Alpha3).count .b = 0 := by decide
  refine ⟨?_, ?_, u.map Alpha2.toAlpha3, rfl, hc_not⟩
  · simp [List.count_append, hca, hcb, hca_c, hcb_c, hu.1]
  · simp [List.count_append, List.count_eq_zero.mpr hc_not]

/-- A word containing `c` followed by any nonempty suffix cannot belong to `Dc`. -/
lemma append_c_nonempty_not_mem_dyckC (u v : List Alpha3) (hv : v ≠ []) :
    u ++ [.c] ++ v ∉ dyckC := by
  intro hw
  rcases (mem_dyckC_props hw).2.2 with ⟨w, heq, hc⟩
  have hcmem : Alpha3.c ∈ w := by
    have hlen : u.length < w.length := by
      have hl := congr_arg List.length heq
      have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    have hget : (u ++ [Alpha3.c] ++ v)[u.length]'(by simp) =
        (w ++ [Alpha3.c])[u.length]'(by simp; omega) := by
      congr 1
    simp only [List.append_assoc, List.getElem_append_right (le_refl u.length), Nat.sub_self,
      List.cons_append, List.getElem_cons_zero] at hget
    rw [List.getElem_append_left hlen] at hget
    rw [hget]
    exact List.getElem_mem hlen
  exact hc hcmem

end Papers.arxiv_2106_02937

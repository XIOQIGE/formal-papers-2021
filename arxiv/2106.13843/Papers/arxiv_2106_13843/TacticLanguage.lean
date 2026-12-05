module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cuconato, Jefferson de Barros Santos,
   Edward Hermann Haeusler, "A logical framework with a graph meta-language", arXiv:2106.13843,
   https://arxiv.org/abs/2106.13843. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13843.RelativeFormulaRef
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Relation

/-!
# Proof Tactic Specification Language and Combinator Semantics

Formalizes the proof tactic specification language of Section 2.3 (`main.tex:228-244`) of
`arXiv:2106.13843`, including primitive combinators `Atomic(r, a)`, `Many(t)`, `Try(t)`, and
`AndThen(t₁, t₂)`, the derived combinator `Some(t) ≡ AndThen(t, Many(t))`, and the semantic
discrepancy in `OrElse(t₁, t₂) ≡ AndThen(Try(t₁), t₂)` (`main.tex:243`).

## Main definitions

* `Papers.arxiv_2106_13843.TacticSem`: backtracking proof-space semantics `σ → Set σ`.
* `trySem`, `andThenSem`, `manySem`, `someSem`, `orElseSem`: denotational semantics of the
  tactic combinators.
* `Papers.arxiv_2106_13843.Tactic`: abstract syntax of GLF tactics (`atomic`, `many`,
  `tryTactic`, `andThen`, and the repaired primitive `orElse`).
* `Tactic.some`, `Tactic.paperOrElse`: the derived combinators written in `main.tex:242-243`.
* `Papers.arxiv_2106_13843.RuleEngine`: rule application and argument enumeration engine.
* `Papers.arxiv_2106_13843.IsSoundSem`, `RuleEngine.IsSound`: backward soundness of tactics.
* `Papers.arxiv_2106_13843.ndBackwardEngine`: concrete backward-ND engine on
  `List (Sequent (Atom := Atom))` for `impIntro`, `andIntro`, and `ass`.

## Main results

* `trySem_nonempty`, `andThenSem_eq_empty_of_left_empty`, `manySem_nonempty_of_wf`:
  operational properties of `Try`, `AndThen`, and `Many`.
* `andThenSem_manySem_eq_someSem` and `RuleEngine.eval_some`: verifies that
  `Some(t) ≡ AndThen(t, Many(t))` (`main.tex:242`) matches its specification exactly.
* `andThenSem_trySem_eq_orElseSem_iff`, `andThenSem_trySem_eq_orElseSem_of_empty`, and
  `paperOrElse_ne_orElse_nd_counterexample`: verifies that `AndThen(Try(t₁), t₂)`
  (`main.tex:243`) does not satisfy the prose specification of `OrElse(t₁, t₂)` when `t₁`
  succeeds, exhibited on concrete backward-ND proof states (`impIntro` vs `andIntro`).
* `RuleEngine.eval_isSound` and `ndBackwardEngine_isSound`: every tactic evaluated over a
  sound rule engine preserves derivability in `Cslib.Logic.PL.NaturalDeduction.ND`.
-/

public section

namespace Papers.arxiv_2106_13843

open Cslib.Logic.PL
open Cslib.Logic.PL.NaturalDeduction
open Cslib.Logic.InferenceSystem

section Semantics

variable {σ : Type*}

/-- Proof-space semantics of a backtracking tactic: maps a proof state `s` to the set of
candidate next states (`∅` denotes failure, `Nonempty` denotes success; `main.tex:230-231`). -/
abbrev TacticSem (σ : Type*) := σ → Set σ

/-- Semantics of `Try(t)`: applies `t` once if possible, leaving `s` unchanged on failure so
that it never fails (`main.tex:237`). -/
def trySem (t : TacticSem σ) : TacticSem σ :=
  fun s ↦ {s' | s' ∈ t s ∨ (t s = ∅ ∧ s' = s)}

/-- Semantics of `AndThen(t₁, t₂)`: applies `t₁` and then `t₂`, failing whenever `t₁` fails
(`main.tex:238`). -/
def andThenSem (t₁ t₂ : TacticSem σ) : TacticSem σ :=
  fun s ↦ ⋃ s' ∈ t₁ s, t₂ s'

/-- Semantics of `Many(t)`: iterates `t` zero or more times until `t` can no longer be applied
(`main.tex:236`). -/
def manySem (t : TacticSem σ) : TacticSem σ :=
  fun s ↦ {s' | Relation.ReflTransGen (fun u v ↦ v ∈ t u) s s' ∧ t s' = ∅}

/-- Intended semantics of `Some(t)`: iterates `t` one or more times until `t` can no longer be
applied, failing if no application is possible (`main.tex:242`). -/
def someSem (t : TacticSem σ) : TacticSem σ :=
  fun s ↦ {s' | Relation.TransGen (fun u v ↦ v ∈ t u) s s' ∧ t s' = ∅}

/-- Intended semantics of `OrElse(t₁, t₂)`: attempts `t₁`, and if `t₁` fails, applies `t₂`
(`main.tex:243`). -/
def orElseSem (t₁ t₂ : TacticSem σ) : TacticSem σ :=
  fun s ↦ {s' | s' ∈ t₁ s ∨ (t₁ s = ∅ ∧ s' ∈ t₂ s)}

/-- Membership characterization for `andThenSem`. -/
theorem mem_andThenSem_iff (t₁ t₂ : TacticSem σ) (s s'' : σ) :
    s'' ∈ andThenSem t₁ t₂ s ↔ ∃ s' ∈ t₁ s, s'' ∈ t₂ s' := by
  simp only [andThenSem, Set.mem_iUnion, exists_prop]

/-- Membership characterization for `manySem`. -/
theorem mem_manySem_iff (t : TacticSem σ) (s s' : σ) :
    s' ∈ manySem t s ↔ Relation.ReflTransGen (fun u v ↦ v ∈ t u) s s' ∧ t s' = ∅ :=
  Iff.rfl

/-- Membership characterization for `someSem`. -/
theorem mem_someSem_iff (t : TacticSem σ) (s s' : σ) :
    s' ∈ someSem t s ↔ Relation.TransGen (fun u v ↦ v ∈ t u) s s' ∧ t s' = ∅ :=
  Iff.rfl

/-- Simplification of `trySem` when `t` succeeds. -/
theorem trySem_of_nonempty {t : TacticSem σ} {s : σ} (h : (t s).Nonempty) :
    trySem t s = t s := by
  ext s'
  have hne : t s ≠ ∅ := h.ne_empty
  simp only [trySem, Set.mem_ofPred_eq, hne, false_and, or_false]

/-- Simplification of `trySem` when `t` fails. -/
theorem trySem_of_empty {t : TacticSem σ} {s : σ} (h : t s = ∅) :
    trySem t s = {s} := by
  ext s'
  simp only [trySem, Set.mem_ofPred_eq, h, Set.mem_empty_iff_false, true_and, false_or,
    Set.mem_singleton_iff]

/-- Simplification of `orElseSem` when `t₁` succeeds. -/
theorem orElseSem_of_nonempty {t₁ t₂ : TacticSem σ} {s : σ} (h : (t₁ s).Nonempty) :
    orElseSem t₁ t₂ s = t₁ s := by
  ext s'
  have hne : t₁ s ≠ ∅ := h.ne_empty
  simp only [orElseSem, Set.mem_ofPred_eq, hne, false_and, or_false]

/-- Simplification of `orElseSem` when `t₁` fails. -/
theorem orElseSem_of_empty {t₁ t₂ : TacticSem σ} {s : σ} (h : t₁ s = ∅) :
    orElseSem t₁ t₂ s = t₂ s := by
  ext s'
  simp only [orElseSem, Set.mem_ofPred_eq, h, Set.mem_empty_iff_false, true_and, false_or]

/-- `Try(t)` never fails (`main.tex:237`). -/
theorem trySem_nonempty (t : TacticSem σ) (s : σ) : (trySem t s).Nonempty := by
  classical
  by_cases h : (t s).Nonempty
  · rw [trySem_of_nonempty h]; exact h
  · rw [trySem_of_empty (Set.not_nonempty_iff_eq_empty.mp h)]; exact Set.singleton_nonempty s

/-- `AndThen(t₁, t₂)` fails whenever `t₁` fails (`main.tex:238`). -/
theorem andThenSem_eq_empty_of_left_empty {t₁ t₂ : TacticSem σ} {s : σ} (h : t₁ s = ∅) :
    andThenSem t₁ t₂ s = ∅ := by
  ext s''
  simp only [mem_andThenSem_iff, h, Set.mem_empty_iff_false, false_and, exists_false]

/-- Sequential composition `AndThen` is associative. -/
theorem andThenSem_assoc (t₁ t₂ t₃ : TacticSem σ) :
    andThenSem (andThenSem t₁ t₂) t₃ = andThenSem t₁ (andThenSem t₂ t₃) := by
  funext s
  ext u
  simp only [mem_andThenSem_iff]
  constructor
  · rintro ⟨s₂, ⟨s₁, h1, h2⟩, h3⟩; exact ⟨s₁, h1, s₂, h2, h3⟩
  · rintro ⟨s₁, h1, s₂, h2, h3⟩; exact ⟨s₂, ⟨s₁, h1, h2⟩, h3⟩

/-- When `t` fails on `s`, `Many(t)` leaves `s` unchanged. -/
theorem manySem_of_empty {t : TacticSem σ} {s : σ} (h : t s = ∅) :
    manySem t s = {s} := by
  ext s'
  simp only [mem_manySem_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hstep, _⟩
    cases hstep using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hab _ _ =>
      rw [h] at hab
      exact False.elim hab
  · rintro rfl
    exact ⟨.refl, h⟩

/-- On any terminating tactic `t`, `Many(t)` never fails (`main.tex:236`). -/
theorem manySem_nonempty_of_wf {t : TacticSem σ}
    (hwf : WellFounded (fun v u ↦ v ∈ t u)) (s : σ) :
    (manySem t s).Nonempty := by
  induction s using hwf.induction with
  | h s ih =>
    by_cases hne : (t s).Nonempty
    · rcases hne with ⟨s₁, hs₁⟩
      rcases ih s₁ hs₁ with ⟨s₂, hstep, hend⟩
      exact ⟨s₂, Relation.ReflTransGen.head hs₁ hstep, hend⟩
    · exact ⟨s, .refl, Set.not_nonempty_iff_eq_empty.mp hne⟩

/-- Exact equivalence `AndThen(t, Many(t)) = Some(t)` (`main.tex:242`). -/
theorem andThenSem_manySem_eq_someSem (t : TacticSem σ) :
    andThenSem t (manySem t) = someSem t := by
  funext s
  ext s''
  simp only [mem_andThenSem_iff, mem_manySem_iff, mem_someSem_iff]
  constructor
  · rintro ⟨s', hs', hrt, hend⟩
    exact ⟨Relation.TransGen.head' hs' hrt, hend⟩
  · rintro ⟨htr, hend⟩
    rcases Relation.TransGen.head'_iff.mp htr with ⟨s', hs', hrt⟩
    exact ⟨s', hs', hrt, hend⟩

/-- Exact condition under which `AndThen(Try(t₁), t₂)` coincides with the intended
`OrElse(t₁, t₂)` on state `s`: whenever `t₁` succeeds on `s`, `t₂` must reproduce `t₁ s`. -/
theorem andThenSem_trySem_eq_orElseSem_iff (t₁ t₂ : TacticSem σ) (s : σ) :
    andThenSem (trySem t₁) t₂ s = orElseSem t₁ t₂ s ↔
      ((t₁ s).Nonempty → andThenSem t₁ t₂ s = t₁ s) := by
  by_cases h : (t₁ s).Nonempty
  · rw [orElseSem_of_nonempty h]
    have htry : andThenSem (trySem t₁) t₂ s = andThenSem t₁ t₂ s := by
      ext s''
      simp only [mem_andThenSem_iff, trySem_of_nonempty h]
    rw [htry]
    exact ⟨fun heq _ ↦ heq, fun himp ↦ himp h⟩
  · have hemp : t₁ s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [orElseSem_of_empty hemp]
    have htry : andThenSem (trySem t₁) t₂ s = t₂ s := by
      ext s''
      simp only [mem_andThenSem_iff, trySem_of_empty hemp, Set.mem_singleton_iff,
        exists_eq_left]
    rw [htry]
    exact ⟨fun _ hne ↦ False.elim (h hne), fun _ ↦ rfl⟩

/-- When `t₁` fails on `s`, `AndThen(Try(t₁), t₂)` agrees with `OrElse(t₁, t₂)` on `s`. -/
theorem andThenSem_trySem_eq_orElseSem_of_empty {t₁ t₂ : TacticSem σ} {s : σ}
    (h : t₁ s = ∅) :
    andThenSem (trySem t₁) t₂ s = orElseSem t₁ t₂ s := by
  rw [andThenSem_trySem_eq_orElseSem_iff]
  intro hne
  rw [h] at hne
  exact False.elim (Set.not_nonempty_empty hne)

/-- Backward soundness of a tactic semantics with respect to a goal-validity predicate `Valid`:
whenever a resulting proof state is valid, the initial proof state is valid. -/
def IsSoundSem (Valid : σ → Prop) (sem : TacticSem σ) : Prop :=
  ∀ s s' : σ, s' ∈ sem s → Valid s' → Valid s

/-- `trySem` preserves backward soundness. -/
theorem IsSoundSem.trySem {Valid : σ → Prop} {t : TacticSem σ} (ht : IsSoundSem Valid t) :
    IsSoundSem Valid (trySem t) := by
  intro s s' hs' hval
  by_cases hne : (t s).Nonempty
  · rw [trySem_of_nonempty hne] at hs'
    exact ht s s' hs' hval
  · rw [trySem_of_empty (Set.not_nonempty_iff_eq_empty.mp hne), Set.mem_singleton_iff] at hs'
    exact hs' ▸ hval

/-- `andThenSem` preserves backward soundness. -/
theorem IsSoundSem.andThenSem {Valid : σ → Prop} {t₁ t₂ : TacticSem σ}
    (h₁ : IsSoundSem Valid t₁) (h₂ : IsSoundSem Valid t₂) :
    IsSoundSem Valid (andThenSem t₁ t₂) := by
  intro s s'' hs'' hval
  rcases (mem_andThenSem_iff t₁ t₂ s s'').mp hs'' with ⟨s', hs', hs''⟩
  exact h₁ s s' hs' (h₂ s' s'' hs'' hval)

/-- `manySem` preserves backward soundness. -/
theorem IsSoundSem.manySem {Valid : σ → Prop} {t : TacticSem σ} (ht : IsSoundSem Valid t) :
    IsSoundSem Valid (manySem t) := by
  intro s s' hs' hval
  rcases (mem_manySem_iff t s s').mp hs' with ⟨hsteps, hend⟩
  clear hs' hend
  induction hsteps with
  | refl => exact hval
  | tail _ hbc ih => exact ih (ht _ _ hbc hval)

/-- `orElseSem` preserves backward soundness. -/
theorem IsSoundSem.orElseSem {Valid : σ → Prop} {t₁ t₂ : TacticSem σ}
    (h₁ : IsSoundSem Valid t₁) (h₂ : IsSoundSem Valid t₂) :
    IsSoundSem Valid (orElseSem t₁ t₂) := by
  intro s s' hs' hval
  by_cases hne : (t₁ s).Nonempty
  · rw [orElseSem_of_nonempty hne] at hs'
    exact h₁ s s' hs' hval
  · rw [orElseSem_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)] at hs'
    exact h₂ s s' hs' hval

end Semantics

section SyntaxAndEngine

/-- Abstract syntax of GLF's proof tactic specification language (`main.tex:232-244`),
including the four primitives `atomic`, `many`, `tryTactic`, `andThen` and the repaired
primitive `orElse` implementing the prose specification of `main.tex:243`. -/
inductive Tactic (Rule ArgEnum : Type*) : Type _ where
  /-- `Atomic(r, a)`: applies deduction rule `r` once with optional argument enumerator `a`. -/
  | atomic (rule : Rule) (argEnum : Option ArgEnum)
  /-- `Many(t)`: applies `t` as many times as possible without failing. -/
  | many (t : Tactic Rule ArgEnum)
  /-- `Try(t)`: attempts `t` once without failing. -/
  | tryTactic (t : Tactic Rule ArgEnum)
  /-- `AndThen(t₁, t₂)`: applies `t₁` then `t₂`, failing if `t₁` fails. -/
  | andThen (t₁ t₂ : Tactic Rule ArgEnum)
  /-- Repaired primitive `OrElse(t₁, t₂)`: attempts `t₁`, and if that fails, applies `t₂`. -/
  | orElse (t₁ t₂ : Tactic Rule ArgEnum)

/-- Derived combinator `Some(t) ≡ AndThen(t, Many(t))` (`main.tex:242`). -/
def Tactic.some {Rule ArgEnum : Type*} (t : Tactic Rule ArgEnum) : Tactic Rule ArgEnum :=
  .andThen t (.many t)

/-- Derived combinator `OrElse(t₁, t₂) ≡ AndThen(Try(t₁), t₂)` as written in `main.tex:243`. -/
def Tactic.paperOrElse {Rule ArgEnum : Type*} (t₁ t₂ : Tactic Rule ArgEnum) :
    Tactic Rule ArgEnum :=
  .andThen (.tryTactic t₁) t₂

/-- A rule application engine supplying default and custom argument enumerators together with a
rule application transition function (`main.tex:135, 233-235`). -/
@[ext]
structure RuleEngine (Rule ArgEnum Arg σ : Type*) where
  /-- Default argument enumerator of each deduction rule. -/
  defaultArgs : Rule → σ → Set Arg
  /-- Optional overriding argument enumerator supplied to `Atomic(r, a)`. -/
  customArgs : ArgEnum → σ → Set Arg
  /-- Single-step rule application (`none` if the rule does not apply). -/
  applyRule : Rule → Arg → σ → Option σ

namespace RuleEngine

variable {Rule ArgEnum Arg σ : Type*}

/-- Semantics of `Atomic(r, a)` under a `RuleEngine` (`main.tex:233-235`). -/
def atomicSem (eng : RuleEngine Rule ArgEnum Arg σ) (r : Rule) (a : Option ArgEnum) :
    TacticSem σ :=
  fun s ↦
    {s' | ∃ arg ∈ a.elim (eng.defaultArgs r s) (fun ae ↦ eng.customArgs ae s),
      eng.applyRule r arg s = some s'}

/-- Denotational evaluation of a `Tactic` under a `RuleEngine`. -/
def eval (eng : RuleEngine Rule ArgEnum Arg σ) : Tactic Rule ArgEnum → TacticSem σ
  | .atomic r a => eng.atomicSem r a
  | .many t => manySem (eng.eval t)
  | .tryTactic t => trySem (eng.eval t)
  | .andThen t₁ t₂ => andThenSem (eng.eval t₁) (eng.eval t₂)
  | .orElse t₁ t₂ => orElseSem (eng.eval t₁) (eng.eval t₂)

/-- A `RuleEngine` is sound for `Valid` if every successful rule application preserves validity
backward. -/
def IsSound (Valid : σ → Prop) (eng : RuleEngine Rule ArgEnum Arg σ) : Prop :=
  ∀ (r : Rule) (arg : Arg) (s s' : σ), eng.applyRule r arg s = some s' → Valid s' → Valid s

/-- Evaluation of `Tactic.some t` coincides exactly with `someSem` (`main.tex:242`). -/
theorem eval_some (eng : RuleEngine Rule ArgEnum Arg σ) (t : Tactic Rule ArgEnum) :
    eng.eval t.some = someSem (eng.eval t) :=
  andThenSem_manySem_eq_someSem (eng.eval t)

/-- Soundness of every GLF tactic evaluated on a sound `RuleEngine`. -/
theorem eval_isSound {Valid : σ → Prop} {eng : RuleEngine Rule ArgEnum Arg σ}
    (hSound : eng.IsSound Valid) (t : Tactic Rule ArgEnum) :
    IsSoundSem Valid (eng.eval t) := by
  induction t with
  | atomic r a =>
    intro s s' hs' hval
    rcases hs' with ⟨arg, _, happ⟩
    exact hSound r arg s s' happ hval
  | many _ ih => exact ih.manySem
  | tryTactic _ ih => exact ih.trySem
  | andThen _ _ ih₁ ih₂ => exact ih₁.andThenSem ih₂
  | orElse _ _ ih₁ ih₂ => exact ih₁.orElseSem ih₂

end RuleEngine

end SyntaxAndEngine

section ConcreteNDCounterexample

/-- Concrete backward Natural Deduction rules used to instantiate GLF's rule engine. -/
inductive NDBackwardRule : Type where
  /-- Implication introduction (`→I`, Figure 2, `main.tex:295-300`). -/
  | impIntro
  /-- Conjunction introduction (`∧I`, Figure 3, `main.tex:403`). -/
  | andIntro
  /-- Assumption leaf discharge (`ass`). -/
  | assumption
  deriving DecidableEq

/-- A backward-ND proof state is a list of open goal sequents. -/
abbrev NDProofState (Atom : Type*) := List (Sequent (Atom := Atom))

/-- A backward-ND proof state is valid in `ND T` when every open goal sequent is derivable. -/
def NDStateValid {Atom : Type*} [DecidableEq Atom] (T : Set (Proposition Atom))
    (gs : NDProofState Atom) : Prop :=
  ∀ s ∈ gs, DerivableIn (ND T) s

/-- Concrete backward-ND rule engine acting on the head goal sequent of `NDProofState Atom`. -/
def ndBackwardEngine (Atom : Type*) [DecidableEq Atom] :
    RuleEngine NDBackwardRule Empty Unit (NDProofState Atom) where
  defaultArgs _ _ := {()}
  customArgs e _ := nomatch e
  applyRule r _ gs :=
    match gs with
    | [] => none
    | (Γ, g) :: rest =>
      match r, g with
      | .impIntro, .imp a b => some ((insert a Γ, b) :: rest)
      | .andIntro, .and a b => some ((Γ, a) :: (Γ, b) :: rest)
      | .assumption, a => if a ∈ Γ then some rest else none
      | _, _ => none

/-- The concrete backward-ND engine is sound for `Cslib.Logic.PL.NaturalDeduction.ND T`. -/
theorem ndBackwardEngine_isSound {Atom : Type*} [DecidableEq Atom]
    (T : Set (Proposition Atom)) :
    (ndBackwardEngine Atom).IsSound (NDStateValid T) := by
  intro r _ gs gs' happ hval
  cases gs with
  | nil => simp [ndBackwardEngine] at happ
  | cons hd rest =>
    rcases hd with ⟨Γ, g⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hrest
    · cases r with
      | impIntro =>
        cases g with
        | imp a b =>
          simp only [ndBackwardEngine, Option.some.injEq] at happ
          subst happ
          have h1 : DerivableIn (ND T) (insert a Γ ⊢ b) :=
            hval (insert a Γ, b) (List.mem_cons_self ..)
          exact ⟨Derivation.impI Γ h1.toDerivation⟩
        | atom _ | falsum | and _ _ | or _ _ =>
          simp [ndBackwardEngine] at happ
      | andIntro =>
        cases g with
        | and a b =>
          simp only [ndBackwardEngine, Option.some.injEq] at happ
          subst happ
          have ha : DerivableIn (ND T) (Γ ⊢ a) := hval (Γ, a) (List.mem_cons_self ..)
          have hb : DerivableIn (ND T) (Γ ⊢ b) :=
            hval (Γ, b) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact ⟨Derivation.andI ha.toDerivation hb.toDerivation⟩
        | atom _ | falsum | or _ _ | imp _ _ =>
          simp [ndBackwardEngine] at happ
      | assumption =>
        dsimp only [ndBackwardEngine] at happ
        split at happ
        · next hmem =>
          exact ⟨Derivation.ass hmem⟩
        · simp at happ
    · cases r with
      | impIntro =>
        cases g with
        | imp a b =>
          simp only [ndBackwardEngine, Option.some.injEq] at happ
          subst happ
          exact hval s (List.mem_cons_of_mem _ hrest)
        | atom _ | falsum | and _ _ | or _ _ =>
          simp [ndBackwardEngine] at happ
      | andIntro =>
        cases g with
        | and a b =>
          simp only [ndBackwardEngine, Option.some.injEq] at happ
          subst happ
          exact hval s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
        | atom _ | falsum | or _ _ | imp _ _ =>
          simp [ndBackwardEngine] at happ
      | assumption =>
        dsimp only [ndBackwardEngine] at happ
        split at happ
        · simp only [Option.some.injEq] at happ
          subst happ
          exact hval s hrest
        · simp at happ

/-- Concrete counterexample to `OrElse(t₁, t₂) ≡ AndThen(Try(t₁), t₂)` (`main.tex:243`) on the
sound backward-ND engine `ndBackwardEngine ℕ`: on goal `[∅ ⊢ (.atom 0 → .atom 1)]`,
`t₁ = Atomic(impIntro)` succeeds with `[({.atom 0}, .atom 1)]` and `t₂ = Atomic(andIntro)` fails
on that resulting state, so `AndThen(Try(t₁), t₂)` fails (`∅`) while `OrElse(t₁, t₂)` succeeds
with `{[({.atom 0}, .atom 1)]}`. -/
theorem paperOrElse_ne_orElse_nd_counterexample :
    let eng := ndBackwardEngine ℕ
    let t₁ : Tactic NDBackwardRule Empty := .atomic .impIntro none
    let t₂ : Tactic NDBackwardRule Empty := .atomic .andIntro none
    let s₀ : NDProofState ℕ := [(∅, .imp (.atom 0) (.atom 1))]
    let s₁ : NDProofState ℕ := [({.atom 0}, .atom 1)]
    eng.IsSound (NDStateValid (IPL ℕ)) ∧
    eng.eval (Tactic.paperOrElse t₁ t₂) s₀ = ∅ ∧
    eng.eval (.orElse t₁ t₂) s₀ = {s₁} ∧
    eng.eval (Tactic.paperOrElse t₁ t₂) ≠ eng.eval (.orElse t₁ t₂) := by
  intro eng t₁ t₂ s₀ s₁
  have ht₁ : eng.eval t₁ s₀ = {s₁} := by
    ext gs
    simp [eng, t₁, s₀, s₁, RuleEngine.eval, RuleEngine.atomicSem, ndBackwardEngine, eq_comm]
  have ht₂ : eng.eval t₂ s₁ = ∅ := by
    ext gs
    simp [eng, t₂, s₁, RuleEngine.eval, RuleEngine.atomicSem, ndBackwardEngine]
  have hpaper : eng.eval (Tactic.paperOrElse t₁ t₂) s₀ = ∅ := by
    ext gs
    simp only [Tactic.paperOrElse, RuleEngine.eval, mem_andThenSem_iff,
      trySem_of_nonempty (ht₁ ▸ Set.singleton_nonempty s₁), ht₁, Set.mem_singleton_iff,
      exists_eq_left, ht₂, Set.mem_empty_iff_false]
  have hspec : eng.eval (.orElse t₁ t₂) s₀ = {s₁} := by
    simp only [RuleEngine.eval, orElseSem_of_nonempty (ht₁ ▸ Set.singleton_nonempty s₁), ht₁]
  refine ⟨ndBackwardEngine_isSound (IPL ℕ), hpaper, hspec, ?_⟩
  intro heq
  have h0 : eng.eval (Tactic.paperOrElse t₁ t₂) s₀ = eng.eval (.orElse t₁ t₂) s₀ :=
    congrFun heq s₀
  rw [hpaper, hspec] at h0
  exact Set.singleton_ne_empty s₁ h0.symm

end ConcreteNDCounterexample

end Papers.arxiv_2106_13843

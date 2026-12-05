module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovani, Alberto Momigliano,
   "Towards Substructural Property-Based Testing", arXiv:2108.01610,
   https://arxiv.org/abs/2108.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Finmap

import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation

/-!
# IMP Syntax, Static and Dynamic Semantics, and Meta-Theory

This module formalizes the typed imperative language IMP and its five core meta-theoretic
properties from Section 3 (`main.tex`, lines 756–832, 913–917,
959, 985–1012) of *Towards Substructural Property-Based Testing* (`arXiv:2108.01610`).

## Main definitions

- `Papers.arxiv_2108_01610.Expr`, `Papers.arxiv_2108_01610.Val`,
  `Papers.arxiv_2108_01610.Ty`, `Papers.arxiv_2108_01610.Cmd`: syntax of IMP
  (`main.tex:770–811`).
- `Papers.arxiv_2108_01610.State`, `Papers.arxiv_2108_01610.TyEnv`,
  `Papers.arxiv_2108_01610.StateEquiv`: finite-map states (`Mathlib.Data.Finmap`), typing
  environments, and state equivalence $\sigma_1 \approx \sigma_2$.
- `Papers.arxiv_2108_01610.ValHasType`, `Papers.arxiv_2108_01610.ExprHasType`,
  `Papers.arxiv_2108_01610.CmdHasType`, `Papers.arxiv_2108_01610.StateHasType`: static
  semantics (`main.tex:822–825`).
- `Papers.arxiv_2108_01610.Eval`, `Papers.arxiv_2108_01610.BigStep`,
  `Papers.arxiv_2108_01610.SmallStep`, `Papers.arxiv_2108_01610.SmallStepStar`, and
  `Papers.arxiv_2108_01610.impLTS`: big-step, small-step, Kleene-closure, and deterministic
  `Cslib.LTS` semantics (`main.tex:818–821`).

## Main results

- `Papers.arxiv_2108_01610.subject_reduction_eval` (**srv**, `main.tex:990–993`).
- `Papers.arxiv_2108_01610.bigStep_det` (**dtx**, `main.tex:995–998`).
- `Papers.arxiv_2108_01610.state_preservation_bigStep` (**srx**, `main.tex:999–1003`).
- `Papers.arxiv_2108_01610.smallStep_progress` (**pr**, `main.tex:1004–1007`).
- `Papers.arxiv_2108_01610.eq_literal_counterexample`: refutes the literal **eq** statement
  at `main.tex:1010` whose small-step premise starts from $\sigma_1$ instead of $\sigma$.
- `Papers.arxiv_2108_01610.bigStep_smallStep_eq` (**eq** repaired, `main.tex:1008–1011`) and
  `Papers.arxiv_2108_01610.bigStep_iff_smallStepStar`: full equivalence between big-step and
  small-step execution.
-/

public section

namespace Papers.arxiv_2108_01610

universe u

/-- IMP expressions (`main.tex:770–782`) over variable type `Var`. -/
inductive Expr (Var : Type u) : Type u where
  /-- Program variable `var`. -/
  | var (x : Var)
  /-- Integer constant `i`. -/
  | intLit (i : ℤ)
  /-- Boolean constant `b`. -/
  | boolLit (b : Bool)
  /-- Integer addition `e₁ + e₂`. -/
  | add (e₁ e₂ : Expr Var)
  /-- Integer subtraction `e₁ - e₂`. -/
  | sub (e₁ e₂ : Expr Var)
  /-- Integer multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : Expr Var)
  /-- Boolean conjunction `e₁ ∧ e₂`. -/
  | and (e₁ e₂ : Expr Var)
  /-- Boolean disjunction `e₁ ∨ e₂`. -/
  | or (e₁ e₂ : Expr Var)
  /-- Boolean negation `¬ e`. -/
  | not (e : Expr Var)
  /-- Value equality `e₁ == e₂`. -/
  | eq (e₁ e₂ : Expr Var)
  deriving DecidableEq

/-- IMP runtime values (`main.tex:788–790`). -/
inductive Val : Type where
  /-- Integer value `vi`. -/
  | vi (n : ℤ)
  /-- Boolean value `vb`. -/
  | vb (b : Bool)
  deriving DecidableEq

/-- IMP types (`main.tex:797–799`). -/
inductive Ty : Type where
  /-- Integer type `tint`. -/
  | tint
  /-- Boolean type `tbool`. -/
  | tbool
  deriving DecidableEq

/-- IMP commands (`main.tex:804–811`) over variable type `Var`. -/
inductive Cmd (Var : Type u) : Type u where
  /-- No-op `skip`. -/
  | skip
  /-- Sequential composition `c₁ ; c₂`. -/
  | seq (c₁ c₂ : Cmd Var)
  /-- Conditional `if e then c₁ else c₂`. -/
  | ite (e : Expr Var) (c₁ c₂ : Cmd Var)
  /-- Loop `while e do c`. -/
  | whileDo (e : Expr Var) (c : Cmd Var)
  /-- Assignment `x := e`. -/
  | assign (x : Var) (e : Expr Var)
  deriving DecidableEq

/-- Finite-map IMP program state `σ` (`main.tex:837, 845`). -/
abbrev State (Var : Type u) : Type u := Finmap (fun _ : Var => Val)

/-- Finite-map IMP typing context `Γ` (`main.tex:822–825`). -/
abbrev TyEnv (Var : Type u) : Type u := Finmap (fun _ : Var => Ty)

/-- Extensional state equivalence `σ₁ ≈ σ₂` (`main.tex:997, 1010`). -/
def StateEquiv {Var : Type u} [DecidableEq Var] (σ₁ σ₂ : State Var) : Prop :=
  ∀ x : Var, σ₁.lookup x = σ₂.lookup x

/-- For finite maps, state equivalence `σ₁ ≈ σ₂` coincides with equality `σ₁ = σ₂`. -/
theorem stateEquiv_iff_eq {Var : Type u} [DecidableEq Var] {σ₁ σ₂ : State Var} :
    StateEquiv σ₁ σ₂ ↔ σ₁ = σ₂ :=
  ⟨fun h => Finmap.ext_lookup h, fun h _ => h ▸ rfl⟩

/-- Value typing judgment `v : τ` (`main.tex:822`). -/
inductive ValHasType : Val → Ty → Prop where
  /-- Integer values have type `tint`. -/
  | vi (n : ℤ) : ValHasType (.vi n) .tint
  /-- Boolean values have type `tbool`. -/
  | vb (b : Bool) : ValHasType (.vb b) .tbool

/-- Expression typing judgment `Γ ⊢ m : τ` (`main.tex:822`). -/
inductive ExprHasType {Var : Type u} [DecidableEq Var] (Γ : TyEnv Var) :
    Expr Var → Ty → Prop where
  /-- Variable lookup rule. -/
  | var {x τ} : Γ.lookup x = some τ → ExprHasType Γ (.var x) τ
  /-- Integer literal rule. -/
  | intLit (i : ℤ) : ExprHasType Γ (.intLit i) .tint
  /-- Boolean literal rule. -/
  | boolLit (b : Bool) : ExprHasType Γ (.boolLit b) .tbool
  /-- Addition typing rule. -/
  | add {e₁ e₂} :
      ExprHasType Γ e₁ .tint → ExprHasType Γ e₂ .tint → ExprHasType Γ (.add e₁ e₂) .tint
  /-- Subtraction typing rule. -/
  | sub {e₁ e₂} :
      ExprHasType Γ e₁ .tint → ExprHasType Γ e₂ .tint → ExprHasType Γ (.sub e₁ e₂) .tint
  /-- Multiplication typing rule. -/
  | mul {e₁ e₂} :
      ExprHasType Γ e₁ .tint → ExprHasType Γ e₂ .tint → ExprHasType Γ (.mul e₁ e₂) .tint
  /-- Conjunction typing rule. -/
  | and {e₁ e₂} :
      ExprHasType Γ e₁ .tbool → ExprHasType Γ e₂ .tbool → ExprHasType Γ (.and e₁ e₂) .tbool
  /-- Disjunction typing rule. -/
  | or {e₁ e₂} :
      ExprHasType Γ e₁ .tbool → ExprHasType Γ e₂ .tbool → ExprHasType Γ (.or e₁ e₂) .tbool
  /-- Negation typing rule. -/
  | not {e} : ExprHasType Γ e .tbool → ExprHasType Γ (.not e) .tbool
  /-- Equality typing rule (comparing two expressions of the same type). -/
  | eq {e₁ e₂ τ} :
      ExprHasType Γ e₁ τ → ExprHasType Γ e₂ τ → ExprHasType Γ (.eq e₁ e₂) .tbool

/-- Command typing judgment `Γ ⊢ c` (`main.tex:824`). -/
inductive CmdHasType {Var : Type u} [DecidableEq Var] (Γ : TyEnv Var) : Cmd Var → Prop where
  /-- `skip` is always well-typed. -/
  | skip : CmdHasType Γ .skip
  /-- Sequence `c₁ ; c₂` is well-typed when both subcommands are. -/
  | seq {c₁ c₂} : CmdHasType Γ c₁ → CmdHasType Γ c₂ → CmdHasType Γ (.seq c₁ c₂)
  /-- Conditional `if e then c₁ else c₂` requires a Boolean guard and well-typed branches. -/
  | ite {e c₁ c₂} :
      ExprHasType Γ e .tbool → CmdHasType Γ c₁ → CmdHasType Γ c₂ → CmdHasType Γ (.ite e c₁ c₂)
  /-- Loop `while e do c` requires a Boolean guard and well-typed body. -/
  | whileDo {e c} :
      ExprHasType Γ e .tbool → CmdHasType Γ c → CmdHasType Γ (.whileDo e c)
  /-- Assignment `x := e` requires `x : τ` in `Γ` and `Γ ⊢ e : τ`. -/
  | assign {x e τ} :
      Γ.lookup x = some τ → ExprHasType Γ e τ → CmdHasType Γ (.assign x e)

/-- State typing judgment `Γ : σ` (`main.tex:824`): every variable declared in `Γ` with type `τ`
is bound in `σ` to a value of type `τ`. -/
def StateHasType {Var : Type u} [DecidableEq Var] (Γ : TyEnv Var) (σ : State Var) : Prop :=
  ∀ x τ, Γ.lookup x = some τ → ∃ v, σ.lookup x = some v ∧ ValHasType v τ

/-- Lookup projection for `StateHasType`. -/
theorem StateHasType.lookup {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {σ : State Var} (hσ : StateHasType Γ σ) {x : Var} {τ : Ty}
    (hx : Γ.lookup x = some τ) : ∃ v, σ.lookup x = some v ∧ ValHasType v τ :=
  hσ x τ hx

/-- Characterization of `StateHasType`. -/
theorem stateHasType_iff {Var : Type u} [DecidableEq Var] {Γ : TyEnv Var} {σ : State Var} :
    StateHasType Γ σ ↔ ∀ x τ, Γ.lookup x = some τ → ∃ v, σ.lookup x = some v ∧ ValHasType v τ :=
  Iff.rfl

/-- Big-step expression evaluation `σ ⊢ m ⇓ v` (`main.tex:818, 913–917`). -/
inductive Eval {Var : Type u} [DecidableEq Var] (σ : State Var) :
    Expr Var → Val → Prop where
  /-- Variable lookup (`e/v`, `main.tex:914`). -/
  | var {x v} : σ.lookup x = some v → Eval σ (.var x) v
  /-- Integer literal (`e/n`, `main.tex:914`). -/
  | intLit (i : ℤ) : Eval σ (.intLit i) (.vi i)
  /-- Boolean literal. -/
  | boolLit (b : Bool) : Eval σ (.boolLit b) (.vb b)
  /-- Integer addition (`e/p`, `main.tex:915–916`). -/
  | add {e₁ e₂ n₁ n₂} :
      Eval σ e₁ (.vi n₁) → Eval σ e₂ (.vi n₂) → Eval σ (.add e₁ e₂) (.vi (n₁ + n₂))
  /-- Integer subtraction. -/
  | sub {e₁ e₂ n₁ n₂} :
      Eval σ e₁ (.vi n₁) → Eval σ e₂ (.vi n₂) → Eval σ (.sub e₁ e₂) (.vi (n₁ - n₂))
  /-- Integer multiplication. -/
  | mul {e₁ e₂ n₁ n₂} :
      Eval σ e₁ (.vi n₁) → Eval σ e₂ (.vi n₂) → Eval σ (.mul e₁ e₂) (.vi (n₁ * n₂))
  /-- Boolean conjunction. -/
  | and {e₁ e₂ b₁ b₂} :
      Eval σ e₁ (.vb b₁) → Eval σ e₂ (.vb b₂) → Eval σ (.and e₁ e₂) (.vb (b₁ && b₂))
  /-- Boolean disjunction. -/
  | or {e₁ e₂ b₁ b₂} :
      Eval σ e₁ (.vb b₁) → Eval σ e₂ (.vb b₂) → Eval σ (.or e₁ e₂) (.vb (b₁ || b₂))
  /-- Boolean negation. -/
  | not {e b} : Eval σ e (.vb b) → Eval σ (.not e) (.vb (!b))
  /-- Value equality. -/
  | eq {e₁ e₂ v₁ v₂} :
      Eval σ e₁ v₁ → Eval σ e₂ v₂ → Eval σ (.eq e₁ e₂) (.vb (decide (v₁ = v₂)))

/-- Big-step command execution `(c, σ) ⇓ σ'` (`main.tex:819, 959`). Assignment updates an
allocated variable `x ∈ σ`, matching the linear encoding `ceval(asn(X, E), K)` at
`main.tex:962`. -/
inductive BigStep {Var : Type u} [DecidableEq Var] :
    Cmd Var → State Var → State Var → Prop where
  /-- `skip` leaves the state unchanged. -/
  | skip {σ} : BigStep .skip σ σ
  /-- Sequential composition `c₁ ; c₂`. -/
  | seq {c₁ c₂ σ σ' σ''} :
      BigStep c₁ σ σ' → BigStep c₂ σ' σ'' → BigStep (.seq c₁ c₂) σ σ''
  /-- Conditional with true guard. -/
  | iteTrue {e c₁ c₂ σ σ'} :
      Eval σ e (.vb true) → BigStep c₁ σ σ' → BigStep (.ite e c₁ c₂) σ σ'
  /-- Conditional with false guard. -/
  | iteFalse {e c₁ c₂ σ σ'} :
      Eval σ e (.vb false) → BigStep c₂ σ σ' → BigStep (.ite e c₁ c₂) σ σ'
  /-- Loop with true guard (one iteration followed by re-entering the loop). -/
  | whileTrue {e c σ σ' σ''} :
      Eval σ e (.vb true) → BigStep c σ σ' → BigStep (.whileDo e c) σ' σ'' →
      BigStep (.whileDo e c) σ σ''
  /-- Loop with false guard (terminates immediately). -/
  | whileFalse {e c σ} :
      Eval σ e (.vb false) → BigStep (.whileDo e c) σ σ
  /-- Assignment `x := e` updating an existing variable binding in `σ` (`main.tex:959, 962`). -/
  | assign {x e σ v} :
      x ∈ σ → Eval σ e v → BigStep (.assign x e) σ (σ.insert x v)

/-- Small-step execution `(c, σ) ⇝ (c', σ')` following Leroy (2010) (`main.tex:763, 820`). -/
inductive SmallStep {Var : Type u} [DecidableEq Var] :
    Cmd Var → State Var → Cmd Var → State Var → Prop where
  /-- Sequence congruence when the first command can step. -/
  | seqStep {c₁ c₁' c₂ σ σ'} :
      SmallStep c₁ σ c₁' σ' → SmallStep (.seq c₁ c₂) σ (.seq c₁' c₂) σ'
  /-- `skip ; c₂` reduces to `c₂`. -/
  | seqSkip {c₂ σ} : SmallStep (.seq .skip c₂) σ c₂ σ
  /-- Conditional with true guard steps to the `then` branch. -/
  | iteTrue {e c₁ c₂ σ} :
      Eval σ e (.vb true) → SmallStep (.ite e c₁ c₂) σ c₁ σ
  /-- Conditional with false guard steps to the `else` branch. -/
  | iteFalse {e c₁ c₂ σ} :
      Eval σ e (.vb false) → SmallStep (.ite e c₁ c₂) σ c₂ σ
  /-- Loop with true guard unrolls to `c ; while e do c`. -/
  | whileTrue {e c σ} :
      Eval σ e (.vb true) → SmallStep (.whileDo e c) σ (.seq c (.whileDo e c)) σ
  /-- Loop with false guard steps to `skip`. -/
  | whileFalse {e c σ} :
      Eval σ e (.vb false) → SmallStep (.whileDo e c) σ .skip σ
  /-- Assignment steps to `skip` with updated state. -/
  | assign {x e σ v} :
      x ∈ σ → Eval σ e v → SmallStep (.assign x e) σ .skip (σ.insert x v)

/-- Reflexive-transitive (Kleene) closure `(c, σ) ⇝* (c', σ')` (`main.tex:820–821`). -/
def SmallStepStar {Var : Type u} [DecidableEq Var]
    (c : Cmd Var) (σ : State Var) (c' : Cmd Var) (σ' : State Var) : Prop :=
  Relation.ReflTransGen (fun p q : Cmd Var × State Var => SmallStep p.1 p.2 q.1 q.2)
    (c, σ) (c', σ')

/-- Reflexivity of `SmallStepStar`. -/
theorem SmallStepStar.refl {Var : Type u} [DecidableEq Var] {c : Cmd Var} {σ : State Var} :
    SmallStepStar c σ c σ :=
  Relation.ReflTransGen.refl

/-- Appending a single small step to `SmallStepStar`. -/
theorem SmallStepStar.tail {Var : Type u} [DecidableEq Var]
    {c c₁ c₂ : Cmd Var} {σ σ₁ σ₂ : State Var}
    (h : SmallStepStar c σ c₁ σ₁) (hs : SmallStep c₁ σ₁ c₂ σ₂) :
    SmallStepStar c σ c₂ σ₂ :=
  Relation.ReflTransGen.tail h hs

/-- Determinism of expression evaluation `σ ⊢ m ⇓ v`. -/
theorem eval_det {Var : Type u} [DecidableEq Var] {σ : State Var} {e : Expr Var} {v₁ v₂ : Val}
    (h₁ : Eval σ e v₁) (h₂ : Eval σ e v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | var hl =>
    cases h₂ with
    | var hl' =>
      rw [hl] at hl'
      exact Option.some.inj hl'
  | intLit _ => cases h₂; rfl
  | boolLit _ => cases h₂; rfl
  | add _ _ ih₁ ih₂ =>
    cases h₂ with
    | add ha hb =>
      cases ih₁ ha
      cases ih₂ hb
      rfl
  | sub _ _ ih₁ ih₂ =>
    cases h₂ with
    | sub ha hb =>
      cases ih₁ ha
      cases ih₂ hb
      rfl
  | mul _ _ ih₁ ih₂ =>
    cases h₂ with
    | mul ha hb =>
      cases ih₁ ha
      cases ih₂ hb
      rfl
  | and _ _ ih₁ ih₂ =>
    cases h₂ with
    | and ha hb =>
      cases ih₁ ha
      cases ih₂ hb
      rfl
  | or _ _ ih₁ ih₂ =>
    cases h₂ with
    | or ha hb =>
      cases ih₁ ha
      cases ih₂ hb
      rfl
  | not _ ih =>
    cases h₂ with
    | not ha =>
      cases ih ha
      rfl
  | eq _ _ ih₁ ih₂ =>
    cases h₂ with
    | eq ha hb =>
      cases ih₁ ha
      cases ih₂ hb
      rfl

/-- Property **srv** (`main.tex:990–993`): subject reduction for expression evaluation:
`Γ ⊢ m : τ → (σ ⊢ m ⇓ v) → (Γ : σ) → (v : τ)`. -/
theorem subject_reduction_eval {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {σ : State Var} {m : Expr Var} {τ : Ty} {v : Val}
    (ht : ExprHasType Γ m τ) (he : Eval σ m v) (hσ : StateHasType Γ σ) :
    ValHasType v τ := by
  induction ht generalizing v with
  | var hl =>
    cases he with
    | var hσl =>
      rcases hσ _ _ hl with ⟨v', hv', hvt⟩
      rw [hσl] at hv'
      cases Option.some.inj hv'
      exact hvt
  | intLit _ => cases he; exact .vi _
  | boolLit _ => cases he; exact .vb _
  | add _ _ _ _ => cases he; exact .vi _
  | sub _ _ _ _ => cases he; exact .vi _
  | mul _ _ _ _ => cases he; exact .vi _
  | and _ _ _ _ => cases he; exact .vb _
  | or _ _ _ _ => cases he; exact .vb _
  | not _ _ => cases he; exact .vb _
  | eq _ _ _ _ => cases he; exact .vb _

/-- Well-typed expressions always evaluate under a well-typed state. -/
theorem expr_progress {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {σ : State Var} {m : Expr Var} {τ : Ty}
    (ht : ExprHasType Γ m τ) (hσ : StateHasType Γ σ) :
    ∃ v : Val, Eval σ m v ∧ ValHasType v τ := by
  induction ht with
  | var hl =>
    rcases hσ _ _ hl with ⟨v, hv, hvt⟩
    exact ⟨v, .var hv, hvt⟩
  | intLit i => exact ⟨.vi i, .intLit i, .vi i⟩
  | boolLit b => exact ⟨.vb b, .boolLit b, .vb b⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨v₁, he₁, ht₁⟩
    rcases ih₂ with ⟨v₂, he₂, ht₂⟩
    cases ht₁; cases ht₂
    exact ⟨_, .add he₁ he₂, .vi _⟩
  | sub _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨v₁, he₁, ht₁⟩
    rcases ih₂ with ⟨v₂, he₂, ht₂⟩
    cases ht₁; cases ht₂
    exact ⟨_, .sub he₁ he₂, .vi _⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨v₁, he₁, ht₁⟩
    rcases ih₂ with ⟨v₂, he₂, ht₂⟩
    cases ht₁; cases ht₂
    exact ⟨_, .mul he₁ he₂, .vi _⟩
  | and _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨v₁, he₁, ht₁⟩
    rcases ih₂ with ⟨v₂, he₂, ht₂⟩
    cases ht₁; cases ht₂
    exact ⟨_, .and he₁ he₂, .vb _⟩
  | or _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨v₁, he₁, ht₁⟩
    rcases ih₂ with ⟨v₂, he₂, ht₂⟩
    cases ht₁; cases ht₂
    exact ⟨_, .or he₁ he₂, .vb _⟩
  | not _ ih =>
    rcases ih with ⟨v, he, ht⟩
    cases ht
    exact ⟨_, .not he, .vb _⟩
  | eq _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨v₁, he₁, _⟩
    rcases ih₂ with ⟨v₂, he₂, _⟩
    exact ⟨_, .eq he₁ he₂, .vb _⟩

/-- Property **dtx** (`main.tex:995–998`): determinism of big-step execution:
`(c, σ) ⇓ σ₁ → (c, σ) ⇓ σ₂ → σ₁ ≈ σ₂`. -/
theorem bigStep_det {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ₁ σ₂ : State Var}
    (h₁ : BigStep c σ σ₁) (h₂ : BigStep c σ σ₂) : StateEquiv σ₁ σ₂ := by
  rw [stateEquiv_iff_eq]
  induction h₁ generalizing σ₂ with
  | skip => cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq hb₁ hb₂ =>
      have hmid := ih₁ hb₁
      subst hmid
      exact ih₂ hb₂
  | iteTrue he _ ih =>
    cases h₂ with
    | iteTrue _ hb => exact ih hb
    | iteFalse he' _ =>
      have := eval_det he he'
      simp at this
  | iteFalse he _ ih =>
    cases h₂ with
    | iteTrue he' _ =>
      have := eval_det he he'
      simp at this
    | iteFalse _ hb => exact ih hb
  | whileTrue he _ _ ih₁ ih₂ =>
    cases h₂ with
    | whileTrue _ hb₁ hb₂ =>
      have hmid := ih₁ hb₁
      subst hmid
      exact ih₂ hb₂
    | whileFalse he' =>
      have := eval_det he he'
      simp at this
  | whileFalse he =>
    cases h₂ with
    | whileTrue he' _ _ =>
      have := eval_det he he'
      simp at this
    | whileFalse _ => rfl
  | assign _ he =>
    cases h₂ with
    | assign _ he' =>
      rw [eval_det he he']

/-- Updating a well-typed state at variable `x` with a value of the matching type preserves
`StateHasType`. -/
theorem stateHasType_insert {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {σ : State Var} {x : Var} {v : Val} {τ : Ty}
    (hσ : StateHasType Γ σ) (hx : Γ.lookup x = some τ) (hv : ValHasType v τ) :
    StateHasType Γ (σ.insert x v) := by
  intro y τ' hy
  by_cases hyx : y = x
  · subst hyx
    rw [hx] at hy
    cases Option.some.inj hy
    exact ⟨v, Finmap.lookup_insert σ, hv⟩
  · rcases hσ y τ' hy with ⟨w, hw, hwt⟩
    exact ⟨w, by rwa [Finmap.lookup_insert_of_ne _ hyx], hwt⟩

/-- Property **srx** (`main.tex:999–1003`): preservation of state typing under big-step
execution: `Γ ⊢ c → (Γ : σ) → (c, σ) ⇓ σ' → (Γ : σ')`. -/
theorem state_preservation_bigStep {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {c : Cmd Var} {σ σ' : State Var}
    (hc : CmdHasType Γ c) (hσ : StateHasType Γ σ) (he : BigStep c σ σ') :
    StateHasType Γ σ' := by
  induction he generalizing Γ with
  | skip => exact hσ
  | seq _ _ ih₁ ih₂ =>
    cases hc with
    | seq hc₁ hc₂ => exact ih₂ hc₂ (ih₁ hc₁ hσ)
  | iteTrue _ _ ih =>
    cases hc with
    | ite _ hc₁ _ => exact ih hc₁ hσ
  | iteFalse _ _ ih =>
    cases hc with
    | ite _ _ hc₂ => exact ih hc₂ hσ
  | whileTrue _ _ _ ih₁ ih₂ =>
    cases hc with
    | whileDo hge hbody => exact ih₂ (.whileDo hge hbody) (ih₁ hbody hσ)
  | whileFalse _ => exact hσ
  | assign _ heval =>
    cases hc with
    | assign hΓx hte =>
      exact stateHasType_insert hσ hΓx (subject_reduction_eval hte heval hσ)

/-- `skip` cannot take a small step. -/
theorem not_smallStep_skip {Var : Type u} [DecidableEq Var]
    {σ σ' : State Var} {c' : Cmd Var} : ¬ SmallStep .skip σ c' σ' := by
  intro h
  cases h

/-- Determinism of small-step execution `(c, σ) ⇝ (c', σ')`. -/
theorem smallStep_det {Var : Type u} [DecidableEq Var]
    {c c₁ c₂ : Cmd Var} {σ σ₁ σ₂ : State Var}
    (h₁ : SmallStep c σ c₁ σ₁) (h₂ : SmallStep c σ c₂ σ₂) :
    c₁ = c₂ ∧ σ₁ = σ₂ := by
  induction h₁ generalizing c₂ σ₂ with
  | seqStep hs₁ ih =>
    cases h₂ with
    | seqStep hs₂ =>
      rcases ih hs₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | seqSkip => exact absurd hs₁ not_smallStep_skip
  | seqSkip =>
    cases h₂ with
    | seqStep hs₂ => exact absurd hs₂ not_smallStep_skip
    | seqSkip => exact ⟨rfl, rfl⟩
  | iteTrue he =>
    cases h₂ with
    | iteTrue _ => exact ⟨rfl, rfl⟩
    | iteFalse he' =>
      have := eval_det he he'
      simp at this
  | iteFalse he =>
    cases h₂ with
    | iteTrue he' =>
      have := eval_det he he'
      simp at this
    | iteFalse _ => exact ⟨rfl, rfl⟩
  | whileTrue he =>
    cases h₂ with
    | whileTrue _ => exact ⟨rfl, rfl⟩
    | whileFalse he' =>
      have := eval_det he he'
      simp at this
  | whileFalse he =>
    cases h₂ with
    | whileTrue he' =>
      have := eval_det he he'
      simp at this
    | whileFalse _ => exact ⟨rfl, rfl⟩
  | assign _ he =>
    cases h₂ with
    | assign _ he' =>
      rw [eval_det he he']
      exact ⟨rfl, rfl⟩

/-- `Cslib.LTS` view of IMP small-step execution. -/
def impLTS (Var : Type u) [DecidableEq Var] : Cslib.LTS (Cmd Var × State Var) PUnit where
  Tr p _ q := @SmallStep Var _ p.1 p.2 q.1 q.2

/-- IMP small-step transition system is a deterministic `Cslib.LTS`. -/
instance instDeterministicImpLTS (Var : Type u) [DecidableEq Var] :
    (impLTS Var).Deterministic where
  deterministic := by
    intro ⟨c, σ⟩ _ ⟨c₁, σ₁⟩ ⟨c₂, σ₂⟩ h₁ h₂
    rcases smallStep_det h₁ h₂ with ⟨rfl, rfl⟩
    rfl

/-- Property **pr** (`main.tex:1004–1007`): progress for small-step execution:
`Γ ⊢ c → (Γ : σ) → c = skip ∨ ∃ c' σ', (c, σ) ⇝ (c', σ')`. -/
theorem smallStep_progress {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {c : Cmd Var} {σ : State Var}
    (hc : CmdHasType Γ c) (hσ : StateHasType Γ σ) :
    c = .skip ∨ ∃ c' σ', SmallStep c σ c' σ' := by
  induction hc with
  | skip => exact Or.inl rfl
  | @seq c₁ c₂ _ _ ih₁ _ =>
    right
    rcases ih₁ with rfl | ⟨c₁', σ', hstep⟩
    · exact ⟨c₂, σ, .seqSkip⟩
    · exact ⟨.seq c₁' c₂, σ', .seqStep hstep⟩
  | @ite e c₁ c₂ hte _ _ _ _ =>
    right
    rcases expr_progress hte hσ with ⟨v, he, hvt⟩
    cases hvt with
    | vb b =>
      cases b with
      | true => exact ⟨c₁, σ, .iteTrue he⟩
      | false => exact ⟨c₂, σ, .iteFalse he⟩
  | @whileDo e c hte _ _ =>
    right
    rcases expr_progress hte hσ with ⟨v, he, hvt⟩
    cases hvt with
    | vb b =>
      cases b with
      | true => exact ⟨.seq c (.whileDo e c), σ, .whileTrue he⟩
      | false => exact ⟨.skip, σ, .whileFalse he⟩
  | @assign x e τ hΓx hte =>
    right
    rcases hσ x τ hΓx with ⟨v₀, hv₀, _⟩
    have hxmem : x ∈ σ := Finmap.lookup_isSome.mp (by rw [hv₀]; rfl)
    rcases expr_progress hte hσ with ⟨v, he, _⟩
    exact ⟨.skip, σ.insert x v, .assign hxmem he⟩

/-- Type and state preservation for a single small step. -/
theorem smallStep_preservation {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {c c' : Cmd Var} {σ σ' : State Var}
    (hc : CmdHasType Γ c) (hσ : StateHasType Γ σ) (hs : SmallStep c σ c' σ') :
    CmdHasType Γ c' ∧ StateHasType Γ σ' := by
  induction hs generalizing Γ with
  | seqStep _ ih =>
    cases hc with
    | seq hc₁ hc₂ =>
      rcases ih hc₁ hσ with ⟨hc₁', hσ'⟩
      exact ⟨.seq hc₁' hc₂, hσ'⟩
  | seqSkip =>
    cases hc with
    | seq _ hc₂ => exact ⟨hc₂, hσ⟩
  | iteTrue _ =>
    cases hc with
    | ite _ hc₁ _ => exact ⟨hc₁, hσ⟩
  | iteFalse _ =>
    cases hc with
    | ite _ _ hc₂ => exact ⟨hc₂, hσ⟩
  | whileTrue _ =>
    cases hc with
    | whileDo hte hbody => exact ⟨.seq hbody (.whileDo hte hbody), hσ⟩
  | whileFalse _ => exact ⟨.skip, hσ⟩
  | assign _ he =>
    cases hc with
    | assign hΓx hte =>
      exact ⟨.skip, stateHasType_insert hσ hΓx (subject_reduction_eval hte he hσ)⟩

private theorem smallStepStar_seq_congr {Var : Type u} [DecidableEq Var]
    {c₁ c₁' c₂ : Cmd Var} {σ σ' : State Var}
    (h : SmallStepStar c₁ σ c₁' σ') :
    SmallStepStar (.seq c₁ c₂) σ (.seq c₁' c₂) σ' := by
  unfold SmallStepStar at h ⊢
  generalize hp : (c₁, σ) = p at h
  generalize hq : (c₁', σ') = q at h
  induction h generalizing c₁ σ c₁' σ' with
  | refl =>
    subst hp
    rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
    exact .refl
  | @tail b c _ hstep ih =>
    subst hp
    rcases b with ⟨cb, σb⟩
    rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
    exact .tail (ih rfl rfl) (.seqStep hstep)

/-- Big-step execution implies multi-step small-step execution to `skip`. -/
theorem bigStep_to_smallStepStar {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ' : State Var} (h : BigStep c σ σ') :
    SmallStepStar c σ .skip σ' := by
  induction h with
  | skip => exact .refl
  | @seq c₁ c₂ σ σ₁ σ₂ _ _ ih₁ ih₂ =>
    have h1 := smallStepStar_seq_congr (c₂ := c₂) ih₁
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1 .seqSkip) ih₂
  | iteTrue he _ ih =>
    exact Relation.ReflTransGen.head (.iteTrue he) ih
  | iteFalse he _ ih =>
    exact Relation.ReflTransGen.head (.iteFalse he) ih
  | @whileTrue e c σ σ₁ σ₂ he _ _ ih₁ ih₂ =>
    have hhead : SmallStepStar (.whileDo e c) σ (.seq .skip (.whileDo e c)) σ₁ :=
      Relation.ReflTransGen.head (a := (Cmd.whileDo e c, σ)) (SmallStep.whileTrue (c := c) he)
        (smallStepStar_seq_congr (c₂ := .whileDo e c) ih₁)
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail hhead .seqSkip) ih₂
  | whileFalse he =>
    exact Relation.ReflTransGen.single (.whileFalse he)
  | assign hx he =>
    exact Relation.ReflTransGen.single (.assign hx he)

private theorem smallStep_bigStep_prepend {Var : Type u} [DecidableEq Var]
    {c c' : Cmd Var} {σ σ' σ'' : State Var}
    (hs : SmallStep c σ c' σ') (hb : BigStep c' σ' σ'') :
    BigStep c σ σ'' := by
  induction hs generalizing σ'' with
  | seqStep _ ih =>
    cases hb with
    | seq hb₁ hb₂ => exact .seq (ih hb₁) hb₂
  | seqSkip => exact .seq .skip hb
  | iteTrue he => exact .iteTrue he hb
  | iteFalse he => exact .iteFalse he hb
  | whileTrue he =>
    cases hb with
    | seq hb₁ hb₂ => exact .whileTrue he hb₁ hb₂
  | whileFalse he =>
    cases hb
    exact .whileFalse he
  | assign hx he =>
    cases hb
    exact .assign hx he

/-- Multi-step small-step execution to `skip` implies big-step execution. -/
theorem smallStepStar_to_bigStep {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ' : State Var} (h : SmallStepStar c σ .skip σ') :
    BigStep c σ σ' := by
  unfold SmallStepStar at h
  generalize hp : (c, σ) = p at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing c σ with
  | refl =>
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact .skip
  | @head a b hstep _ ih =>
    rcases b with ⟨cb, σb⟩
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact smallStep_bigStep_prepend hstep (ih rfl)

/-- Full equivalence between big-step and small-step execution of IMP commands. -/
theorem bigStep_iff_smallStepStar {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ' : State Var} :
    BigStep c σ σ' ↔ SmallStepStar c σ .skip σ' :=
  ⟨bigStep_to_smallStepStar, smallStepStar_to_bigStep⟩

/-- Repaired property **eq** (`main.tex:1008–1011`): starting both executions from the same
initial state `σ`, big-step and small-step execution agree up to state equivalence. -/
theorem bigStep_smallStep_eq {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ₁ σ₂ : State Var}
    (hb : BigStep c σ σ₁) (hs : SmallStepStar c σ .skip σ₂) :
    StateEquiv σ₁ σ₂ :=
  bigStep_det hb (smallStepStar_to_bigStep hs)

/-- Counterexample refuting the literal **eq** formula at `main.tex:1010`, which mistakenly
starts the small-step execution from `σ₁` rather than `σ`:
`(c, σ) ⇓ σ₁ → (c, σ₁) ⇝* (skip, σ₂) → σ₁ ≈ σ₂`.
Witnessed on the well-typed command `x := x + 1` and well-typed state `σ = {x ↦ 0}`, giving
`σ₁ = {x ↦ 1}` and `σ₂ = {x ↦ 2}` with `¬ (σ₁ ≈ σ₂)`. -/
theorem eq_literal_counterexample :
    let Γ : TyEnv ℕ := Finmap.singleton 0 .tint
    let c : Cmd ℕ := .assign 0 (.add (.var 0) (.intLit 1))
    let σ : State ℕ := Finmap.singleton 0 (.vi 0)
    let σ₁ : State ℕ := Finmap.singleton 0 (.vi 1)
    let σ₂ : State ℕ := Finmap.singleton 0 (.vi 2)
    CmdHasType Γ c ∧ StateHasType Γ σ ∧
      BigStep c σ σ₁ ∧ SmallStepStar c σ₁ .skip σ₂ ∧ ¬ StateEquiv σ₁ σ₂ := by
  dsimp only
  have hΓ0 : ((Finmap.singleton 0 Ty.tint : TyEnv ℕ)).lookup 0 = some Ty.tint :=
    Finmap.lookup_singleton_eq
  have hCmd : CmdHasType (Finmap.singleton 0 Ty.tint : TyEnv ℕ)
      (.assign 0 (.add (.var 0) (.intLit 1))) :=
    .assign hΓ0 (.add (.var hΓ0) (.intLit 1))
  have hState : StateHasType (Finmap.singleton 0 Ty.tint : TyEnv ℕ)
      (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by
    intro x τ hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [Finmap.lookup_singleton_eq] at hx
      cases Option.some.inj hx
      exact ⟨.vi 0, Finmap.lookup_singleton_eq, .vi 0⟩
    · rw [Finmap.lookup_eq_none.mpr (by simp [hx0])] at hx
      cases hx
  have hmem0 : (0 : ℕ) ∈ (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by simp
  have hmem1 : (0 : ℕ) ∈ (Finmap.singleton 0 (Val.vi 1) : State ℕ) := by simp
  have hIns1 :
      (Finmap.singleton 0 (Val.vi 0) : State ℕ).insert 0 (.vi 1) =
        (Finmap.singleton 0 (Val.vi 1) : State ℕ) := by
    apply Finmap.ext_lookup
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [Finmap.lookup_insert, Finmap.lookup_singleton_eq]
    · rw [Finmap.lookup_insert_of_ne _ hy, Finmap.lookup_eq_none.mpr (by simp [hy]),
        Finmap.lookup_eq_none.mpr (by simp [hy])]
  have hIns2 :
      (Finmap.singleton 0 (Val.vi 1) : State ℕ).insert 0 (.vi 2) =
        (Finmap.singleton 0 (Val.vi 2) : State ℕ) := by
    apply Finmap.ext_lookup
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [Finmap.lookup_insert, Finmap.lookup_singleton_eq]
    · rw [Finmap.lookup_insert_of_ne _ hy, Finmap.lookup_eq_none.mpr (by simp [hy]),
        Finmap.lookup_eq_none.mpr (by simp [hy])]
  have hBig :
      BigStep (.assign (0 : ℕ) (.add (.var 0) (.intLit 1)))
        (Finmap.singleton 0 (.vi 0) : State ℕ) (Finmap.singleton 0 (.vi 1) : State ℕ) := by
    rw [← hIns1]
    exact .assign hmem0 (.add (.var Finmap.lookup_singleton_eq) (.intLit 1))
  have hSmall :
      SmallStepStar (.assign (0 : ℕ) (.add (.var 0) (.intLit 1)))
        (Finmap.singleton 0 (.vi 1) : State ℕ) .skip (Finmap.singleton 0 (.vi 2) : State ℕ) := by
    apply bigStep_to_smallStepStar
    rw [← hIns2]
    exact .assign hmem1 (.add (.var Finmap.lookup_singleton_eq) (.intLit 1))
  have hNeq :
      ¬ StateEquiv (Finmap.singleton 0 (Val.vi 1) : State ℕ)
          (Finmap.singleton 0 (Val.vi 2) : State ℕ) := by
    intro heq
    have h0 := heq 0
    rw [Finmap.lookup_singleton_eq, Finmap.lookup_singleton_eq] at h0
    cases h0
  exact ⟨hCmd, hState, hBig, hSmall, hNeq⟩

/-- Non-vacuity witness demonstrating joint satisfiability of `CmdHasType`, `StateHasType`,
`BigStep`, and `SmallStepStar` on a nontrivial looping IMP program
(`while ¬(x == 1) do x := x + 1`). -/
theorem imp_metatheory_nonvacuity :
    let Γ : TyEnv ℕ := Finmap.singleton 0 .tint
    let c : Cmd ℕ :=
      .whileDo (.not (.eq (.var 0) (.intLit 1))) (.assign 0 (.add (.var 0) (.intLit 1)))
    let σ₀ : State ℕ := Finmap.singleton 0 (.vi 0)
    let σ₁ : State ℕ := Finmap.singleton 0 (.vi 1)
    CmdHasType Γ c ∧ StateHasType Γ σ₀ ∧ BigStep c σ₀ σ₁ ∧ SmallStepStar c σ₀ .skip σ₁ := by
  dsimp only
  have hΓ0 : (Finmap.singleton 0 Ty.tint : TyEnv ℕ).lookup 0 = some Ty.tint :=
    Finmap.lookup_singleton_eq
  have hCmd : CmdHasType (Finmap.singleton 0 Ty.tint : TyEnv ℕ)
      (.whileDo (.not (.eq (.var 0) (.intLit 1))) (.assign 0 (.add (.var 0) (.intLit 1)))) :=
    .whileDo (.not (.eq (.var hΓ0) (.intLit 1))) (.assign hΓ0 (.add (.var hΓ0) (.intLit 1)))
  have hState : StateHasType (Finmap.singleton 0 Ty.tint : TyEnv ℕ)
      (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by
    intro x τ hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [Finmap.lookup_singleton_eq] at hx
      cases Option.some.inj hx
      exact ⟨.vi 0, Finmap.lookup_singleton_eq, .vi 0⟩
    · rw [Finmap.lookup_eq_none.mpr (by simp [hx0])] at hx
      cases hx
  have hIns1 :
      (Finmap.singleton 0 (Val.vi 0) : State ℕ).insert 0 (.vi 1) =
        (Finmap.singleton 0 (Val.vi 1) : State ℕ) := by
    apply Finmap.ext_lookup
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [Finmap.lookup_insert, Finmap.lookup_singleton_eq]
    · rw [Finmap.lookup_insert_of_ne _ hy, Finmap.lookup_eq_none.mpr (by simp [hy]),
        Finmap.lookup_eq_none.mpr (by simp [hy])]
  have hBigBody :
      BigStep (.assign (0 : ℕ) (.add (.var 0) (.intLit 1)))
        (Finmap.singleton 0 (.vi 0) : State ℕ) (Finmap.singleton 0 (.vi 1) : State ℕ) := by
    rw [← hIns1]
    exact .assign (by simp) (.add (.var Finmap.lookup_singleton_eq) (.intLit 1))
  have hGuard0 :
      Eval (Finmap.singleton 0 (Val.vi 0) : State ℕ)
        (.not (.eq (.var 0) (.intLit 1))) (.vb true) :=
    .not (.eq (.var Finmap.lookup_singleton_eq) (.intLit 1))
  have hGuard1 :
      Eval (Finmap.singleton 0 (Val.vi 1) : State ℕ)
        (.not (.eq (.var 0) (.intLit 1))) (.vb false) :=
    .not (.eq (.var Finmap.lookup_singleton_eq) (.intLit 1))
  have hBig :
      BigStep (.whileDo (.not (.eq (.var 0) (.intLit 1))) (.assign 0 (.add (.var 0) (.intLit 1))))
        (Finmap.singleton 0 (.vi 0) : State ℕ) (Finmap.singleton 0 (.vi 1) : State ℕ) :=
    .whileTrue hGuard0 hBigBody (.whileFalse hGuard1)
  exact ⟨hCmd, hState, hBig, bigStep_to_smallStepStar hBig⟩

end Papers.arxiv_2108_01610

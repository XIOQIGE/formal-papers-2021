module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostia Chardonnet, Louis Lemonnier, Benoît
   Valiron, "Categorical Semantics of Reversible Pattern-Matching", arXiv:2109.05837,
   https://arxiv.org/abs/2109.05837, DOI: https://doi.org/10.4204/EPTCS.351.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.Termination
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Reversible Pattern-Matching Language (`arXiv:2109.05837`, Section 1)

This module formalizes the syntax, linear type system, orthogonality of patterns,
call-by-value operational semantics, and safety properties of the first-order reversible
functional language from Section 1 of Chardonnet, Lemonnier,
and Valiron (`arXiv:2109.05837`).

## Main definitions

- `EnumSig`, `minimalEnumSig`: enumeration base types and constants, and the minimal
  unit-only language.
- `ValType`, `IsoType`, `Val`, `Iso`, `Term`: types, values/patterns, isos, and terms.
- `ValOrth`: orthogonality of patterns (`v₁ ⊥ v₂`).
- `CtxSplit`, `ValTyping`, `IsoTyping`, `TermTyping`: linear typing judgments.
- `Valuation`, `ValMatch`, `Val.subst`: pattern matching (`σ[v] = w`) and substitution.
- `Step`, `Reduces`: one-step and multi-step reduction (`def:reduction`).
- `Iso.inv`: syntactic inverse `ω⁻¹` of an iso.
- `OpEquiv`, `OpEquivLiteral`: Kleene partial operational equivalence and the literal
  convergent form from `def:opeq`.

## Main results

- `step_deterministic`: determinism of reduction on well-typed terms (Section 1.3 Remark).
- `subject_reduction`: type preservation (`lem:sr`).
- `step_terminating`, `termination`: strong normalization and termination (`lem:term`).
- `iso_inv_typing`, `iso_inverse`: reversibility of syntactic inversion (`lem:inv`).
-/

public section

namespace Papers.arxiv_2109_05837

universe u v w

/-- An enumeration signature specifying base enum types (`α`) and their constant values
(`c_α`). -/
structure EnumSig : Type (max (u + 1) (v + 1)) where
  /-- The type of enumeration base types. -/
  EnumTy : Type u
  /-- The type of constants for each enumeration base type. -/
  Const : EnumTy → Type v

/-- The minimal language signature, whose only enum type is `unit` with a single unit
constant `()`. -/
@[expose] def minimalEnumSig : EnumSig.{0, 0} where
  EnumTy := Unit
  Const := fun _ ↦ Unit

/-- Value types `a, b ::= α | a ⊕ b | a ⊗ b` (Section 1.1). -/
inductive ValType (S : EnumSig.{u, v}) : Type u
  | enum : S.EnumTy → ValType S
  | sum : ValType S → ValType S → ValType S
  | prod : ValType S → ValType S → ValType S

/-- Iso types `T ::= a ↔ b` (Section 1.1). -/
@[ext] structure IsoType (S : EnumSig.{u, v}) : Type u where
  /-- Domain value type. -/
  dom : ValType S
  /-- Codomain value type. -/
  cod : ValType S

/-- Values (and patterns) `v ::= c_α | x | inj_l v | inj_r v | ⟨v₁, v₂⟩` (Section 1.1). -/
inductive Val (S : EnumSig.{u, v}) (Var : Type w) : Type (max u v w)
  | const : (α : S.EnumTy) → S.Const α → Val S Var
  | var : Var → Val S Var
  | inl : Val S Var → Val S Var
  | inr : Val S Var → Val S Var
  | pair : Val S Var → Val S Var → Val S Var

/-- Functions (isos) `ω ::= { | v₁ ↔ v₁' | ... | vₙ ↔ vₙ' }` (Section 1.1). -/
@[ext] structure Iso (S : EnumSig.{u, v}) (Var : Type w) : Type (max u v w) where
  /-- The list of bidirectional pattern-matching clauses `(vᵢ, vᵢ')`. -/
  clauses : List (Val S Var × Val S Var)

/-- Terms `t ::= v | ω t` (Section 1.1). -/
inductive Term (S : EnumSig.{u, v}) (Var : Type w) : Type (max u v w)
  | val : Val S Var → Term S Var
  | app : Iso S Var → Term S Var → Term S Var

variable {S : EnumSig.{u, v}} {Var : Type w}

/-- Syntactic inverse `ω⁻¹` of an iso, swapping left and right patterns in each clause. -/
@[expose] def Iso.inv (ω : Iso S Var) : Iso S Var :=
  ⟨ω.clauses.map Prod.swap⟩

@[simp] theorem Iso.inv_clauses (ω : Iso S Var) :
    ω.inv.clauses = ω.clauses.map Prod.swap := rfl

@[simp] theorem Iso.inv_inv (ω : Iso S Var) : ω.inv.inv = ω := by
  ext
  simp [Iso.inv, List.map_map]

/-- Free variables occurring in a value, listed in left-to-right traversal order. -/
@[expose] def Val.freeVars : Val S Var → List Var
  | .const _ _ => []
  | .var x => [x]
  | .inl v => v.freeVars
  | .inr v => v.freeVars
  | .pair v₁ v₂ => v₁.freeVars ++ v₂.freeVars

@[simp] theorem Val.freeVars_const (α : S.EnumTy) (c : S.Const α) :
    (Val.const α c : Val S Var).freeVars = [] := rfl

@[simp] theorem Val.freeVars_var (x : Var) :
    (Val.var x : Val S Var).freeVars = [x] := rfl

@[simp] theorem Val.freeVars_inl (v : Val S Var) :
    v.inl.freeVars = v.freeVars := rfl

@[simp] theorem Val.freeVars_inr (v : Val S Var) :
    v.inr.freeVars = v.freeVars := rfl

@[simp] theorem Val.freeVars_pair (v₁ v₂ : Val S Var) :
    (Val.pair v₁ v₂).freeVars = v₁.freeVars ++ v₂.freeVars := rfl

/-- Typing contexts `Δ` represented as lists of variable-type bindings. -/
abbrev Ctx (S : EnumSig.{u, v}) (Var : Type w) : Type (max u w) :=
  List (Var × ValType S)

/-- Order-preserving disjoint splitting of a linear typing context `Δ` into `Δ₁` and `Δ₂`. -/
inductive CtxSplit : Ctx S Var → Ctx S Var → Ctx S Var → Prop
  | nil : CtxSplit [] [] []
  | left (p : Var × ValType S) {Δ Δ₁ Δ₂ : Ctx S Var} :
      (∀ q ∈ Δ, q.1 ≠ p.1) →
      CtxSplit Δ Δ₁ Δ₂ →
      CtxSplit (p :: Δ) (p :: Δ₁) Δ₂
  | right (p : Var × ValType S) {Δ Δ₁ Δ₂ : Ctx S Var} :
      (∀ q ∈ Δ, q.1 ≠ p.1) →
      CtxSplit Δ Δ₁ Δ₂ →
      CtxSplit (p :: Δ) Δ₁ (p :: Δ₂)

/-- Orthogonality relation `v₁ ⊥ v₂` between values/patterns (Section 1.1). -/
inductive ValOrth : Val S Var → Val S Var → Prop
  | const {α : S.EnumTy} {c d : S.Const α} : c ≠ d → ValOrth (.const α c) (.const α d)
  | inl_inr (v₁ v₂ : Val S Var) : ValOrth (.inl v₁) (.inr v₂)
  | inr_inl (v₁ v₂ : Val S Var) : ValOrth (.inr v₁) (.inl v₂)
  | inl {v₁ v₂ : Val S Var} : ValOrth v₁ v₂ → ValOrth (.inl v₁) (.inl v₂)
  | inr {v₁ v₂ : Val S Var} : ValOrth v₁ v₂ → ValOrth (.inr v₁) (.inr v₂)
  | pair_right (v v' : Val S Var) {v₁ v₂ : Val S Var} :
      ValOrth v₁ v₂ → ValOrth (.pair v v₁) (.pair v' v₂)
  | pair_left {v₁ v₂ : Val S Var} (v v' : Val S Var) :
      ValOrth v₁ v₂ → ValOrth (.pair v₁ v) (.pair v₂ v')

/-- Linear value typing judgment `Δ ⊢_v v : a` (Section 1.1). -/
inductive ValTyping : Ctx S Var → Val S Var → ValType S → Prop
  | const (α : S.EnumTy) (c : S.Const α) : ValTyping [] (.const α c) (.enum α)
  | var (x : Var) (a : ValType S) : ValTyping [(x, a)] (.var x) a
  | pair {Δ Δ₁ Δ₂ : Ctx S Var} {v₁ v₂ : Val S Var} {a b : ValType S} :
      ValTyping Δ₁ v₁ a →
      ValTyping Δ₂ v₂ b →
      CtxSplit Δ Δ₁ Δ₂ →
      ValTyping Δ (.pair v₁ v₂) (.prod a b)
  | inl {Δ : Ctx S Var} {v : Val S Var} {a b : ValType S} :
      ValTyping Δ v a → ValTyping Δ (.inl v) (.sum a b)
  | inr {Δ : Ctx S Var} {v : Val S Var} {a b : ValType S} :
      ValTyping Δ v b → ValTyping Δ (.inr v) (.sum a b)

/-- Iso typing judgment `⊢_ω ω : a ↔ b` (`eq:typ-iso-specialized`, Section 1.1). -/
def IsoTyping (ω : Iso S Var) (a b : ValType S) : Prop :=
  (∀ c ∈ ω.clauses, ∃ Δ, ValTyping Δ c.1 a ∧ ValTyping Δ c.2 b) ∧
  (∀ i j (hi : i < ω.clauses.length) (hj : j < ω.clauses.length), i ≠ j →
    ValOrth (ω.clauses[i]'hi).1 (ω.clauses[j]'hj).1 ∧
    ValOrth (ω.clauses[i]'hi).2 (ω.clauses[j]'hj).2)

theorem isoTyping_iff {ω : Iso S Var} {a b : ValType S} :
    IsoTyping ω a b ↔
      (∀ c ∈ ω.clauses, ∃ Δ, ValTyping Δ c.1 a ∧ ValTyping Δ c.2 b) ∧
      (∀ i j (hi : i < ω.clauses.length) (hj : j < ω.clauses.length), i ≠ j →
        ValOrth (ω.clauses[i]'hi).1 (ω.clauses[j]'hj).1 ∧
        ValOrth (ω.clauses[i]'hi).2 (ω.clauses[j]'hj).2) := Iff.rfl

/-- Closed term typing judgment `⊢_v t : a` (Section 1.1). -/
inductive TermTyping : Term S Var → ValType S → Prop
  | val {v : Val S Var} {a : ValType S} :
      ValTyping [] v a → TermTyping (.val v) a
  | app {ω : Iso S Var} {t : Term S Var} {a b : ValType S} :
      TermTyping t a → IsoTyping ω a b → TermTyping (.app ω t) b

/-- A valuation is a partial map from variables to values (Section 1.2). -/
abbrev Valuation (S : EnumSig.{u, v}) (Var : Type w) : Type (max u v w) :=
  Var → Option (Val S Var)

/-- Disjointness of supports of two valuations. -/
def DisjointSupp (σ₁ σ₂ : Valuation S Var) : Prop :=
  ∀ x, σ₁ x = none ∨ σ₂ x = none

/-- Witness that `σ` is the disjoint union `σ₁ ∪ σ₂` of two valuations. -/
def IsUnionVal (σ σ₁ σ₂ : Valuation S Var) : Prop :=
  ∀ x, (σ₁ x ≠ none → σ x = σ₁ x) ∧
       (σ₂ x ≠ none → σ x = σ₂ x) ∧
       (σ₁ x = none → σ₂ x = none → σ x = none)

/-- Pattern-matching relation `σ[v] = w` (Section 1.2). -/
inductive ValMatch : Valuation S Var → Val S Var → Val S Var → Prop
  | const {σ : Valuation S Var} (α : S.EnumTy) (c : S.Const α) :
      (∀ y, σ y = none) → ValMatch σ (.const α c) (.const α c)
  | var {σ : Valuation S Var} (x : Var) (w : Val S Var) :
      σ x = some w → (∀ y, y ≠ x → σ y = none) → ValMatch σ (.var x) w
  | inl {σ : Valuation S Var} {v w : Val S Var} :
      ValMatch σ v w → ValMatch σ (.inl v) (.inl w)
  | inr {σ : Valuation S Var} {v w : Val S Var} :
      ValMatch σ v w → ValMatch σ (.inr v) (.inr w)
  | pair {σ σ₁ σ₂ : Valuation S Var} {v₁ v₂ w₁ w₂ : Val S Var} :
      ValMatch σ₁ v₁ w₁ →
      ValMatch σ₂ v₂ w₂ →
      DisjointSupp σ₁ σ₂ →
      IsUnionVal σ σ₁ σ₂ →
      ValMatch σ (.pair v₁ v₂) (.pair w₁ w₂)

/-- Substitution `σ(v)` replacing variables of `v` using valuation `σ` (Section 1.2). -/
@[expose] def Val.subst (σ : Valuation S Var) : Val S Var → Val S Var
  | .const α c => .const α c
  | .var x => (σ x).getD (.var x)
  | .inl v => .inl (v.subst σ)
  | .inr v => .inr (v.subst σ)
  | .pair v₁ v₂ => .pair (v₁.subst σ) (v₂.subst σ)

@[simp] theorem Val.subst_const (σ : Valuation S Var) (α : S.EnumTy) (c : S.Const α) :
    (Val.const α c).subst σ = .const α c := rfl

@[simp] theorem Val.subst_var (σ : Valuation S Var) (x : Var) :
    (Val.var x).subst σ = (σ x).getD (.var x) := rfl

@[simp] theorem Val.subst_inl (σ : Valuation S Var) (v : Val S Var) :
    v.inl.subst σ = .inl (v.subst σ) := rfl

@[simp] theorem Val.subst_inr (σ : Valuation S Var) (v : Val S Var) :
    v.inr.subst σ = .inr (v.subst σ) := rfl

@[simp] theorem Val.subst_pair (σ : Valuation S Var) (v₁ v₂ : Val S Var) :
    (Val.pair v₁ v₂).subst σ = .pair (v₁.subst σ) (v₂.subst σ) := rfl

/-- One-step call-by-value reduction `s → t` (`def:reduction`, Section 1.2). -/
inductive Step : Term S Var → Term S Var → Prop
  | app {ω : Iso S Var} {t t' : Term S Var} :
      Step t t' → Step (.app ω t) (.app ω t')
  | redex {ω : Iso S Var} {v vᵢ vᵢ' : Val S Var} {σ : Valuation S Var} :
      (vᵢ, vᵢ') ∈ ω.clauses →
      ValMatch σ vᵢ v →
      Step (.app ω (.val v)) (.val (vᵢ'.subst σ))

/-- Multi-step reduction `s →* t` (`def:reduction`, Section 1.2). -/
abbrev Reduces : Term S Var → Term S Var → Prop :=
  Relation.ReflTransGen Step

/-- Literal operational equivalence from `def:opeq` (`∃ v, t₁ →* v ∧ t₂ →* v`).
This requires both terms to reduce to a common value; for partial (non-exhaustive) isos,
stuck terms are not related even to themselves. See `OpEquiv`. -/
def OpEquivLiteral (t₁ t₂ : Term S Var) : Prop :=
  ∃ v : Val S Var, Reduces t₁ (.val v) ∧ Reduces t₂ (.val v)

theorem opEquivLiteral_iff {t₁ t₂ : Term S Var} :
    OpEquivLiteral t₁ t₂ ↔ ∃ v : Val S Var, Reduces t₁ (.val v) ∧ Reduces t₂ (.val v) := Iff.rfl

/-- Kleene partial operational equivalence `t₁ ≡_op t₂`: `t₁` and `t₂` reduce to the exact
same closed values (either both reduce to the same value `v`, or both get stuck). -/
def OpEquiv (t₁ t₂ : Term S Var) : Prop :=
  ∀ v : Val S Var, Reduces t₁ (.val v) ↔ Reduces t₂ (.val v)

theorem opEquiv_iff {t₁ t₂ : Term S Var} :
    OpEquiv t₁ t₂ ↔ ∀ v : Val S Var, Reduces t₁ (.val v) ↔ Reduces t₂ (.val v) := Iff.rfl

/-! ### Basic properties of `CtxSplit`, `ValTyping`, `ValOrth`, and `ValMatch` -/

theorem CtxSplit.perm {Δ Δ₁ Δ₂ : Ctx S Var} (h : CtxSplit Δ Δ₁ Δ₂) :
    Δ.Perm (Δ₁ ++ Δ₂) := by
  induction h with
  | nil => exact .nil
  | left p _ _ ih => exact ih.cons p
  | right p _ _ ih => exact (ih.cons p).trans List.perm_middle.symm

theorem CtxSplit.mem_iff {Δ Δ₁ Δ₂ : Ctx S Var} (h : CtxSplit Δ Δ₁ Δ₂) (q : Var × ValType S) :
    q ∈ Δ ↔ q ∈ Δ₁ ∨ q ∈ Δ₂ := by
  simpa [List.mem_append] using h.perm.mem_iff (a := q)

theorem CtxSplit.nodup_fst {Δ Δ₁ Δ₂ : Ctx S Var} (h : CtxSplit Δ Δ₁ Δ₂) :
    (Δ.map Prod.fst).Nodup := by
  induction h with
  | nil => simp
  | left p hp _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun q hq heq ↦ hp q hq heq, ih⟩
  | right p hp _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun q hq heq ↦ hp q hq heq, ih⟩

theorem CtxSplit.disjoint_fst {Δ Δ₁ Δ₂ : Ctx S Var} (h : CtxSplit Δ Δ₁ Δ₂) :
    ∀ x, x ∈ Δ₁.map Prod.fst → x ∉ Δ₂.map Prod.fst := by
  have hnd : ((Δ₁ ++ Δ₂).map Prod.fst).Nodup := (h.perm.map Prod.fst).nodup_iff.mp h.nodup_fst
  rw [List.map_append, List.nodup_append] at hnd
  intro x hx₁ hx₂
  exact hnd.2.2 x hx₁ x hx₂ rfl

theorem CtxSplit.filter_left {Δ Δ₁ Δ₂ : Ctx S Var} (h : CtxSplit Δ Δ₁ Δ₂) (P : Var → Bool)
    (hP₁ : ∀ q ∈ Δ₁, P q.1 = true) (hP₂ : ∀ q ∈ Δ₂, P q.1 = false) :
    Δ.filter (fun q ↦ P q.1) = Δ₁ := by
  induction h with
  | nil => simp
  | left x _ _ ih =>
    simp [hP₁ x (by simp), ih (fun q hq ↦ hP₁ q (by simp [hq])) hP₂]
  | right x _ _ ih =>
    simp [hP₂ x (by simp), ih hP₁ (fun q hq ↦ hP₂ q (by simp [hq]))]

theorem CtxSplit.filter_right {Δ Δ₁ Δ₂ : Ctx S Var} (h : CtxSplit Δ Δ₁ Δ₂) (P : Var → Bool)
    (hP₁ : ∀ q ∈ Δ₁, P q.1 = false) (hP₂ : ∀ q ∈ Δ₂, P q.1 = true) :
    Δ.filter (fun q ↦ P q.1) = Δ₂ := by
  induction h with
  | nil => simp
  | left x _ _ ih =>
    simp [hP₁ x (by simp), ih (fun q hq ↦ hP₁ q (by simp [hq])) hP₂]
  | right x _ _ ih =>
    simp [hP₂ x (by simp), ih hP₁ (fun q hq ↦ hP₂ q (by simp [hq]))]

theorem CtxSplit.of_perm {Δ Δ' Δ₁ Δ₂ : Ctx S Var} (hperm : Δ.Perm Δ')
    (h : CtxSplit Δ Δ₁ Δ₂) :
    ∃ Δ₁' Δ₂', Δ₁.Perm Δ₁' ∧ Δ₂.Perm Δ₂' ∧ CtxSplit Δ' Δ₁' Δ₂' := by
  classical
  have hnd : (Δ'.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mp h.nodup_fst
  have hdisj := h.disjoint_fst
  let P : Var → Bool := fun x ↦ decide (x ∈ Δ₁.map Prod.fst)
  refine ⟨Δ'.filter (fun q ↦ P q.1), Δ'.filter (fun q ↦ !P q.1), ?_, ?_, ?_⟩
  · have hfilt : Δ.filter (fun q ↦ P q.1) = Δ₁ :=
      h.filter_left P
        (fun q hq ↦ by
          dsimp only [P]
          exact decide_eq_true (List.mem_map.mpr ⟨q, hq, rfl⟩))
        (fun q hq ↦ by
          dsimp only [P]
          exact decide_eq_false (fun hm ↦ hdisj q.1 hm (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    rw [← hfilt]
    exact hperm.filter _
  · have hfilt : Δ.filter (fun q ↦ !P q.1) = Δ₂ :=
      h.filter_right (fun x ↦ !P x)
        (fun q hq ↦ by
          dsimp only [P]
          rw [decide_eq_true (List.mem_map.mpr ⟨q, hq, rfl⟩)]
          rfl)
        (fun q hq ↦ by
          dsimp only [P]
          rw [decide_eq_false (fun hm ↦ hdisj q.1 hm (List.mem_map.mpr ⟨q, hq, rfl⟩))]
          rfl)
    rw [← hfilt]
    exact hperm.filter _
  · clear hperm h hdisj
    induction Δ' with
    | nil => exact .nil
    | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
      cases hp : P p.1
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact .right p (fun q hq heq ↦ hnd.1 q hq heq) (ih hnd.2)
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact .left p (fun q hq heq ↦ hnd.1 q hq heq) (ih hnd.2)

/-- Every variable in a well-typed value's context appears in its free variables, and
conversely (as a permutation of lists). -/
theorem ValTyping.map_fst_perm_freeVars {Δ : Ctx S Var} {v : Val S Var} {a : ValType S}
    (h : ValTyping Δ v a) : (Δ.map Prod.fst).Perm v.freeVars := by
  induction h with
  | const _ _ => simp
  | var _ _ => simp
  | pair _ _ hsp ih₁ ih₂ =>
    have hmap : (List.map Prod.fst _).Perm _ := hsp.perm.map Prod.fst
    rw [List.map_append] at hmap
    exact hmap.trans (ih₁.append ih₂)
  | inl _ ih => exact ih
  | inr _ ih => exact ih

theorem ValTyping.nodup_fst {Δ : Ctx S Var} {v : Val S Var} {a : ValType S}
    (h : ValTyping Δ v a) : (Δ.map Prod.fst).Nodup := by
  induction h with
  | const _ _ => simp
  | var _ _ => simp
  | pair _ _ hsp _ _ => exact hsp.nodup_fst
  | inl _ ih => exact ih
  | inr _ ih => exact ih

/-- Context permutation preserves value typing. -/
theorem ValTyping.perm {Δ Δ' : Ctx S Var} {v : Val S Var} {a : ValType S}
    (h : ValTyping Δ v a) (hperm : Δ.Perm Δ') : ValTyping Δ' v a := by
  induction h generalizing Δ' with
  | const α c =>
    have hnil : Δ' = [] := (List.Perm.nil_eq hperm).symm
    subst hnil
    exact .const α c
  | var x a =>
    have hsg : Δ' = [(x, a)] := (List.Perm.singleton_eq hperm).symm
    subst hsg
    exact .var x a
  | pair h₁ h₂ hsp ih₁ ih₂ =>
    rcases hsp.of_perm hperm with ⟨Δ₁', Δ₂', hp₁, hp₂, hsp'⟩
    exact .pair (ih₁ hp₁) (ih₂ hp₂) hsp'
  | inl _ ih => exact .inl (ih hperm)
  | inr _ ih => exact .inr (ih hperm)

/-- If `Δ` splits into `Δ₁, Δ₂` with `Δ₁ ⊢_v v₁ : a`, then `Δ₁` and `Δ₂` are
uniquely determined as the filters of `Δ` by `v₁.freeVars`. -/
theorem CtxSplit.eq_filter_of_valTyping [DecidableEq Var]
    {Δ Δ₁ Δ₂ : Ctx S Var} {v₁ : Val S Var} {a : ValType S}
    (h₁ : ValTyping Δ₁ v₁ a) (hsp : CtxSplit Δ Δ₁ Δ₂) :
    Δ₁ = Δ.filter (fun p ↦ decide (p.1 ∈ v₁.freeVars)) ∧
    Δ₂ = Δ.filter (fun p ↦ decide (p.1 ∉ v₁.freeVars)) := by
  have hp₁ := h₁.map_fst_perm_freeVars
  have hdisj := hsp.disjoint_fst
  constructor
  · exact (hsp.filter_left (fun x ↦ decide (x ∈ v₁.freeVars))
      (fun q hq ↦ by
        simp only [decide_eq_true_eq]
        exact hp₁.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩))
      (fun q hq ↦ by
        simp only [decide_eq_false_iff_not]
        intro hfv
        exact hdisj q.1 (hp₁.mem_iff.mpr hfv) (List.mem_map.mpr ⟨q, hq, rfl⟩))).symm
  · exact (hsp.filter_right (fun x ↦ decide (x ∉ v₁.freeVars))
      (fun q hq ↦ by
        simp only [decide_eq_false_iff_not, not_not]
        exact hp₁.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩))
      (fun q hq ↦ by
        simp only [decide_eq_true_eq]
        intro hfv
        exact hdisj q.1 (hp₁.mem_iff.mpr hfv) (List.mem_map.mpr ⟨q, hq, rfl⟩))).symm

/-- Canonical typing context extracted in left-to-right order from a value and its type. -/
@[expose] def canonCtx : Val S Var → ValType S → Ctx S Var
  | .const _ _, _ => []
  | .var x, a => [(x, a)]
  | .inl v, .sum a _ => canonCtx v a
  | .inr v, .sum _ b => canonCtx v b
  | .pair v₁ v₂, .prod a b => canonCtx v₁ a ++ canonCtx v₂ b
  | _, _ => []

/-- Any typing context for `v : a` is a permutation of `canonCtx v a`. -/
theorem ValTyping.perm_canonCtx {Δ : Ctx S Var} {v : Val S Var} {a : ValType S}
    (h : ValTyping Δ v a) : Δ.Perm (canonCtx v a) := by
  induction h with
  | const _ _ => exact .nil
  | var _ _ => exact .refl _
  | pair _ _ hsp ih₁ ih₂ => exact hsp.perm.trans (ih₁.append ih₂)
  | inl _ ih => exact ih
  | inr _ ih => exact ih

/-- A well-typed value is typed in its canonical context `canonCtx v a`. -/
theorem ValTyping.to_canonCtx {Δ : Ctx S Var} {v : Val S Var} {a : ValType S}
    (h : ValTyping Δ v a) : ValTyping (canonCtx v a) v a :=
  h.perm h.perm_canonCtx

/-- Orthogonality of values is symmetric. -/
theorem ValOrth.symm {v₁ v₂ : Val S Var} (h : ValOrth v₁ v₂) : ValOrth v₂ v₁ := by
  induction h with
  | const hne => exact .const hne.symm
  | inl_inr v₁ v₂ => exact .inr_inl v₂ v₁
  | inr_inl v₁ v₂ => exact .inl_inr v₂ v₁
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | pair_right v v' _ ih => exact .pair_right v' v ih
  | pair_left v v' _ ih => exact .pair_left v' v ih

/-- Orthogonality of values is irreflexive. -/
theorem ValOrth.irrefl {v : Val S Var} (h : ValOrth v v) : False := by
  induction v with
  | const α c => cases h with | const hne => exact hne rfl
  | var x => cases h
  | inl v ih => cases h with | inl h' => exact ih h'
  | inr v ih => cases h with | inr h' => exact ih h'
  | pair v₁ v₂ ih₁ ih₂ =>
    cases h with
    | pair_left _ _ h' => exact ih₁ h'
    | pair_right _ _ h' => exact ih₂ h'

/-- Support of a matching valuation equals the free variables of the pattern. -/
theorem ValMatch.mem_freeVars_iff {σ : Valuation S Var} {v w : Val S Var}
    (h : ValMatch σ v w) (x : Var) : σ x ≠ none ↔ x ∈ v.freeVars := by
  induction h with
  | const _ _ hnone => simp [hnone x]
  | var y w hy hother =>
    constructor
    · intro hne
      by_cases hxy : x = y
      · simp [hxy]
      · exact False.elim (hne (hother x hxy))
    · intro hmem
      simp only [Val.freeVars_var, List.mem_singleton] at hmem
      subst hmem
      simp [hy]
  | inl _ ih => exact ih
  | inr _ ih => exact ih
  | @pair σ σ₁ σ₂ _ _ _ _ _ _ _ hunion ih₁ ih₂ =>
    simp only [Val.freeVars_pair, List.mem_append]
    rcases hunion x with ⟨h₁, h₂, hnone⟩
    constructor
    · intro hne
      by_cases hx₁ : σ₁ x = none
      · by_cases hx₂ : σ₂ x = none
        · exact False.elim (hne (hnone hx₁ hx₂))
        · exact Or.inr (ih₂.mp hx₂)
      · exact Or.inl (ih₁.mp hx₁)
    · rintro (hx₁ | hx₂)
      · have hne := ih₁.mpr hx₁
        rw [h₁ hne]
        exact hne
      · have hne := ih₂.mpr hx₂
        rw [h₂ hne]
        exact hne

/-- Two orthogonal patterns cannot both match the same value. -/
theorem ValOrth.not_both_match {v₁ v₂ w : Val S Var} {σ₁ σ₂ : Valuation S Var}
    (horth : ValOrth v₁ v₂) (h₁ : ValMatch σ₁ v₁ w) (h₂ : ValMatch σ₂ v₂ w) : False := by
  induction horth generalizing w σ₁ σ₂ with
  | const hne =>
    cases h₁
    cases h₂
    exact hne rfl
  | inl_inr _ _ =>
    cases h₁
    cases h₂
  | inr_inl _ _ =>
    cases h₁
    cases h₂
  | inl _ ih =>
    cases h₁ with | inl h₁' =>
    cases h₂ with | inl h₂' =>
    exact ih h₁' h₂'
  | inr _ ih =>
    cases h₁ with | inr h₁' =>
    cases h₂ with | inr h₂' =>
    exact ih h₁' h₂'
  | pair_right _ _ _ ih =>
    cases h₁ with | pair _ h₁r _ _ =>
    cases h₂ with | pair _ h₂r _ _ =>
    exact ih h₁r h₂r
  | pair_left _ _ _ ih =>
    cases h₁ with | pair h₁l _ _ _ =>
    cases h₂ with | pair h₂l _ _ _ =>
    exact ih h₁l h₂l

/-- If `p ⊥ q` and `σ[q] = w`, then `p ⊥ w`. -/
theorem ValOrth.of_match_right {p q w : Val S Var} {σ : Valuation S Var}
    (horth : ValOrth p q) (hm : ValMatch σ q w) : ValOrth p w := by
  induction horth generalizing w σ with
  | const hne =>
    cases hm
    exact .const hne
  | inl_inr p₁ _ =>
    cases hm
    exact .inl_inr p₁ _
  | inr_inl p₁ _ =>
    cases hm
    exact .inr_inl p₁ _
  | inl _ ih =>
    cases hm with | inl hm' => exact .inl (ih hm')
  | inr _ ih =>
    cases hm with | inr hm' => exact .inr (ih hm')
  | pair_right p₁ _ _ ih =>
    cases hm with | pair _ hmr _ _ => exact .pair_right p₁ _ (ih hmr)
  | pair_left p₂ _ _ ih =>
    cases hm with | pair hml _ _ _ => exact .pair_left p₂ _ (ih hml)

/-- The matching valuation `σ` satisfying `σ[v] = w` is unique. -/
theorem ValMatch.unique {σ₁ σ₂ : Valuation S Var} {v w : Val S Var}
    (h₁ : ValMatch σ₁ v w) (h₂ : ValMatch σ₂ v w) : σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | const _ _ hnone₁ =>
    cases h₂ with | const _ _ hnone₂ =>
    funext x
    rw [hnone₁ x, hnone₂ x]
  | var y w hy₁ hother₁ =>
    cases h₂ with | var _ _ hy₂ hother₂ =>
    funext x
    by_cases hxy : x = y
    · subst hxy
      rw [hy₁, hy₂]
    · rw [hother₁ x hxy, hother₂ x hxy]
  | inl _ ih =>
    cases h₂ with | inl h₂' => exact ih h₂'
  | inr _ ih =>
    cases h₂ with | inr h₂' => exact ih h₂'
  | @pair _ σ₁l σ₁r _ _ _ _ h₁l h₁r _ hu₁ ih₁ ih₂ =>
    cases h₂ with | pair h₂l h₂r _ hu₂ =>
    have hl := ih₁ h₂l
    have hr := ih₂ h₂r
    subst hl hr
    funext x
    rcases hu₁ x with ⟨ha₁, hb₁, hc₁⟩
    rcases hu₂ x with ⟨ha₂, hb₂, hc₂⟩
    by_cases hxa : σ₁l x = none
    · by_cases hxb : σ₁r x = none
      · rw [hc₁ hxa hxb, hc₂ hxa hxb]
      · rw [hb₁ hxb, hb₂ hxb]
    · rw [ha₁ hxa, ha₂ hxa]

/-- Substitution depends only on the values of `σ` on free variables of `v`. -/
theorem Val.subst_congr {σ₁ σ₂ : Valuation S Var} {v : Val S Var}
    (h : ∀ x ∈ v.freeVars, σ₁ x = σ₂ x) : v.subst σ₁ = v.subst σ₂ := by
  induction v with
  | const _ _ => rfl
  | var x =>
    simp [Val.subst, h x (by simp)]
  | inl v ih =>
    simp [Val.subst, ih h]
  | inr v ih =>
    simp [Val.subst, ih h]
  | pair v₁ v₂ ih₁ ih₂ =>
    simp only [Val.subst, Val.pair.injEq]
    exact ⟨ih₁ (fun x hx ↦ h x (by simp [hx])), ih₂ (fun x hx ↦ h x (by simp [hx]))⟩

/-- If `σ[v] = w`, then `σ(v) = w`. -/
theorem ValMatch.subst_eq {σ : Valuation S Var} {v w : Val S Var}
    (h : ValMatch σ v w) : v.subst σ = w := by
  induction h with
  | const _ _ _ => rfl
  | var x w hx _ => simp [Val.subst, hx]
  | inl _ ih => simp [Val.subst, ih]
  | inr _ ih => simp [Val.subst, ih]
  | @pair σ σ₁ σ₂ v₁ v₂ _ _ h₁ h₂ _ hu ih₁ ih₂ =>
    simp only [Val.subst, Val.pair.injEq]
    constructor
    · rw [Val.subst_congr (σ₂ := σ₁) (fun x hx ↦ (hu x).1 ((h₁.mem_freeVars_iff x).mpr hx)), ih₁]
    · rw [Val.subst_congr (σ₂ := σ₂) (fun x hx ↦ (hu x).2.1 ((h₂.mem_freeVars_iff x).mpr hx)), ih₂]

/-- A valuation `σ` is well-typed for a context `Δ` when its support is exactly the
variables of `Δ`, mapping each `(x, a) ∈ Δ` to a closed value of type `a`. -/
def ValuationTyping (σ : Valuation S Var) (Δ : Ctx S Var) : Prop :=
  (∀ x a, (x, a) ∈ Δ → ∃ w, σ x = some w ∧ ValTyping [] w a) ∧
  (∀ x, (∀ a, (x, a) ∉ Δ) → σ x = none)

theorem valuationTyping_iff {σ : Valuation S Var} {Δ : Ctx S Var} :
    ValuationTyping σ Δ ↔
      (∀ x a, (x, a) ∈ Δ → ∃ w, σ x = some w ∧ ValTyping [] w a) ∧
      (∀ x, (∀ a, (x, a) ∉ Δ) → σ x = none) := Iff.rfl

theorem ValuationTyping.perm {σ : Valuation S Var} {Δ Δ' : Ctx S Var}
    (h : ValuationTyping σ Δ) (hperm : Δ.Perm Δ') : ValuationTyping σ Δ' :=
  ⟨fun x a hmem ↦ h.1 x a (hperm.mem_iff.mpr hmem),
   fun x hnone ↦ h.2 x (fun a hmem ↦ hnone a (hperm.mem_iff.mp hmem))⟩

private theorem valuationTyping_restrict [DecidableEq Var]
    {σ : Valuation S Var} {Δ Δ₁ Δ₂ : Ctx S Var}
    (hσ : ValuationTyping σ Δ) (hsp : CtxSplit Δ Δ₁ Δ₂) :
    ValuationTyping (fun x ↦ if x ∈ Δ₁.map Prod.fst then σ x else none) Δ₁ ∧
    ValuationTyping (fun x ↦ if x ∈ Δ₂.map Prod.fst then σ x else none) Δ₂ := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro x c hmem
      have hxf : x ∈ Δ₁.map Prod.fst := List.mem_map.mpr ⟨(x, c), hmem, rfl⟩
      rcases hσ.1 x c ((hsp.mem_iff (x, c)).mpr (.inl hmem)) with ⟨w, hw, htw⟩
      exact ⟨w, by simp only [hxf, ↓reduceIte, hw], htw⟩
    · intro x hnot
      have hxf : x ∉ Δ₁.map Prod.fst := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨⟨y, c⟩, hmem, rfl⟩
        exact hnot c hmem
      simp only [hxf, ↓reduceIte]
  · refine ⟨?_, ?_⟩
    · intro x c hmem
      have hxf : x ∈ Δ₂.map Prod.fst := List.mem_map.mpr ⟨(x, c), hmem, rfl⟩
      rcases hσ.1 x c ((hsp.mem_iff (x, c)).mpr (.inr hmem)) with ⟨w, hw, htw⟩
      exact ⟨w, by simp only [hxf, ↓reduceIte, hw], htw⟩
    · intro x hnot
      have hxf : x ∉ Δ₂.map Prod.fst := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨⟨y, c⟩, hmem, rfl⟩
        exact hnot c hmem
      simp only [hxf, ↓reduceIte]

/-- Matching a closed well-typed value against a well-typed pattern yields a well-typed
valuation for the pattern's context. -/
theorem ValMatch.valuationTyping {Δ : Ctx S Var} {p w : Val S Var} {a : ValType S}
    {σ : Valuation S Var}
    (hp : ValTyping Δ p a) (hw : ValTyping [] w a) (hm : ValMatch σ p w) :
    ValuationTyping σ Δ := by
  induction hp generalizing w σ with
  | const α c =>
    cases hm with | const _ _ hnone =>
    exact ⟨(fun _ _ h ↦ nomatch h), fun x _ ↦ hnone x⟩
  | var x a =>
    cases hm with | var _ _ hx hother =>
    refine ⟨?_, ?_⟩
    · intro y b hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨w, hx, hw⟩
    · intro y hnot
      exact hother y (fun hxy ↦ hnot a (by simp [hxy]))
  | inl hp' ih =>
    cases hm with | inl hm' =>
    cases hw with | inl hw' =>
    exact ih hw' hm'
  | inr hp' ih =>
    cases hm with | inr hm' =>
    cases hw with | inr hw' =>
    exact ih hw' hm'
  | pair hp₁ hp₂ hsp ih₁ ih₂ =>
    cases hm with | @pair _ σ₁ σ₂ _ _ _ _ hm₁ hm₂ _ hu =>
    cases hw with | pair hw₁ hw₂ hspw =>
    cases hspw
    have hv₁ := ih₁ hw₁ hm₁
    have hv₂ := ih₂ hw₂ hm₂
    refine ⟨?_, ?_⟩
    · intro x c hmem
      rcases (hsp.mem_iff (x, c)).mp hmem with h₁ | h₂
      · rcases hv₁.1 x c h₁ with ⟨u, hu₁, htu⟩
        refine ⟨u, ?_, htu⟩
        rw [(hu x).1 (by simp [hu₁]), hu₁]
      · rcases hv₂.1 x c h₂ with ⟨u, hu₂, htu⟩
        refine ⟨u, ?_, htu⟩
        rw [(hu x).2.1 (by simp [hu₂]), hu₂]
    · intro x hnot
      have hn₁ : σ₁ x = none := hv₁.2 x (fun c hc ↦ hnot c ((hsp.mem_iff (x, c)).mpr (.inl hc)))
      have hn₂ : σ₂ x = none := hv₂.2 x (fun c hc ↦ hnot c ((hsp.mem_iff (x, c)).mpr (.inr hc)))
      exact (hu x).2.2 hn₁ hn₂

/-- Substituting a well-typed valuation into a well-typed value produces a closed well-typed
value. -/
theorem ValTyping.subst {Δ : Ctx S Var} {v : Val S Var} {a : ValType S}
    {σ : Valuation S Var}
    (hv : ValTyping Δ v a) (hσ : ValuationTyping σ Δ) : ValTyping [] (v.subst σ) a := by
  induction hv generalizing σ with
  | const α c => exact .const α c
  | var x a =>
    rcases hσ.1 x a (by simp) with ⟨w, hw, htw⟩
    simpa [Val.subst, hw] using htw
  | inl _ ih => exact .inl (ih hσ)
  | inr _ ih => exact .inr (ih hσ)
  | @pair Δ Δ₁ Δ₂ v₁ v₂ _ _ h₁ h₂ hsp ih₁ ih₂ =>
    classical
    let σ₁ : Valuation S Var := fun x ↦ if x ∈ Δ₁.map Prod.fst then σ x else none
    let σ₂ : Valuation S Var := fun x ↦ if x ∈ Δ₂.map Prod.fst then σ x else none
    rcases valuationTyping_restrict hσ hsp with ⟨hσ₁, hσ₂⟩
    have heq₁ : v₁.subst σ = v₁.subst σ₁ := Val.subst_congr fun x hx ↦ by
      have hxf : x ∈ Δ₁.map Prod.fst := h₁.map_fst_perm_freeVars.mem_iff.mpr hx
      simp only [σ₁, hxf, ↓reduceIte]
    have heq₂ : v₂.subst σ = v₂.subst σ₂ := Val.subst_congr fun x hx ↦ by
      have hxf : x ∈ Δ₂.map Prod.fst := h₂.map_fst_perm_freeVars.mem_iff.mpr hx
      simp only [σ₂, hxf, ↓reduceIte]
    rw [Val.subst_pair, heq₁, heq₂]
    exact .pair (ih₁ hσ₁) (ih₂ hσ₂) .nil

/-- If `Δ ⊢_v p : a` and `σ` has support matching `Δ`, then `σ[p] = σ(p)`. -/
theorem ValTyping.valMatch_subst {Δ : Ctx S Var} {p : Val S Var} {a : ValType S}
    {σ : Valuation S Var}
    (hp : ValTyping Δ p a) (hσ : ValuationTyping σ Δ) : ValMatch σ p (p.subst σ) := by
  induction hp generalizing σ with
  | const α c =>
    exact .const α c (fun y ↦ hσ.2 y (fun _ h ↦ nomatch h))
  | var x a =>
    rcases hσ.1 x a (by simp) with ⟨w, hw, _⟩
    rw [Val.subst_var, hw, Option.getD_some]
    exact .var x w hw (fun y hne ↦ hσ.2 y (fun b hmem ↦ by
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      exact hne hmem.1))
  | inl _ ih => exact .inl (ih hσ)
  | inr _ ih => exact .inr (ih hσ)
  | @pair Δ Δ₁ Δ₂ p₁ p₂ _ _ h₁ h₂ hsp ih₁ ih₂ =>
    classical
    let σ₁ : Valuation S Var := fun x ↦ if x ∈ Δ₁.map Prod.fst then σ x else none
    let σ₂ : Valuation S Var := fun x ↦ if x ∈ Δ₂.map Prod.fst then σ x else none
    have hdisj := hsp.disjoint_fst
    rcases valuationTyping_restrict hσ hsp with ⟨hσ₁, hσ₂⟩
    have heq₁ : p₁.subst σ = p₁.subst σ₁ := Val.subst_congr fun x hx ↦ by
      have hxf : x ∈ Δ₁.map Prod.fst := h₁.map_fst_perm_freeVars.mem_iff.mpr hx
      simp only [σ₁, hxf, ↓reduceIte]
    have heq₂ : p₂.subst σ = p₂.subst σ₂ := Val.subst_congr fun x hx ↦ by
      have hxf : x ∈ Δ₂.map Prod.fst := h₂.map_fst_perm_freeVars.mem_iff.mpr hx
      simp only [σ₂, hxf, ↓reduceIte]
    have hds : DisjointSupp σ₁ σ₂ := by
      intro x
      by_cases hx₁ : x ∈ Δ₁.map Prod.fst
      · exact Or.inr (by simp only [σ₂, hdisj x hx₁, ↓reduceIte])
      · exact Or.inl (by simp only [σ₁, hx₁, ↓reduceIte])
    have hu : IsUnionVal σ σ₁ σ₂ := by
      intro x
      refine ⟨?_, ?_, ?_⟩
      · intro hne
        by_cases hx₁ : x ∈ Δ₁.map Prod.fst
        · simp only [σ₁, hx₁, ↓reduceIte]
        · exact False.elim (hne (by simp only [σ₁, hx₁, ↓reduceIte]))
      · intro hne
        by_cases hx₂ : x ∈ Δ₂.map Prod.fst
        · simp only [σ₂, hx₂, ↓reduceIte]
        · exact False.elim (hne (by simp only [σ₂, hx₂, ↓reduceIte]))
      · intro hn₁ hn₂
        by_cases hx₁ : x ∈ Δ₁.map Prod.fst
        · simpa only [σ₁, hx₁, ↓reduceIte] using hn₁
        · by_cases hx₂ : x ∈ Δ₂.map Prod.fst
          · simpa only [σ₂, hx₂, ↓reduceIte] using hn₂
          · exact hσ.2 x (fun c hmem ↦ by
              rcases (hsp.mem_iff (x, c)).mp hmem with hm₁ | hm₂
              · exact hx₁ (List.mem_map.mpr ⟨(x, c), hm₁, rfl⟩)
              · exact hx₂ (List.mem_map.mpr ⟨(x, c), hm₂, rfl⟩))
    rw [Val.subst_pair, heq₁, heq₂]
    exact .pair (ih₁ hσ₁) (ih₂ hσ₂) hds hu

/-- Given a well-typed pattern `Δ ⊢_v p : a` and a closed value `⊢_v w : a`, either `w`
matches `p` for some valuation `σ`, or `p` and `w` are orthogonal (`p ⊥ w`). -/
theorem valMatch_or_valOrth {Δ : Ctx S Var} {p w : Val S Var} {a : ValType S}
    (hp : ValTyping Δ p a) (hw : ValTyping [] w a) :
    (∃ σ, ValMatch σ p w) ∨ ValOrth p w := by
  classical
  induction hp generalizing w with
  | const α c =>
    cases hw with | const _ d =>
    by_cases hcd : c = d
    · subst hcd
      exact Or.inl ⟨fun _ ↦ none, .const α c (fun _ ↦ rfl)⟩
    · exact Or.inr (.const hcd)
  | var x a =>
    exact Or.inl ⟨fun y ↦ if y = x then some w else none,
      .var x w (by simp) (fun y hne ↦ by simp [hne])⟩
  | inl _ ih =>
    cases hw with
    | inl hw' =>
      rcases ih hw' with ⟨σ, hm⟩ | horth
      · exact Or.inl ⟨σ, .inl hm⟩
      · exact Or.inr (.inl horth)
    | inr _ => exact Or.inr (.inl_inr _ _)
  | inr _ ih =>
    cases hw with
    | inl _ => exact Or.inr (.inr_inl _ _)
    | inr hw' =>
      rcases ih hw' with ⟨σ, hm⟩ | horth
      · exact Or.inl ⟨σ, .inr hm⟩
      · exact Or.inr (.inr horth)
  | @pair Δ Δ₁ Δ₂ p₁ p₂ _ _ hp₁ hp₂ hsp ih₁ ih₂ =>
    cases hw with | pair hw₁ hw₂ hspw =>
    cases hspw
    rcases ih₁ hw₁ with ⟨σ₁, hm₁⟩ | horth₁
    · rcases ih₂ hw₂ with ⟨σ₂, hm₂⟩ | horth₂
      · have hds : DisjointSupp σ₁ σ₂ := by
          intro x
          by_cases hx₁ : σ₁ x = none
          · exact Or.inl hx₁
          · right
            by_contra hx₂
            have h₁ : x ∈ Δ₁.map Prod.fst :=
              hp₁.map_fst_perm_freeVars.mem_iff.mpr ((hm₁.mem_freeVars_iff x).mp hx₁)
            have h₂ : x ∈ Δ₂.map Prod.fst :=
              hp₂.map_fst_perm_freeVars.mem_iff.mpr ((hm₂.mem_freeVars_iff x).mp hx₂)
            exact hsp.disjoint_fst x h₁ h₂
        let σ : Valuation S Var := fun x ↦ (σ₁ x).or (σ₂ x)
        have hu : IsUnionVal σ σ₁ σ₂ := by
          intro x
          refine ⟨?_, ?_, ?_⟩
          · intro hne
            cases h : σ₁ x with
            | none => exact False.elim (hne h)
            | some u => simp [σ, h]
          · intro hne
            have h₁ : σ₁ x = none := (hds x).resolve_right hne
            simp [σ, h₁]
          · intro h₁ h₂
            simp [σ, h₁, h₂]
        exact Or.inl ⟨σ, .pair hm₁ hm₂ hds hu⟩
      · exact Or.inr (.pair_right _ _ horth₂)
    · exact Or.inr (.pair_left _ _ horth₁)

/-- Any two closed well-typed values of the same type are either equal or orthogonal. -/
theorem closed_val_eq_or_orth {v₁ v₂ : Val S Var} {a : ValType S}
    (h₁ : ValTyping [] v₁ a) (h₂ : ValTyping [] v₂ a) :
    v₁ = v₂ ∨ ValOrth v₁ v₂ := by
  rcases valMatch_or_valOrth h₁ h₂ with ⟨σ, hm⟩ | horth
  · left
    have hfv_nil : v₁.freeVars = [] := (List.Perm.nil_eq h₁.map_fst_perm_freeVars).symm
    have hsub : v₁.subst σ = v₁ := by
      have : ∀ (u : Val S Var), u.freeVars = [] → u.subst σ = u := by
        intro u hu
        induction u with
        | const _ _ => rfl
        | var _ => simp at hu
        | inl _ ih => simp [Val.subst, ih hu]
        | inr _ ih => simp [Val.subst, ih hu]
        | pair _ _ ih₁ ih₂ =>
          simp only [Val.freeVars_pair, List.append_eq_nil_iff] at hu
          simp [Val.subst, ih₁ hu.1, ih₂ hu.2]
      exact this v₁ hfv_nil
    exact hsub.symm.trans hm.subst_eq
  · exact Or.inr horth

/-! ### Section 1.3: Safety Properties (Determinism, Subject Reduction, Termination, Inverse) -/

/-- Values are normal forms (cannot take a reduction step). -/
theorem not_step_val (v : Val S Var) (t : Term S Var) : ¬ Step (.val v) t := by
  intro h
  cases h

/-- Values are normal forms in the sense of `Relation.Normal`. -/
theorem normal_val (v : Val S Var) : Relation.Normal Step (.val v) :=
  (Relation.normal_iff Step (.val v)).mpr (not_step_val v)

/-- If a value reduces in zero or more steps to `t`, then `t = .val v`. -/
theorem reduces_val_eq {v : Val S Var} {t : Term S Var} (h : Reduces (.val v) t) :
    t = .val v :=
  ((normal_val v).reflTransGen_eq h).symm

/-- Determinism of one-step reduction on well-typed terms (Section 1.3 Remark,
`main.tex:573-576`). -/
theorem step_deterministic {s t₁ t₂ : Term S Var} {a : ValType S}
    (hs : TermTyping s a) (h₁ : Step s t₁) (h₂ : Step s t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ a with
  | app hstep ih =>
    cases hs with | app ht _ =>
    cases h₂ with
    | app hstep₂ => rw [ih ht hstep₂]
    | redex _ _ => exact False.elim (not_step_val _ _ hstep)
  | @redex ω v v₁ v₁' σ₁ hmem₁ hm₁ =>
    cases hs with | app _ hω =>
    cases h₂ with
    | app hstep₂ => exact False.elim (not_step_val _ _ hstep₂)
    | @redex _ _ v₂ v₂' σ₂ hmem₂ hm₂ =>
      rcases List.getElem_of_mem hmem₁ with ⟨i, hi, heq₁⟩
      rcases List.getElem_of_mem hmem₂ with ⟨j, hj, heq₂⟩
      have hij : i = j := by
        by_contra hne
        have horth := (hω.2 i j hi hj hne).1
        rw [heq₁, heq₂] at horth
        exact horth.not_both_match hm₁ hm₂
      subst hij
      have hpair : (v₁, v₁') = (v₂, v₂') := heq₁.symm.trans heq₂
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hσ : σ₁ = σ₂ := hm₁.unique hm₂
      subst hσ
      rfl

/-- Subject reduction (`lem:sr`, Section 1.3): well-typedness is preserved by one-step
reduction. -/
theorem subject_reduction {s t : Term S Var} {a : ValType S}
    (hs : TermTyping s a) (hstep : Step s t) : TermTyping t a := by
  induction hstep generalizing a with
  | app hstep' ih =>
    cases hs with | app ht hω =>
    exact .app (ih ht) hω
  | @redex ω v vᵢ vᵢ' σ hmem hm =>
    cases hs with | app hv hω =>
    cases hv with | val hv' =>
    rcases hω.1 (vᵢ, vᵢ') hmem with ⟨Δ, hvᵢ, hvᵢ'⟩
    exact .val (hvᵢ'.subst (hm.valuationTyping hvᵢ hv'))

/-- Multi-step subject reduction: well-typedness is preserved by `→*`. -/
theorem subject_reduction_multi {s t : Term S Var} {a : ValType S}
    (hs : TermTyping s a) (hred : Reduces s t) : TermTyping t a := by
  induction hred with
  | refl => exact hs
  | tail _ hstep ih => exact subject_reduction ih hstep

/-- Uniqueness of normal forms reachable from a well-typed term. -/
theorem reduces_normal_unique {s t₁ t₂ : Term S Var} {a : ValType S}
    (hs : TermTyping s a)
    (h₁ : Reduces s t₁) (hn₁ : Relation.Normal Step t₁)
    (h₂ : Reduces s t₂) (hn₂ : Relation.Normal Step t₂) : t₁ = t₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact hn₁.reflTransGen_eq h₂
  | @head x y hxy _ ih =>
    rcases Relation.ReflTransGen.cases_head h₂ with heq | ⟨y', hxy', hy'⟩
    · subst heq
      exact False.elim ((Relation.normal_iff Step x).mp hn₂ y hxy)
    · have heq : y = y' := step_deterministic hs hxy hxy'
      subst heq
      exact ih (subject_reduction hs hxy) hy'

/-- Number of iso applications wrapping a term; decreases by 1 at every reduction step. -/
@[expose] def Term.appDepth : Term S Var → ℕ
  | .val _ => 0
  | .app _ t => t.appDepth + 1

theorem Step.appDepth_lt {s t : Term S Var} (h : Step s t) : t.appDepth < s.appDepth := by
  induction h with
  | app _ ih => exact Nat.add_lt_add_right ih 1
  | redex _ _ => exact Nat.zero_lt_succ _

/-- Reduction is strongly normalizing / terminating on all terms (reusing `Cslib`
`Relation.Terminating`). -/
theorem step_terminating : Relation.Terminating (Step (S := S) (Var := Var)) := by
  refine Relation.Terminating.iff_forall_sn.mpr fun t ↦ ?_
  have haux : ∀ n (s : Term S Var), s.appDepth ≤ n → Relation.SN Step s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      refine Relation.SN.intro fun s' hstep ↦ ?_
      have := hstep.appDepth_lt
      omega
    | succ n ih =>
      intro s hs
      refine Relation.SN.intro fun s' hstep ↦ ih s' ?_
      have := hstep.appDepth_lt
      omega
  exact haux t.appDepth t le_rfl

/-- Termination (`lem:term`, Section 1.3): every term (in particular every well-typed term)
reduces to a normal form that does not reduce further. -/
theorem termination (s : Term S Var) :
    ∃ t : Term S Var, (∀ t', ¬ Step t t') ∧ Reduces s t := by
  rcases step_terminating.to_normalizing s with ⟨t, hred, hnorm⟩
  exact ⟨t, (Relation.normal_iff Step t).mp hnorm, hred⟩

/-- Typing of the syntactic inverse `ω⁻¹` (`lem:inv`, first part). -/
theorem iso_inv_typing {ω : Iso S Var} {a b : ValType S} (hω : IsoTyping ω a b) :
    IsoTyping ω.inv b a := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Iso.inv_clauses, List.mem_map] at hc
    rcases hc with ⟨⟨v, v'⟩, hmem, rfl⟩
    rcases hω.1 (v, v') hmem with ⟨Δ, hv, hv'⟩
    exact ⟨Δ, hv', hv⟩
  · intro i j hi hj hne
    simp only [Iso.inv_clauses, List.length_map] at hi hj
    have horth := hω.2 i j hi hj hne
    simpa [Iso.inv_clauses] using And.intro horth.2 horth.1

/-- Inverse lemma (`lem:inv`, Section 1.3): if `⊢_ω ω : a ↔ b`, `⊢_v v : a`, and
`ω v →* w` with `w` a value, then `⊢_ω ω⁻¹ : b ↔ a` and `ω⁻¹ w →* v`. -/
theorem iso_inverse {ω : Iso S Var} {a b : ValType S} {v w : Val S Var}
    (hω : IsoTyping ω a b) (hv : ValTyping [] v a)
    (hred : Reduces (.app ω (.val v)) (.val w)) :
    IsoTyping ω.inv b a ∧ Reduces (.app ω.inv (.val w)) (.val v) := by
  refine ⟨iso_inv_typing hω, ?_⟩
  rcases Relation.ReflTransGen.cases_head hred with heq | ⟨t', hstep₁, hrest⟩
  · cases heq
  · cases hstep₁ with
    | app hbad => exact False.elim (not_step_val v _ hbad)
    | @redex _ _ vᵢ vᵢ' σ hmem hm =>
      have hw : Term.val w = Term.val (vᵢ'.subst σ) := reduces_val_eq hrest
      injection hw with hw'
      subst hw'
      rcases hω.1 (vᵢ, vᵢ') hmem with ⟨Δ, hvᵢ, hvᵢ'⟩
      have hσ : ValuationTyping σ Δ := hm.valuationTyping hvᵢ hv
      have hm' : ValMatch σ vᵢ' (vᵢ'.subst σ) := hvᵢ'.valMatch_subst hσ
      have hmem' : (vᵢ', vᵢ) ∈ ω.inv.clauses := by
        simp only [Iso.inv_clauses, List.mem_map]
        exact ⟨(vᵢ, vᵢ'), hmem, rfl⟩
      have hstep_inv : Step (.app ω.inv (.val (vᵢ'.subst σ))) (.val (vᵢ.subst σ)) :=
        .redex hmem' hm'
      rw [hm.subst_eq] at hstep_inv
      exact Relation.ReflTransGen.single hstep_inv

end Papers.arxiv_2109_05837

end

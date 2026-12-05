module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McAllester, "Dependent Type Theory as
   Related to the Bourbaki Notions of Structure and Isomorphism", arXiv:2104.08958,
   https://arxiv.org/abs/2104.08958. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08958.TaggedUniverse

/-!
# Bourbaki Type Theory: Syntax, Substitution, Head Reduction, and SA-Class Transformation

This module formalizes the syntax of Bourbaki Type Theory (BTT) from Sections 3.1 and 3.4
(`main.tex:388-468, 583-686`) of David McAllester, *Dependent Type Theory as Related to the
Bourbaki Notions of Structure and Isomorphism* (`arXiv:2104.08958`).

## Main definitions

- `Expr`: de Bruijn syntax covering all 14 BTT constructs (`Set`, `Bool`, `Σ`, pairs,
  projections, `Π`, `λ`, application, comprehension `S`, set equality `=`, class isomorphism
  `= _σ`, quantifiers `∀`/`∃`, Boolean connectives, and definite description `The`).
- `CtxEntry`, `Ctx`, `lookupVar`, `numVars`: typing contexts with declarations and assumptions.
- `shift`, `liftSub`, `psubst`, `subst0`, `swap01`, `freeIn`: shifting and parallel substitution.
- `isClassShape`, `isoDepth`, `exprSize`, `ctorSize`, `projHead`: syntactic predicates,
  measures, and head reduction for `S`-subsets and explicit pair projections.
- `SATransform`, `saTransform`: syntactic transformation of every class expression `σ` into a
  signature-axiom (SA) class `Σ_{α : Set^(n+1)} S_{x : s[α]} Φ[α, x]` with functors `toSA` and
  `fromSA` (`main.tex:634-685`).

## Main results

- `isoDepth_shift`, `isoDepth_psubst_of_zero`, `ctorSize_psubst_of_zero`,
  `isoDepth_saTransform`: exact measure-preservation theorems.
- `exprSize_projHead_le`, `ctorSize_projHead_le`, `isoDepth_projHead_le`,
  `projHead_shift_one`: properties of `projHead`.
- `saTransform_shift_one`: commutation of `saTransform` with shifting.
-/

public section

namespace Papers.arxiv_2104_08958

section Syntax

/-- Expressions of Bourbaki Type Theory (BTT) using de Bruijn indices (`main.tex:394-447`). -/
inductive Expr : Type where
  /-- Bound or context variable referenced by de Bruijn index. -/
  | var (idx : ℕ) : Expr
  /-- The class `Set` (`U_0`) of all sets. -/
  | setType : Expr
  /-- The set `Bool` of two Boolean truth values. -/
  | boolType : Expr
  /-- Boolean literal `True` or `False`. -/
  | boolLit (b : Bool) : Expr
  /-- Dependent pair type `Σ_{x:σ} τ[x]`. -/
  | sigma (σ τ : Expr) : Expr
  /-- Pair constructor `⟨u, w⟩`. -/
  | pair (u w : Expr) : Expr
  /-- First projection `π₁(e)`. -/
  | fst (e : Expr) : Expr
  /-- Second projection `π₂(e)`. -/
  | snd (e : Expr) : Expr
  /-- Set-level dependent function type `Π_{x:s} u[x]`. -/
  | pi (s u : Expr) : Expr
  /-- Set-level lambda abstraction `λ x:s. e[x]`. -/
  | lam (s e : Expr) : Expr
  /-- Function application `f(e)`. -/
  | app (f e : Expr) : Expr
  /-- Subset/subclass comprehension `S_{x:σ} φ[x]`. -/
  | sub (σ φ : Expr) : Expr
  /-- Set-element equality `u = w`. -/
  | eq (u w : Expr) : Expr
  /-- Class-element isomorphism `n =_σ m`. -/
  | isoEq (σ n m : Expr) : Expr
  /-- Universal quantification `∀ x:σ. φ[x]`. -/
  | forallE (σ φ : Expr) : Expr
  /-- Existential quantification `∃ x:σ. φ[x]`. -/
  | existsE (σ φ : Expr) : Expr
  /-- Boolean negation `¬ φ`. -/
  | notE (φ : Expr) : Expr
  /-- Boolean disjunction `φ ∨ ψ`. -/
  | orE (φ ψ : Expr) : Expr
  /-- Boolean conjunction `φ ∧ ψ`. -/
  | andE (φ ψ : Expr) : Expr
  /-- Boolean implication `φ ⇒ ψ`. -/
  | impE (φ ψ : Expr) : Expr
  /-- Boolean biconditional `φ ⇔ ψ`. -/
  | iffE (φ ψ : Expr) : Expr
  /-- Definite description `The x:s. φ[x]`. -/
  | theE (s φ : Expr) : Expr
  deriving DecidableEq, Repr

/-- Context entry: either a variable declaration `x : τ` (binds index 0) or an assumption `φ`
(does not shift variable indices) (`main.tex:458`). -/
inductive CtxEntry : Type where
  /-- Variable declaration introducing a new bound variable of type `ty`. -/
  | decl (ty : Expr) : CtxEntry
  /-- Boolean assumption restricting valid variable interpretations. -/
  | assume (prop : Expr) : CtxEntry
  deriving DecidableEq, Repr

/-- A BTT typing context (newest entries at the head of the list). -/
abbrev Ctx : Type := List CtxEntry

/-- Shifts all free variables with index `≥ c` up by `d`. -/
@[expose, simp] def shift (d c : ℕ) : Expr → Expr
  | .var i => .var (if c ≤ i then i + d else i)
  | .setType => .setType
  | .boolType => .boolType
  | .boolLit b => .boolLit b
  | .sigma σ τ => .sigma (shift d c σ) (shift d (c + 1) τ)
  | .pair u w => .pair (shift d c u) (shift d c w)
  | .fst e => .fst (shift d c e)
  | .snd e => .snd (shift d c e)
  | .pi s u => .pi (shift d c s) (shift d (c + 1) u)
  | .lam s e => .lam (shift d c s) (shift d (c + 1) e)
  | .app f e => .app (shift d c f) (shift d c e)
  | .sub σ φ => .sub (shift d c σ) (shift d (c + 1) φ)
  | .eq u w => .eq (shift d c u) (shift d c w)
  | .isoEq σ n m => .isoEq (shift d c σ) (shift d c n) (shift d c m)
  | .forallE σ φ => .forallE (shift d c σ) (shift d (c + 1) φ)
  | .existsE σ φ => .existsE (shift d c σ) (shift d (c + 1) φ)
  | .notE φ => .notE (shift d c φ)
  | .orE φ ψ => .orE (shift d c φ) (shift d c ψ)
  | .andE φ ψ => .andE (shift d c φ) (shift d c ψ)
  | .impE φ ψ => .impE (shift d c φ) (shift d c ψ)
  | .iffE φ ψ => .iffE (shift d c φ) (shift d c ψ)
  | .theE s φ => .theE (shift d c s) (shift d (c + 1) φ)

/-- Lifts a parallel substitution `σ : ℕ → Expr` under one binder. -/
@[expose, simp] def liftSub (σ : ℕ → Expr) : ℕ → Expr
  | 0 => .var 0
  | k + 1 => shift 1 0 (σ k)

/-- Simultaneous (parallel) de Bruijn substitution `psubst σ e`. -/
@[expose, simp] def psubst (σ : ℕ → Expr) : Expr → Expr
  | .var i => σ i
  | .setType => .setType
  | .boolType => .boolType
  | .boolLit b => .boolLit b
  | .sigma a b => .sigma (psubst σ a) (psubst (liftSub σ) b)
  | .pair u w => .pair (psubst σ u) (psubst σ w)
  | .fst e => .fst (psubst σ e)
  | .snd e => .snd (psubst σ e)
  | .pi s u => .pi (psubst σ s) (psubst (liftSub σ) u)
  | .lam s e => .lam (psubst σ s) (psubst (liftSub σ) e)
  | .app f e => .app (psubst σ f) (psubst σ e)
  | .sub a φ => .sub (psubst σ a) (psubst (liftSub σ) φ)
  | .eq u w => .eq (psubst σ u) (psubst σ w)
  | .isoEq a n m => .isoEq (psubst σ a) (psubst σ n) (psubst σ m)
  | .forallE a φ => .forallE (psubst σ a) (psubst (liftSub σ) φ)
  | .existsE a φ => .existsE (psubst σ a) (psubst (liftSub σ) φ)
  | .notE φ => .notE (psubst σ φ)
  | .orE φ ψ => .orE (psubst σ φ) (psubst σ ψ)
  | .andE φ ψ => .andE (psubst σ φ) (psubst σ ψ)
  | .impE φ ψ => .impE (psubst σ φ) (psubst σ ψ)
  | .iffE φ ψ => .iffE (psubst σ φ) (psubst σ ψ)
  | .theE s φ => .theE (psubst σ s) (psubst (liftSub σ) φ)

/-- Single-variable substitution replacing variable `0` by `arg` and shifting variables `> 0`
down by `1`. -/
@[expose] def subst0 (arg : Expr) : Expr → Expr :=
  psubst fun
    | 0 => arg
    | k + 1 => .var k

/-- Swaps de Bruijn variables `0` and `1`. -/
abbrev swap01 : Expr → Expr :=
  psubst fun
    | 0 => .var 1
    | 1 => .var 0
    | k + 2 => .var (k + 2)

/-- Decidable check whether de Bruijn variable `k` occurs free in an expression. -/
@[expose] def freeIn (k : ℕ) : Expr → Bool
  | .var i => i == k
  | .setType => false
  | .boolType => false
  | .boolLit _ => false
  | .sigma σ τ => freeIn k σ || freeIn (k + 1) τ
  | .pair u w => freeIn k u || freeIn k w
  | .fst e => freeIn k e
  | .snd e => freeIn k e
  | .pi s u => freeIn k s || freeIn (k + 1) u
  | .lam s e => freeIn k s || freeIn (k + 1) e
  | .app f e => freeIn k f || freeIn k e
  | .sub σ φ => freeIn k σ || freeIn (k + 1) φ
  | .eq u w => freeIn k u || freeIn k w
  | .isoEq σ n m => freeIn k σ || freeIn k n || freeIn k m
  | .forallE σ φ => freeIn k σ || freeIn (k + 1) φ
  | .existsE σ φ => freeIn k σ || freeIn (k + 1) φ
  | .notE φ => freeIn k φ
  | .orE φ ψ => freeIn k φ || freeIn k ψ
  | .andE φ ψ => freeIn k φ || freeIn k ψ
  | .impE φ ψ => freeIn k φ || freeIn k ψ
  | .iffE φ ψ => freeIn k φ || freeIn k ψ
  | .theE s φ => freeIn k s || freeIn (k + 1) φ

/-- Syntactic predicate identifying class expressions (`Set`, class `Σ`, class `S`)
(`main.tex:384-385, 634`). -/
@[expose, simp] def isClassShape : Expr → Bool
  | .setType => true
  | .sigma σ τ => isClassShape σ || isClassShape τ
  | .sub σ _ => isClassShape σ
  | _ => false

/-- Maximum nesting depth of `isoEq` constructors in an expression. -/
@[expose, simp] def isoDepth : Expr → ℕ
  | .var _ => 0
  | .setType => 0
  | .boolType => 0
  | .boolLit _ => 0
  | .sigma σ τ => max (isoDepth σ) (isoDepth τ)
  | .pair u w => max (isoDepth u) (isoDepth w)
  | .fst e => isoDepth e
  | .snd e => isoDepth e
  | .pi s u => max (isoDepth s) (isoDepth u)
  | .lam s e => max (isoDepth s) (isoDepth e)
  | .app f e => max (isoDepth f) (isoDepth e)
  | .sub σ φ => max (isoDepth σ) (isoDepth φ)
  | .eq u w => max (isoDepth u) (isoDepth w)
  | .isoEq σ n m => max (isoDepth σ) (max (isoDepth n) (isoDepth m)) + 1
  | .forallE σ φ => max (isoDepth σ) (isoDepth φ)
  | .existsE σ φ => max (isoDepth σ) (isoDepth φ)
  | .notE φ => isoDepth φ
  | .orE φ ψ => max (isoDepth φ) (isoDepth ψ)
  | .andE φ ψ => max (isoDepth φ) (isoDepth ψ)
  | .impE φ ψ => max (isoDepth φ) (isoDepth ψ)
  | .iffE φ ψ => max (isoDepth φ) (isoDepth ψ)
  | .theE s φ => max (isoDepth s) (isoDepth φ)

/-- Standard AST node count (`≥ 1`), ending in `+ 1` so `Nat.succ` reduces definitionally. -/
@[expose, simp] def exprSize : Expr → ℕ
  | .var _ => 1
  | .setType => 1
  | .boolType => 1
  | .boolLit _ => 1
  | .sigma σ τ => exprSize σ + exprSize τ + 1
  | .pair u w => exprSize u + exprSize w + 1
  | .fst e => exprSize e + 1
  | .snd e => exprSize e + 1
  | .pi s u => exprSize s + exprSize u + 1
  | .lam s e => exprSize s + exprSize e + 1
  | .app f e => exprSize f + exprSize e + 1
  | .sub σ φ => exprSize σ + exprSize φ + 1
  | .eq u w => exprSize u + exprSize w + 1
  | .isoEq σ n m => exprSize σ + exprSize n + exprSize m + 1
  | .forallE σ φ => exprSize σ + exprSize φ + 1
  | .existsE σ φ => exprSize σ + exprSize φ + 1
  | .notE φ => exprSize φ + 1
  | .orE φ ψ => exprSize φ + exprSize ψ + 1
  | .andE φ ψ => exprSize φ + exprSize ψ + 1
  | .impE φ ψ => exprSize φ + exprSize ψ + 1
  | .iffE φ ψ => exprSize φ + exprSize ψ + 1
  | .theE s φ => exprSize s + exprSize φ + 1

/-- Every expression has positive `exprSize`. -/
theorem exprSize_pos (e : Expr) : 0 < exprSize e := by
  cases e <;> simp [exprSize]

/-- Type-constructor size counting `sigma`, `pi`, `sub`, and `pair` nodes (`main.tex:922-923`). -/
@[expose, simp] def ctorSize : Expr → ℕ
  | .var _ => 0
  | .setType => 0
  | .boolType => 0
  | .boolLit _ => 0
  | .sigma σ τ => ctorSize σ + ctorSize τ + 1
  | .pair u w => ctorSize u + ctorSize w + 1
  | .fst e => ctorSize e
  | .snd e => ctorSize e
  | .pi s u => ctorSize s + ctorSize u + 1
  | .lam s e => ctorSize s + ctorSize e
  | .app f e => ctorSize f + ctorSize e
  | .sub σ φ => ctorSize σ + ctorSize φ + 1
  | .eq u w => ctorSize u + ctorSize w
  | .isoEq σ n m => ctorSize σ + ctorSize n + ctorSize m
  | .forallE σ φ => ctorSize σ + ctorSize φ
  | .existsE σ φ => ctorSize σ + ctorSize φ
  | .notE φ => ctorSize φ
  | .orE φ ψ => ctorSize φ + ctorSize ψ
  | .andE φ ψ => ctorSize φ + ctorSize ψ
  | .impE φ ψ => ctorSize φ + ctorSize ψ
  | .iffE φ ψ => ctorSize φ + ctorSize ψ
  | .theE s φ => ctorSize s + ctorSize φ

/-- Non-dependent product `σ × τ := Σ_{x:σ} shift 1 0 τ` (`main.tex:403`). -/
abbrev prodE (σ τ : Expr) : Expr :=
  .sigma σ (shift 1 0 τ)

/-- Non-dependent function space `s → u := Π_{x:s} shift 1 0 u` (`main.tex:417`). -/
abbrev arrowE (s u : Expr) : Expr :=
  .pi s (shift 1 0 u)

/-- Right-nested `(n + 1)`-fold product `Set^(n+1)` (`main.tex:588`). -/
@[expose, simp] def setPow : ℕ → Expr
  | 0 => .setType
  | n + 1 => prodE .setType (setPow n)

/-- Concatenates a `Set^(n+1)` tuple `a` with a `Set^(m+1)` tuple `b` into `Set^(n+m+2)`. -/
@[expose, simp] def concatSorts : ℕ → Expr → Expr → Expr
  | 0, a, b => .pair a b
  | n + 1, a, b => .pair (.fst a) (concatSorts n (.snd a) b)

/-- Extracts the first `n + 1` sorts from a `Set^(n+m+2)` tuple `c`. -/
@[expose, simp] def splitSortsLeft : ℕ → Expr → Expr
  | 0, c => .fst c
  | n + 1, c => .pair (.fst c) (splitSortsLeft n (.snd c))

/-- Extracts the remaining `m + 1` sorts after the first `n + 1` sorts of `c`. -/
@[expose, simp] def splitSortsRight : ℕ → Expr → Expr
  | 0, c => .snd c
  | n + 1, c => splitSortsRight n (.snd c)

/-- Projects the `i`-th sort (`0 ≤ i ≤ n`) from a `Set^(n+1)` tuple `e`. -/
@[expose] def projSort : (n : ℕ) → Fin (n + 1) → Expr → Expr
  | 0, ⟨0, _⟩, e => e
  | _ + 1, ⟨0, _⟩, e => .fst e
  | n + 1, ⟨i + 1, h⟩, e => projSort n ⟨i, Nat.lt_of_succ_lt_succ h⟩ (.snd e)

/-- Looks up the declared type of de Bruijn variable `idx` in context `Γ`, shifted to `Γ`. -/
@[expose, simp] def lookupVar : Ctx → ℕ → Option Expr
  | [], _ => none
  | .decl ty :: _, 0 => some (shift 1 0 ty)
  | .decl _ :: Γ, k + 1 => (lookupVar Γ k).map (shift 1 0)
  | .assume _ :: Γ, k => lookupVar Γ k

/-- Number of variable declarations (`decl` entries) in context `Γ`. -/
@[expose, simp] def numVars : Ctx → ℕ
  | [] => 0
  | .decl _ :: Γ => numVars Γ + 1
  | .assume _ :: Γ => numVars Γ

/-- Shifting by `0` is the identity. -/
@[simp] theorem shift_zero (c : ℕ) : ∀ e : Expr, shift 0 c e = e
  | .var i => by simp [shift]
  | .setType => rfl
  | .boolType => rfl
  | .boolLit _ => rfl
  | .sigma σ τ => by simp [shift, shift_zero c σ, shift_zero (c + 1) τ]
  | .pair u w => by simp [shift, shift_zero c u, shift_zero c w]
  | .fst e => by simp [shift, shift_zero c e]
  | .snd e => by simp [shift, shift_zero c e]
  | .pi s u => by simp [shift, shift_zero c s, shift_zero (c + 1) u]
  | .lam s e => by simp [shift, shift_zero c s, shift_zero (c + 1) e]
  | .app f e => by simp [shift, shift_zero c f, shift_zero c e]
  | .sub σ φ => by simp [shift, shift_zero c σ, shift_zero (c + 1) φ]
  | .eq u w => by simp [shift, shift_zero c u, shift_zero c w]
  | .isoEq σ n m => by simp [shift, shift_zero c σ, shift_zero c n, shift_zero c m]
  | .forallE σ φ => by simp [shift, shift_zero c σ, shift_zero (c + 1) φ]
  | .existsE σ φ => by simp [shift, shift_zero c σ, shift_zero (c + 1) φ]
  | .notE φ => by simp [shift, shift_zero c φ]
  | .orE φ ψ => by simp [shift, shift_zero c φ, shift_zero c ψ]
  | .andE φ ψ => by simp [shift, shift_zero c φ, shift_zero c ψ]
  | .impE φ ψ => by simp [shift, shift_zero c φ, shift_zero c ψ]
  | .iffE φ ψ => by simp [shift, shift_zero c φ, shift_zero c ψ]
  | .theE s φ => by simp [shift, shift_zero c s, shift_zero (c + 1) φ]

/-- Shifting commutes across cutoffs `k ≤ c`. -/
theorem shift_one_comm_of_le {k c : ℕ} (hkc : k ≤ c) (e : Expr) :
    shift 1 (c + 1) (shift 1 k e) = shift 1 k (shift 1 c e) := by
  induction e generalizing k c with
  | var i => by_cases h1 : k ≤ i <;> by_cases h2 : c ≤ i <;> simp [shift, h1, h2] <;> omega
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    simp [shift, iha hkc, ihb (Nat.succ_le_succ hkc)]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp [shift, iha hkc, ihb hkc]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp [shift, ihe hkc]
  | isoEq _ _ _ iha ihb ihc => simp [shift, iha hkc, ihb hkc, ihc hkc]

/-- Shifting commutes across cutoff `c + 1` and `0`. -/
theorem shift_one_comm (c : ℕ) (e : Expr) :
    shift 1 (c + 1) (shift 1 0 e) = shift 1 0 (shift 1 c e) :=
  shift_one_comm_of_le (Nat.zero_le c) e

/-- Shifting a parallel substitution distributes into the substitution function. -/
theorem shift_one_psubst (σ : ℕ → Expr) (c : ℕ) (e : Expr) :
    shift 1 c (psubst σ e) = psubst (fun k ↦ shift 1 c (σ k)) e := by
  have hlift : ∀ (τ : ℕ → Expr) (c : ℕ),
      (fun k ↦ shift 1 (c + 1) (liftSub τ k)) = liftSub (fun k ↦ shift 1 c (τ k)) := by
    intro τ c; funext k; cases k with
    | zero => rfl
    | succ k => simp [liftSub, shift_one_comm]
  induction e generalizing σ c with
  | var _ => rfl
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    simp only [psubst, shift, iha, ihb, hlift]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp only [psubst, shift, iha, ihb]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp only [psubst, shift, ihe]
  | isoEq _ _ _ iha ihb ihc => simp only [psubst, shift, iha, ihb, ihc]

/-- Substituting into a shifted expression composes the index shift into `σ`. -/
theorem psubst_shift_one (σ : ℕ → Expr) (c : ℕ) (e : Expr) :
    psubst σ (shift 1 c e) = psubst (fun i ↦ σ (if c ≤ i then i + 1 else i)) e := by
  have hlift : ∀ (τ : ℕ → Expr) (c : ℕ),
      (fun i ↦ liftSub τ (if c + 1 ≤ i then i + 1 else i)) =
        liftSub (fun i ↦ τ (if c ≤ i then i + 1 else i)) := by
    intro τ c; funext i; cases i with
    | zero => simp [liftSub]
    | succ i => by_cases h : c ≤ i <;> simp [liftSub, h]
  induction e generalizing σ c with
  | var _ => rfl
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    simp only [shift, psubst, iha, ihb, hlift]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp only [shift, psubst, iha, ihb]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp only [shift, psubst, ihe]
  | isoEq _ _ _ iha ihb ihc => simp only [shift, psubst, iha, ihb, ihc]

/-- `psubst .var e = e`. -/
@[simp] theorem psubst_var (e : Expr) : psubst .var e = e := by
  have hlift : liftSub .var = .var := by funext k; cases k <;> rfl
  induction e with
  | var _ => rfl
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    simp [psubst, hlift, iha, ihb]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp [psubst, iha, ihb]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp [psubst, ihe]
  | isoEq _ _ _ iha ihb ihc => simp [psubst, iha, ihb, ihc]

/-- `subst0 arg (shift 1 0 e) = e`. -/
@[simp] theorem subst0_shift_one (arg e : Expr) : subst0 arg (shift 1 0 e) = e := by
  unfold subst0
  rw [psubst_shift_one]
  exact psubst_var e

/-- Shifting preserves `isClassShape`. -/
@[simp] theorem isClassShape_shift (d c : ℕ) :
    ∀ e : Expr, isClassShape (shift d c e) = isClassShape e
  | .setType => rfl
  | .sigma σ τ => by
      simp [shift, isClassShape, isClassShape_shift d c σ, isClassShape_shift d (c + 1) τ]
  | .sub σ _ => by simp [shift, isClassShape, isClassShape_shift d c σ]
  | .var _ | .boolType | .boolLit _ | .pair _ _ | .fst _ | .snd _ | .pi _ _ | .lam _ _
  | .app _ _ | .eq _ _ | .isoEq _ _ _ | .forallE _ _ | .existsE _ _ | .notE _ | .orE _ _
  | .andE _ _ | .impE _ _ | .iffE _ _ | .theE _ _ => rfl

/-- Shifting preserves `isoDepth`. -/
@[simp] theorem isoDepth_shift (d c : ℕ) : ∀ e : Expr, isoDepth (shift d c e) = isoDepth e
  | .var _ | .setType | .boolType | .boolLit _ => rfl
  | .sigma σ τ => by simp [shift, isoDepth, isoDepth_shift d c σ, isoDepth_shift d (c + 1) τ]
  | .pair u w => by simp [shift, isoDepth, isoDepth_shift d c u, isoDepth_shift d c w]
  | .fst e => by simp [shift, isoDepth, isoDepth_shift d c e]
  | .snd e => by simp [shift, isoDepth, isoDepth_shift d c e]
  | .pi s u => by simp [shift, isoDepth, isoDepth_shift d c s, isoDepth_shift d (c + 1) u]
  | .lam s e => by simp [shift, isoDepth, isoDepth_shift d c s, isoDepth_shift d (c + 1) e]
  | .app f e => by simp [shift, isoDepth, isoDepth_shift d c f, isoDepth_shift d c e]
  | .sub σ φ => by simp [shift, isoDepth, isoDepth_shift d c σ, isoDepth_shift d (c + 1) φ]
  | .eq u w => by simp [shift, isoDepth, isoDepth_shift d c u, isoDepth_shift d c w]
  | .isoEq σ n m => by
      simp [shift, isoDepth, isoDepth_shift d c σ, isoDepth_shift d c n, isoDepth_shift d c m]
  | .forallE σ φ => by simp [shift, isoDepth, isoDepth_shift d c σ, isoDepth_shift d (c + 1) φ]
  | .existsE σ φ => by simp [shift, isoDepth, isoDepth_shift d c σ, isoDepth_shift d (c + 1) φ]
  | .notE φ => by simp [shift, isoDepth, isoDepth_shift d c φ]
  | .orE φ ψ => by simp [shift, isoDepth, isoDepth_shift d c φ, isoDepth_shift d c ψ]
  | .andE φ ψ => by simp [shift, isoDepth, isoDepth_shift d c φ, isoDepth_shift d c ψ]
  | .impE φ ψ => by simp [shift, isoDepth, isoDepth_shift d c φ, isoDepth_shift d c ψ]
  | .iffE φ ψ => by simp [shift, isoDepth, isoDepth_shift d c φ, isoDepth_shift d c ψ]
  | .theE s φ => by simp [shift, isoDepth, isoDepth_shift d c s, isoDepth_shift d (c + 1) φ]

/-- Shifting preserves `exprSize`. -/
@[simp] theorem exprSize_shift (d c : ℕ) : ∀ e : Expr, exprSize (shift d c e) = exprSize e
  | .var _ | .setType | .boolType | .boolLit _ => rfl
  | .sigma σ τ => by simp [shift, exprSize, exprSize_shift d c σ, exprSize_shift d (c + 1) τ]
  | .pair u w => by simp [shift, exprSize, exprSize_shift d c u, exprSize_shift d c w]
  | .fst e => by simp [shift, exprSize, exprSize_shift d c e]
  | .snd e => by simp [shift, exprSize, exprSize_shift d c e]
  | .pi s u => by simp [shift, exprSize, exprSize_shift d c s, exprSize_shift d (c + 1) u]
  | .lam s e => by simp [shift, exprSize, exprSize_shift d c s, exprSize_shift d (c + 1) e]
  | .app f e => by simp [shift, exprSize, exprSize_shift d c f, exprSize_shift d c e]
  | .sub σ φ => by simp [shift, exprSize, exprSize_shift d c σ, exprSize_shift d (c + 1) φ]
  | .eq u w => by simp [shift, exprSize, exprSize_shift d c u, exprSize_shift d c w]
  | .isoEq σ n m => by
      simp [shift, exprSize, exprSize_shift d c σ, exprSize_shift d c n, exprSize_shift d c m]
  | .forallE σ φ => by simp [shift, exprSize, exprSize_shift d c σ, exprSize_shift d (c + 1) φ]
  | .existsE σ φ => by simp [shift, exprSize, exprSize_shift d c σ, exprSize_shift d (c + 1) φ]
  | .notE φ => by simp [shift, exprSize, exprSize_shift d c φ]
  | .orE φ ψ => by simp [shift, exprSize, exprSize_shift d c φ, exprSize_shift d c ψ]
  | .andE φ ψ => by simp [shift, exprSize, exprSize_shift d c φ, exprSize_shift d c ψ]
  | .impE φ ψ => by simp [shift, exprSize, exprSize_shift d c φ, exprSize_shift d c ψ]
  | .iffE φ ψ => by simp [shift, exprSize, exprSize_shift d c φ, exprSize_shift d c ψ]
  | .theE s φ => by simp [shift, exprSize, exprSize_shift d c s, exprSize_shift d (c + 1) φ]

/-- Shifting preserves `ctorSize`. -/
@[simp] theorem ctorSize_shift (d c : ℕ) : ∀ e : Expr, ctorSize (shift d c e) = ctorSize e
  | .var _ | .setType | .boolType | .boolLit _ => rfl
  | .sigma σ τ => by simp [shift, ctorSize, ctorSize_shift d c σ, ctorSize_shift d (c + 1) τ]
  | .pair u w => by simp [shift, ctorSize, ctorSize_shift d c u, ctorSize_shift d c w]
  | .fst e => by simp [shift, ctorSize, ctorSize_shift d c e]
  | .snd e => by simp [shift, ctorSize, ctorSize_shift d c e]
  | .pi s u => by simp [shift, ctorSize, ctorSize_shift d c s, ctorSize_shift d (c + 1) u]
  | .lam s e => by simp [shift, ctorSize, ctorSize_shift d c s, ctorSize_shift d (c + 1) e]
  | .app f e => by simp [shift, ctorSize, ctorSize_shift d c f, ctorSize_shift d c e]
  | .sub σ φ => by simp [shift, ctorSize, ctorSize_shift d c σ, ctorSize_shift d (c + 1) φ]
  | .eq u w => by simp [shift, ctorSize, ctorSize_shift d c u, ctorSize_shift d c w]
  | .isoEq σ n m => by
      simp [shift, ctorSize, ctorSize_shift d c σ, ctorSize_shift d c n, ctorSize_shift d c m]
  | .forallE σ φ => by simp [shift, ctorSize, ctorSize_shift d c σ, ctorSize_shift d (c + 1) φ]
  | .existsE σ φ => by simp [shift, ctorSize, ctorSize_shift d c σ, ctorSize_shift d (c + 1) φ]
  | .notE φ => by simp [shift, ctorSize, ctorSize_shift d c φ]
  | .orE φ ψ => by simp [shift, ctorSize, ctorSize_shift d c φ, ctorSize_shift d c ψ]
  | .andE φ ψ => by simp [shift, ctorSize, ctorSize_shift d c φ, ctorSize_shift d c ψ]
  | .impE φ ψ => by simp [shift, ctorSize, ctorSize_shift d c φ, ctorSize_shift d c ψ]
  | .iffE φ ψ => by simp [shift, ctorSize, ctorSize_shift d c φ, ctorSize_shift d c ψ]
  | .theE s φ => by simp [shift, ctorSize, ctorSize_shift d c s, ctorSize_shift d (c + 1) φ]

/-- Parallel substitution by `isoDepth = 0` expressions preserves `isoDepth`. -/
theorem isoDepth_psubst_of_zero {σ : ℕ → Expr} (hσ : ∀ k, isoDepth (σ k) = 0) :
    ∀ e : Expr, isoDepth (psubst σ e) = isoDepth e := by
  have hlift : ∀ {τ : ℕ → Expr}, (∀ k, isoDepth (τ k) = 0) →
      ∀ k, isoDepth (liftSub τ k) = 0 := by
    intro τ hτ k; cases k with
    | zero => rfl
    | succ k => simp [liftSub, hτ k]
  intro e
  induction e generalizing σ with
  | var i => exact hσ i
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    simp [psubst, isoDepth, iha hσ, ihb (hlift hσ)]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp [psubst, isoDepth, iha hσ, ihb hσ]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp [psubst, isoDepth, ihe hσ]
  | isoEq _ _ _ iha ihb ihc => simp [psubst, isoDepth, iha hσ, ihb hσ, ihc hσ]

/-- Parallel substitution by `ctorSize = 0` expressions preserves `ctorSize`. -/
theorem ctorSize_psubst_of_zero {σ : ℕ → Expr} (hσ : ∀ k, ctorSize (σ k) = 0) :
    ∀ e : Expr, ctorSize (psubst σ e) = ctorSize e := by
  have hlift : ∀ {τ : ℕ → Expr}, (∀ k, ctorSize (τ k) = 0) →
      ∀ k, ctorSize (liftSub τ k) = 0 := by
    intro τ hτ k; cases k with
    | zero => rfl
    | succ k => simp [liftSub, hτ k]
  intro e
  induction e generalizing σ with
  | var i => exact hσ i
  | setType | boolType | boolLit _ => rfl
  | sigma _ _ iha ihb | pi _ _ iha ihb | lam _ _ iha ihb | sub _ _ iha ihb
  | forallE _ _ iha ihb | existsE _ _ iha ihb | theE _ _ iha ihb =>
    simp [psubst, ctorSize, iha hσ, ihb (hlift hσ)]
  | pair _ _ iha ihb | app _ _ iha ihb | eq _ _ iha ihb | orE _ _ iha ihb
  | andE _ _ iha ihb | impE _ _ iha ihb | iffE _ _ iha ihb =>
    simp [psubst, ctorSize, iha hσ, ihb hσ]
  | fst _ ihe | snd _ ihe | notE _ ihe => simp [psubst, ctorSize, ihe hσ]
  | isoEq _ _ _ iha ihb ihc => simp [psubst, ctorSize, iha hσ, ihb hσ, ihc hσ]

/-- Fuel-indexed head reduction stripping `S`-subsets and reducing explicit `π_i⟨a, b⟩`. -/
@[expose] def projHeadFuel : ℕ → Expr → Expr
  | 0, e => e
  | n + 1, .sub t _ => projHeadFuel n t
  | n + 1, .fst e =>
    match projHeadFuel n e with
    | .pair a _ => projHeadFuel n a
    | e' => .fst e'
  | n + 1, .snd e =>
    match projHeadFuel n e with
    | .pair _ b => projHeadFuel n b
    | e' => .snd e'
  | _ + 1, e => e

/-- `projHead e` strips outer `S`-subsets and reduces explicit pair projections `π_i⟨a, b⟩`. -/
@[expose] def projHead (e : Expr) : Expr :=
  projHeadFuel (exprSize e) e

/-- `projHeadFuel` never increases `exprSize`. -/
theorem exprSize_projHeadFuel_le : ∀ n e, exprSize (projHeadFuel n e) ≤ exprSize e
  | 0, _ => le_rfl
  | n + 1, .sub t _ => by
      have h := exprSize_projHeadFuel_le n t
      simp only [projHeadFuel, exprSize]; omega
  | n + 1, .fst e => by
      simp only [projHeadFuel]
      have he := exprSize_projHeadFuel_le n e
      cases h : projHeadFuel n e with
      | pair a b =>
        rw [h] at he; have ha := exprSize_projHeadFuel_le n a
        simp only [exprSize] at he ⊢; omega
      | _ =>
        rw [h] at he; simp only [exprSize] at he ⊢; omega
  | n + 1, .snd e => by
      simp only [projHeadFuel]
      have he := exprSize_projHeadFuel_le n e
      cases h : projHeadFuel n e with
      | pair a b =>
        rw [h] at he; have hb := exprSize_projHeadFuel_le n b
        simp only [exprSize] at he ⊢; omega
      | _ =>
        rw [h] at he; simp only [exprSize] at he ⊢; omega
  | _ + 1, .var _ | _ + 1, .setType | _ + 1, .boolType | _ + 1, .boolLit _
  | _ + 1, .sigma _ _ | _ + 1, .pair _ _ | _ + 1, .pi _ _ | _ + 1, .lam _ _
  | _ + 1, .app _ _ | _ + 1, .eq _ _ | _ + 1, .isoEq _ _ _ | _ + 1, .forallE _ _
  | _ + 1, .existsE _ _ | _ + 1, .notE _ | _ + 1, .orE _ _ | _ + 1, .andE _ _
  | _ + 1, .impE _ _ | _ + 1, .iffE _ _ | _ + 1, .theE _ _ => le_rfl

/-- `projHead` never increases `exprSize`. -/
theorem exprSize_projHead_le (e : Expr) : exprSize (projHead e) ≤ exprSize e :=
  exprSize_projHeadFuel_le (exprSize e) e

/-- `projHeadFuel` never increases `ctorSize`. -/
theorem ctorSize_projHeadFuel_le : ∀ n e, ctorSize (projHeadFuel n e) ≤ ctorSize e
  | 0, _ => le_rfl
  | n + 1, .sub t _ => by
      have h := ctorSize_projHeadFuel_le n t
      simp only [projHeadFuel, ctorSize]; omega
  | n + 1, .fst e => by
      simp only [projHeadFuel]
      have he := ctorSize_projHeadFuel_le n e
      cases h : projHeadFuel n e with
      | pair a b =>
        rw [h] at he; have ha := ctorSize_projHeadFuel_le n a
        simp only [ctorSize] at he ⊢; omega
      | _ =>
        rw [h] at he; simp only [ctorSize] at he ⊢; omega
  | n + 1, .snd e => by
      simp only [projHeadFuel]
      have he := ctorSize_projHeadFuel_le n e
      cases h : projHeadFuel n e with
      | pair a b =>
        rw [h] at he; have hb := ctorSize_projHeadFuel_le n b
        simp only [ctorSize] at he ⊢; omega
      | _ =>
        rw [h] at he; simp only [ctorSize] at he ⊢; omega
  | _ + 1, .var _ | _ + 1, .setType | _ + 1, .boolType | _ + 1, .boolLit _
  | _ + 1, .sigma _ _ | _ + 1, .pair _ _ | _ + 1, .pi _ _ | _ + 1, .lam _ _
  | _ + 1, .app _ _ | _ + 1, .eq _ _ | _ + 1, .isoEq _ _ _ | _ + 1, .forallE _ _
  | _ + 1, .existsE _ _ | _ + 1, .notE _ | _ + 1, .orE _ _ | _ + 1, .andE _ _
  | _ + 1, .impE _ _ | _ + 1, .iffE _ _ | _ + 1, .theE _ _ => le_rfl

/-- `projHead` never increases `ctorSize`. -/
theorem ctorSize_projHead_le (e : Expr) : ctorSize (projHead e) ≤ ctorSize e :=
  ctorSize_projHeadFuel_le (exprSize e) e

/-- `projHeadFuel` never increases `isoDepth`. -/
theorem isoDepth_projHeadFuel_le : ∀ n e, isoDepth (projHeadFuel n e) ≤ isoDepth e
  | 0, _ => le_rfl
  | n + 1, .sub t _ => by
      have h := isoDepth_projHeadFuel_le n t
      simp only [projHeadFuel, isoDepth]; omega
  | n + 1, .fst e => by
      simp only [projHeadFuel]
      have he := isoDepth_projHeadFuel_le n e
      cases h : projHeadFuel n e with
      | pair a b =>
        rw [h] at he; have ha := isoDepth_projHeadFuel_le n a
        simp only [isoDepth] at he ⊢; omega
      | _ =>
        rw [h] at he; simp only [isoDepth] at he ⊢; omega
  | n + 1, .snd e => by
      simp only [projHeadFuel]
      have he := isoDepth_projHeadFuel_le n e
      cases h : projHeadFuel n e with
      | pair a b =>
        rw [h] at he; have hb := isoDepth_projHeadFuel_le n b
        simp only [isoDepth] at he ⊢; omega
      | _ =>
        rw [h] at he; simp only [isoDepth] at he ⊢; omega
  | _ + 1, .var _ | _ + 1, .setType | _ + 1, .boolType | _ + 1, .boolLit _
  | _ + 1, .sigma _ _ | _ + 1, .pair _ _ | _ + 1, .pi _ _ | _ + 1, .lam _ _
  | _ + 1, .app _ _ | _ + 1, .eq _ _ | _ + 1, .isoEq _ _ _ | _ + 1, .forallE _ _
  | _ + 1, .existsE _ _ | _ + 1, .notE _ | _ + 1, .orE _ _ | _ + 1, .andE _ _
  | _ + 1, .impE _ _ | _ + 1, .iffE _ _ | _ + 1, .theE _ _ => le_rfl

/-- `projHead` never increases `isoDepth`. -/
theorem isoDepth_projHead_le (e : Expr) : isoDepth (projHead e) ≤ isoDepth e :=
  isoDepth_projHeadFuel_le (exprSize e) e

/-- `projHeadFuel` stabilizes once fuel reaches `exprSize e`. -/
theorem projHeadFuel_eq_of_le : ∀ {n m : ℕ} {e : Expr},
    exprSize e ≤ n → exprSize e ≤ m → projHeadFuel n e = projHeadFuel m e := by
  intro n
  induction n with
  | zero =>
    intro m e h1 _
    have hp := exprSize_pos e; omega
  | succ n ih =>
    intro m e h1 h2
    cases m with
    | zero => have hp := exprSize_pos e; omega
    | succ m =>
      cases e with
      | sub t φ =>
        simp only [exprSize] at h1 h2
        exact ih (m := m) (e := t) (by omega) (by omega)
      | fst e =>
        simp only [exprSize] at h1 h2
        have hstep := ih (m := m) (e := e) (by omega) (by omega)
        simp only [projHeadFuel, hstep]
        cases h : projHeadFuel m e with
        | pair a b =>
          have hsz := exprSize_projHeadFuel_le m e
          rw [h] at hsz; simp only [exprSize] at hsz
          exact ih (m := m) (e := a) (by omega) (by omega)
        | _ => rfl
      | snd e =>
        simp only [exprSize] at h1 h2
        have hstep := ih (m := m) (e := e) (by omega) (by omega)
        simp only [projHeadFuel, hstep]
        cases h : projHeadFuel m e with
        | pair a b =>
          have hsz := exprSize_projHeadFuel_le m e
          rw [h] at hsz; simp only [exprSize] at hsz
          exact ih (m := m) (e := b) (by omega) (by omega)
        | _ => rfl
      | _ => rfl

/-- `projHead` commutes with `shift 1 c`. -/
theorem projHead_shift_one (c : ℕ) (e : Expr) :
    projHead (shift 1 c e) = shift 1 c (projHead e) := by
  have aux : ∀ m c e, projHeadFuel m (shift 1 c e) = shift 1 c (projHeadFuel m e) := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ihm =>
      intro c e; cases e with
      | sub t _ => exact ihm c t
      | fst e =>
        simp only [shift, projHeadFuel, ihm c e]
        cases projHeadFuel m e with
        | pair a _ => exact ihm c a
        | _ => rfl
      | snd e =>
        simp only [shift, projHeadFuel, ihm c e]
        cases projHeadFuel m e with
        | pair _ b => exact ihm c b
        | _ => rfl
      | _ => rfl
  unfold projHead
  rw [exprSize_shift]
  exact aux (exprSize e) c e

/-- `projHead` on `.sub`. -/
@[simp] theorem projHead_sub (t φ : Expr) : projHead (.sub t φ) = projHead t := by
  unfold projHead
  simp only [exprSize, projHeadFuel]
  exact projHeadFuel_eq_of_le (e := t) (by omega) le_rfl

/-- `projHead` on `.boolType`. -/
@[simp] theorem projHead_boolType : projHead .boolType = .boolType := by rfl

/-- `projHead` on `.setType`. -/
@[simp] theorem projHead_setType : projHead .setType = .setType := by rfl

/-- `projHead` on `.sigma`. -/
@[simp] theorem projHead_sigma (v w : Expr) : projHead (.sigma v w) = .sigma v w := by
  unfold projHead; rfl

/-- `projHead` on `.pi`. -/
@[simp] theorem projHead_pi (v w : Expr) : projHead (.pi v w) = .pi v w := by
  unfold projHead; rfl

/-- `projHead` on `.var`. -/
@[simp] theorem projHead_var (i : ℕ) : projHead (.var i) = .var i := by rfl

/-- `projHead` on `.pair`. -/
@[simp] theorem projHead_pair (a b : Expr) : projHead (.pair a b) = .pair a b := by
  unfold projHead; rfl

/-- `projHead` on `.fst`. -/
theorem projHead_fst (e : Expr) :
    projHead (.fst e) =
      match projHead e with
      | .pair a _ => projHead a
      | e' => .fst e' := by
  unfold projHead
  simp only [exprSize, projHeadFuel]
  cases h : projHeadFuel (exprSize e) e with
  | pair a b =>
    have hsz := exprSize_projHeadFuel_le (exprSize e) e
    rw [h] at hsz; simp only [exprSize] at hsz
    exact projHeadFuel_eq_of_le (e := a) (by omega) le_rfl
  | _ => rfl

/-- `projHead` on `.snd`. -/
theorem projHead_snd (e : Expr) :
    projHead (.snd e) =
      match projHead e with
      | .pair _ b => projHead b
      | e' => .snd e' := by
  unfold projHead
  simp only [exprSize, projHeadFuel]
  cases h : projHeadFuel (exprSize e) e with
  | pair a b =>
    have hsz := exprSize_projHeadFuel_le (exprSize e) e
    rw [h] at hsz; simp only [exprSize] at hsz
    exact projHeadFuel_eq_of_le (e := b) (by omega) le_rfl
  | _ => rfl

end Syntax

section SATransformSection

/-- Output of the structural signature-axiom (SA) transformation of a class expression `σ`
(`main.tex:606-685`). Represents the SA class
`Σ_{α : Set^(sorts+1)} S_{x : sig[α]} ax[α, x]` together with the cryptomorphism functors
`toSA[N]` and `fromSA[S]`. -/
@[ext] structure SATransform : Type where
  /-- Number of sorts minus one (`setPow sorts` = `Set^(sorts + 1)`). -/
  sorts : ℕ
  /-- Signature set expression `s[α]` (`α` at index 0, outer `Γ` at `≥ 1`). -/
  sig : Expr
  /-- Axiom Boolean expression `Φ[α, x]` (`x` at index 0, `α` at index 1, outer `Γ` at `≥ 2`). -/
  ax : Expr
  /-- Forward functor `SA_σ[N]` (`N : σ` at index 0, outer `Γ` at `≥ 1`). -/
  toSA : Expr
  /-- Inverse functor `SA_σ⁻¹[S]` (`S : σ̄` at index 0, outer `Γ` at `≥ 1`). -/
  fromSA : Expr
  deriving DecidableEq, Repr

/-- The signature-axiom class expression `Σ_{α : Set^(sorts+1)} S_{x : sig[α]} ax[α, x]`. -/
abbrev SATransform.saClass (T : SATransform) : Expr :=
  .sigma (setPow T.sorts) (.sub T.sig T.ax)

/-- Structural transformation of every class expression `σ` into an equivalent signature-axiom
class (`main.tex:634-685`). -/
@[expose, simp] def saTransform : Expr → SATransform
  | .setType =>
    { sorts := 0
      sig := .boolType
      ax := .var 0
      toSA := .pair (.var 0) (.boolLit true)
      fromSA := .fst (.var 0) }
  | .sub τ φ =>
    let T := saTransform τ
    let xτ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
    let φ' := psubst (fun | 0 => xτ | k + 1 => .var (k + 2)) φ
    { sorts := T.sorts
      sig := T.sig
      ax := .andE T.ax φ'
      toSA := T.toSA
      fromSA := T.fromSA }
  | .sigma τ γ =>
    match isClassShape τ, isClassShape γ with
    | true, false =>
      let T := saTransform τ
      let xτ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
      let γ' := psubst (fun | 0 => xτ | k + 1 => .var (k + 2)) γ
      let ax' := psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2)) T.ax
      let W := psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA
      let N₁ := psubst (fun
        | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
        | k + 1 => .var (k + 1)) T.fromSA
      { sorts := T.sorts
        sig := .sigma (.sub T.sig T.ax) γ'
        ax := ax'
        toSA := .pair (.fst W) (.pair (.snd W) (.snd (.var 0)))
        fromSA := .pair N₁ (.snd (.snd (.var 0))) }
    | false, true =>
      let G := saTransform γ
      let sig' := .sigma (shift 1 0 τ) (swap01 G.sig)
      let ax' := psubst (fun
        | 0 => .snd (.var 0)
        | 1 => .var 1
        | 2 => .fst (.var 0)
        | k + 3 => .var (k + 2)) G.ax
      let W := psubst (fun
        | 0 => .snd (.var 0)
        | 1 => .fst (.var 0)
        | k + 2 => .var (k + 1)) G.toSA
      let M := psubst (fun
        | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
        | 1 => .fst (.snd (.var 0))
        | k + 2 => .var (k + 1)) G.fromSA
      { sorts := G.sorts
        sig := sig'
        ax := ax'
        toSA := .pair (.fst W) (.pair (.fst (.var 0)) (.snd W))
        fromSA := .pair (.fst (.snd (.var 0))) M }
    | true, true =>
      let T := saTransform τ
      let G := saTransform γ
      let n := T.sorts
      let α₀ := splitSortsLeft n (.var 0)
      let α₁ := splitSortsLeft n (.var 1)
      let β₁ := splitSortsRight n (.var 1)
      let s₁' := psubst (fun | 0 => α₀ | k + 1 => .var (k + 1)) T.sig
      let Φ₁' := psubst (fun | 0 => .var 0 | 1 => α₁ | k + 2 => .var (k + 2)) T.ax
      let xw := psubst (fun | 0 => .pair α₁ (.var 0) | k + 1 => .var (k + 2)) T.fromSA
      let s₂' := psubst (fun | 0 => β₁ | 1 => xw | k + 2 => .var (k + 2)) G.sig
      let xz := psubst (fun | 0 => .pair α₁ (.fst (.var 0)) | k + 1 => .var (k + 2)) T.fromSA
      let Φ₁z := psubst (fun | 0 => .fst (.var 0) | 1 => α₁ | k + 2 => .var (k + 2)) T.ax
      let Ψ₂z := psubst (fun
        | 0 => .snd (.var 0)
        | 1 => β₁
        | 2 => xz
        | k + 3 => .var (k + 2)) G.ax
      let W₁ := psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA
      let W₂ := psubst (fun
        | 0 => .snd (.var 0)
        | 1 => .fst (.var 0)
        | k + 2 => .var (k + 1)) G.toSA
      let αS := splitSortsLeft n (.fst (.var 0))
      let βS := splitSortsRight n (.fst (.var 0))
      let N₁ := psubst (fun
        | 0 => .pair αS (.fst (.snd (.var 0)))
        | k + 1 => .var (k + 1)) T.fromSA
      let N₂ := psubst (fun
        | 0 => .pair βS (.snd (.snd (.var 0)))
        | 1 => N₁
        | k + 2 => .var (k + 1)) G.fromSA
      { sorts := n + G.sorts + 1
        sig := .sigma (.sub s₁' Φ₁') s₂'
        ax := .andE Φ₁z Ψ₂z
        toSA := .pair (concatSorts n (.fst W₁) (.fst W₂)) (.pair (.snd W₁) (.snd W₂))
        fromSA := .pair N₁ N₂ }
    | false, false =>
      { sorts := 0
        sig := .boolType
        ax := .boolLit true
        toSA := .pair (.var 0) (.boolLit true)
        fromSA := .fst (.var 0) }
  | _ =>
    { sorts := 0
      sig := .boolType
      ax := .boolLit true
      toSA := .pair (.var 0) (.boolLit true)
      fromSA := .fst (.var 0) }

private lemma isoDepth_concatSorts : ∀ n a b,
    isoDepth a = 0 → isoDepth b = 0 → isoDepth (concatSorts n a b) = 0
  | 0, _, _, ha, hb => by simp [concatSorts, isoDepth, ha, hb]
  | n + 1, a, b, ha, hb => by
      simp [concatSorts, isoDepth, ha, isoDepth_concatSorts n (.snd a) b ha hb]

private lemma isoDepth_splitSortsLeft : ∀ n c,
    isoDepth c = 0 → isoDepth (splitSortsLeft n c) = 0
  | 0, _, hc => by simp [splitSortsLeft, isoDepth, hc]
  | n + 1, c, hc => by
      simp [splitSortsLeft, isoDepth, hc, isoDepth_splitSortsLeft n (.snd c) hc]

private lemma isoDepth_splitSortsRight : ∀ n c,
    isoDepth c = 0 → isoDepth (splitSortsRight n c) = 0
  | 0, _, hc => by simp [splitSortsRight, isoDepth, hc]
  | n + 1, c, hc => isoDepth_splitSortsRight n (.snd c) hc

private lemma shift_one_concatSorts : ∀ n c a b,
    shift 1 c (concatSorts n a b) = concatSorts n (shift 1 c a) (shift 1 c b)
  | 0, _, _, _ => rfl
  | n + 1, c, a, b => by simp [concatSorts, shift, shift_one_concatSorts n c (.snd a) b]

private lemma shift_one_splitSortsLeft : ∀ n c e,
    shift 1 c (splitSortsLeft n e) = splitSortsLeft n (shift 1 c e)
  | 0, _, _ => rfl
  | n + 1, c, e => by simp [splitSortsLeft, shift, shift_one_splitSortsLeft n c (.snd e)]

private lemma shift_one_splitSortsRight : ∀ n c e,
    shift 1 c (splitSortsRight n e) = splitSortsRight n (shift 1 c e)
  | 0, _, _ => rfl
  | n + 1, c, e => by simp [splitSortsRight, shift, shift_one_splitSortsRight n c (.snd e)]

/-- The `saTransform` functors `toSA` and `fromSA` have `isoDepth = 0`, and `sig` and `ax` have
`isoDepth ≤ isoDepth σ`. -/
theorem isoDepth_saTransform (σ : Expr) :
    isoDepth (saTransform σ).toSA = 0 ∧
    isoDepth (saTransform σ).fromSA = 0 ∧
    isoDepth (saTransform σ).sig ≤ isoDepth σ ∧
    isoDepth (saTransform σ).ax ≤ isoDepth σ := by
  induction σ with
  | setType => simp [saTransform, isoDepth]
  | sub τ φ ihτ _ =>
    obtain ⟨h1, h2, h3, h4⟩ := ihτ
    let xτ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
      (saTransform τ).fromSA
    have hx : isoDepth xτ = 0 := by
      rw [isoDepth_psubst_of_zero ?_, h2]; intro k; cases k <;> rfl
    have hφ : isoDepth (psubst (fun | 0 => xτ | k + 1 => .var (k + 2)) φ) = isoDepth φ := by
      refine isoDepth_psubst_of_zero ?_ φ
      intro k; match k with | 0 => exact hx | _ + 1 => rfl
    simp only [saTransform, isoDepth, h1, h2]
    refine ⟨trivial, trivial, le_trans h3 (le_max_left _ _), ?_⟩
    change max (isoDepth (saTransform τ).ax)
      (isoDepth (psubst (fun | 0 => xτ | k + 1 => .var (k + 2)) φ)) ≤ max (isoDepth τ) (isoDepth φ)
    rw [hφ]; exact max_le_max h4 le_rfl
  | sigma τ γ ihτ ihγ =>
    obtain ⟨ht1, ht2, ht3, ht4⟩ := ihτ
    obtain ⟨hg1, hg2, hg3, hg4⟩ := ihγ
    simp only [saTransform]
    cases isClassShape τ <;> cases isClassShape γ
    · simp [isoDepth]
    · have hswap : isoDepth (swap01 (saTransform γ).sig) = isoDepth (saTransform γ).sig := by
        refine isoDepth_psubst_of_zero ?_ _; intro k; match k with | 0 | 1 | _ + 2 => rfl
      have hax : isoDepth (psubst (fun
          | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0) | k + 3 => .var (k + 2))
          (saTransform γ).ax) = isoDepth (saTransform γ).ax := by
        refine isoDepth_psubst_of_zero ?_ _; intro k; match k with | 0 | 1 | 2 | _ + 3 => rfl
      have hW : isoDepth (psubst (fun
          | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
          (saTransform γ).toSA) = 0 := by
        rw [isoDepth_psubst_of_zero ?_, hg1]; intro k; match k with | 0 | 1 | _ + 2 => rfl
      have hM : isoDepth (psubst (fun
          | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
          | 1 => .fst (.snd (.var 0))
          | k + 2 => .var (k + 1)) (saTransform γ).fromSA) = 0 := by
        rw [isoDepth_psubst_of_zero ?_, hg2]; intro k; match k with | 0 | 1 | _ + 2 => rfl
      simp only [isoDepth, hswap, hax, hW, hM, isoDepth_shift]
      exact ⟨rfl, rfl, max_le_max le_rfl hg3, le_trans hg4 (le_max_right _ _)⟩
    · let xτ := psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
        (saTransform τ).fromSA
      have hx : isoDepth xτ = 0 := by
        rw [isoDepth_psubst_of_zero ?_, ht2]; intro k; cases k <;> rfl
      have hγ' : isoDepth (psubst (fun | 0 => xτ | k + 1 => .var (k + 2)) γ) = isoDepth γ := by
        refine isoDepth_psubst_of_zero ?_ γ
        intro k; match k with | 0 => exact hx | _ + 1 => rfl
      have hax' : isoDepth (psubst (fun
          | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
          (saTransform τ).ax) = isoDepth (saTransform τ).ax := by
        refine isoDepth_psubst_of_zero ?_ _; intro k; match k with | 0 | 1 | _ + 2 => rfl
      have hW : isoDepth (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
          (saTransform τ).toSA) = 0 := by
        rw [isoDepth_psubst_of_zero ?_, ht1]; intro k; cases k <;> rfl
      have hN₁ : isoDepth (psubst (fun
          | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
          | k + 1 => .var (k + 1)) (saTransform τ).fromSA) = 0 := by
        rw [isoDepth_psubst_of_zero ?_, ht2]; intro k; cases k <;> rfl
      simp only [isoDepth, hax', hW, hN₁]
      refine ⟨rfl, rfl, ?_, le_trans ht4 (le_max_left _ _)⟩
      change max (max (isoDepth (saTransform τ).sig) (isoDepth (saTransform τ).ax))
        (isoDepth (psubst (fun | 0 => xτ | k + 1 => .var (k + 2)) γ)) ≤
        max (isoDepth τ) (isoDepth γ)
      rw [hγ']
      exact max_le (max_le (le_trans ht3 (le_max_left _ _))
        (le_trans ht4 (le_max_left _ _))) (le_max_right _ _)
    · let n := (saTransform τ).sorts
      let α₀ := splitSortsLeft n (.var 0)
      let α₁ := splitSortsLeft n (.var 1)
      let β₁ := splitSortsRight n (.var 1)
      let αS := splitSortsLeft n (.fst (.var 0))
      let βS := splitSortsRight n (.fst (.var 0))
      have hα₀ : isoDepth α₀ = 0 := isoDepth_splitSortsLeft _ _ rfl
      have hα₁ : isoDepth α₁ = 0 := isoDepth_splitSortsLeft _ _ rfl
      have hβ₁ : isoDepth β₁ = 0 := isoDepth_splitSortsRight _ _ rfl
      have hαS : isoDepth αS = 0 := isoDepth_splitSortsLeft _ _ rfl
      have hβS : isoDepth βS = 0 := isoDepth_splitSortsRight _ _ rfl
      let xw := psubst (fun | 0 => .pair α₁ (.var 0) | k + 1 => .var (k + 2))
        (saTransform τ).fromSA
      let xz := psubst (fun | 0 => .pair α₁ (.fst (.var 0)) | k + 1 => .var (k + 2))
        (saTransform τ).fromSA
      let N₁ := psubst (fun | 0 => .pair αS (.fst (.snd (.var 0))) | k + 1 => .var (k + 1))
        (saTransform τ).fromSA
      have hs₁' : isoDepth (psubst (fun | 0 => α₀ | k + 1 => .var (k + 1))
          (saTransform τ).sig) = isoDepth (saTransform τ).sig := by
        refine isoDepth_psubst_of_zero ?_ _
        intro k; match k with | 0 => exact hα₀ | _ + 1 => rfl
      have hΦ₁' : isoDepth (psubst (fun | 0 => .var 0 | 1 => α₁ | k + 2 => .var (k + 2))
          (saTransform τ).ax) = isoDepth (saTransform τ).ax := by
        refine isoDepth_psubst_of_zero ?_ _
        intro k; match k with | 0 => rfl | 1 => exact hα₁ | _ + 2 => rfl
      have hxw : isoDepth xw = 0 := by
        rw [isoDepth_psubst_of_zero ?_, ht2]
        intro k; match k with | 0 => simp [isoDepth, hα₁] | _ + 1 => rfl
      have hs₂' : isoDepth (psubst (fun | 0 => β₁ | 1 => xw | k + 2 => .var (k + 2))
          (saTransform γ).sig) = isoDepth (saTransform γ).sig := by
        refine isoDepth_psubst_of_zero ?_ _
        intro k; match k with | 0 => exact hβ₁ | 1 => exact hxw | _ + 2 => rfl
      have hxz : isoDepth xz = 0 := by
        rw [isoDepth_psubst_of_zero ?_, ht2]
        intro k; match k with | 0 => simp [isoDepth, hα₁] | _ + 1 => rfl
      have hΦ₁z : isoDepth (psubst (fun | 0 => .fst (.var 0) | 1 => α₁ | k + 2 => .var (k + 2))
          (saTransform τ).ax) = isoDepth (saTransform τ).ax := by
        refine isoDepth_psubst_of_zero ?_ _
        intro k; match k with | 0 => rfl | 1 => exact hα₁ | _ + 2 => rfl
      have hΨ₂z : isoDepth (psubst (fun
          | 0 => .snd (.var 0) | 1 => β₁ | 2 => xz | k + 3 => .var (k + 2))
          (saTransform γ).ax) = isoDepth (saTransform γ).ax := by
        refine isoDepth_psubst_of_zero ?_ _
        intro k; match k with | 0 => rfl | 1 => exact hβ₁ | 2 => exact hxz | _ + 3 => rfl
      have hW₁ : isoDepth (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
          (saTransform τ).toSA) = 0 := by
        rw [isoDepth_psubst_of_zero ?_, ht1]; intro k; cases k <;> rfl
      have hW₂ : isoDepth (psubst (fun
          | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
          (saTransform γ).toSA) = 0 := by
        rw [isoDepth_psubst_of_zero ?_, hg1]; intro k; match k with | 0 | 1 | _ + 2 => rfl
      have hN₁ : isoDepth N₁ = 0 := by
        rw [isoDepth_psubst_of_zero ?_, ht2]
        intro k; match k with | 0 => simp [isoDepth, hαS] | _ + 1 => rfl
      have hN₂ : isoDepth (psubst (fun
          | 0 => .pair βS (.snd (.snd (.var 0))) | 1 => N₁ | k + 2 => .var (k + 1))
          (saTransform γ).fromSA) = 0 := by
        rw [isoDepth_psubst_of_zero ?_, hg2]
        intro k; match k with | 0 => simp [isoDepth, hβS] | 1 => exact hN₁ | _ + 2 => rfl
      have hcc : isoDepth (concatSorts n
          (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA))
          (.fst (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
            (saTransform γ).toSA))) = 0 :=
        isoDepth_concatSorts _ _ _ (by simp [isoDepth, hW₁]) (by simp [isoDepth, hW₂])
      refine ⟨by dsimp only [isoDepth]; rw [hcc, hW₁, hW₂]; rfl,
        by dsimp only [isoDepth]; rw [hN₁, hN₂]; rfl, ?_, ?_⟩
      · change max (max (isoDepth (psubst _ (saTransform τ).sig))
            (isoDepth (psubst _ (saTransform τ).ax)))
          (isoDepth (psubst _ (saTransform γ).sig)) ≤ max (isoDepth τ) (isoDepth γ)
        rw [hs₁', hΦ₁', hs₂']
        exact max_le (max_le (le_trans ht3 (le_max_left _ _))
          (le_trans ht4 (le_max_left _ _))) (le_trans hg3 (le_max_right _ _))
      · change max (isoDepth (psubst _ (saTransform τ).ax))
          (isoDepth (psubst _ (saTransform γ).ax)) ≤ max (isoDepth τ) (isoDepth γ)
        rw [hΦ₁z, hΨ₂z]
        exact max_le (le_trans ht4 (le_max_left _ _)) (le_trans hg4 (le_max_right _ _))
  | var _ | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _ | impE _ _
  | iffE _ _ | theE _ _ => simp [saTransform, isoDepth]

/-- `saTransform` commutes with shifting by `1` at cutoff `c`. -/
theorem saTransform_shift_one (σ : Expr) (c : ℕ) :
    let T := saTransform σ
    saTransform (shift 1 c σ) =
      { sorts := T.sorts
        sig := shift 1 (c + 1) T.sig
        ax := shift 1 (c + 2) T.ax
        toSA := shift 1 (c + 1) T.toSA
        fromSA := shift 1 (c + 1) T.fromSA } := by
  induction σ generalizing c with
  | setType => simp [saTransform, shift]
  | sub τ φ ihτ _ =>
    simp only [shift, saTransform, ihτ c]
    refine SATransform.ext rfl rfl ?_ rfl rfl
    simp only [shift_one_psubst, psubst_shift_one]
    congr 1; congr 1; funext k; cases k with
    | zero =>
      simp only [Nat.not_le.mpr (Nat.zero_lt_succ c), ↓reduceIte, shift_one_psubst]
      congr 1; funext j; cases j with
      | zero => simp [shift]
      | succ j => by_cases h : c ≤ j <;> simp [shift, h]
    | succ k => by_cases h : c ≤ k <;> simp [shift, h]
  | sigma τ γ ihτ ihγ =>
    simp only [shift, saTransform, isClassShape_shift]
    cases isClassShape τ <;> cases isClassShape γ
    · simp [shift]
    · simp only [ihγ (c + 1)]
      refine SATransform.ext rfl ?_ ?_ ?_ ?_
      · simp only [shift, swap01, shift_one_psubst, psubst_shift_one, shift_one_comm]
        congr 1; congr 1; funext k; match k with
        | 0 | 1 => simp [shift]
        | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
      · simp only [shift_one_psubst, psubst_shift_one]
        congr 1; funext k; match k with
        | 0 | 1 | 2 => simp [shift]
        | k + 3 => by_cases h : c ≤ k <;> simp [shift, h]
      · simp only [shift, shift_one_psubst, psubst_shift_one]
        have hW : psubst (fun i ↦ match if c + 2 ≤ i then i + 1 else i with
              | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
            (saTransform γ).toSA =
          psubst (fun k ↦ shift 1 (c + 1) (match k with
              | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)))
            (saTransform γ).toSA := by
          congr 1; funext k; match k with
          | 0 | 1 => simp [shift]
          | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
        rw [hW]; simp
      · simp only [shift, shift_one_psubst, psubst_shift_one]
        refine congrArg₂ Expr.pair (by simp) ?_
        congr 1; funext k; match k with
        | 0 | 1 => simp [shift]
        | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
    · simp only [ihτ c]
      refine SATransform.ext rfl ?_ ?_ ?_ ?_
      · simp only [shift, shift_one_psubst, psubst_shift_one]
        congr 1; congr 1; funext k; cases k with
        | zero =>
          simp only [Nat.not_le.mpr (Nat.zero_lt_succ c), ↓reduceIte, shift_one_psubst]
          congr 1; funext j; cases j with
          | zero => simp [shift]
          | succ j => by_cases h : c ≤ j <;> simp [shift, h]
        | succ k => by_cases h : c ≤ k <;> simp [shift, h]
      · simp only [shift_one_psubst, psubst_shift_one]
        congr 1; funext k; match k with
        | 0 | 1 => simp [shift]
        | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
      · simp only [shift, shift_one_psubst, psubst_shift_one]
        have hW : psubst (fun i ↦ match if c + 1 ≤ i then i + 1 else i with
              | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA =
          psubst (fun k ↦ shift 1 (c + 1) (match k with
              | 0 => .fst (.var 0) | k + 1 => .var (k + 1))) (saTransform τ).toSA := by
          congr 1; funext k; cases k with
          | zero => simp [shift]
          | succ k => by_cases h : c ≤ k <;> simp [shift, h]
        rw [hW]; simp
      · simp only [shift, shift_one_psubst, psubst_shift_one]
        refine congrArg₂ Expr.pair ?_ (by simp)
        congr 1; funext k; cases k with
        | zero => simp [shift]
        | succ k => by_cases h : c ≤ k <;> simp [shift, h]
    · simp only [ihτ c, ihγ (c + 1)]
      refine SATransform.ext rfl ?_ ?_ ?_ ?_
      · simp only [shift, shift_one_psubst, psubst_shift_one]
        congr 1
        · congr 1
          · congr 1; funext k; cases k with
            | zero => simp [shift, shift_one_splitSortsLeft]
            | succ k => by_cases h : c ≤ k <;> simp [shift, h]
          · congr 1; funext k; match k with
            | 0 => simp [shift]
            | 1 => simp [shift, shift_one_splitSortsLeft]
            | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
        · congr 1; funext k; match k with
          | 0 => simp [shift, shift_one_splitSortsRight]
          | 1 =>
            simp only [Nat.not_le.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ c)), ↓reduceIte,
              shift_one_psubst]
            congr 1; funext j; cases j with
            | zero => simp [shift, shift_one_splitSortsLeft]
            | succ j => by_cases h : c ≤ j <;> simp [shift, h]
          | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
      · simp only [shift, shift_one_psubst, psubst_shift_one]
        congr 1
        · congr 1; funext k; match k with
          | 0 => simp [shift]
          | 1 => simp [shift, shift_one_splitSortsLeft]
          | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
        · congr 1; funext k; match k with
          | 0 => simp [shift]
          | 1 => simp [shift, shift_one_splitSortsRight]
          | 2 =>
            simp only [Nat.not_le.mpr (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ c))),
              ↓reduceIte, shift_one_psubst]
            congr 1; funext j; cases j with
            | zero => simp [shift, shift_one_splitSortsLeft]
            | succ j => by_cases h : c ≤ j <;> simp [shift, h]
          | k + 3 => by_cases h : c ≤ k <;> simp [shift, h]
      · simp only [shift, shift_one_concatSorts, shift_one_psubst, psubst_shift_one]
        have hW1 : psubst (fun i ↦ match if c + 1 ≤ i then i + 1 else i with
              | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) (saTransform τ).toSA =
          psubst (fun k ↦ shift 1 (c + 1) (match k with
              | 0 => .fst (.var 0) | k + 1 => .var (k + 1))) (saTransform τ).toSA := by
          congr 1; funext k; cases k with
          | zero => simp [shift]
          | succ k => by_cases h : c ≤ k <;> simp [shift, h]
        have hW2 : psubst (fun i ↦ match if c + 2 ≤ i then i + 1 else i with
              | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
            (saTransform γ).toSA =
          psubst (fun k ↦ shift 1 (c + 1) (match k with
              | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)))
            (saTransform γ).toSA := by
          congr 1; funext k; match k with
          | 0 | 1 => simp [shift]
          | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
        rw [hW1, hW2]
      · simp only [shift, shift_one_psubst, psubst_shift_one]
        have hN1 : psubst (fun i ↦ match if c + 1 ≤ i then i + 1 else i with
              | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                  (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1)) (saTransform τ).fromSA =
          psubst (fun k ↦ shift 1 (c + 1) (match k with
              | 0 => .pair (splitSortsLeft (saTransform τ).sorts (.fst (.var 0)))
                  (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1))) (saTransform τ).fromSA := by
          congr 1; funext k; cases k with
          | zero => simp [shift, shift_one_splitSortsLeft]
          | succ k => by_cases h : c ≤ k <;> simp [shift, h]
        rw [hN1]
        congr 1; congr 1; funext k; match k with
        | 0 => simp [shift, shift_one_splitSortsRight]
        | 1 =>
          simp only [Nat.not_le.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ c)), ↓reduceIte,
            shift_one_psubst]
        | k + 2 => by_cases h : c ≤ k <;> simp [shift, h]
  | var _ | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _ | impE _ _
  | iffE _ _ | theE _ _ => simp [shift, saTransform]

end SATransformSection

section SyntaxAPI

/-- Rewrites `subst0 arg e` into parallel substitution. -/
theorem subst0_eq_psubst (arg e : Expr) :
    subst0 arg e = psubst (fun | 0 => arg | k + 1 => .var k) e := rfl

/-- `subst0` on variable `0`. -/
@[simp] theorem subst0_var_zero (arg : Expr) : subst0 arg (.var 0) = arg := rfl

/-- `subst0` on successor variable `k + 1`. -/
@[simp] theorem subst0_var_succ (arg : Expr) (k : ℕ) : subst0 arg (.var (k + 1)) = .var k := rfl

/-- `subst0` on `.setType`. -/
@[simp] theorem subst0_setType (arg : Expr) : subst0 arg .setType = .setType := rfl

/-- `subst0` on `.boolType`. -/
@[simp] theorem subst0_boolType (arg : Expr) : subst0 arg .boolType = .boolType := rfl

/-- `subst0` on `.boolLit`. -/
@[simp] theorem subst0_boolLit (arg : Expr) (b : Bool) :
    subst0 arg (.boolLit b) = .boolLit b := rfl

/-- `subst0` on `.pair`. -/
@[simp] theorem subst0_pair (arg u w : Expr) :
    subst0 arg (.pair u w) = .pair (subst0 arg u) (subst0 arg w) := rfl

/-- `subst0` on `.fst`. -/
@[simp] theorem subst0_fst (arg e : Expr) : subst0 arg (.fst e) = .fst (subst0 arg e) := rfl

/-- `subst0` on `.snd`. -/
@[simp] theorem subst0_snd (arg e : Expr) : subst0 arg (.snd e) = .snd (subst0 arg e) := rfl

/-- `subst0` on `.app`. -/
@[simp] theorem subst0_app (arg f e : Expr) :
    subst0 arg (.app f e) = .app (subst0 arg f) (subst0 arg e) := rfl

/-- `subst0` on `.eq`. -/
@[simp] theorem subst0_eq (arg u w : Expr) :
    subst0 arg (.eq u w) = .eq (subst0 arg u) (subst0 arg w) := rfl

/-- `subst0` on `.isoEq`. -/
@[simp] theorem subst0_isoEq (arg σ n m : Expr) :
    subst0 arg (.isoEq σ n m) = .isoEq (subst0 arg σ) (subst0 arg n) (subst0 arg m) := rfl

/-- `subst0` on `.notE`. -/
@[simp] theorem subst0_notE (arg φ : Expr) : subst0 arg (.notE φ) = .notE (subst0 arg φ) := rfl

/-- `subst0` on `.orE`. -/
@[simp] theorem subst0_orE (arg φ ψ : Expr) :
    subst0 arg (.orE φ ψ) = .orE (subst0 arg φ) (subst0 arg ψ) := rfl

/-- `subst0` on `.andE`. -/
@[simp] theorem subst0_andE (arg φ ψ : Expr) :
    subst0 arg (.andE φ ψ) = .andE (subst0 arg φ) (subst0 arg ψ) := rfl

/-- `subst0` on `.impE`. -/
@[simp] theorem subst0_impE (arg φ ψ : Expr) :
    subst0 arg (.impE φ ψ) = .impE (subst0 arg φ) (subst0 arg ψ) := rfl

/-- `subst0` on `.iffE`. -/
@[simp] theorem subst0_iffE (arg φ ψ : Expr) :
    subst0 arg (.iffE φ ψ) = .iffE (subst0 arg φ) (subst0 arg ψ) := rfl

/-- `shift` on `.var`. -/
theorem shift_var (d c i : ℕ) : shift d c (.var i) = .var (if c ≤ i then i + d else i) := rfl

/-- `shift` on `.sigma`. -/
theorem shift_sigma (d c : ℕ) (σ τ : Expr) :
    shift d c (.sigma σ τ) = .sigma (shift d c σ) (shift d (c + 1) τ) := rfl

/-- `shift` on `.sub`. -/
theorem shift_sub (d c : ℕ) (σ φ : Expr) :
    shift d c (.sub σ φ) = .sub (shift d c σ) (shift d (c + 1) φ) := rfl

/-- `shift` on `.pi`. -/
theorem shift_pi (d c : ℕ) (a b : Expr) :
    shift d c (.pi a b) = .pi (shift d c a) (shift d (c + 1) b) := rfl

/-- `ctorSize` on `.sigma`. -/
theorem ctorSize_sigma (a b : Expr) : ctorSize (.sigma a b) = ctorSize a + ctorSize b + 1 := rfl

/-- `ctorSize` on `.boolType`. -/
theorem ctorSize_boolType : ctorSize .boolType = 0 := rfl

/-- `concatSorts` at `0`. -/
theorem concatSorts_zero (a b : Expr) : concatSorts 0 a b = .pair a b := rfl

/-- `liftSub` at index `0`. -/
theorem liftSub_zero (f : ℕ → Expr) : liftSub f 0 = .var 0 := rfl

/-- `liftSub` at successor index `k + 1`. -/
theorem liftSub_succ (f : ℕ → Expr) (k : ℕ) : liftSub f (k + 1) = shift 1 0 (f k) := rfl

/-- `psubst` on `.var`. -/
theorem psubst_var_apply (f : ℕ → Expr) (i : ℕ) : psubst f (.var i) = f i := rfl

/-- `psubst` on `.sigma`. -/
theorem psubst_sigma (f : ℕ → Expr) (a b : Expr) :
    psubst f (.sigma a b) = .sigma (psubst f a) (psubst (liftSub f) b) := rfl

/-- `psubst` on `.pair`. -/
theorem psubst_pair (f : ℕ → Expr) (u w : Expr) :
    psubst f (.pair u w) = .pair (psubst f u) (psubst f w) := rfl

/-- `psubst` on `.fst`. -/
theorem psubst_fst (f : ℕ → Expr) (e : Expr) : psubst f (.fst e) = .fst (psubst f e) := rfl

/-- `psubst` on `.snd`. -/
theorem psubst_snd (f : ℕ → Expr) (e : Expr) : psubst f (.snd e) = .snd (psubst f e) := rfl

/-- `psubst` on `.pi`. -/
theorem psubst_pi (f : ℕ → Expr) (s u : Expr) :
    psubst f (.pi s u) = .pi (psubst f s) (psubst (liftSub f) u) := rfl

/-- `psubst` on `.lam`. -/
theorem psubst_lam (f : ℕ → Expr) (s e : Expr) :
    psubst f (.lam s e) = .lam (psubst f s) (psubst (liftSub f) e) := rfl

/-- `psubst` on `.sub`. -/
theorem psubst_sub (f : ℕ → Expr) (a φ : Expr) :
    psubst f (.sub a φ) = .sub (psubst f a) (psubst (liftSub f) φ) := rfl

/-- `psubst` on `.forallE`. -/
theorem psubst_forallE (f : ℕ → Expr) (a φ : Expr) :
    psubst f (.forallE a φ) = .forallE (psubst f a) (psubst (liftSub f) φ) := rfl

/-- `psubst` on `.existsE`. -/
theorem psubst_existsE (f : ℕ → Expr) (a φ : Expr) :
    psubst f (.existsE a φ) = .existsE (psubst f a) (psubst (liftSub f) φ) := rfl

/-- `psubst` on `.andE`. -/
theorem psubst_andE (f : ℕ → Expr) (φ ψ : Expr) :
    psubst f (.andE φ ψ) = .andE (psubst f φ) (psubst f ψ) := rfl

/-- `psubst` on `.theE`. -/
theorem psubst_theE (f : ℕ → Expr) (s φ : Expr) :
    psubst f (.theE s φ) = .theE (psubst f s) (psubst (liftSub f) φ) := rfl

/-- `isClassShape` on `.setType`. -/
theorem isClassShape_setType : isClassShape .setType = true := rfl

/-- `isClassShape` on `.sigma`. -/
theorem isClassShape_sigma (σ τ : Expr) :
    isClassShape (.sigma σ τ) = (isClassShape σ || isClassShape τ) := rfl

/-- `isClassShape` on `.sub`. -/
theorem isClassShape_sub (σ φ : Expr) : isClassShape (.sub σ φ) = isClassShape σ := rfl

/-- `setPow` at `0`. -/
theorem setPow_zero : setPow 0 = .setType := rfl

/-- `lookupVar` on empty context. -/
theorem lookupVar_nil (k : ℕ) : lookupVar [] k = none := rfl

/-- `lookupVar` on `.decl` at index `0`. -/
theorem lookupVar_cons_decl_zero (ty : Expr) (Γ : Ctx) :
    lookupVar (.decl ty :: Γ) 0 = some (shift 1 0 ty) := rfl

/-- `lookupVar` on `.decl` at successor index. -/
theorem lookupVar_cons_decl_succ (ty : Expr) (Γ : Ctx) (k : ℕ) :
    lookupVar (.decl ty :: Γ) (k + 1) = (lookupVar Γ k).map (shift 1 0) := rfl

/-- `lookupVar` on `.assume`. -/
theorem lookupVar_cons_assume (φ : Expr) (Γ : Ctx) (k : ℕ) :
    lookupVar (.assume φ :: Γ) k = lookupVar Γ k := rfl

/-- `numVars` on empty context. -/
theorem numVars_nil : numVars [] = 0 := rfl

/-- `numVars` on `.decl`. -/
theorem numVars_cons_decl (ty : Expr) (Γ : Ctx) : numVars (.decl ty :: Γ) = numVars Γ + 1 := rfl

/-- `numVars` on `.assume`. -/
theorem numVars_cons_assume (φ : Expr) (Γ : Ctx) : numVars (.assume φ :: Γ) = numVars Γ := rfl

/-- `projHead` in terms of `projHeadFuel`. -/
theorem projHead_eq_fuel (e : Expr) : projHead e = projHeadFuel (exprSize e) e := rfl

/-- `projHeadFuel` at fuel `0`. -/
@[simp] theorem projHeadFuel_zero (e : Expr) : projHeadFuel 0 e = e := rfl

/-- `projHeadFuel` on `.sub` at successor fuel. -/
@[simp] theorem projHeadFuel_succ_sub (n : ℕ) (t φ : Expr) :
    projHeadFuel (n + 1) (.sub t φ) = projHeadFuel n t := rfl

/-- `projHeadFuel` on `.fst` at successor fuel. -/
theorem projHeadFuel_succ_fst (n : ℕ) (e : Expr) :
    projHeadFuel (n + 1) (.fst e) =
      match projHeadFuel n e with
      | .pair a _ => projHeadFuel n a
      | e' => .fst e' := rfl

/-- `projHeadFuel` on `.snd` at successor fuel. -/
theorem projHeadFuel_succ_snd (n : ℕ) (e : Expr) :
    projHeadFuel (n + 1) (.snd e) =
      match projHeadFuel n e with
      | .pair _ b => projHeadFuel n b
      | e' => .snd e' := rfl

end SyntaxAPI

end Papers.arxiv_2104_08958

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Ugo Dal Lago, Paolo
   Pistone, "On Measure Quantifiers in First-Order Arithmetic (Long Version)", arXiv:2104.12124
   (v1), https://arxiv.org/abs/2104.12124. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12124.Semantics
public import Papers.arxiv_2104_12124.ArithmeticCoding

/-!
# Modified Realizability for MQPA

This module formalizes Section 5 (`Realizability.tex`) of Antonelli, Dal Lago, and Pistone,
*On Measure Quantifiers in First-Order Arithmetic (Long Version)* (`arXiv:2104.12124v1`), under
standard Lean axioms:

- **PCF-style language with oracles**: types `PCFType`, oracle type `oracleType = nat → bool`,
  typed de Bruijn terms `PCFTerm`, Gödel numbering `encodePCFTerm` (`Countable (PCFTerm Γ σ)`),
  normal forms `IsPCFNormalForm`, call-by-name reduction `pcfStep`, and convergence `PCFEvalsTo`.
- **Implicational `MQPA` and realizability**: `RFormula`, defined connectives `RFormula.neg`,
  `RFormula.orLiteral`, and `RFormula.or`, embeddings `RFormula.toFormula` and `Formula.toRFormula`,
  realizer types `realizerType` ($A^*$), and realizability `Realizes` ($M, \omega \Vdash A$).
- **Main results and examples**: Lemma 5 (`measurableSet_pcfConvSet`), Lemma 6
  (`measurableSet_realizeSet`), Theorem 4 (`soundness_realizability`), Example 1
  (`realizes_example1`), and Example 2 (`not_realizes_example2Literal`, `realizes_example2`).

## Main declarations

- `Papers.arxiv_2104_12124.PCFType`, `Papers.arxiv_2104_12124.PCFTerm`,
  `Papers.arxiv_2104_12124.pcfStep`, `Papers.arxiv_2104_12124.PCFEvalsTo`,
  `Papers.arxiv_2104_12124.measurableSet_pcfConvSet`.
- `Papers.arxiv_2104_12124.RFormula`, `Papers.arxiv_2104_12124.Formula.toRFormula`,
  `Papers.arxiv_2104_12124.realizerType`, `Papers.arxiv_2104_12124.Realizes`,
  `Papers.arxiv_2104_12124.measurableSet_realizeSet`,
  `Papers.arxiv_2104_12124.soundness_realizability`.
- `Papers.arxiv_2104_12124.example1Realizer`, `Papers.arxiv_2104_12124.realizes_example1`,
  `Papers.arxiv_2104_12124.not_realizes_example2Literal`,
  `Papers.arxiv_2104_12124.example2Realizer`, `Papers.arxiv_2104_12124.realizes_example2`.

## Source correspondence

Corresponds to `Realizability.tex` (`arXiv:2104.12124v1`):
lines 28–40 (`PCFType`, `PCFTerm`, `pcfStep`, `PCFEvalsTo`), lines 44–116 (`RFormula`,
`realizerType`, `Realizes`), Lemma 5 (``), Lemma 6 (``),
Theorem 4 (``), and lines 367–376 (`realizes_example1`, `realizes_example2`).

## Formalization notes

1. In `Realizability.tex` (line 45), `RFormula.orLiteral` quantifies $x$ over $\mathbb{N}$, so
   $x = 2$ makes both implications vacuously true (`not_logEquiv_toFormula_orLiteral`,
   `realizes_orLiteral_bot`); `RFormula.or` uses $\lnot(x = \mathtt{0})$ (`logEquiv_toFormula_or`).
2. In `Realizability.tex` (lines 371–372), Example 2 with $y \le x$ (`example2LiteralRFormula`)
   has measure $1/2 < 1/2^0$ at $x = 0$ (`not_realizes_example2Literal`); replacing $y \le x$ by
   $y < x$ gives `example2RFormula` (`realizes_example2`).
-/

public section

namespace Papers.arxiv_2104_12124

section PCFLanguage

/-- Simple types of the PCF-style language with oracles (`nat`, `bool`, `→`, `×`). -/
inductive PCFType : Type
  /-- Natural-number ground type `nat`. -/
  | nat : PCFType
  /-- Boolean ground type `bool`. -/
  | bool : PCFType
  /-- Function type `σ → τ`. -/
  | arrow : PCFType → PCFType → PCFType
  /-- Cartesian product type `σ × τ`. -/
  | prod : PCFType → PCFType → PCFType
  deriving DecidableEq, Repr, Inhabited

/-- Type `O := nat → bool` of Cantor-space oracles. -/
abbrev oracleType : PCFType := .arrow .nat .bool

/-- Typed de Bruijn variable in context `Γ : List PCFType`. -/
inductive PCFVar : List PCFType → PCFType → Type
  /-- Top bound variable in `σ :: Γ`. -/
  | here {Γ : List PCFType} {σ : PCFType} : PCFVar (σ :: Γ) σ
  /-- Shifted variable in the tail of `τ :: Γ`. -/
  | there {Γ : List PCFType} {σ τ : PCFType} : PCFVar Γ σ → PCFVar (τ :: Γ) σ

/-- Intrinsically typed de Bruijn terms of the PCF-style language over context `Γ`. -/
inductive PCFTerm : List PCFType → PCFType → Type
  /-- Variable reference. -/
  | var {Γ : List PCFType} {σ : PCFType} : PCFVar Γ σ → PCFTerm Γ σ
  /-- Zero constant `0 : nat`. -/
  | zero {Γ : List PCFType} : PCFTerm Γ .nat
  /-- Successor `succ(t) : nat`. -/
  | succ {Γ : List PCFType} : PCFTerm Γ .nat → PCFTerm Γ .nat
  /-- Predecessor `pred(t) : nat`. -/
  | pred {Γ : List PCFType} : PCFTerm Γ .nat → PCFTerm Γ .nat
  /-- Zero test `iszero(t) : bool`. -/
  | isZero {Γ : List PCFType} : PCFTerm Γ .nat → PCFTerm Γ .bool
  /-- Boolean constant `b : bool`. -/
  | boolLit {Γ : List PCFType} : Bool → PCFTerm Γ .bool
  /-- Conditional `cond c t e` (`if c then t else e`). -/
  | cond {Γ : List PCFType} {σ : PCFType} :
      PCFTerm Γ .bool → PCFTerm Γ σ → PCFTerm Γ σ → PCFTerm Γ σ
  /-- Pair introduction `⟨a, b⟩`. -/
  | pair {Γ : List PCFType} {σ τ : PCFType} : PCFTerm Γ σ → PCFTerm Γ τ → PCFTerm Γ (.prod σ τ)
  /-- First projection `π₁(p)`. -/
  | fst {Γ : List PCFType} {σ τ : PCFType} : PCFTerm Γ (.prod σ τ) → PCFTerm Γ σ
  /-- Second projection `π₂(p)`. -/
  | snd {Γ : List PCFType} {σ τ : PCFType} : PCFTerm Γ (.prod σ τ) → PCFTerm Γ τ
  /-- Lambda abstraction `λ x : σ. body`. -/
  | lam {Γ : List PCFType} {σ τ : PCFType} : PCFTerm (σ :: Γ) τ → PCFTerm Γ (.arrow σ τ)
  /-- Application `f a`. -/
  | app {Γ : List PCFType} {σ τ : PCFType} : PCFTerm Γ (.arrow σ τ) → PCFTerm Γ σ → PCFTerm Γ τ
  /-- Fixed-point combinator `fix(f)`. -/
  | fix {Γ : List PCFType} {σ : PCFType} : PCFTerm Γ (.arrow σ σ) → PCFTerm Γ σ

/-- Closed PCF terms `[σ]` of type `σ`. -/
abbrev ClosedPCFTerm (σ : PCFType) : Type := PCFTerm [] σ

/-- PCF terms `[σ]_O` of type `σ` with a unique free oracle variable `o : O`. -/
abbrev OraclePCFTerm (σ : PCFType) : Type := PCFTerm [oracleType] σ

/-- Canonical numeral `n̄` of type `nat` in context `Γ`. -/
def pcfNatLit {Γ : List PCFType} : ℕ → PCFTerm Γ .nat
  | 0 => .zero
  | n + 1 => .succ (pcfNatLit n)

@[simp] lemma pcfNatLit_zero {Γ : List PCFType} : pcfNatLit (Γ := Γ) 0 = .zero := by rfl
@[simp] lemma pcfNatLit_succ {Γ : List PCFType} (n : ℕ) :
    pcfNatLit (Γ := Γ) (n + 1) = .succ (pcfNatLit n) := by rfl

/-- Canonical boolean normal form `ī` of type `bool` in context `Γ`. -/
def pcfBoolLit {Γ : List PCFType} (b : Bool) : PCFTerm Γ .bool := .boolLit b

@[simp] lemma pcfBoolLit_apply {Γ : List PCFType} (b : Bool) :
    pcfBoolLit (Γ := Γ) b = .boolLit b := by rfl

/-- Unique free oracle variable `o : O` in `[oracleType]`. -/
def oracleVar : OraclePCFTerm oracleType := .var .here

lemma oracleVar_def : oracleVar = .var .here := by rfl

/-- Reindex a typed PCF term along an equality of output types. -/
def PCFTerm.castType {Γ : List PCFType} {σ τ : PCFType} (h : σ = τ) (M : PCFTerm Γ σ) :
    PCFTerm Γ τ := h ▸ M

@[simp] lemma PCFTerm.castType_self {Γ : List PCFType} {σ : PCFType}
    (h : σ = σ) (M : PCFTerm Γ σ) : M.castType h = M := by rfl
@[simp] lemma PCFTerm.castType_trans {Γ : List PCFType} {σ τ υ : PCFType}
    (h₁ : σ = τ) (h₂ : τ = υ) (M : PCFTerm Γ σ) :
    (M.castType h₁).castType h₂ = M.castType (h₁.trans h₂) := by subst h₁; subst h₂; rfl

private def encodePCFType : PCFType → ℕ
  | .nat => Nat.pair 0 0
  | .bool => Nat.pair 1 0
  | .arrow σ τ => Nat.pair 2 (Nat.pair (encodePCFType σ) (encodePCFType τ))
  | .prod σ τ => Nat.pair 3 (Nat.pair (encodePCFType σ) (encodePCFType τ))

private lemma encodePCFType_injective : Function.Injective encodePCFType := by
  intro σ; induction σ with
  | nat | bool =>
    intro τ h; cases τ <;> simp only [encodePCFType, Nat.pair_eq_pair] at h <;> first | rfl | omega
  | arrow _ _ ih₁ ih₂ | prod _ _ ih₁ ih₂ =>
    intro τ h; cases τ <;> simp only [encodePCFType, Nat.pair_eq_pair] at h <;> try omega
    rw [ih₁ h.2.1, ih₂ h.2.2]

private def encodePCFVar : ∀ {Γ : List PCFType} {σ : PCFType}, PCFVar Γ σ → ℕ
  | _, _, .here => 0
  | _, _, .there v => encodePCFVar v + 1

private lemma encodePCFVar_injective {Γ : List PCFType} {σ : PCFType} :
    Function.Injective (encodePCFVar (Γ := Γ) (σ := σ)) := by
  intro v₁ v₂ h; induction v₁ with
  | here => cases v₂ with | here => rfl | there _ => simp only [encodePCFVar] at h; omega
  | there _ ih =>
    cases v₂ with
    | here => simp only [encodePCFVar] at h; omega
    | there _ => simp only [encodePCFVar, add_left_inj] at h; exact congrArg _ (ih h)

/-- Explicit Gödel-number encoding of typed PCF terms into `ℕ`. -/
def encodePCFTerm : ∀ {Γ : List PCFType} {σ : PCFType}, PCFTerm Γ σ → ℕ
  | _, _, .var v => Nat.pair 0 (encodePCFVar v)
  | _, _, .zero => Nat.pair 1 0
  | _, _, .succ t => Nat.pair 2 (encodePCFTerm t)
  | _, _, .pred t => Nat.pair 3 (encodePCFTerm t)
  | _, _, .isZero t => Nat.pair 4 (encodePCFTerm t)
  | _, _, .boolLit b => Nat.pair 5 (cond b 1 0)
  | _, _, .cond c t e =>
      Nat.pair 6 (Nat.pair (encodePCFTerm c) (Nat.pair (encodePCFTerm t) (encodePCFTerm e)))
  | _, _, .pair a b => Nat.pair 7 (Nat.pair (encodePCFTerm a) (encodePCFTerm b))
  | _, _, .fst (τ := τ) p => Nat.pair 8 (Nat.pair (encodePCFType τ) (encodePCFTerm p))
  | _, _, .snd (σ := σ) p => Nat.pair 9 (Nat.pair (encodePCFType σ) (encodePCFTerm p))
  | _, _, .lam body => Nat.pair 10 (encodePCFTerm body)
  | _, _, .app (σ := σ) f a =>
      Nat.pair 11 (Nat.pair (encodePCFType σ) (Nat.pair (encodePCFTerm f) (encodePCFTerm a)))
  | _, _, .fix f => Nat.pair 12 (encodePCFTerm f)

/-- `encodePCFTerm` is injective on `PCFTerm Γ σ` for every context `Γ` and type `σ`. -/
theorem encodePCFTerm_injective {Γ : List PCFType} {σ : PCFType} :
    Function.Injective (encodePCFTerm (Γ := Γ) (σ := σ)) := by
  intro M₁; induction M₁ with
  | var _ =>
    intro M₂ h; cases M₂ <;> simp only [encodePCFTerm, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg PCFTerm.var (encodePCFVar_injective h.2)
  | zero =>
    intro M₂ h; cases M₂ <;> simp only [encodePCFTerm, Nat.pair_eq_pair] at h <;>
      first | rfl | omega
  | succ _ ih | pred _ ih | isZero _ ih | lam _ ih | fix _ ih =>
    intro M₂ h; cases M₂ <;> simp only [encodePCFTerm, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg _ (ih h.2)
  | boolLit b₁ =>
    intro M₂ h; cases M₂ with
    | boolLit b₂ =>
      simp only [encodePCFTerm, Nat.pair_eq_pair] at h
      cases b₁ <;> cases b₂ <;> simp only [cond] at h <;> first | rfl | omega
    | _ => simp only [encodePCFTerm, Nat.pair_eq_pair] at h; omega
  | cond _ _ _ ihc iht ihe =>
    intro M₂ h; cases M₂ <;> simp only [encodePCFTerm, Nat.pair_eq_pair] at h <;> try omega
    rw [ihc h.2.1, iht h.2.2.1, ihe h.2.2.2]
  | pair _ _ iha ihb =>
    intro M₂ h; cases M₂ <;> simp only [encodePCFTerm, Nat.pair_eq_pair] at h <;> try omega
    rw [iha h.2.1, ihb h.2.2]
  | @fst _ _ _ _ ih =>
    intro M₂ h; cases M₂ with
    | @fst _ _ _ _ =>
      simp only [encodePCFTerm, Nat.pair_eq_pair] at h
      obtain rfl := encodePCFType_injective h.2.1; exact congrArg PCFTerm.fst (ih h.2.2)
    | _ => simp only [encodePCFTerm, Nat.pair_eq_pair] at h; omega
  | @snd _ _ _ _ ih =>
    intro M₂ h; cases M₂ with
    | @snd _ _ _ _ =>
      simp only [encodePCFTerm, Nat.pair_eq_pair] at h
      obtain rfl := encodePCFType_injective h.2.1; exact congrArg PCFTerm.snd (ih h.2.2)
    | _ => simp only [encodePCFTerm, Nat.pair_eq_pair] at h; omega
  | @app _ _ _ _ _ ihf iha =>
    intro M₂ h; cases M₂ with
    | @app _ _ _ _ _ =>
      simp only [encodePCFTerm, Nat.pair_eq_pair] at h
      obtain rfl := encodePCFType_injective h.2.1; rw [ihf h.2.2.1, iha h.2.2.2]
    | _ => simp only [encodePCFTerm, Nat.pair_eq_pair] at h; omega

/-- Every set of typed PCF terms `PCFTerm Γ σ` is countable. -/
instance instCountablePCFTerm (Γ : List PCFType) (σ : PCFType) : Countable (PCFTerm Γ σ) :=
  encodePCFTerm_injective.countable

private def liftRen {Γ Δ : List PCFType} {σ : PCFType}
    (ρ : ∀ ⦃τ : PCFType⦄, PCFVar Γ τ → PCFVar Δ τ) :
    ∀ ⦃τ : PCFType⦄, PCFVar (σ :: Γ) τ → PCFVar (σ :: Δ) τ
  | _, .here => .here
  | _, .there v => .there (ρ v)

/-- Context renaming on typed PCF terms. -/
def PCFTerm.rename {Γ Δ : List PCFType}
    (ρ : ∀ ⦃τ : PCFType⦄, PCFVar Γ τ → PCFVar Δ τ) :
    ∀ {σ : PCFType}, PCFTerm Γ σ → PCFTerm Δ σ
  | _, .var v => .var (ρ v)
  | _, .zero => .zero
  | _, .succ t => .succ (t.rename ρ)
  | _, .pred t => .pred (t.rename ρ)
  | _, .isZero t => .isZero (t.rename ρ)
  | _, .boolLit b => .boolLit b
  | _, .cond c t e => .cond (c.rename ρ) (t.rename ρ) (e.rename ρ)
  | _, .pair a b => .pair (a.rename ρ) (b.rename ρ)
  | _, .fst p => .fst (p.rename ρ)
  | _, .snd p => .snd (p.rename ρ)
  | _, .lam body => .lam (body.rename (liftRen ρ))
  | _, .app f a => .app (f.rename ρ) (a.rename ρ)
  | _, .fix f => .fix (f.rename ρ)

private def emptyRen : ∀ ⦃τ : PCFType⦄, PCFVar [] τ → PCFVar [oracleType] τ :=
  fun ⦃_⦄ v ↦ nomatch v

namespace ClosedPCFTerm

/-- Weaken a closed PCF term `M : ClosedPCFTerm σ` into `[oracleType]`. -/
def toOracle {σ : PCFType} (M : ClosedPCFTerm σ) : OraclePCFTerm σ := M.rename emptyRen

@[simp] lemma toOracle_zero : toOracle .zero = .zero := by rfl
@[simp] lemma toOracle_succ (t : ClosedPCFTerm .nat) :
    toOracle (.succ t) = .succ (toOracle t) := by rfl
@[simp] lemma toOracle_pred (t : ClosedPCFTerm .nat) :
    toOracle (.pred t) = .pred (toOracle t) := by rfl
@[simp] lemma toOracle_isZero (t : ClosedPCFTerm .nat) :
    toOracle (.isZero t) = .isZero (toOracle t) := by rfl
@[simp] lemma toOracle_boolLit (b : Bool) : toOracle (.boolLit b) = .boolLit b := by rfl
@[simp] lemma toOracle_cond {σ} (c : ClosedPCFTerm .bool) (t e : ClosedPCFTerm σ) :
    toOracle (.cond c t e) = .cond (toOracle c) (toOracle t) (toOracle e) := by rfl
@[simp] lemma toOracle_pair {σ τ} (a : ClosedPCFTerm σ) (b : ClosedPCFTerm τ) :
    toOracle (.pair a b) = .pair (toOracle a) (toOracle b) := by rfl
@[simp] lemma toOracle_fst {σ τ} (p : ClosedPCFTerm (.prod σ τ)) :
    toOracle (.fst p) = .fst (toOracle p) := by rfl
@[simp] lemma toOracle_snd {σ τ} (p : ClosedPCFTerm (.prod σ τ)) :
    toOracle (.snd p) = .snd (toOracle p) := by rfl
@[simp] lemma toOracle_app {σ τ} (f : ClosedPCFTerm (.arrow σ τ)) (a : ClosedPCFTerm σ) :
    toOracle (.app f a) = .app (toOracle f) (toOracle a) := by rfl
@[simp] lemma toOracle_fix {σ} (f : ClosedPCFTerm (.arrow σ σ)) :
    toOracle (.fix f) = .fix (toOracle f) := by rfl
@[simp] lemma toOracle_pcfNatLit (n : ℕ) : toOracle (pcfNatLit n) = pcfNatLit n := by
  induction n with | zero => rfl | succ _ ih => simp [ih]
@[simp] lemma toOracle_castType {σ τ} (h : σ = τ) (M : ClosedPCFTerm σ) :
    toOracle (M.castType h) = (toOracle M).castType h := by subst h; rfl

end ClosedPCFTerm

private def liftSub {Γ Δ : List PCFType} {σ : PCFType}
    (θ : ∀ ⦃τ : PCFType⦄, PCFVar Γ τ → PCFTerm Δ τ) :
    ∀ ⦃τ : PCFType⦄, PCFVar (σ :: Γ) τ → PCFTerm (σ :: Δ) τ
  | _, .here => .var .here
  | _, .there v => (θ v).rename fun ⦃_⦄ u ↦ .there u

/-- Parallel capture-avoiding substitution on typed PCF terms. -/
def PCFTerm.subst {Γ Δ : List PCFType}
    (θ : ∀ ⦃τ : PCFType⦄, PCFVar Γ τ → PCFTerm Δ τ) :
    ∀ {σ : PCFType}, PCFTerm Γ σ → PCFTerm Δ σ
  | _, .var v => θ v
  | _, .zero => .zero
  | _, .succ t => .succ (t.subst θ)
  | _, .pred t => .pred (t.subst θ)
  | _, .isZero t => .isZero (t.subst θ)
  | _, .boolLit b => .boolLit b
  | _, .cond c t e => .cond (c.subst θ) (t.subst θ) (e.subst θ)
  | _, .pair a b => .pair (a.subst θ) (b.subst θ)
  | _, .fst p => .fst (p.subst θ)
  | _, .snd p => .snd (p.subst θ)
  | _, .lam body => .lam (body.subst (liftSub θ))
  | _, .app f a => .app (f.subst θ) (a.subst θ)
  | _, .fix f => .fix (f.subst θ)

private def substTopSub {Γ : List PCFType} {σ : PCFType} (arg : PCFTerm Γ σ) :
    ∀ ⦃τ : PCFType⦄, PCFVar (σ :: Γ) τ → PCFTerm Γ τ
  | _, .here => arg
  | _, .there u => .var u

/-- Substitute `arg` for the top bound variable `.here` in `body`. -/
def substTop {Γ : List PCFType} {σ τ : PCFType}
    (arg : PCFTerm Γ σ) (body : PCFTerm (σ :: Γ) τ) : PCFTerm Γ τ :=
  body.subst (substTopSub arg)

/-- Extract `n` when a PCF term of type `nat` is syntactically the numeral `pcfNatLit n`. -/
def isNatLit {Γ : List PCFType} : PCFTerm Γ .nat → Option ℕ
  | .zero => some 0
  | .succ t => (isNatLit t).map (· + 1)
  | _ => none

@[simp] lemma isNatLit_pcfNatLit {Γ : List PCFType} (n : ℕ) :
    isNatLit (pcfNatLit (Γ := Γ) n) = some n := by
  induction n with
  | zero => simp [pcfNatLit, isNatLit]
  | succ _ ih => simp [pcfNatLit, isNatLit, ih]

lemma isNatLit_eq_some_iff {Γ : List PCFType} {t : PCFTerm Γ .nat} {n : ℕ} :
    isNatLit t = some n ↔ t = pcfNatLit n := by
  induction n generalizing t with
  | zero => cases t <;> simp [isNatLit, pcfNatLit]
  | succ _ ih => cases t with | succ _ => simp [isNatLit, pcfNatLit, ih] | _ => simp [isNatLit]

/-- Closed canonical normal forms of the PCF-style language. -/
inductive IsPCFNormalForm : ∀ {σ : PCFType}, ClosedPCFTerm σ → Prop
  | zero : IsPCFNormalForm .zero
  | succ {t : ClosedPCFTerm .nat} : IsPCFNormalForm t → IsPCFNormalForm (.succ t)
  | boolLit (b : Bool) : IsPCFNormalForm (.boolLit b)
  | pair {σ τ : PCFType} {a : ClosedPCFTerm σ} {b : ClosedPCFTerm τ} :
      IsPCFNormalForm a → IsPCFNormalForm b → IsPCFNormalForm (.pair a b)
  | lam {σ τ : PCFType} (body : PCFTerm [σ] τ) : IsPCFNormalForm (.lam body)

lemma isPCFNormalForm_pcfNatLit (n : ℕ) : IsPCFNormalForm (pcfNatLit n) := by
  induction n with | zero => exact .zero | succ _ ih => exact .succ ih

private lemma isPCFNormalForm_nat_aux :
    ∀ (N : ClosedPCFTerm .nat), IsPCFNormalForm N → ∃ n : ℕ, N = pcfNatLit n
  | .zero, _ => ⟨0, rfl⟩
  | .succ t, .succ ht => by obtain ⟨n, rfl⟩ := isPCFNormalForm_nat_aux t ht; exact ⟨n + 1, rfl⟩

lemma isPCFNormalForm_nat_iff (N : ClosedPCFTerm .nat) :
    IsPCFNormalForm N ↔ ∃ n : ℕ, N = pcfNatLit n :=
  ⟨isPCFNormalForm_nat_aux N, fun ⟨n, hn⟩ ↦ hn ▸ isPCFNormalForm_pcfNatLit n⟩

private lemma isPCFNormalForm_bool_aux :
    ∀ (N : ClosedPCFTerm .bool), IsPCFNormalForm N → ∃ b : Bool, N = .boolLit b
  | .boolLit b, _ => ⟨b, rfl⟩
private lemma isPCFNormalForm_prod_aux {σ τ : PCFType} :
    ∀ (N : ClosedPCFTerm (.prod σ τ)), IsPCFNormalForm N →
      ∃ (a : ClosedPCFTerm σ) (b : ClosedPCFTerm τ), N = .pair a b
  | .pair a b, _ => ⟨a, b, rfl⟩
private lemma isPCFNormalForm_arrow_aux {σ τ : PCFType} :
    ∀ (N : ClosedPCFTerm (.arrow σ τ)), IsPCFNormalForm N → ∃ body : PCFTerm [σ] τ, N = .lam body
  | .lam body, _ => ⟨body, rfl⟩

private lemma isNatLit_toOracle :
    ∀ (t : ClosedPCFTerm .nat), isNatLit (ClosedPCFTerm.toOracle t) = isNatLit t
  | .var v => nomatch v
  | .zero => by simp [isNatLit]
  | .succ u => by simp only [ClosedPCFTerm.toOracle_succ, isNatLit, isNatLit_toOracle u]
  | .pred _ | .cond _ _ _ | .fst _ | .snd _ | .app _ _ | .fix _ => by simp [isNatLit]

private def asBoolLit {Γ : List PCFType} : PCFTerm Γ .bool → Option Bool
  | .boolLit b => some b | _ => none
private def asPair {Γ : List PCFType} {σ τ : PCFType} :
    PCFTerm Γ (.prod σ τ) → Option (PCFTerm Γ σ × PCFTerm Γ τ)
  | .pair a b => some (a, b) | _ => none

/-- Deterministic call-by-name one-step reduction on `OraclePCFTerm` with oracle `ω`. -/
def pcfStep (ω : CantorSpace) : ∀ {σ : PCFType}, OraclePCFTerm σ → Option (OraclePCFTerm σ)
  | _, .var _ => none
  | _, .zero => none
  | _, .succ t => (pcfStep ω t).map .succ
  | _, .pred t => match isNatLit t with
      | some 0 => some .zero | some (n + 1) => some (pcfNatLit n) | none => (pcfStep ω t).map .pred
  | _, .isZero t => match isNatLit t with
      | some 0 => some (.boolLit true) | some (_ + 1) => some (.boolLit false)
      | none => (pcfStep ω t).map .isZero
  | _, .boolLit _ => none
  | _, .cond c t e => match asBoolLit c with
      | some true => some t | some false => some e
      | none => (pcfStep ω c).map fun c' ↦ .cond c' t e
  | _, .pair a b => match pcfStep ω a with
      | some a' => some (.pair a' b) | none => (pcfStep ω b).map fun b' ↦ .pair a b'
  | _, .fst p => match asPair p with | some (a, _) => some a | none => (pcfStep ω p).map .fst
  | _, .snd p => match asPair p with | some (_, b) => some b | none => (pcfStep ω p).map .snd
  | _, .lam _ => none
  | _, .app (.lam body) a => some (substTop a body)
  | _, .app (.var .here) a => match isNatLit a with
      | some n => some (.boolLit (ω n)) | none => (pcfStep ω a).map fun a' ↦ .app (.var .here) a'
  | _, .app f a => (pcfStep ω f).map fun f' ↦ .app f' a
  | _, .fix f => some (.app f (.fix f))

/-- Iterate `pcfStep ω` for `steps` deterministic reduction steps. -/
def pcfRunSteps : ℕ → CantorSpace → ∀ {σ : PCFType}, OraclePCFTerm σ → Option (OraclePCFTerm σ)
  | 0, _, _, M => some M
  | n + 1, ω, _, M => (pcfStep ω M).bind (pcfRunSteps n ω)
@[simp] lemma pcfRunSteps_zero (ω : CantorSpace) {σ : PCFType} (M : OraclePCFTerm σ) :
    pcfRunSteps 0 ω M = some M := by rfl
@[simp] lemma pcfRunSteps_succ (n : ℕ) (ω : CantorSpace) {σ : PCFType} (M : OraclePCFTerm σ) :
    pcfRunSteps (n + 1) ω M = (pcfStep ω M).bind (pcfRunSteps n ω) := by rfl
lemma pcfRunSteps_add (m n : ℕ) (ω : CantorSpace) {σ : PCFType} (M : OraclePCFTerm σ) :
    pcfRunSteps (m + n) ω M = (pcfRunSteps m ω M).bind (pcfRunSteps n ω) := by
  induction m generalizing M with
  | zero => simp
  | succ _ ih =>
    rw [Nat.succ_add, pcfRunSteps_succ, pcfRunSteps_succ]
    cases pcfStep ω M with | none => rfl | some M' => exact ih M'

private lemma asBoolLit_toOracle :
    ∀ (c : ClosedPCFTerm .bool), asBoolLit (ClosedPCFTerm.toOracle c) = asBoolLit c
  | .var v => nomatch v | .boolLit _ => rfl | .isZero _ => rfl | .cond _ _ _ => rfl
  | .fst _ => rfl | .snd _ => rfl | .app _ _ => rfl | .fix _ => rfl
private lemma asPair_toOracle_eq_none_iff {σ τ : PCFType} :
    ∀ (p : ClosedPCFTerm (.prod σ τ)),
      asPair (ClosedPCFTerm.toOracle p) = none ↔ ∀ a b, p ≠ .pair a b
  | .var v => nomatch v | .pair _ _ => by simp [asPair] | .cond _ _ _ => by simp [asPair]
  | .fst _ => by simp [asPair] | .snd _ => by simp [asPair] | .app _ _ => by simp [asPair]
  | .fix _ => by simp [asPair]
private lemma pcfStep_app_toOracle_eq_none_iff {σ τ : PCFType} (ω : CantorSpace) :
    ∀ (f : ClosedPCFTerm (.arrow σ τ)) (a : ClosedPCFTerm σ),
      pcfStep ω (.app (ClosedPCFTerm.toOracle f) (ClosedPCFTerm.toOracle a)) = none ↔
        (∀ body, f ≠ .lam body) ∧ pcfStep ω (ClosedPCFTerm.toOracle f) = none
  | .var v, _ => nomatch v | .lam _, _ => by simp [ClosedPCFTerm.toOracle, PCFTerm.rename, pcfStep]
  | .cond _ _ _, _ => by simp [pcfStep] | .fst _, _ => by simp [pcfStep]
  | .snd _, _ => by simp [pcfStep] | .app _ _, _ => by simp [pcfStep]
  | .fix _, _ => by simp [pcfStep]
private lemma IsPCFNormalForm.pcfStep_toOracle {ω : CantorSpace} :
    ∀ {σ : PCFType} {N : ClosedPCFTerm σ},
      IsPCFNormalForm N → pcfStep ω (ClosedPCFTerm.toOracle N) = none
  | _, _, .zero | _, _, .boolLit _ => by simp [pcfStep]
  | _, _, .succ h => by simp [pcfStep, h.pcfStep_toOracle]
  | _, _, .pair ha hb => by simp [pcfStep, ha.pcfStep_toOracle, hb.pcfStep_toOracle]
  | _, _, .lam _ => by simp [ClosedPCFTerm.toOracle, PCFTerm.rename, pcfStep]

private def pcfTermSize : ∀ {Γ : List PCFType} {σ : PCFType}, PCFTerm Γ σ → ℕ
  | _, _, .var _ => 0 | _, _, .zero => 0 | _, _, .boolLit _ => 0
  | _, _, .succ t => pcfTermSize t + 1 | _, _, .pred t => pcfTermSize t + 1
  | _, _, .isZero t => pcfTermSize t + 1 | _, _, .fst p => pcfTermSize p + 1
  | _, _, .snd p => pcfTermSize p + 1 | _, _, .lam body => pcfTermSize body + 1
  | _, _, .fix f => pcfTermSize f + 1 | _, _, .pair a b => pcfTermSize a + pcfTermSize b + 1
  | _, _, .app f a => pcfTermSize f + pcfTermSize a + 1
  | _, _, .cond c t e => pcfTermSize c + pcfTermSize t + pcfTermSize e + 1

private lemma isPCFNormalForm_of_pcfStep_eq_none (ω : CantorSpace) :
    ∀ {σ : PCFType} (N : ClosedPCFTerm σ),
      pcfStep ω (ClosedPCFTerm.toOracle N) = none → IsPCFNormalForm N
  | _, .var v, _ => nomatch v
  | _, .zero, _ => .zero
  | _, .succ t, h => by
    simp only [ClosedPCFTerm.toOracle_succ, pcfStep, Option.map_eq_none_iff] at h
    exact .succ (isPCFNormalForm_of_pcfStep_eq_none ω t h)
  | _, .pred t, h => by
    simp only [ClosedPCFTerm.toOracle_pred, pcfStep, isNatLit_toOracle] at h
    cases hnat : isNatLit t with
    | none =>
      simp only [hnat, Option.map_eq_none_iff] at h
      obtain ⟨n, rfl⟩ := (isPCFNormalForm_nat_iff t).mp (isPCFNormalForm_of_pcfStep_eq_none ω t h)
      simp at hnat
    | some k => cases k <;> simp [hnat] at h
  | _, .isZero t, h => by
    simp only [ClosedPCFTerm.toOracle_isZero, pcfStep, isNatLit_toOracle] at h
    cases hnat : isNatLit t with
    | none =>
      simp only [hnat, Option.map_eq_none_iff] at h
      obtain ⟨n, rfl⟩ := (isPCFNormalForm_nat_iff t).mp (isPCFNormalForm_of_pcfStep_eq_none ω t h)
      simp at hnat
    | some k => cases k <;> simp [hnat] at h
  | _, .boolLit b, _ => .boolLit b
  | _, .cond c t e, h => by
    simp only [ClosedPCFTerm.toOracle_cond, pcfStep, asBoolLit_toOracle] at h
    cases hb : asBoolLit c with
    | none =>
      simp only [hb, Option.map_eq_none_iff] at h
      obtain ⟨b, rfl⟩ := isPCFNormalForm_bool_aux c (isPCFNormalForm_of_pcfStep_eq_none ω c h)
      simp [asBoolLit] at hb
    | some b => cases b <;> simp [hb] at h
  | _, .pair a b, h => by
    simp only [ClosedPCFTerm.toOracle_pair, pcfStep] at h
    cases ha : pcfStep ω (ClosedPCFTerm.toOracle a) with
    | some _ => simp [ha] at h
    | none =>
      simp only [ha, Option.map_eq_none_iff] at h
      exact .pair (isPCFNormalForm_of_pcfStep_eq_none ω a ha)
        (isPCFNormalForm_of_pcfStep_eq_none ω b h)
  | _, .fst p, h => by
    simp only [ClosedPCFTerm.toOracle_fst, pcfStep] at h
    cases hp : asPair (ClosedPCFTerm.toOracle p) with
    | some _ => simp [hp] at h
    | none =>
      simp only [hp, Option.map_eq_none_iff] at h
      obtain ⟨a, b, rfl⟩ := isPCFNormalForm_prod_aux p (isPCFNormalForm_of_pcfStep_eq_none ω p h)
      exact False.elim ((asPair_toOracle_eq_none_iff _).mp hp a b rfl)
  | _, .snd p, h => by
    simp only [ClosedPCFTerm.toOracle_snd, pcfStep] at h
    cases hp : asPair (ClosedPCFTerm.toOracle p) with
    | some _ => simp [hp] at h
    | none =>
      simp only [hp, Option.map_eq_none_iff] at h
      obtain ⟨a, b, rfl⟩ := isPCFNormalForm_prod_aux p (isPCFNormalForm_of_pcfStep_eq_none ω p h)
      exact False.elim ((asPair_toOracle_eq_none_iff _).mp hp a b rfl)
  | _, .lam body, _ => .lam body
  | _, .app f a, h => by
    simp only [ClosedPCFTerm.toOracle_app, pcfStep_app_toOracle_eq_none_iff] at h
    obtain ⟨body, rfl⟩ := isPCFNormalForm_arrow_aux f (isPCFNormalForm_of_pcfStep_eq_none ω f h.2)
    exact False.elim (h.1 body rfl)
  | _, .fix _, h => by simp [pcfStep] at h
  termination_by _ N => pcfTermSize N
  decreasing_by
    all_goals (simp only [pcfTermSize]; omega)

/-- Closed term `N` halts under `pcfStep ω` iff `N` is a canonical normal form `IsPCFNormalForm`. -/
theorem pcfStep_toOracle_eq_none_iff (ω : CantorSpace) {σ : PCFType} (N : ClosedPCFTerm σ) :
    pcfStep ω (ClosedPCFTerm.toOracle N) = none ↔ IsPCFNormalForm N :=
  ⟨isPCFNormalForm_of_pcfStep_eq_none ω N, IsPCFNormalForm.pcfStep_toOracle⟩

/-- Convergence relation $M^\omega \Downarrow N$: `M` reduces in finitely many steps under oracle
`ω` to the closed normal form `N`. -/
def PCFEvalsTo {σ : PCFType} (M : OraclePCFTerm σ) (ω : CantorSpace) (N : ClosedPCFTerm σ) : Prop :=
  ∃ steps : ℕ, pcfRunSteps steps ω M = some (ClosedPCFTerm.toOracle N) ∧
    pcfStep ω (ClosedPCFTerm.toOracle N) = none
lemma pcfEvalsTo_def {σ : PCFType} (M : OraclePCFTerm σ) (ω : CantorSpace) (N : ClosedPCFTerm σ) :
    PCFEvalsTo M ω N ↔ ∃ steps : ℕ, pcfRunSteps steps ω M = some (ClosedPCFTerm.toOracle N) ∧
      pcfStep ω (ClosedPCFTerm.toOracle N) = none := by rfl
lemma pcfEvalsTo_iff_isPCFNormalForm {σ : PCFType} (M : OraclePCFTerm σ) (ω : CantorSpace)
    (N : ClosedPCFTerm σ) :
    PCFEvalsTo M ω N ↔
      IsPCFNormalForm N ∧ ∃ steps : ℕ, pcfRunSteps steps ω M = some (ClosedPCFTerm.toOracle N) := by
  rw [pcfEvalsTo_def, pcfStep_toOracle_eq_none_iff]
  exact ⟨fun ⟨s, hs, hN⟩ ↦ ⟨hN, s, hs⟩, fun ⟨hN, s, hs⟩ ↦ ⟨s, hs, hN⟩⟩

private inductive StepBehavior {σ : PCFType} (M : OraclePCFTerm σ) : Prop
  | halt : (∀ ω, pcfStep ω M = none) → StepBehavior M
  | det (M' : OraclePCFTerm σ) : (∀ ω, pcfStep ω M = some M') → StepBehavior M
  | branch (n : ℕ) (Mt Mf : OraclePCFTerm σ) :
      (∀ ω, pcfStep ω M = some (if ω n then Mt else Mf)) → StepBehavior M
private lemma StepBehavior.ofMap {σ τ : PCFType} {sub : OraclePCFTerm σ} {M : OraclePCFTerm τ}
    (f : OraclePCFTerm σ → OraclePCFTerm τ)
    (hstep : ∀ ω, pcfStep ω M = (pcfStep ω sub).map f) (hsub : StepBehavior sub) :
    StepBehavior M := by
  rcases hsub with h | ⟨sub', h⟩ | ⟨n, st, sf, h⟩
  · exact .halt fun ω ↦ by simp [hstep ω, h ω]
  · exact .det (f sub') fun ω ↦ by simp [hstep ω, h ω]
  · refine .branch n (f st) (f sf) fun ω ↦ ?_; cases hω : ω n <;> simp [hstep ω, h ω, hω]

private lemma stepBehavior_all : ∀ {σ : PCFType} (M : OraclePCFTerm σ), StepBehavior M
  | _, .var _ => .halt fun _ ↦ by simp [pcfStep]
  | _, .zero => .halt fun _ ↦ by simp [pcfStep]
  | _, .succ t => StepBehavior.ofMap PCFTerm.succ (fun _ ↦ by simp [pcfStep]) (stepBehavior_all t)
  | _, .pred t => by
    rcases hnat : isNatLit t with _ | _ | n
    · exact StepBehavior.ofMap PCFTerm.pred (fun ω ↦ by simp [pcfStep, hnat]) (stepBehavior_all t)
    · exact .det .zero fun ω ↦ by simp [pcfStep, hnat]
    · exact .det (pcfNatLit n) fun ω ↦ by simp [pcfStep, hnat]
  | _, .isZero t => by
    rcases hnat : isNatLit t with _ | _ | n
    · exact StepBehavior.ofMap PCFTerm.isZero (fun ω ↦ by simp [pcfStep, hnat]) (stepBehavior_all t)
    · exact .det (.boolLit true) fun ω ↦ by simp [pcfStep, hnat]
    · exact .det (.boolLit false) fun ω ↦ by simp [pcfStep, hnat]
  | _, .boolLit _ => .halt fun _ ↦ by simp [pcfStep]
  | _, .cond c t e => by
    rcases hb : asBoolLit c with _ | _ | _
    · exact StepBehavior.ofMap (fun c' ↦ .cond c' t e)
        (fun ω ↦ by simp [pcfStep, hb]) (stepBehavior_all c)
    · exact .det e fun ω ↦ by simp [pcfStep, hb]
    · exact .det t fun ω ↦ by simp [pcfStep, hb]
  | _, .pair a b => by
    rcases stepBehavior_all a with ha | ⟨a', ha⟩ | ⟨n, at', af', ha⟩
    · exact StepBehavior.ofMap (fun b' ↦ .pair a b') (fun ω ↦ by simp [pcfStep, ha ω])
        (stepBehavior_all b)
    · exact .det (.pair a' b) fun ω ↦ by simp [pcfStep, ha ω]
    · refine .branch n (.pair at' b) (.pair af' b) fun ω ↦ ?_
      cases hω : ω n <;> simp [pcfStep, ha ω, hω]
  | _, .fst p => by
    rcases hp : asPair p with _ | ab
    · exact StepBehavior.ofMap PCFTerm.fst (fun ω ↦ by simp [pcfStep, hp]) (stepBehavior_all p)
    · exact .det ab.1 fun ω ↦ by simp [pcfStep, hp]
  | _, .snd p => by
    rcases hp : asPair p with _ | ab
    · exact StepBehavior.ofMap PCFTerm.snd (fun ω ↦ by simp [pcfStep, hp]) (stepBehavior_all p)
    · exact .det ab.2 fun ω ↦ by simp [pcfStep, hp]
  | _, .lam _ => .halt fun _ ↦ by simp [pcfStep]
  | _, .app (.lam body) a => .det (substTop a body) fun _ ↦ by simp [pcfStep]
  | _, .app (.var .here) a => by
    rcases hnat : isNatLit a with _ | n
    · exact StepBehavior.ofMap (fun a' ↦ .app (.var .here) a')
        (fun ω ↦ by simp [pcfStep, hnat]) (stepBehavior_all a)
    · refine .branch n (.boolLit true) (.boolLit false) fun ω ↦ ?_
      cases hω : ω n <;> simp [pcfStep, hnat, hω]
  | _, .app (.var (.there v)) _ => nomatch v
  | _, .app (.cond c₁ t₁ e₁) a =>
    StepBehavior.ofMap (·.app a) (fun _ ↦ by simp [pcfStep]) (stepBehavior_all (.cond c₁ t₁ e₁))
  | _, .app (.fst p) a =>
    StepBehavior.ofMap (·.app a) (fun _ ↦ by simp [pcfStep]) (stepBehavior_all (.fst p))
  | _, .app (.snd p) a =>
    StepBehavior.ofMap (·.app a) (fun _ ↦ by simp [pcfStep]) (stepBehavior_all (.snd p))
  | _, .app (.app g b) a =>
    StepBehavior.ofMap (·.app a) (fun _ ↦ by simp [pcfStep]) (stepBehavior_all (.app g b))
  | _, .app (.fix g) a =>
    StepBehavior.ofMap (·.app a) (fun _ ↦ by simp [pcfStep]) (stepBehavior_all (.fix g))
  | _, .fix f => .det (.app f (.fix f)) fun _ ↦ by simp [pcfStep]

private lemma measurableSet_pcfRunSteps_eq {σ : PCFType} (steps : ℕ) (M Q : OraclePCFTerm σ) :
    MeasurableSet {ω : CantorSpace | pcfRunSteps steps ω M = some Q} := by
  classical
  induction steps generalizing M with
  | zero => by_cases h : M = Q <;> [subst h; skip] <;> simp [*]
  | succ steps ih =>
    rcases stepBehavior_all M with hhalt | ⟨M', hdet⟩ | ⟨n, Mt, Mf, hbr⟩
    · have hemp : {ω : CantorSpace | pcfRunSteps (steps + 1) ω M = some Q} = ∅ := by
        ext ω; simp [hhalt ω]
      rw [hemp]; exact .empty
    · have heq : {ω : CantorSpace | pcfRunSteps (steps + 1) ω M = some Q} =
          {ω : CantorSpace | pcfRunSteps steps ω M' = some Q} := by ext ω; simp [hdet ω]
      rw [heq]; exact ih M'
    · have heq : {ω : CantorSpace | pcfRunSteps (steps + 1) ω M = some Q} =
          (bitCylinder n true ∩ {ω | pcfRunSteps steps ω Mt = some Q}) ∪
          (bitCylinder n false ∩ {ω | pcfRunSteps steps ω Mf = some Q}) := by
        ext ω; cases hω : ω n <;> simp [hbr ω, hω]
      rw [heq]
      exact ((measurableSet_bitCylinder n true).inter (ih Mt)).union
        ((measurableSet_bitCylinder n false).inter (ih Mf))

/-- For every oracle term `M` and closed term `N`, the convergence set `{ω | PCFEvalsTo M ω N}` is
measurable in Cantor space. -/
theorem measurableSet_pcfConvSet {σ : PCFType} (M : OraclePCFTerm σ) (N : ClosedPCFTerm σ) :
    MeasurableSet {ω : CantorSpace | PCFEvalsTo M ω N} := by
  classical
  by_cases hN : IsPCFNormalForm N
  · have heq : {ω : CantorSpace | PCFEvalsTo M ω N} =
        ⋃ steps : ℕ, {ω : CantorSpace |
          pcfRunSteps steps ω M = some (ClosedPCFTerm.toOracle N)} := by
      ext ω; simp [pcfEvalsTo_iff_isPCFNormalForm, hN]
    rw [heq]
    exact MeasurableSet.iUnion fun steps ↦
      measurableSet_pcfRunSteps_eq steps M (ClosedPCFTerm.toOracle N)
  · have hemp : {ω : CantorSpace | PCFEvalsTo M ω N} = ∅ := by
      ext ω; simp [pcfEvalsTo_iff_isPCFNormalForm, hN]
    rw [hemp]; exact .empty

end PCFLanguage

section Realizability

/-- Positive/implicational `MQPA` formulas used for modified realizability. -/
inductive RFormula : Type
  /-- Random coin-flip predicate `FLIP(t)`. -/
  | flip : Term → RFormula
  /-- Arithmetic equality `t = s`. -/
  | eq : Term → Term → RFormula
  /-- Conjunction `A ∧ B`. -/
  | and : RFormula → RFormula → RFormula
  /-- Implication `A → B`. -/
  | imp : RFormula → RFormula → RFormula
  /-- First-order existential quantification `∃ x. A`. -/
  | exists : ℕ → RFormula → RFormula
  /-- First-order universal quantification `∀ x. A`. -/
  | forall : ℕ → RFormula → RFormula
  /-- Upper-threshold measure quantification `C^{t/s} A`. -/
  | box : Term → Term → RFormula → RFormula
  /-- Strict-lower-threshold measure quantification `D^{t/s} A`. -/
  | dia : Term → Term → RFormula → RFormula
  deriving DecidableEq, Repr, Inhabited

namespace RFormula

/-- Defined negation `¬ A := A → (0 = S(0))`. -/
def neg (A : RFormula) : RFormula := .imp A (.eq .zero (.succ .zero))
lemma neg_def (A : RFormula) : neg A = .imp A (.eq .zero (.succ .zero)) := by rfl

/-- Literal defined disjunction `∃ x. (x = 0 → A) ∧ (x = S(0) → B)` written in the source text. -/
def orLiteral (x : ℕ) (A B : RFormula) : RFormula :=
  .exists x (.and (.imp (.eq (.var x) .zero) A) (.imp (.eq (.var x) (.succ .zero)) B))
lemma orLiteral_def (x : ℕ) (A B : RFormula) :
    orLiteral x A B =
      .exists x (.and (.imp (.eq (.var x) .zero) A) (.imp (.eq (.var x) (.succ .zero)) B)) := by
  rfl

/-- Repaired Kreisel–Troelstra defined disjunction `∃ x. (x = 0 → A) ∧ (¬(x = 0) → B)`. -/
def or (x : ℕ) (A B : RFormula) : RFormula :=
  .exists x (.and (.imp (.eq (.var x) .zero) A) (.imp (neg (.eq (.var x) .zero)) B))
lemma or_def (x : ℕ) (A B : RFormula) :
    or x A B = .exists x (.and (.imp (.eq (.var x) .zero) A) (.imp (neg (.eq (.var x) .zero)) B)) :=
  by rfl

/-- Semantic translation of an `RFormula` into a standard `MQPA` `Formula`. -/
def toFormula : RFormula → Formula
  | .flip t => .flip t | .eq t s => .eq t s | .and A B => .and A.toFormula B.toFormula
  | .imp A B => Formula.imp A.toFormula B.toFormula | .exists x A => .exists x A.toFormula
  | .forall x A => .forall x A.toFormula | .box t s A => .box t s A.toFormula
  | .dia t s A => .dia t s A.toFormula
@[simp] lemma toFormula_flip (t : Term) : (flip t).toFormula = .flip t := by rfl
@[simp] lemma toFormula_eq (t s : Term) : (eq t s).toFormula = .eq t s := by rfl
@[simp] lemma toFormula_and (A B : RFormula) :
    (and A B).toFormula = .and A.toFormula B.toFormula := by rfl
@[simp] lemma toFormula_imp (A B : RFormula) :
    (imp A B).toFormula = Formula.imp A.toFormula B.toFormula := by rfl
@[simp] lemma toFormula_exists (x : ℕ) (A : RFormula) :
    («exists» x A).toFormula = .exists x A.toFormula := by rfl
@[simp] lemma toFormula_forall (x : ℕ) (A : RFormula) :
    («forall» x A).toFormula = .forall x A.toFormula := by rfl
@[simp] lemma toFormula_box (t s : Term) (A : RFormula) :
    (box t s A).toFormula = .box t s A.toFormula := by rfl
@[simp] lemma toFormula_dia (t s : Term) (A : RFormula) :
    (dia t s A).toFormula = .dia t s A.toFormula := by rfl

/-- Free ground variables of an `RFormula`. -/
def freeVars : RFormula → Finset ℕ
  | .flip t => freeVarsTerm t | .eq t s => freeVarsTerm t ∪ freeVarsTerm s
  | .and A B | .imp A B => A.freeVars ∪ B.freeVars
  | .exists x A | .forall x A => A.freeVars.erase x
  | .box t s A | .dia t s A => freeVarsTerm t ∪ freeVarsTerm s ∪ A.freeVars
@[simp] lemma freeVars_flip (t : Term) : (flip t).freeVars = freeVarsTerm t := by rfl
@[simp] lemma freeVars_eq (t s : Term) : (eq t s).freeVars = freeVarsTerm t ∪ freeVarsTerm s := by
  rfl
@[simp] lemma freeVars_and (A B : RFormula) : (and A B).freeVars = A.freeVars ∪ B.freeVars := by rfl
@[simp] lemma freeVars_imp (A B : RFormula) : (imp A B).freeVars = A.freeVars ∪ B.freeVars := by rfl
@[simp] lemma freeVars_exists (x : ℕ) (A : RFormula) :
    («exists» x A).freeVars = A.freeVars.erase x := by rfl
@[simp] lemma freeVars_forall (x : ℕ) (A : RFormula) :
    («forall» x A).freeVars = A.freeVars.erase x := by rfl
@[simp] lemma freeVars_box (t s : Term) (A : RFormula) :
    (box t s A).freeVars = freeVarsTerm t ∪ freeVarsTerm s ∪ A.freeVars := by rfl
@[simp] lemma freeVars_dia (t s : Term) (A : RFormula) :
    (dia t s A).freeVars = freeVarsTerm t ∪ freeVarsTerm s ∪ A.freeVars := by rfl

/-- An `RFormula` is closed if it has no free ground variables. -/
def IsClosed (A : RFormula) : Prop := A.freeVars = ∅
lemma isClosed_iff (A : RFormula) : A.IsClosed ↔ A.freeVars = ∅ := by rfl

end RFormula

@[simp] lemma freeVars_toFormula (A : RFormula) : freeVars A.toFormula = A.freeVars := by
  induction A <;> simp [*]

/-- `RFormula.neg A` is logically equivalent to `Formula.neg A.toFormula`. -/
theorem logEquiv_toFormula_neg (A : RFormula) :
    LogEquiv (RFormula.neg A).toFormula (.neg A.toFormula) := by
  rw [logEquiv_def]; intro ξ; simp [RFormula.neg_def]

/-- Counterexample to `RFormula.orLiteral`: for `A = B = (0 = S(0))`, `(orLiteral 0 A B).toFormula`
evaluates to `Set.univ` (via witness `x = 2`) whereas `Formula.or A.toFormula B.toFormula`
evaluates to `∅`. -/
theorem not_logEquiv_toFormula_orLiteral :
    ¬ LogEquiv (RFormula.orLiteral 0 (.eq .zero (.succ .zero)) (.eq .zero (.succ .zero))).toFormula
        (.or (.eq .zero (.succ .zero)) (.eq .zero (.succ .zero))) := by
  intro heq
  have h0 := (logEquiv_def _ _).mp heq (fun _ ↦ 0)
  have hmem : (fun _ : ℕ ↦ false) ∈ evalFormula (fun _ ↦ 0)
      (RFormula.orLiteral 0 (.eq .zero (.succ .zero)) (.eq .zero (.succ .zero))).toFormula := by
    simp only [RFormula.orLiteral_def, RFormula.toFormula_exists, RFormula.toFormula_and,
      RFormula.toFormula_imp, RFormula.toFormula_eq, evalFormula_exists, evalFormula_and,
      evalFormula_imp, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨2, by simp, by simp⟩
  rw [h0] at hmem; simp at hmem

/-- When `x` is fresh for `A` and `B`, `RFormula.or x A B` is logically equivalent to
`Formula.or A.toFormula B.toFormula`. -/
theorem logEquiv_toFormula_or {x : ℕ} {A B : RFormula}
    (hxA : x ∉ A.freeVars) (hxB : x ∉ B.freeVars) :
    LogEquiv (RFormula.or x A B).toFormula (.or A.toFormula B.toFormula) := by
  rw [logEquiv_def]; intro ξ; ext ω
  simp only [RFormula.or_def, RFormula.neg_def, RFormula.toFormula_exists, RFormula.toFormula_and,
    RFormula.toFormula_imp, RFormula.toFormula_eq, evalFormula_exists, evalFormula_and,
    evalFormula_or, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union, mem_evalFormula_imp_iff]
  have hA_env : ∀ i : ℕ, evalFormula (envUpdate ξ x i) A.toFormula = evalFormula ξ A.toFormula :=
    fun i ↦ evalFormula_congr_env fun z hz ↦ by
      rw [freeVars_toFormula] at hz; exact envUpdate_of_ne _ _ fun hzx ↦ hxA (hzx ▸ hz)
  have hB_env : ∀ i : ℕ, evalFormula (envUpdate ξ x i) B.toFormula = evalFormula ξ B.toFormula :=
    fun i ↦ evalFormula_congr_env fun z hz ↦ by
      rw [freeVars_toFormula] at hz; exact envUpdate_of_ne _ _ fun hzx ↦ hxB (hzx ▸ hz)
  refine ⟨fun ⟨i, hiA, hiB⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi; left; rw [← hA_env 0]; exact hiA (by simp)
    · right; rw [← hB_env i]; exact hiB fun h0 ↦ by simp [hi] at h0
  · rcases h with hA | hB
    · refine ⟨0, fun _ ↦ by rwa [hA_env 0], fun hnot ↦ ?_⟩
      have hf : ω ∈ evalFormula (envUpdate ξ x 0) (.eq .zero (.succ .zero)) := hnot (by simp)
      simp at hf
    · exact ⟨1, fun h0 ↦ by simp at h0, fun _ ↦ by rwa [hB_env 1]⟩

/-- Translate any `MQPA` `Formula` into an `RFormula` by encoding `¬` and `∨` via `RFormula.neg`
and `RFormula.or` with a fresh witness variable. -/
def Formula.toRFormula : Formula → RFormula
  | .flip t => .flip t | .eq t s => .eq t s | .neg F => .neg F.toRFormula
  | .or F G =>
      let A := F.toRFormula; let B := G.toRFormula
      .or ((A.freeVars ∪ B.freeVars).sup id + 1) A B
  | .and F G => .and F.toRFormula G.toRFormula | .exists x F => .exists x F.toRFormula
  | .forall x F => .forall x F.toRFormula | .box t s F => .box t s F.toRFormula
  | .dia t s F => .dia t s F.toRFormula

private lemma freshSup_notMem {S T : Finset ℕ} : (S ∪ T).sup id + 1 ∉ S := fun hx ↦ by
  have hle := Finset.le_sup (f := id) (Finset.mem_union_left T hx); dsimp at hle; omega
private lemma freshSup_notMem_right {S T : Finset ℕ} : (S ∪ T).sup id + 1 ∉ T := fun hx ↦ by
  have hle := Finset.le_sup (f := id) (Finset.mem_union_right S hx); dsimp at hle; omega
private lemma freeVars_or_of_notMem {x : ℕ} {A B : RFormula}
    (hxA : x ∉ A.freeVars) (hxB : x ∉ B.freeVars) :
    (RFormula.or x A B).freeVars = A.freeVars ∪ B.freeVars := by
  ext y
  simp only [RFormula.or_def, RFormula.neg_def, RFormula.freeVars_exists, RFormula.freeVars_and,
    RFormula.freeVars_imp, RFormula.freeVars_eq, freeVarsTerm_var, freeVarsTerm_zero,
    freeVarsTerm_succ, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false]
  refine ⟨by tauto, ?_⟩
  rintro (hyA | hyB)
  · exact ⟨fun hxy ↦ hxA (hxy ▸ hyA), by tauto⟩
  · exact ⟨fun hxy ↦ hxB (hxy ▸ hyB), by tauto⟩

/-- `Formula.toRFormula` preserves the set of free ground variables. -/
@[simp] theorem freeVars_toRFormula (F : Formula) : F.toRFormula.freeVars = freeVars F := by
  induction F with
  | flip _ | eq _ _ => simp [Formula.toRFormula]
  | neg _ ih => simp [Formula.toRFormula, RFormula.neg_def, ih]
  | or _ _ ihF ihG =>
    dsimp only [Formula.toRFormula]
    rw [freeVars_or_of_notMem freshSup_notMem freshSup_notMem_right, ihF, ihG, freeVars_or]
  | and _ _ ihF ihG => simp [Formula.toRFormula, ihF, ihG]
  | «exists» _ _ ih | «forall» _ _ ih | box _ _ _ ih | dia _ _ _ ih =>
    simp [Formula.toRFormula, ih]

/-- Semantic preservation of `Formula.toRFormula` under `RFormula.toFormula`. -/
@[simp] theorem evalFormula_toFormula_toRFormula (F : Formula) (ξ : Env) :
    evalFormula ξ F.toRFormula.toFormula = evalFormula ξ F := by
  induction F generalizing ξ with
  | flip _ | eq _ _ => simp [Formula.toRFormula]
  | neg F ih =>
    rw [Formula.toRFormula, (logEquiv_def _ _).mp (logEquiv_toFormula_neg F.toRFormula) ξ,
      evalFormula_neg, ih, evalFormula_neg]
  | or _ _ ihF ihG =>
    dsimp only [Formula.toRFormula]
    rw [(logEquiv_def _ _).mp (logEquiv_toFormula_or freshSup_notMem freshSup_notMem_right) ξ,
      evalFormula_or, ihF, ihG, evalFormula_or]
  | and _ _ ihF ihG => simp [Formula.toRFormula, ihF, ihG]
  | «exists» _ _ ih | «forall» _ _ ih => simp [Formula.toRFormula, ih]
  | box _ _ _ ih => simp [Formula.toRFormula, evalFormula_box, ih]
  | dia _ _ _ ih => simp [Formula.toRFormula, evalFormula_dia, ih]

/-- Every `MQPA` `Formula` is logically equivalent to `(F.toRFormula).toFormula`. -/
theorem logEquiv_toFormula_toRFormula (F : Formula) : LogEquiv F.toRFormula.toFormula F := by
  rw [logEquiv_def]; exact evalFormula_toFormula_toRFormula F

namespace RFormula

/-- Connective/quantifier depth of an `RFormula`, invariant under term substitution. -/
def depth : RFormula → ℕ
  | .flip _ | .eq _ _ => 0
  | .and A B | .imp A B => max A.depth B.depth + 1
  | .exists _ A | .forall _ A | .box _ _ A | .dia _ _ A => A.depth + 1

/-- Substitute `u : Term` for free occurrences of `x : ℕ` in an `RFormula`. -/
def subst (x : ℕ) (u : Term) : RFormula → RFormula
  | .flip t => .flip (substTerm x u t) | .eq t s => .eq (substTerm x u t) (substTerm x u s)
  | .and A B => .and (A.subst x u) (B.subst x u) | .imp A B => .imp (A.subst x u) (B.subst x u)
  | .exists y A => if y = x then .exists y A else .exists y (A.subst x u)
  | .forall y A => if y = x then .forall y A else .forall y (A.subst x u)
  | .box t s A => .box (substTerm x u t) (substTerm x u s) (A.subst x u)
  | .dia t s A => .dia (substTerm x u t) (substTerm x u s) (A.subst x u)
@[simp] lemma subst_flip (x : ℕ) (u t : Term) : (flip t).subst x u = .flip (substTerm x u t) := by
  rfl
@[simp] lemma subst_eq (x : ℕ) (u t s : Term) :
    (eq t s).subst x u = .eq (substTerm x u t) (substTerm x u s) := by rfl
@[simp] lemma subst_and (x : ℕ) (u : Term) (A B : RFormula) :
    (and A B).subst x u = .and (A.subst x u) (B.subst x u) := by rfl
@[simp] lemma subst_imp (x : ℕ) (u : Term) (A B : RFormula) :
    (imp A B).subst x u = .imp (A.subst x u) (B.subst x u) := by rfl
@[simp] lemma subst_exists (x y : ℕ) (u : Term) (A : RFormula) :
    («exists» y A).subst x u = if y = x then .exists y A else .exists y (A.subst x u) := by rfl
@[simp] lemma subst_forall (x y : ℕ) (u : Term) (A : RFormula) :
    («forall» y A).subst x u = if y = x then .forall y A else .forall y (A.subst x u) := by rfl
@[simp] lemma subst_box (x : ℕ) (u t s : Term) (A : RFormula) :
    (box t s A).subst x u = .box (substTerm x u t) (substTerm x u s) (A.subst x u) := by rfl
@[simp] lemma subst_dia (x : ℕ) (u t s : Term) (A : RFormula) :
    (dia t s A).subst x u = .dia (substTerm x u t) (substTerm x u s) (A.subst x u) := by rfl
@[simp] lemma depth_subst (x : ℕ) (u : Term) (A : RFormula) : (A.subst x u).depth = A.depth := by
  induction A with
  | flip _ | eq _ _ => rfl
  | and _ _ ihA ihB | imp _ _ ihA ihB => simp [depth, ihA, ihB]
  | «exists» _ _ ih => simp only [subst_exists]; split_ifs <;> simp [depth, ih]
  | «forall» _ _ ih => simp only [subst_forall]; split_ifs <;> simp [depth, ih]
  | box _ _ _ ih | dia _ _ _ ih => simp [depth, ih]

/-- Term substitution commutes with `RFormula.toFormula`. -/
@[simp] theorem toFormula_subst (x : ℕ) (u : Term) (A : RFormula) :
    (A.subst x u).toFormula = substFormula x u A.toFormula := by
  induction A with
  | flip _ | eq _ _ => simp
  | and _ _ ihA ihB => simp [ihA, ihB]
  | imp _ _ ihA ihB => simp [Formula.imp_def, ihA, ihB]
  | «exists» _ _ ih =>
    simp only [subst_exists, toFormula_exists, substFormula_exists]; split_ifs <;> simp [ih]
  | «forall» _ _ ih =>
    simp only [subst_forall, toFormula_forall, substFormula_forall]; split_ifs <;> simp [ih]
  | box _ _ _ ih | dia _ _ _ ih => simp [ih]

/-- Substituting a closed term `u` removes `x` from `RFormula.freeVars`. -/
theorem freeVars_subst_of_closed {x : ℕ} {u : Term} (hu : freeVarsTerm u = ∅) (A : RFormula) :
    (A.subst x u).freeVars = A.freeVars.erase x := by
  rw [← freeVars_toFormula, toFormula_subst, freeVars_substFormula_of_closed hu, freeVars_toFormula]

end RFormula

@[simp] lemma substTerm_numeral (x : ℕ) (u : Term) (n : ℕ) :
    substTerm x u (numeral n) = numeral n := by
  induction n with | zero => simp | succ _ ih => simp [ih]

/-- PCF type $A^*$ of modified realizers associated with an `RFormula` $A$. -/
abbrev realizerType : RFormula → PCFType
  | .flip _ => .nat | .eq _ _ => .bool | .and A B => .prod (realizerType A) (realizerType B)
  | .imp A B => .arrow (realizerType A) (realizerType B)
  | .exists _ A => .prod .nat (realizerType A) | .forall _ A => .arrow .nat (realizerType A)
  | .box _ _ A | .dia _ _ A => .arrow oracleType (realizerType A)

@[simp] lemma realizerType_subst (x : ℕ) (u : Term) (A : RFormula) :
    realizerType (A.subst x u) = realizerType A := by
  induction A with
  | flip _ | eq _ _ => rfl
  | and _ _ ihA ihB | imp _ _ ihA ihB => simp [realizerType, ihA, ihB]
  | «exists» _ _ ih => simp only [RFormula.subst_exists]; split_ifs <;> simp [realizerType, ih]
  | «forall» _ _ ih => simp only [RFormula.subst_forall]; split_ifs <;> simp [realizerType, ih]
  | box _ _ _ ih | dia _ _ _ ih => simp [realizerType, ih]

/-- Modified realizability relation $M, \omega \Vdash A$ on `RFormula`. -/
noncomputable def Realizes : ∀ (A : RFormula), OraclePCFTerm (realizerType A) → CantorSpace → Prop
  | .flip t, _, ω => ω (evalTerm (fun _ ↦ 0) t) = true
  | .eq t s, _, _ => evalTerm (fun _ ↦ 0) t = evalTerm (fun _ ↦ 0) s
  | .and A₁ A₂, M, ω => Realizes A₁ (.fst M) ω ∧ Realizes A₂ (.snd M) ω
  | .imp A₁ A₂, M, ω => ω ∈ evalFormula (fun _ ↦ 0) (RFormula.imp A₁ A₂).toFormula ∧
      ∀ P : OraclePCFTerm (realizerType A₁), Realizes A₁ P ω → Realizes A₂ (.app M P) ω
  | .exists x B, M, ω => ∃ k : ℕ, PCFEvalsTo (.fst M) ω (pcfNatLit k) ∧
      Realizes (B.subst x (numeral k))
        ((PCFTerm.snd M).castType (realizerType_subst x (numeral k) B).symm) ω
  | .forall x B, M, ω => ∀ k : ℕ, Realizes (B.subst x (numeral k))
      ((PCFTerm.app M (pcfNatLit k)).castType (realizerType_subst x (numeral k) B).symm) ω
  | .box t s B, M, _ => 0 < evalTerm (fun _ ↦ 0) s ∧
      (evalTerm (fun _ ↦ 0) t : ℝ) / (evalTerm (fun _ ↦ 0) s : ℝ) ≤
        Computability.fairCoinMeasure.real {ω' | Realizes B (.app M oracleVar) ω'}
  | .dia t s B, M, ω => ω ∈ evalFormula (fun _ ↦ 0) (RFormula.dia t s B).toFormula ∧
      (evalTerm (fun _ ↦ 0) s = 0 ∨
        Computability.fairCoinMeasure.real {ω' | Realizes B (.app M oracleVar) ω'} <
          (evalTerm (fun _ ↦ 0) t : ℝ) / (evalTerm (fun _ ↦ 0) s : ℝ))
  termination_by A => A.depth
  decreasing_by all_goals simp_wf; simp [RFormula.depth]

@[simp] lemma realizes_flip (t : Term) (M : OraclePCFTerm (realizerType (.flip t)))
    (ω : CantorSpace) : Realizes (.flip t) M ω ↔ ω (evalTerm (fun _ ↦ 0) t) = true := by
  rw [Realizes]
@[simp] lemma realizes_eq (t s : Term) (M : OraclePCFTerm (realizerType (.eq t s)))
    (ω : CantorSpace) :
    Realizes (.eq t s) M ω ↔ evalTerm (fun _ ↦ 0) t = evalTerm (fun _ ↦ 0) s := by rw [Realizes]
@[simp] lemma realizes_and (A₁ A₂ : RFormula) (M : OraclePCFTerm (realizerType (.and A₁ A₂)))
    (ω : CantorSpace) :
    Realizes (.and A₁ A₂) M ω ↔ Realizes A₁ (.fst M) ω ∧ Realizes A₂ (.snd M) ω := by rw [Realizes]
@[simp] lemma realizes_imp (A₁ A₂ : RFormula) (M : OraclePCFTerm (realizerType (.imp A₁ A₂)))
    (ω : CantorSpace) :
    Realizes (.imp A₁ A₂) M ω ↔ ω ∈ evalFormula (fun _ ↦ 0) (RFormula.imp A₁ A₂).toFormula ∧
      ∀ P : OraclePCFTerm (realizerType A₁), Realizes A₁ P ω → Realizes A₂ (.app M P) ω := by
  rw [Realizes]
@[simp] lemma realizes_exists (x : ℕ) (B : RFormula)
    (M : OraclePCFTerm (realizerType (.exists x B))) (ω : CantorSpace) :
    Realizes (.exists x B) M ω ↔ ∃ k : ℕ, PCFEvalsTo (.fst M) ω (pcfNatLit k) ∧
      Realizes (B.subst x (numeral k))
        ((PCFTerm.snd M).castType (realizerType_subst x (numeral k) B).symm) ω := by rw [Realizes]
@[simp] lemma realizes_forall (x : ℕ) (B : RFormula)
    (M : OraclePCFTerm (realizerType (.forall x B))) (ω : CantorSpace) :
    Realizes (.forall x B) M ω ↔ ∀ k : ℕ, Realizes (B.subst x (numeral k))
      ((PCFTerm.app M (pcfNatLit k)).castType (realizerType_subst x (numeral k) B).symm) ω := by
  rw [Realizes]
@[simp] lemma realizes_box (t s : Term) (B : RFormula)
    (M : OraclePCFTerm (realizerType (.box t s B))) (ω : CantorSpace) :
    Realizes (.box t s B) M ω ↔ 0 < evalTerm (fun _ ↦ 0) s ∧
      (evalTerm (fun _ ↦ 0) t : ℝ) / (evalTerm (fun _ ↦ 0) s : ℝ) ≤
        Computability.fairCoinMeasure.real {ω' | Realizes B (.app M oracleVar) ω'} := by
  rw [Realizes]
@[simp] lemma realizes_dia (t s : Term) (B : RFormula)
    (M : OraclePCFTerm (realizerType (.dia t s B))) (ω : CantorSpace) :
    Realizes (.dia t s B) M ω ↔ ω ∈ evalFormula (fun _ ↦ 0) (RFormula.dia t s B).toFormula ∧
      (evalTerm (fun _ ↦ 0) s = 0 ∨
        Computability.fairCoinMeasure.real {ω' | Realizes B (.app M oracleVar) ω'} <
          (evalTerm (fun _ ↦ 0) t : ℝ) / (evalTerm (fun _ ↦ 0) s : ℝ)) := by rw [Realizes]

private lemma realizes_congr_formula {A B : RFormula} (h : A = B)
    (M : OraclePCFTerm (realizerType A)) (ω : CantorSpace) :
    Realizes A M ω ↔ Realizes B (M.castType (congrArg realizerType h)) ω := by subst h; rfl

/-- Counterexample showing `RFormula.orLiteral 0 bot bot` is even realized by choosing `k = 2`. -/
theorem realizes_orLiteral_bot (ω : CantorSpace) :
    ∃ M : ClosedPCFTerm (realizerType
        (RFormula.orLiteral 0 (.eq .zero (.succ .zero)) (.eq .zero (.succ .zero)))),
      Realizes (RFormula.orLiteral 0 (.eq .zero (.succ .zero)) (.eq .zero (.succ .zero)))
        (ClosedPCFTerm.toOracle M) ω := by
  let B : RFormula := .eq .zero (.succ .zero)
  have hdef := RFormula.orLiteral_def 0 B B
  let M0 : ClosedPCFTerm (.prod .nat (.prod (.arrow .bool .bool) (.arrow .bool .bool))) :=
    .pair (pcfNatLit 2) (.pair (.lam (.boolLit false)) (.lam (.boolLit false)))
  have hty : PCFType.prod .nat (.prod (.arrow .bool .bool) (.arrow .bool .bool)) =
      realizerType (RFormula.orLiteral 0 B B) := by rw [hdef]
  refine ⟨M0.castType hty, ?_⟩
  rw [realizes_congr_formula hdef, ClosedPCFTerm.toOracle_castType, PCFTerm.castType_trans,
    PCFTerm.castType_self, realizes_exists]
  have hsub : ((RFormula.and (.imp (.eq (.var 0) .zero) B)
        (.imp (.eq (.var 0) (.succ .zero)) B)).subst 0 (numeral 2)) =
      RFormula.and (.imp (.eq (numeral 2) .zero) B) (.imp (.eq (numeral 2) (.succ .zero)) B) := by
    simp [B]
  refine ⟨2, ?_, ?_⟩
  · rw [pcfEvalsTo_iff_isPCFNormalForm]
    exact ⟨isPCFNormalForm_pcfNatLit 2, 1, by simp [M0, pcfStep, asPair]⟩
  · rw [realizes_congr_formula hsub]; simp [B]

private lemma measurableSet_const (P : Prop) : MeasurableSet {_ω : CantorSpace | P} := by
  classical
  by_cases h : P
  · have heq : {_ω : CantorSpace | P} = Set.univ := by ext; simp [h]
    rw [heq]; exact .univ
  · have heq : {_ω : CantorSpace | P} = ∅ := by ext; simp [h]
    rw [heq]; exact .empty

/-- For every `RFormula` `A` and term `M`, the realizability set `{ω | Realizes A M ω}` is
measurable in Cantor space. -/
theorem measurableSet_realizeSet (A : RFormula) (M : OraclePCFTerm (realizerType A)) :
    MeasurableSet {ω : CantorSpace | Realizes A M ω} := by
  suffices ∀ (n : ℕ) (A : RFormula), A.depth = n →
      ∀ M : OraclePCFTerm (realizerType A), MeasurableSet {ω : CantorSpace | Realizes A M ω} from
    this A.depth A rfl M
  intro n; refine Nat.strong_induction_on n fun n ih A hn M ↦ ?_; subst hn
  cases A with
  | flip t =>
    have heq : {ω : CantorSpace | Realizes (.flip t) M ω} = flipSet (evalTerm (fun _ ↦ 0) t) := by
      ext ω; simp
    rw [heq]; exact measurableSet_flipSet _
  | eq _ _ => simp only [realizes_eq]; exact measurableSet_const _
  | and A₁ A₂ =>
    have heq : {ω : CantorSpace | Realizes (.and A₁ A₂) M ω} =
        {ω | Realizes A₁ (.fst M) ω} ∩ {ω | Realizes A₂ (.snd M) ω} := by ext ω; simp
    rw [heq]
    exact (ih A₁.depth (by simp [RFormula.depth]) A₁ rfl (.fst M)).inter
      (ih A₂.depth (by simp [RFormula.depth]) A₂ rfl (.snd M))
  | imp A₁ A₂ =>
    have heq : {ω : CantorSpace | Realizes (.imp A₁ A₂) M ω} =
        evalFormula (fun _ ↦ 0) (RFormula.imp A₁ A₂).toFormula ∩
          ⋂ P : OraclePCFTerm (realizerType A₁),
            ({ω | Realizes A₁ P ω}ᶜ ∪ {ω | Realizes A₂ (.app M P) ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, realizes_imp, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
    rw [heq]
    exact (measurableSet_evalFormula _ _).inter (MeasurableSet.iInter fun P ↦
      (ih A₁.depth (by simp [RFormula.depth]) A₁ rfl P).compl.union
        (ih A₂.depth (by simp [RFormula.depth]) A₂ rfl (.app M P)))
  | «exists» x B =>
    have heq : {ω : CantorSpace | Realizes (.exists x B) M ω} =
        ⋃ k : ℕ, ({ω | PCFEvalsTo (.fst M) ω (pcfNatLit k)} ∩
          {ω | Realizes (B.subst x (numeral k))
            ((PCFTerm.snd M).castType (realizerType_subst x (numeral k) B).symm) ω}) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (measurableSet_pcfConvSet (.fst M) (pcfNatLit k)).inter
        (ih B.depth (by simp [RFormula.depth]) (B.subst x (numeral k)) (by simp) _)
  | «forall» x B =>
    have heq : {ω : CantorSpace | Realizes (.forall x B) M ω} =
        ⋂ k : ℕ, {ω | Realizes (B.subst x (numeral k))
          ((PCFTerm.app M (pcfNatLit k)).castType
            (realizerType_subst x (numeral k) B).symm) ω} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      ih B.depth (by simp [RFormula.depth]) (B.subst x (numeral k)) (by simp) _
  | box _ _ _ => simp only [realizes_box]; exact measurableSet_const _
  | dia t s B =>
    have heq : {ω : CantorSpace | Realizes (.dia t s B) M ω} =
        evalFormula (fun _ ↦ 0) (RFormula.dia t s B).toFormula ∩
          {_ω | evalTerm (fun _ ↦ 0) s = 0 ∨
            Computability.fairCoinMeasure.real {ω' | Realizes B (.app M oracleVar) ω'} <
              (evalTerm (fun _ ↦ 0) t : ℝ) / (evalTerm (fun _ ↦ 0) s : ℝ)} := by
      ext ω; simp [realizes_dia]
    rw [heq]; exact (measurableSet_evalFormula _ _).inter (measurableSet_const _)

/-- Soundness of modified realizability: for every closed `RFormula` `A`, if `Realizes A M ω`
holds, then `ω ∈ ⟦A⟧`. -/
theorem soundness_realizability {A : RFormula} (hA : A.IsClosed)
    {M : OraclePCFTerm (realizerType A)} {ω : CantorSpace} (hM : Realizes A M ω) :
    ω ∈ evalFormula (fun _ ↦ 0) A.toFormula := by
  suffices ∀ (n : ℕ) (A : RFormula), A.depth = n → A.IsClosed →
      ∀ (M : OraclePCFTerm (realizerType A)) (ω : CantorSpace),
        Realizes A M ω → ω ∈ evalFormula (fun _ ↦ 0) A.toFormula from
    this A.depth A rfl hA M ω hM
  intro n; refine Nat.strong_induction_on n fun n ih A hn hclosed M ω hM ↦ ?_; subst hn
  cases A with
  | flip t => rw [realizes_flip] at hM; simpa using hM
  | eq t s => rw [realizes_eq] at hM; simp [hM]
  | and A₁ A₂ =>
    simp only [RFormula.isClosed_iff, RFormula.freeVars_and, Finset.union_eq_empty] at hclosed
    rw [realizes_and] at hM; rw [RFormula.toFormula_and, evalFormula_and]
    exact ⟨ih A₁.depth (by simp [RFormula.depth]) A₁ rfl hclosed.1 (.fst M) ω hM.1,
      ih A₂.depth (by simp [RFormula.depth]) A₂ rfl hclosed.2 (.snd M) ω hM.2⟩
  | imp _ _ => rw [realizes_imp] at hM; exact hM.1
  | «exists» x B =>
    simp only [RFormula.isClosed_iff, RFormula.freeVars_exists] at hclosed
    rw [realizes_exists] at hM; obtain ⟨k, _, hBk⟩ := hM
    have hBk_closed : (B.subst x (numeral k)).IsClosed := by
      rwa [RFormula.isClosed_iff, RFormula.freeVars_subst_of_closed (freeVarsTerm_numeral k)]
    have hmem := ih B.depth (by simp [RFormula.depth]) (B.subst x (numeral k)) (by simp)
      hBk_closed _ ω hBk
    rw [RFormula.toFormula_subst, evalFormula_subst_numeral] at hmem
    rw [RFormula.toFormula_exists, evalFormula_exists]; exact Set.mem_iUnion.mpr ⟨k, hmem⟩
  | «forall» x B =>
    simp only [RFormula.isClosed_iff, RFormula.freeVars_forall] at hclosed
    rw [realizes_forall] at hM; rw [RFormula.toFormula_forall, evalFormula_forall]
    refine Set.mem_iInter.mpr fun k ↦ ?_
    have hBk_closed : (B.subst x (numeral k)).IsClosed := by
      rwa [RFormula.isClosed_iff, RFormula.freeVars_subst_of_closed (freeVarsTerm_numeral k)]
    have hmem := ih B.depth (by simp [RFormula.depth]) (B.subst x (numeral k)) (by simp)
      hBk_closed _ ω (hM k)
    rwa [RFormula.toFormula_subst, evalFormula_subst_numeral] at hmem
  | box t s B =>
    simp only [RFormula.isClosed_iff, RFormula.freeVars_box, Finset.union_eq_empty] at hclosed
    rw [realizes_box] at hM; obtain ⟨hs, hle⟩ := hM
    have hsub : {ω' | Realizes B (.app M oracleVar) ω'} ⊆ evalFormula (fun _ ↦ 0) B.toFormula :=
      fun ω' hω' ↦ ih B.depth (by simp [RFormula.depth]) B rfl hclosed.2 (.app M oracleVar) ω' hω'
    have hmono := MeasureTheory.measureReal_mono (μ := Computability.fairCoinMeasure) hsub
    have hbox := (evalFormula_box_eq_univ_iff _ t s _).mpr ⟨hs, hle.trans hmono⟩
    rw [RFormula.toFormula_box, hbox]; exact Set.mem_univ ω
  | dia _ _ _ => rw [realizes_dia] at hM; exact hM.1

/-- Closed-program soundness corollary: if a closed PCF term `M` realizes a closed formula `A` at
oracle `ω`, then `ω ∈ ⟦A⟧`. -/
theorem soundness_realizability_closed {A : RFormula} (hA : A.IsClosed)
    {M : ClosedPCFTerm (realizerType A)} {ω : CantorSpace}
    (hM : Realizes A (ClosedPCFTerm.toOracle M) ω) : ω ∈ evalFormula (fun _ ↦ 0) A.toFormula :=
  soundness_realizability hA hM

/-- Closed-formula validity corollary: if `A` is closed, `⟦A⟧` is `Set.univ` or `∅`, and `A` has
some realizer at some oracle, then `A.toFormula` is valid in `MQPA`. -/
theorem valid_of_realizes_closed {A : RFormula} (hA : A.IsClosed)
    (hdich : evalFormula (fun _ ↦ 0) A.toFormula = Set.univ ∨
      evalFormula (fun _ ↦ 0) A.toFormula = ∅)
    {M : OraclePCFTerm (realizerType A)} {ω : CantorSpace} (hM : Realizes A M ω) :
    Valid A.toFormula := by
  have hmem := soundness_realizability hA hM
  have huniv : evalFormula (fun _ ↦ 0) A.toFormula = Set.univ :=
    hdich.resolve_right fun hemp ↦ by rw [hemp] at hmem; exact hmem
  have hclosedF : IsClosedFormula A.toFormula := by rwa [isClosedFormula_def, freeVars_toFormula]
  rw [valid_def]; intro ξ; rw [evalFormula_of_isClosed hclosedF ξ (fun _ ↦ 0), huniv]

end Realizability

section Examples

/-- Positive `RFormula` version of Example 1: `C^{1/1} ∃ x. FLIP(x)`. -/
def example1RFormula : RFormula := .box (numeral 1) (numeral 1) (.exists 0 (.flip (.var 0)))

private def example1StepFn {Γ : List PCFType} (oVar : PCFVar Γ oracleType) :
    PCFTerm Γ (.arrow (.arrow .nat (.prod .nat .nat)) (.arrow .nat (.prod .nat .nat))) :=
  .lam (.lam (.cond (.app (.var (.there (.there oVar))) (.var .here))
    (.pair (.var .here) (.var .here)) (.app (.var (.there .here)) (.succ (.var .here)))))

/-- Closed PCF realizer `λ o. fix (λ f x. cond (o x) ⟨x, x⟩ (f (succ x))) 0` for
`example1RFormula`. -/
def example1Realizer : ClosedPCFTerm (realizerType example1RFormula) :=
  (.lam (.app (.fix (example1StepFn .here)) .zero) :
    ClosedPCFTerm (.arrow oracleType (.prod .nat .nat))).castType (by dsimp [example1RFormula])

private def ex1Loop (j : ℕ) : OraclePCFTerm (.prod .nat .nat) :=
  .app (.fix (example1StepFn .here)) (pcfNatLit j)
private lemma ex1Loop_step3 (ω : CantorSpace) (j : ℕ) :
    pcfRunSteps 3 ω (.fst (ex1Loop j)) =
      some (.fst (.cond (.app (.var .here) (pcfNatLit j))
        (.pair (pcfNatLit j) (pcfNatLit j)) (ex1Loop (j + 1)))) := by
  simp [pcfRunSteps, Option.bind, ex1Loop, example1StepFn, pcfStep, asPair, substTop,
    substTopSub, PCFTerm.subst, liftSub, PCFTerm.rename, liftRen]
private lemma ex1Loop_step_false (ω : CantorSpace) (j : ℕ) (hω : ω j = false) :
    pcfRunSteps 5 ω (.fst (ex1Loop j)) = some (.fst (ex1Loop (j + 1))) := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, pcfRunSteps_add, ex1Loop_step3]
  simp [Option.bind, pcfRunSteps, pcfStep, asPair, asBoolLit, isNatLit_pcfNatLit, hω]
private lemma ex1Loop_step_true (ω : CantorSpace) (j : ℕ) (hω : ω j = true) :
    pcfRunSteps 6 ω (.fst (ex1Loop j)) = some (pcfNatLit j) := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pcfRunSteps_add, ex1Loop_step3]
  simp [Option.bind, pcfRunSteps, pcfStep, asPair, asBoolLit, isNatLit_pcfNatLit, hω]
private lemma ex1Loop_evals (ω : CantorSpace) :
    ∀ (m j : ℕ), (∀ i < m, ω (j + i) = false) → ω (j + m) = true →
      pcfRunSteps (5 * m + 6) ω (.fst (ex1Loop j)) = some (pcfNatLit (j + m))
  | 0, j, _, htrue => by simpa using ex1Loop_step_true ω j (by simpa using htrue)
  | m + 1, j, hfalse, htrue => by
    have h0 : ω j = false := by simpa using hfalse 0 (Nat.zero_lt_succ m)
    rw [show 5 * (m + 1) + 6 = 5 + (5 * m + 6) by omega, pcfRunSteps_add, ex1Loop_step_false ω j h0]
    have hrec := ex1Loop_evals ω m (j + 1)
      (fun i hi ↦ by rw [show j + 1 + i = j + (i + 1) by omega]; exact hfalse (i + 1) (by omega))
      (by rw [show j + 1 + m = j + (m + 1) by omega]; exact htrue)
    rw [show j + 1 + m = j + (m + 1) by omega] at hrec; simpa [Option.bind] using hrec

/-- `example1Realizer` realizes `example1RFormula` (`C^{1/1} ∃ x. FLIP(x)`) at every oracle `ω`. -/
theorem realizes_example1 (ω : CantorSpace) :
    Realizes example1RFormula (ClosedPCFTerm.toOracle example1Realizer) ω := by
  classical
  have hdef : example1RFormula = .box (numeral 1) (numeral 1) (.exists 0 (.flip (.var 0))) := by rfl
  rw [realizes_congr_formula hdef]
  have h1 : ∀ ω' : CantorSpace,
      pcfStep ω' (.fst (.app ((ClosedPCFTerm.toOracle example1Realizer).castType
        (congrArg realizerType hdef)) oracleVar)) = some (.fst (ex1Loop 0)) := fun ω' ↦ by
    simp [example1Realizer, example1StepFn, PCFTerm.castType, ClosedPCFTerm.toOracle,
      oracleVar, pcfStep, asPair, substTop, substTopSub, PCFTerm.subst, liftSub, PCFTerm.rename,
      liftRen, ex1Loop]
  generalize (ClosedPCFTerm.toOracle example1Realizer).castType (congrArg realizerType hdef) = P
    at h1 ⊢
  rw [realizes_box]; refine ⟨by simp, ?_⟩
  have hsub : (⋃ i : ℕ, flipSet i) ⊆
      {ω' | Realizes (.exists 0 (.flip (.var 0))) (.app P oracleVar) ω'} := by
    intro ω' hω'
    rw [Set.mem_iUnion] at hω'; simp only [mem_flipSet_iff] at hω'
    let k := Nat.find hω'
    have hk : ω' k = true := Nat.find_spec hω'
    have hmin : ∀ i < k, ω' i = false := fun i hi ↦ Bool.eq_false_iff.mpr (Nat.find_min hω' hi)
    have hfl : (RFormula.flip (.var 0)).subst 0 (numeral k) = .flip (numeral k) := by simp
    rw [Set.mem_ofPred_eq, realizes_exists]; refine ⟨k, ?_, ?_⟩
    · rw [pcfEvalsTo_iff_isPCFNormalForm]
      refine ⟨isPCFNormalForm_pcfNatLit k, 1 + (5 * k + 6), ?_⟩
      rw [pcfRunSteps_add, pcfRunSteps_succ, h1 ω', ClosedPCFTerm.toOracle_pcfNatLit]
      simpa [Option.bind] using ex1Loop_evals ω' k 0 (by simpa using hmin) (by simpa using hk)
    · rw [realizes_congr_formula hfl]; simp [hk]
  have hmono := MeasureTheory.measureReal_mono (μ := Computability.fairCoinMeasure) hsub
  have hunion : (⋃ i : ℕ, flipSet i) ∪ {(fun _ : ℕ ↦ false)} = Set.univ := by
    ext ω'; simp only [Set.mem_union, Set.mem_iUnion, mem_flipSet_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    by_cases hall : ∀ i : ℕ, ω' i = false
    · exact Or.inr (funext hall)
    · push Not at hall; obtain ⟨i, hi⟩ := hall; exact Or.inl ⟨i, Bool.eq_true_of_not_eq_false hi⟩
  have hmeas1 : (1 : ENNReal) ≤ Computability.fairCoinMeasure (⋃ i : ℕ, flipSet i) := by
    have hle := MeasureTheory.measure_union_le (μ := Computability.fairCoinMeasure)
      (⋃ i : ℕ, flipSet i) {(fun _ : ℕ ↦ false)}
    rwa [hunion, Computability.fairCoinMeasure_univ, Computability.fairCoinMeasure_singleton,
      add_zero] at hle
  have hreal1 : (1 : ℝ) ≤ Computability.fairCoinMeasure.real (⋃ i : ℕ, flipSet i) := by
    rw [MeasureTheory.measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hmeas1
  simpa using hreal1.trans hmono

/-- `example1RFormula.toFormula` is logically equivalent to `example1Formula`. -/
theorem logEquiv_toFormula_example1RFormula :
    LogEquiv example1RFormula.toFormula example1Formula := by
  have hclosed : example1RFormula.IsClosed := by simp [RFormula.isClosed_iff, example1RFormula]
  have huniv : evalFormula (fun _ ↦ 0) example1RFormula.toFormula = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ soundness_realizability hclosed (realizes_example1 ω)
  have hclosedF : IsClosedFormula example1RFormula.toFormula := by
    rwa [isClosedFormula_def, freeVars_toFormula]
  rw [logEquiv_def]; intro ξ
  rw [evalFormula_of_isClosed hclosedF ξ (fun _ ↦ 0), huniv, (valid_def _).mp valid_example1 ξ]

/-- Order comparison `t ≤ s` in `RFormula` (`∃ w. t + w = s`). -/
def leRFormula (t s : Term) (w : ℕ) : RFormula := .exists w (.eq (.add t (.var w)) s)
@[simp] lemma toFormula_leRFormula (t s : Term) (w : ℕ) :
    (leRFormula t s w).toFormula = Formula.leTerm t s w := by simp [leRFormula, Formula.leTerm_def]
@[simp] lemma freeVars_leRFormula (t s : Term) (w : ℕ) :
    (leRFormula t s w).freeVars = (freeVarsTerm t ∪ freeVarsTerm s).erase w := by
  rw [← freeVars_toFormula, toFormula_leRFormula, freeVars_leTerm]

/-- Strict order comparison `t < s` in `RFormula` (`∃ w. t + S(w) = s`). -/
def ltRFormula (t s : Term) (w : ℕ) : RFormula := .exists w (.eq (.add t (.succ (.var w))) s)
@[simp] lemma toFormula_ltRFormula (t s : Term) (w : ℕ) :
    (ltRFormula t s w).toFormula = Formula.ltTerm t s w := by simp [ltRFormula, Formula.ltTerm_def]
@[simp] lemma freeVars_ltRFormula (t s : Term) (w : ℕ) :
    (ltRFormula t s w).freeVars = (freeVarsTerm t ∪ freeVarsTerm s).erase w := by
  rw [← freeVars_toFormula, toFormula_ltRFormula, freeVars_ltTerm]

/-- Positive `RFormula` encoding `z = 2 ^ x` (`EXP(z, x)`), obtained by embedding `pow2Formula`. -/
def pow2RFormula (x z : Term) : RFormula := (pow2Formula x z).toRFormula
private lemma freeVars_pow2RFormula_subset (x z : Term) :
    (pow2RFormula x z).freeVars ⊆ freeVarsTerm x ∪ freeVarsTerm z := by
  rw [pow2RFormula, freeVars_toRFormula]; exact freeVars_pow2Formula_subset x z

/-- Semantic characterization of `(pow2RFormula x z).toFormula`. -/
theorem evalFormula_toFormula_pow2RFormula (ξ : Env) (x z : Term) :
    evalFormula ξ (pow2RFormula x z).toFormula =
      if evalTerm ξ z = 2 ^ evalTerm ξ x then Set.univ else ∅ := by
  rw [pow2RFormula, evalFormula_toFormula_toRFormula, evalFormula_pow2Formula]

/-- `(pow2RFormula x z).toFormula` is logically equivalent to `pow2Formula x z`. -/
theorem logEquiv_toFormula_pow2RFormula (x z : Term) :
    LogEquiv (pow2RFormula x z).toFormula (pow2Formula x z) :=
  logEquiv_toFormula_toRFormula (pow2Formula x z)

private lemma isClosed_example2Shape {B : RFormula} (hB : B.freeVars ⊆ {0, 2}) :
    (RFormula.forall 0 (.forall 1 (.imp (pow2RFormula (.var 0) (.var 1))
      (.box (numeral 1) (.var 1) (.forall 2 B))))).IsClosed := by
  rw [RFormula.isClosed_iff]; ext v
  simp only [RFormula.freeVars_forall, RFormula.freeVars_imp, RFormula.freeVars_box,
    freeVarsTerm_numeral, freeVarsTerm_var, Finset.mem_erase, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  intro hv0 hv1 hmem
  rcases hmem with hp | h1 | ⟨hv2, hvB⟩
  · have hp' := freeVars_pow2RFormula_subset (.var 0) (.var 1) hp
    simp only [freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton] at hp'; tauto
  · tauto
  · have hvB' := hB hvB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvB'; tauto

/-- Literal Example 2 in `RFormula` with inclusive bound `y ≤ x`:
`∀ x. ∀ z. EXP(z, x) → C^{1/z} ∀ y. (y ≤ x → FLIP(y))`. -/
def example2LiteralRFormula : RFormula :=
  .forall 0 (.forall 1 (.imp (pow2RFormula (.var 0) (.var 1))
    (.box (numeral 1) (.var 1)
      (.forall 2 (.imp (leRFormula (.var 2) (.var 0) 3) (.flip (.var 2)))))))

/-- Non-realizability of the inclusive-bound formula `example2LiteralRFormula`: no oracle program
realizes `∀ x. ∀ z. EXP(z, x) → C^{1/z} ∀ y ≤ x. FLIP(y)` at any oracle `ω`. -/
theorem not_realizes_example2Literal (M : OraclePCFTerm (realizerType example2LiteralRFormula))
    (ω : CantorSpace) : ¬ Realizes example2LiteralRFormula M ω := by
  intro hM
  have hclosed : example2LiteralRFormula.IsClosed :=
    isClosed_example2Shape fun v hv ↦ by simp at hv ⊢; tauto
  have hmem := soundness_realizability hclosed hM
  simp only [example2LiteralRFormula, RFormula.toFormula_forall, RFormula.toFormula_imp,
    RFormula.toFormula_box, toFormula_leRFormula, RFormula.toFormula_flip, evalFormula_forall,
    Set.mem_iInter] at hmem
  have h01 := (mem_evalFormula_imp_iff.mp (hmem 0 1)) (by
    rw [evalFormula_toFormula_pow2RFormula]; simp)
  rw [evalFormula_box] at h01; split_ifs at h01 with hbox
  · have hsub : evalFormula (envUpdate (envUpdate (fun _ ↦ 0) 0 0) 1 1)
        (.forall 2 (Formula.imp (Formula.leTerm (.var 2) (.var 0) 3) (.flip (.var 2)))) ⊆
        flipSet 0 := by
      intro ω' hω'; simp only [evalFormula_forall, Set.mem_iInter] at hω'
      have hy0 := mem_evalFormula_imp_iff.mp (hω' 0)
      have hle0 : evalFormula (envUpdate (envUpdate (envUpdate (fun _ ↦ 0) 0 0) 1 1) 2 0)
          (Formula.leTerm (.var 2) (.var 0) 3) = Set.univ := by
        rw [evalFormula_leTerm_eq_univ_iff _ (by simp) (by simp)]; simp
      simpa using hy0 (hle0 ▸ Set.mem_univ ω')
    have hmono := MeasureTheory.measureReal_mono (μ := Computability.fairCoinMeasure) hsub
    rw [fairCoinMeasure_real_flipSet] at hmono
    have hle := hbox.2.trans hmono
    simp only [evalTerm_numeral, evalTerm_var, envUpdate_same] at hle; norm_num at hle
  · exact h01

private abbrev ex2Box (vz vx : Term) : RFormula :=
  .box (numeral 1) vz (.forall 2 (.imp (ltRFormula (.var 2) vx 3) (.flip (.var 2))))

/-- Repaired positive `RFormula` version of Example 2 (`y < x`):
`∀ x. ∀ z. EXP(z, x) → C^{1/z} ∀ y. (y < x → FLIP(y))`. -/
def example2RFormula : RFormula :=
  .forall 0 (.forall 1 (.imp (pow2RFormula (.var 0) (.var 1)) (ex2Box (.var 1) (.var 0))))

/-- Closed PCF realizer `λ x z _hExp o y _hLt. cond (o y) 1 0` for `example2RFormula`. -/
def example2Realizer : ClosedPCFTerm (realizerType example2RFormula) :=
  (.lam (.lam (.lam (.lam (.lam (.lam
    (.cond (.app (.var (.there (.there .here))) (.var (.there .here)))
      (pcfNatLit 1) (pcfNatLit 0))))))) :
    ClosedPCFTerm (.arrow .nat (.arrow .nat (.arrow
      (realizerType (pow2RFormula (.var 0) (.var 1)))
      (.arrow oracleType (.arrow .nat (.arrow (.prod .nat .bool) .nat))))))).castType
    (by dsimp [example2RFormula, ex2Box, ltRFormula])

private lemma realizes_example2_box (vx vz : ℕ) (hvz : vz = 2 ^ vx)
    (M : OraclePCFTerm (realizerType (ex2Box (numeral vz) (numeral vx)))) (ω : CantorSpace) :
    Realizes (ex2Box (numeral vz) (numeral vx)) M ω := by
  rw [realizes_box]; refine ⟨by simp [hvz], ?_⟩
  have hsub : (⋂ i : ℕ, ⋂ (_ : i < vx), flipSet i) ⊆
      {ω' | Realizes (.forall 2 (.imp (ltRFormula (.var 2) (numeral vx) 3) (.flip (.var 2))))
        (.app M oracleVar) ω'} := by
    intro ω' hω'; simp only [Set.mem_iInter, mem_flipSet_iff] at hω'
    rw [Set.mem_ofPred_eq, realizes_forall]; intro vy
    have hsub2 : (RFormula.imp (ltRFormula (.var 2) (numeral vx) 3) (.flip (.var 2))).subst 2
        (numeral vy) = RFormula.imp (ltRFormula (numeral vy) (numeral vx) 3)
          (.flip (numeral vy)) := by simp [ltRFormula]
    rw [realizes_congr_formula hsub2, realizes_imp]
    have hlt_eval : evalFormula (fun _ ↦ 0) (Formula.ltTerm (numeral vy) (numeral vx) 3) =
        if vy < vx then Set.univ else ∅ :=
      evalFormula_eq_ite_of_isArithmetic (by simp) (fun _ ↦ 0) (by
        rw [evalFormula_ltTerm_eq_univ_iff _ (by simp) (by simp)]; simp)
    refine ⟨?_, fun Q hQ ↦ ?_⟩
    · rw [RFormula.toFormula_imp, toFormula_ltRFormula, RFormula.toFormula_flip,
        mem_evalFormula_imp_iff, hlt_eval]
      intro hmemLt
      have hvy : vy < vx := by by_contra hge; simp [hge] at hmemLt
      simpa using hω' vy hvy
    · have hlt_closed : (ltRFormula (numeral vy) (numeral vx) 3).IsClosed := by
        rw [RFormula.isClosed_iff]; ext; simp
      have hmemLt := soundness_realizability hlt_closed hQ
      rw [toFormula_ltRFormula, hlt_eval] at hmemLt
      have hvy : vy < vx := by by_contra hge; simp [hge] at hmemLt
      rw [realizes_flip]; simpa using hω' vy hvy
  have hmono := MeasureTheory.measureReal_mono (μ := Computability.fairCoinMeasure) hsub
  rw [fairCoinMeasure_real_iInter_lt_flipSet] at hmono
  have h1 : (evalTerm (fun _ ↦ 0) (numeral 1) : ℝ) /
      (evalTerm (fun _ ↦ 0) (numeral vz) : ℝ) = (1 / 2 : ℝ) ^ vx := by simp [hvz, one_div, inv_pow]
  rwa [h1]

/-- `example2Realizer` realizes `example2RFormula` at every oracle `ω`. -/
theorem realizes_example2 (ω : CantorSpace) :
    Realizes example2RFormula (ClosedPCFTerm.toOracle example2Realizer) ω := by
  have hdef : example2RFormula =
      .forall 0 (.forall 1 (.imp (pow2RFormula (.var 0) (.var 1)) (ex2Box (.var 1) (.var 0)))) :=
    by rfl
  rw [realizes_congr_formula hdef]
  generalize (ClosedPCFTerm.toOracle example2Realizer).castType (congrArg realizerType hdef) = M
  rw [realizes_forall]; intro vx
  have hsub1 : (RFormula.forall 1 (.imp (pow2RFormula (.var 0) (.var 1))
      (ex2Box (.var 1) (.var 0)))).subst 0 (numeral vx) =
    RFormula.forall 1 (.imp ((pow2RFormula (.var 0) (.var 1)).subst 0 (numeral vx))
      (ex2Box (.var 1) (numeral vx))) := by simp [ltRFormula]
  rw [realizes_congr_formula hsub1, realizes_forall]; intro vz
  let E := ((pow2RFormula (.var 0) (.var 1)).subst 0 (numeral vx)).subst 1 (numeral vz)
  have hsub2 : (RFormula.imp ((pow2RFormula (.var 0) (.var 1)).subst 0 (numeral vx))
      (ex2Box (.var 1) (numeral vx))).subst 1 (numeral vz) =
    RFormula.imp E (ex2Box (numeral vz) (numeral vx)) := by simp [E, ltRFormula]
  rw [realizes_congr_formula hsub2, realizes_imp]
  have hE_eval : evalFormula (fun _ ↦ 0) E.toFormula =
      if vz = 2 ^ vx then Set.univ else ∅ := by
    simp [E, evalFormula_subst_numeral, evalFormula_toFormula_pow2RFormula]
  have hE_closed : E.IsClosed := by
    rw [RFormula.isClosed_iff]
    simp only [E, RFormula.freeVars_subst_of_closed (freeVarsTerm_numeral _)]
    ext v; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
    intro hv1 hv0 hmem
    have hp := freeVars_pow2RFormula_subset (.var 0) (.var 1) hmem
    simp only [freeVarsTerm_var, Finset.mem_union, Finset.mem_singleton] at hp; tauto
  refine ⟨?_, fun P hP ↦ ?_⟩
  · rw [RFormula.toFormula_imp, mem_evalFormula_imp_iff, hE_eval]
    intro hmemE
    have hvz : vz = 2 ^ vx := by by_contra hne; simp [hne] at hmemE
    have hbox_closed : (ex2Box (numeral vz) (numeral vx)).IsClosed := by
      rw [RFormula.isClosed_iff]; ext v; simp
    exact soundness_realizability hbox_closed
      (realizes_example2_box vx vz hvz (.lam (.lam (.lam .zero))) ω)
  · have hmemE := soundness_realizability hE_closed hP
    rw [hE_eval] at hmemE
    have hvz : vz = 2 ^ vx := by by_contra hne; simp [hne] at hmemE
    exact realizes_example2_box vx vz hvz _ ω

/-- `example2RFormula.toFormula` is logically equivalent to `example2Formula`. -/
theorem logEquiv_toFormula_example2RFormula :
    LogEquiv example2RFormula.toFormula example2Formula := by
  have hclosed : example2RFormula.IsClosed :=
    isClosed_example2Shape fun v hv ↦ by simp at hv ⊢; tauto
  have huniv : evalFormula (fun _ ↦ 0) example2RFormula.toFormula = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ soundness_realizability hclosed (realizes_example2 ω)
  have hclosedF : IsClosedFormula example2RFormula.toFormula := by
    rwa [isClosedFormula_def, freeVars_toFormula]
  rw [logEquiv_def]; intro ξ
  rw [evalFormula_of_isClosed hclosedF ξ (fun _ ↦ 0), huniv, (valid_def _).mp valid_example2 ξ]

end Examples

end Papers.arxiv_2104_12124

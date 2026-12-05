module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Mironov, "Verification of MPI
   programs", arXiv:2110.08537, https://arxiv.org/abs/2110.08537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Set.Insert

/-!
# Typed Signatures, Terms, Channels, Queues, and Bindings

This module formalizes the auxiliary typed-term and channel concepts from Section 4.1 of
Andrew M. Mironov, *"Verification of MPI programs"* (`arXiv:2110.08537`).

## Main definitions

- `Channel`: indexed point-to-point channels `c_i` (`Channel.indexed i`) and the distinct
  broadcast channel `∘` (`Channel.broadcast`).
- `Signature`: multi-sorted signature of types `𝒯` (including `B`, `N`, `C`), value domains `𝒟_τ`,
  variables `𝒳`, function symbols `ℱ`, and semantic interpretations.
- `Term`, `Formula`, `ChanTerm`, `Binding`, `Valuation`, `Queue`: well-typed terms `ℰ`, Boolean
  formulas `ℬ`, channel terms `𝒞`, substitutions `Θ`, ground valuations, and channel queues `𝒟*`.
- `Term.vars`, `Term.IsClosed`, `Term.subst`, `Term.eval`, `Binding.comp`: free variables,
  substitution, composition, and semantic evaluation.
-/

public section

namespace Papers.arxiv_2110_08537

universe u v w z

/-- Communication channels in Mironov's MPI model (Section 4.1): indexed point-to-point channels
`c_i` (`i ∈ ℕ`) together with a distinguished broadcast channel `∘` distinct from every `c_i`. -/
inductive Channel : Type where
  /-- Point-to-point channel `c_n` associated with process rank `n`. -/
  | indexed (n : ℕ) : Channel
  /-- Broadcast channel `∘` used by collective `MPI_Bcast` operations. -/
  | broadcast : Channel
  deriving DecidableEq, Repr

/-- The broadcast channel `∘` differs from every indexed channel `c_n`. -/
theorem Channel.broadcast_ne_indexed (n : ℕ) : Channel.broadcast ≠ Channel.indexed n :=
  fun h ↦ Channel.noConfusion h

/-- Indexed channels are injective in their rank index. -/
theorem Channel.indexed_injective : Function.Injective Channel.indexed :=
  fun _ _ h ↦ Channel.indexed.inj h

/-- A multi-sorted signature `(𝒯, 𝒳, ℱ, 𝒟)` for sequential and distributed processes
(Section 4.1), containing distinguished Boolean (`B`), natural-number (`N`), and channel (`C`)
types together with value domains and interpretations of all function symbols. -/
structure Signature.{u₁, v₁, w₁, z₁} where
  /-- The set `𝒯` of types. -/
  Ty : Type u₁
  /-- Distinguished Boolean type `B ∈ 𝒯`. -/
  boolTy : Ty
  /-- Distinguished natural-number type `N ∈ 𝒯`. -/
  natTy : Ty
  /-- Distinguished channel type `C ∈ 𝒯`. -/
  chanTy : Ty
  /-- Value domain `𝒟_τ` for each type `τ ∈ 𝒯`. -/
  Val : Ty → Type v₁
  /-- Identification of `𝒟_B` with `Bool`. -/
  valBool : Val boolTy ≃ Bool
  /-- Identification of `𝒟_N` with `ℕ`. -/
  valNat : Val natTy ≃ ℕ
  /-- Identification of `𝒟_C` with `Channel`. -/
  valChan : Val chanTy ≃ Channel
  /-- Variables of each type `τ ∈ 𝒯`. -/
  Var : Ty → Type w₁
  /-- Function symbols `ℱ`. -/
  FunSym : Type z₁
  /-- Arity `n` of each function symbol `f : (τ₁, ..., τ_n) → τ`. -/
  arity : FunSym → ℕ
  /-- Argument types `τ₁, ..., τ_n` of each function symbol. -/
  argTy : (f : FunSym) → Fin (arity f) → Ty
  /-- Result type `τ` of each function symbol. -/
  resTy : FunSym → Ty
  /-- Semantic interpretation `𝒟_{τ₁} × ... × 𝒟_{τ_n} → 𝒟_τ` of each function symbol. -/
  interp : (f : FunSym) → ((i : Fin (arity f)) → Val (argTy f i)) → Val (resTy f)

/-- A variable bundled with its sort (`x ∈ 𝒳`). -/
abbrev TypedVar (sig : Signature.{u, v, w, z}) : Type (max u w) :=
  Σ τ : sig.Ty, sig.Var τ

/-- A dynamically typed value (`d ∈ 𝒟 = ⋃_τ 𝒟_τ`). -/
abbrev DynVal (sig : Signature.{u, v, w, z}) : Type (max u v) :=
  Σ τ : sig.Ty, sig.Val τ

/-- A channel message queue (`𝒟*`), represented as a finite list of dynamically typed values with
`[]` denoting the empty queue `ε`. -/
abbrev Queue (sig : Signature.{u, v, w, z}) : Type (max u v) :=
  List (DynVal sig)

/-- Intrinsically well-typed terms `e ∈ ℰ` of type `τ` over signature `sig` (Section 4.1). -/
inductive Term (sig : Signature.{u, v, w, z}) : sig.Ty → Type (max u v w z) where
  /-- Constant value term `d ∈ 𝒟_τ`. -/
  | val {τ : sig.Ty} (d : sig.Val τ) : Term sig τ
  /-- Variable term `x ∈ 𝒳_τ`. -/
  | var {τ : sig.Ty} (x : sig.Var τ) : Term sig τ
  /-- Function application `f(e₁, ..., e_n)` of result type `resTy f`. -/
  | app (f : sig.FunSym) (args : (i : Fin (sig.arity f)) → Term sig (sig.argTy f i)) :
      Term sig (sig.resTy f)

/-- Boolean formulas `ℬ = ℰ_B`. -/
abbrev Formula (sig : Signature.{u, v, w, z}) : Type (max u v w z) :=
  Term sig sig.boolTy

/-- Channel-valued terms `𝒞 = ℰ_C`. -/
abbrev ChanTerm (sig : Signature.{u, v, w, z}) : Type (max u v w z) :=
  Term sig sig.chanTy

/-- Type-preserving substitutions (bindings `θ ∈ Θ : 𝒳 → ℰ`). -/
@[ext]
structure Binding (sig : Signature.{u, v, w, z}) : Type (max u v w z) where
  /-- Term assigned to each typed variable. -/
  get : ∀ {τ : sig.Ty}, sig.Var τ → Term sig τ

/-- Ground valuations assigning a value `d ∈ 𝒟_τ` to each variable `x ∈ 𝒳_τ`. -/
@[ext]
structure Valuation (sig : Signature.{u, v, w, z}) : Type (max u v w) where
  /-- Value assigned to each typed variable. -/
  get : ∀ {τ : sig.Ty}, sig.Var τ → sig.Val τ

namespace Term

variable {sig : Signature.{u, v, w, z}}

/-- The set `𝒳_e` of variables occurring in a term `e`. -/
def vars : ∀ {τ : sig.Ty}, Term sig τ → Set (TypedVar sig)
  | _, .val _ => ∅
  | τ, .var x => {⟨τ, x⟩}
  | _, .app f args => ⋃ i : Fin (sig.arity f), vars (args i)

@[simp]
theorem vars_val {τ : sig.Ty} (d : sig.Val τ) : (Term.val d : Term sig τ).vars = ∅ := by rfl

@[simp]
theorem vars_var {τ : sig.Ty} (x : sig.Var τ) : (Term.var x : Term sig τ).vars = {⟨τ, x⟩} := by rfl

theorem vars_app (f : sig.FunSym) (args : (i : Fin (sig.arity f)) → Term sig (sig.argTy f i)) :
    (Term.app f args).vars = ⋃ i : Fin (sig.arity f), (args i).vars := by rfl

/-- A term `e` is closed (`e ∈ ℰ₀`) if no variables occur in it (`𝒳_e = ∅`). -/
def IsClosed {τ : sig.Ty} (e : Term sig τ) : Prop :=
  e.vars = ∅

/-- Simultaneous substitution `e^θ` of binding `θ` into term `e`. -/
def subst (θ : Binding sig) : ∀ {τ : sig.Ty}, Term sig τ → Term sig τ
  | _, .val d => .val d
  | _, .var x => θ.get x
  | _, .app f args => .app f fun i ↦ subst θ (args i)

@[simp]
theorem subst_val (θ : Binding sig) {τ : sig.Ty} (d : sig.Val τ) :
    (Term.val d : Term sig τ).subst θ = .val d := by rfl

@[simp]
theorem subst_var (θ : Binding sig) {τ : sig.Ty} (x : sig.Var τ) :
    (Term.var x : Term sig τ).subst θ = θ.get x := by rfl

@[simp]
theorem subst_app (θ : Binding sig) (f : sig.FunSym)
    (args : (i : Fin (sig.arity f)) → Term sig (sig.argTy f i)) :
    (Term.app f args).subst θ = .app f (fun i ↦ (args i).subst θ) := by rfl

/-- Semantic evaluation `e^ρ ∈ 𝒟_τ` of a term `e` under a ground valuation `ρ`. -/
def eval (ρ : Valuation sig) : ∀ {τ : sig.Ty}, Term sig τ → sig.Val τ
  | _, .val d => d
  | _, .var x => ρ.get x
  | _, .app f args => sig.interp f fun i ↦ eval ρ (args i)

@[simp]
theorem eval_val (ρ : Valuation sig) {τ : sig.Ty} (d : sig.Val τ) :
    (Term.val d : Term sig τ).eval ρ = d := by rfl

@[simp]
theorem eval_var (ρ : Valuation sig) {τ : sig.Ty} (x : sig.Var τ) :
    (Term.var x : Term sig τ).eval ρ = ρ.get x := by rfl

@[simp]
theorem eval_app (ρ : Valuation sig) (f : sig.FunSym)
    (args : (i : Fin (sig.arity f)) → Term sig (sig.argTy f i)) :
    (Term.app f args).eval ρ = sig.interp f (fun i ↦ (args i).eval ρ) := by rfl

/-- Evaluation of a Boolean formula `φ ∈ ℬ` as a `Bool`. -/
def evalBool (ρ : Valuation sig) (φ : Formula sig) : Bool :=
  sig.valBool (φ.eval ρ)

/-- Evaluation of a natural-number term as a `ℕ`. -/
def evalNat (ρ : Valuation sig) (e : Term sig sig.natTy) : ℕ :=
  sig.valNat (e.eval ρ)

/-- Evaluation of a channel term `c ∈ 𝒞` as a `Channel`. -/
def evalChan (ρ : Valuation sig) (c : ChanTerm sig) : Channel :=
  sig.valChan (c.eval ρ)

@[simp]
theorem evalBool_eq (ρ : Valuation sig) (φ : Formula sig) :
    φ.evalBool ρ = sig.valBool (φ.eval ρ) := by rfl

@[simp]
theorem evalNat_eq (ρ : Valuation sig) (e : Term sig sig.natTy) :
    e.evalNat ρ = sig.valNat (e.eval ρ) := by rfl

@[simp]
theorem evalChan_eq (ρ : Valuation sig) (c : ChanTerm sig) :
    c.evalChan ρ = sig.valChan (c.eval ρ) := by rfl

/-- Evaluation depends only on the values assigned to variables occurring in the term. -/
theorem eval_eq_of_eqOn {τ : sig.Ty} (e : Term sig τ) {ρ₁ ρ₂ : Valuation sig}
    (h : ∀ {τ'} (x : sig.Var τ'), ⟨τ', x⟩ ∈ e.vars → ρ₁.get x = ρ₂.get x) :
    e.eval ρ₁ = e.eval ρ₂ := by
  induction e with
  | val d => rfl
  | var x => exact h x (Set.mem_singleton _)
  | app f args ih =>
    simp only [eval_app]
    congr 1
    funext i
    apply ih i
    intro τ' x hx
    exact h x (Set.mem_iUnion.mpr ⟨i, hx⟩)

/-- Closed terms evaluate identically under every ground valuation. -/
theorem eval_closed {τ : sig.Ty} {e : Term sig τ} (hclosed : e.IsClosed)
    (ρ₁ ρ₂ : Valuation sig) : e.eval ρ₁ = e.eval ρ₂ :=
  eval_eq_of_eqOn e fun _ hx ↦ by rw [hclosed] at hx; exact False.elim hx

end Term

namespace Binding

variable {sig : Signature.{u, v, w, z}}

/-- Composition `θ θ'` of bindings, defined by `(θ θ')(x) = (x^θ)^{θ'}` (Section 4.1). -/
def comp (θ θ' : Binding sig) : Binding sig where
  get x := (θ.get x).subst θ'

/-- A binding belongs to `Θ(X)` if it fixes every variable outside `X`. -/
def InVars (X : Set (TypedVar sig)) (θ : Binding sig) : Prop :=
  ∀ {τ : sig.Ty} (x : sig.Var τ), ⟨τ, x⟩ ∉ X → θ.get x = .var x

/-- The grounding binding associated with a valuation `ρ`. -/
def ofValuation (ρ : Valuation sig) : Binding sig where
  get x := .val (ρ.get x)

/-- Substitution commutes with binding composition: `(e^θ)^{θ'} = e^{θ θ'}`. -/
theorem subst_comp {τ : sig.Ty} (e : Term sig τ) (θ θ' : Binding sig) :
    (e.subst θ).subst θ' = e.subst (comp θ θ') := by
  induction e with
  | val d => rfl
  | var x => rfl
  | app f args ih =>
    simp only [Term.subst_app]
    congr 1
    funext i
    exact ih i

/-- Evaluation after substitution equals evaluation under the composed valuation. -/
theorem eval_subst {τ : sig.Ty} (e : Term sig τ) (θ : Binding sig) (ρ : Valuation sig) :
    (e.subst θ).eval ρ = e.eval ⟨fun x ↦ (θ.get x).eval ρ⟩ := by
  induction e with
  | val d => rfl
  | var x => rfl
  | app f args ih =>
    simp only [Term.subst_app, Term.eval_app]
    congr 1
    funext i
    exact ih i

end Binding

namespace Valuation

variable {sig : Signature.{u, v, w, z}}

/-- Pointwise update of a ground valuation `ρ` at a single typed variable `x₀` to value `v`. -/
noncomputable def update (ρ : Valuation sig) {τ₀ : sig.Ty} (x₀ : sig.Var τ₀) (v : sig.Val τ₀) :
    Valuation sig where
  get {τ} x := by
    classical
    exact if h : (⟨τ, x⟩ : TypedVar sig) = ⟨τ₀, x₀⟩ then
      Eq.mp (congrArg sig.Val (congrArg Sigma.fst h).symm) v
    else
      ρ.get x

@[simp]
theorem update_self (ρ : Valuation sig) {τ₀ : sig.Ty} (x₀ : sig.Var τ₀) (v : sig.Val τ₀) :
    (ρ.update x₀ v).get x₀ = v := by
  classical
  simp [update]

/-- Updating `ρ` at `x₀` leaves every variable distinct from `x₀` unchanged. -/
theorem update_of_ne (ρ : Valuation sig) {τ₀ τ : sig.Ty} {x₀ : sig.Var τ₀} {x : sig.Var τ}
    (v : sig.Val τ₀) (hne : (⟨τ, x⟩ : TypedVar sig) ≠ ⟨τ₀, x₀⟩) :
    (ρ.update x₀ v).get x = ρ.get x := by
  classical
  simp only [update, hne, ↓reduceDIte]

/-- Updating `ρ` at `x₀` leaves every other variable of the same sort unchanged. -/
theorem update_of_ne_same_ty (ρ : Valuation sig) {τ : sig.Ty} {x₀ x : sig.Var τ}
    (v : sig.Val τ) (hne : x ≠ x₀) :
    (ρ.update x₀ v).get x = ρ.get x :=
  update_of_ne ρ v fun h ↦ by
    cases h
    exact hne rfl

end Valuation

end Papers.arxiv_2110_08537

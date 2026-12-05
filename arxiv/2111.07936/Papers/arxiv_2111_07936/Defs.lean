module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Abel, "Birkhoff's Completeness
   Theorem for Multi-Sorted Algebras Formalized in Agda", arXiv:2111.07936,
   https://arxiv.org/abs/2111.07936. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.RelIso.Basic

/-!
# Multi-Sorted Algebras via Indexed Containers: Core Definitions

This module formalizes Sections 2–4 of Andreas Abel, *"Birkhoff's Completeness Theorem for
Multi-Sorted Algebras Formalized in Agda"* (`arXiv:2111.07936`).

## Main definitions

* `Papers.arxiv_2111_07936.IndexedContainer`: Indexed (heterogeneous) containers with
  commands/shapes, responses/positions, and next-index maps (Section 2).
* `Papers.arxiv_2111_07936.IndexedContainer.Ext`,
  `Papers.arxiv_2111_07936.IndexedContainer.extSetoid`: Extension of an indexed container on
  families of types and families of setoids (Section 2).
* `Papers.arxiv_2111_07936.IndexedW`: Indexed W-types (least fixed points of indexed
  endo-containers, Sections 2–3).
* `Papers.arxiv_2111_07936.Signature`, `Papers.arxiv_2111_07936.SetModel`,
  `Papers.arxiv_2111_07936.SetoidModel`: Multi-sorted signatures, set models, and setoid
  models (Section 3 and Section 3.1).
* `Papers.arxiv_2111_07936.Cxt`, `Papers.arxiv_2111_07936.Tm`,
  `Papers.arxiv_2111_07936.Sub`, `Papers.arxiv_2111_07936.Tm.subst`: Variable contexts,
  intrinsically typed open terms as the indexed W-type of the free-monad container, and parallel
  substitutions (Section 4 and Section 4.1).
* `Papers.arxiv_2111_07936.Equation`, `Papers.arxiv_2111_07936.Derives`: Equations and the
  inductive equational logic derivation relation `E ⊢ Γ ▷ t ≡ t'` (Section 6 and Section 6.1).
-/

public section

namespace Papers.arxiv_2111_07936

universe uI uS uO uA uM uV uW

/-! ### Section 2: Indexed Containers and Setoid Extensions -/

/-- An indexed (heterogeneous) container with input index type `I` and output index type `S`
(Altenkirch et al., 2015; Abel, Section 2). -/
structure IndexedContainer (I : Type uI) (S : Type uS) :
    Type (max uI uS (uO + 1) (uA + 1)) where
  /-- Commands (or shapes / operator symbols) at each output index `s : S`. -/
  Command : S → Type uO
  /-- Responses (or positions / arity index sets) for each command `c : Command s`. -/
  Response : ∀ {s : S}, Command s → Type uA
  /-- Input index (or argument sort / next state) for each response `i : Response c`. -/
  next : ∀ {s : S} (c : Command s), Response c → I

namespace IndexedContainer

/-- Extension (interpretation) `⟦ C ⟧ X s` of an indexed container `C` on an `I`-indexed family
of types `X` at output index `s : S` (Section 2). -/
structure Ext {I : Type uI} {S : Type uS}
    (C : IndexedContainer.{uI, uS, uO, uA} I S) (X : I → Type uM) (s : S) :
    Type (max uO uA uM) where
  /-- The chosen command (operator symbol) at index `s`. -/
  cmd : C.Command s
  /-- The argument tuple indexed by `C.Response cmd`. -/
  args : (i : C.Response cmd) → X (C.next cmd i)

/-- Equivalence relation induced by a family of setoids `R` on the container extension
`C.Ext X s` (Abel's `⟦ C ⟧s ξ s ._≈_`, Section 2). Two pairs are equivalent iff they share the
same command and their arguments are pointwise equivalent. -/
inductive ExtRel {I : Type uI} {S : Type uS}
    (C : IndexedContainer.{uI, uS, uO, uA} I S)
    (X : I → Type uM) (R : ∀ i, Setoid (X i)) {s : S} :
    C.Ext X s → C.Ext X s → Prop where
  /-- Two container elements with identical command and pointwise equivalent arguments are
  related. -/
  | mk (cmd : C.Command s)
      (args args' : (i : C.Response cmd) → X (C.next cmd i))
      (hargs : ∀ i, (R (C.next cmd i)).r (args i) (args' i)) :
      ExtRel C X R ⟨cmd, args⟩ ⟨cmd, args'⟩

/-- Characterization of `ExtRel` for two elements with the same command. -/
theorem extRel_mk_same_iff {I : Type uI} {S : Type uS}
    (C : IndexedContainer.{uI, uS, uO, uA} I S)
    (X : I → Type uM) (R : ∀ i, Setoid (X i)) {s : S}
    (cmd : C.Command s) (args args' : (i : C.Response cmd) → X (C.next cmd i)) :
    C.ExtRel X R ⟨cmd, args⟩ ⟨cmd, args'⟩ ↔
      ∀ i, (R (C.next cmd i)).r (args i) (args' i) := by
  constructor
  · rintro ⟨_, _, _, hargs⟩
    exact hargs
  · exact ExtRel.mk cmd args args'

/-- `ExtRel` is an equivalence relation on `C.Ext X s` (Section 2). -/
theorem extRel_equivalence {I : Type uI} {S : Type uS}
    (C : IndexedContainer.{uI, uS, uO, uA} I S)
    (X : I → Type uM) (R : ∀ i, Setoid (X i)) (s : S) :
    Equivalence (C.ExtRel X R (s := s)) where
  refl x := ExtRel.mk x.cmd x.args x.args (fun i ↦ (R _).refl _)
  symm := by
    rintro _ _ ⟨cmd, args, args', hargs⟩
    exact ExtRel.mk cmd args' args (fun i ↦ (R _).symm (hargs i))
  trans := by
    rintro _ _ _ ⟨cmd, a, b, h1⟩ ⟨_, _, c, h2⟩
    exact ExtRel.mk cmd a c (fun i ↦ (R _).trans (h1 i) (h2 i))

/-- Interpretation `⟦ C ⟧s` of an indexed container on an `I`-indexed family of setoids
(Section 2). -/
@[expose]
def extSetoid {I : Type uI} {S : Type uS}
    (C : IndexedContainer.{uI, uS, uO, uA} I S)
    (X : I → Type uM) (R : ∀ i, Setoid (X i)) (s : S) :
    Setoid (C.Ext X s) where
  r := C.ExtRel X R
  iseqv := C.extRel_equivalence X R s

/-- Explicit description of the equivalence relation of `extSetoid`. -/
theorem extSetoid_rel_iff {I : Type uI} {S : Type uS}
    (C : IndexedContainer.{uI, uS, uO, uA} I S)
    (X : I → Type uM) (R : ∀ i, Setoid (X i)) {s : S}
    (x y : C.Ext X s) :
    (C.extSetoid X R s).r x y ↔ C.ExtRel X R x y :=
  Iff.rfl

/-- Free-monad container extension `C ⋆C Var` adding a nullary command for each variable in
`Var s` (Section 4). Unlike the Agda standard library's `FreeMonad`, variable contexts may
reside in an arbitrary universe `uV` independent of `uO`. -/
@[expose]
def addVars {S : Type uS}
    (C : IndexedContainer.{uS, uS, uO, uA} S S) (Var : S → Type uV) :
    IndexedContainer.{uS, uS, max uV uO, uA} S S where
  Command s := Var s ⊕ C.Command s
  Response
    | Sum.inl _ => PEmpty.{uA + 1}
    | Sum.inr c => C.Response c
  next
    | Sum.inl _, e => PEmpty.elim e
    | Sum.inr c, i => C.next c i

end IndexedContainer

/-- Indexed W-type `W C s` (least fixed point of an indexed endo-container `C`, Sections 2–3).
Elements are well-founded trees whose nodes at sort `s` are commands `c : C.Command s` with
subtrees indexed by `i : C.Response c` of sort `C.next c i`. -/
inductive IndexedW {S : Type uS} (C : IndexedContainer.{uS, uS, uO, uA} S S) :
    S → Type (max uS uO uA) where
  /-- Tree node applying command `c` to child trees `args`. -/
  | sup {s : S} (c : C.Command s)
      (args : (i : C.Response c) → IndexedW C (C.next c i)) :
      IndexedW C s

/-! ### Section 3: Multi-Sorted Signatures and Models -/

/-- A multi-sorted signature consisting of a type of sorts and an indexed endo-container of
operators over those sorts (Section 3). -/
structure Signature : Type (max (uS + 1) (uO + 1) (uA + 1)) where
  /-- The type of sort symbols. -/
  Sorts : Type uS
  /-- The indexed endo-container of operators, arities, and argument sorts. -/
  Ops : IndexedContainer.{uS, uS, uO, uA} Sorts Sorts

namespace Signature

/-- Operator symbols of result sort `s` in `Sig` (renaming `Command` to `Op`, Section 3). -/
abbrev Op (Sig : Signature.{uS, uO, uA}) (s : Sig.Sorts) : Type uO :=
  Sig.Ops.Command s

/-- Arity index type of operator `op` (renaming `Response` to `Arity`, Section 3). -/
abbrev Arity (Sig : Signature.{uS, uO, uA}) {s : Sig.Sorts} (op : Sig.Op s) : Type uA :=
  Sig.Ops.Response op

/-- Sort of the `i`-th argument of operator `op` (renaming `next` to `sort`, Section 3). -/
abbrev argSort (Sig : Signature.{uS, uO, uA}) {s : Sig.Sorts} (op : Sig.Op s)
    (i : Sig.Arity op) : Sig.Sorts :=
  Sig.Ops.next op i

/-- Extended container `Ops+ = Ops ⋆C Var` obtained by adjoining nullary variable operators
(Section 4). -/
abbrev opsWithVars (Sig : Signature.{uS, uO, uA}) (Var : Sig.Sorts → Type uV) :
    IndexedContainer.{uS, uS, max uV uO, uA} Sig.Sorts Sig.Sorts :=
  Sig.Ops.addVars Var

end Signature

/-- A set-based model (multi-sorted algebra) for a signature `Sig` (Section 3.1). -/
structure SetModel (Sig : Signature.{uS, uO, uA}) : Type (max uS uO uA (uM + 1)) where
  /-- Interpretation of each sort as a carrier type. -/
  Den : Sig.Sorts → Type uM
  /-- Interpretation of each sort's operators. -/
  den : ∀ {s : Sig.Sorts}, Sig.Ops.Ext Den s → Den s

/-- A setoid-based model (multi-sorted algebra on setoids) for a signature `Sig` (Section 3.1).
Each sort is interpreted by a carrier equipped with a `Setoid`, and each operator
interpretation is a relation-preserving homomorphism (`RelHom`, matching Agda's `Func`). -/
structure SetoidModel (Sig : Signature.{uS, uO, uA}) : Type (max uS uO uA (uM + 1)) where
  /-- Carrier type interpreting each sort `s`. -/
  Den : Sig.Sorts → Type uM
  /-- Equivalence relation on each sort's carrier. -/
  setoid : ∀ s, Setoid (Den s)
  /-- Congruence-preserving interpretation of operators at each sort `s`. -/
  den : ∀ {s : Sig.Sorts}, (Sig.Ops.extSetoid Den setoid s).r →r (setoid s).r

/-! ### Section 4: Open Terms and Parallel Substitutions -/

/-- A variable context assigns a type of variable symbols to each sort (Section 4). -/
abbrev Cxt (Sig : Signature.{uS, uO, uA}) : Type (max uS (uV + 1)) :=
  Sig.Sorts → Type uV

/-- Intrinsically typed open terms `Tm Sig Γ s` of sort `s` with free variables in context `Γ`,
defined as the indexed W-type of the free-monad container `Ops ⋆C Γ` (Section 4). -/
abbrev Tm (Sig : Signature.{uS, uO, uA}) (Γ : Cxt.{uS, uO, uA, uV} Sig) (s : Sig.Sorts) :
    Type (max uS uO uA uV) :=
  IndexedW (Sig.opsWithVars Γ) s

namespace Tm

/-- Raw variable term constructor `var' x f` carrying an explicit empty-domain argument function
`f : PEmpty → ...` (Section 4). -/
@[expose]
def var' {Sig : Signature.{uS, uO, uA}} {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts}
    (x : Γ s)
    (f : (e : PEmpty.{uA + 1}) → Tm Sig Γ (PEmpty.elim e)) :
    Tm Sig Γ s :=
  IndexedW.sup (Sum.inl x) f

/-- Canonical variable term `var x = var' x (fun e ↦ PEmpty.elim e)` (Section 4). -/
@[expose]
def var {Sig : Signature.{uS, uO, uA}} {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts}
    (x : Γ s) : Tm Sig Γ s :=
  var' x (fun e ↦ PEmpty.elim e)

/-- Operator application term `op • args` (Section 4). -/
@[expose]
def app {Sig : Signature.{uS, uO, uA}} {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts}
    (op : Sig.Op s) (args : (i : Sig.Arity op) → Tm Sig Γ (Sig.argSort op i)) :
    Tm Sig Γ s :=
  IndexedW.sup (Sum.inr op) args

/-- Representation of `var' x f` as an `IndexedW.sup` node. -/
theorem var'_eq_sup {Sig : Signature.{uS, uO, uA}} {Γ : Cxt.{uS, uO, uA, uV} Sig}
    {s : Sig.Sorts} (x : Γ s)
    (f : (e : PEmpty.{uA + 1}) → Tm Sig Γ (PEmpty.elim e)) :
    var' x f = IndexedW.sup (Sum.inl x) f :=
  rfl

/-- Representation of `app op args` as an `IndexedW.sup` node. -/
theorem app_eq_sup {Sig : Signature.{uS, uO, uA}} {Γ : Cxt.{uS, uO, uA, uV} Sig}
    {s : Sig.Sorts} (op : Sig.Op s)
    (args : (i : Sig.Arity op) → Tm Sig Γ (Sig.argSort op i)) :
    app op args = IndexedW.sup (Sum.inr op) args :=
  rfl

/-- Structural induction principle for open terms `Tm Sig Γ s` in terms of `var'` and `app`. -/
theorem recOn' {Sig : Signature.{uS, uO, uA}} {Γ : Cxt.{uS, uO, uA, uV} Sig}
    {motive : ∀ {s : Sig.Sorts}, Tm Sig Γ s → Prop}
    (hvar : ∀ {s : Sig.Sorts} (x : Γ s)
      (f : (e : PEmpty.{uA + 1}) → Tm Sig Γ (PEmpty.elim e)), motive (var' x f))
    (happ : ∀ {s : Sig.Sorts} (op : Sig.Op s)
      (args : (i : Sig.Arity op) → Tm Sig Γ (Sig.argSort op i)),
      (∀ i, motive (args i)) → motive (app op args)) :
    ∀ {s : Sig.Sorts} (t : Tm Sig Γ s), motive t
  | _, IndexedW.sup (Sum.inl x) f => hvar x f
  | _, IndexedW.sup (Sum.inr op) args =>
    happ op args (fun i ↦ recOn' hvar happ (args i))

/-- Structural induction principle for open terms `Tm Sig Γ s` in terms of canonical `var` and
`app` (using function extensionality on `PEmpty`). -/
theorem recOn {Sig : Signature.{uS, uO, uA}} {Γ : Cxt.{uS, uO, uA, uV} Sig}
    {motive : ∀ {s : Sig.Sorts}, Tm Sig Γ s → Prop}
    (hvar : ∀ {s : Sig.Sorts} (x : Γ s), motive (var x))
    (happ : ∀ {s : Sig.Sorts} (op : Sig.Op s)
      (args : (i : Sig.Arity op) → Tm Sig Γ (Sig.argSort op i)),
      (∀ i, motive (args i)) → motive (app op args)) :
    ∀ {s : Sig.Sorts} (t : Tm Sig Γ s), motive t := by
  intro s t
  refine recOn' (fun x f ↦ ?_) happ t
  have hf : f = (fun e ↦ PEmpty.elim e) := funext (fun e ↦ PEmpty.elim e)
  subst hf
  exact hvar x

/-- Every raw variable term `var' x f` is propositionally equal to `var x`. -/
theorem var'_eq_var {Sig : Signature.{uS, uO, uA}} {Γ : Cxt.{uS, uO, uA, uV} Sig}
    {s : Sig.Sorts} (x : Γ s)
    (f : (e : PEmpty.{uA + 1}) → Tm Sig Γ (PEmpty.elim e)) :
    var' x f = var x :=
  congrArg (var' x) (funext (fun e ↦ PEmpty.elim e))

end Tm

/-- A parallel substitution `Sub Sig Γ Δ` from context `Δ` to context `Γ` assigns a term in
context `Γ` of sort `s` to each variable in `Δ s` (Section 4.1). -/
abbrev Sub (Sig : Signature.{uS, uO, uA})
    (Γ : Cxt.{uS, uO, uA, uV} Sig) (Δ : Cxt.{uS, uO, uA, uW} Sig) :
    Type (max uS uO uA uV uW) :=
  ∀ s : Sig.Sorts, Δ s → Tm Sig Γ s

namespace Tm

/-- Application `t [ σ ]` of a parallel substitution `σ : Sub Sig Γ Δ` to a term `t : Tm Sig Δ s`
(Section 4.1). -/
def subst {Sig : Signature.{uS, uO, uA}}
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {Δ : Cxt.{uS, uO, uA, uW} Sig}
    {s : Sig.Sorts} : Tm Sig Δ s → Sub Sig Γ Δ → Tm Sig Γ s
  | IndexedW.sup (Sum.inl x) _, σ => σ s x
  | IndexedW.sup (Sum.inr op) args, σ => app op (fun i ↦ subst (args i) σ)

/-- Substitution on a raw variable term `var' x f` returns `σ s x`. -/
@[simp]
theorem subst_var' {Sig : Signature.{uS, uO, uA}}
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {Δ : Cxt.{uS, uO, uA, uW} Sig}
    {s : Sig.Sorts} (x : Δ s)
    (f : (e : PEmpty.{uA + 1}) → Tm Sig Δ (PEmpty.elim e)) (σ : Sub Sig Γ Δ) :
    (var' x f).subst σ = σ s x := by
  rw [var', subst.eq_def]

/-- Substitution on a canonical variable term `var x` returns `σ s x`. -/
@[simp]
theorem subst_var {Sig : Signature.{uS, uO, uA}}
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {Δ : Cxt.{uS, uO, uA, uW} Sig}
    {s : Sig.Sorts} (x : Δ s) (σ : Sub Sig Γ Δ) :
    (var x).subst σ = σ s x := by
  rw [var, subst_var']

/-- Substitution distributes over operator application `app op args`. -/
@[simp]
theorem subst_app {Sig : Signature.{uS, uO, uA}}
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {Δ : Cxt.{uS, uO, uA, uW} Sig}
    {s : Sig.Sorts} (op : Sig.Op s)
    (args : (i : Sig.Arity op) → Tm Sig Δ (Sig.argSort op i)) (σ : Sub Sig Γ Δ) :
    (app op args).subst σ = app op (fun i ↦ (args i).subst σ) := by
  rw [app, subst.eq_def]

end Tm

/-! ### Section 6 & 6.1: Equations and Equational Derivations -/

/-- An equation `t ≐ t'` is a pair of terms of the same sort in the same variable context
(Section 6). -/
structure Equation (Sig : Signature.{uS, uO, uA}) : Type (max uS uO uA (uV + 1)) where
  /-- The context of free variables of the equation. -/
  cxt : Cxt.{uS, uO, uA, uV} Sig
  /-- The sort of both sides of the equation. -/
  srt : Sig.Sorts
  /-- The left-hand side term. -/
  lhs : Tm Sig cxt srt
  /-- The right-hand side term. -/
  rhs : Tm Sig cxt srt

/-- Equational logic derivation judgment `E ⊢ Γ ▷ t ≡ t'` (Section 6.1): the least congruence
over the indexed family of equations `E` closed under parallel substitution. -/
inductive Derives {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) :
    ∀ (Γ : Cxt.{uS, uO, uA, uV} Sig) {s : Sig.Sorts}, Tm Sig Γ s → Tm Sig Γ s → Prop where
  /-- Axiom rule: every equation in `E` is derivable in its context. -/
  | hyp (i : I) : Derives E (E i).cxt (E i).lhs (E i).rhs
  /-- Variable base congruence rule identifying raw variable terms with the same variable
  (Section 6.1, `base`). -/
  | base {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (x : Γ s)
      (f f' : (e : PEmpty.{uA + 1}) → Tm Sig Γ (PEmpty.elim e)) :
      Derives E Γ (Tm.var' x f) (Tm.var' x f')
  /-- Congruence rule for operator application (`app`). -/
  | app {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (op : Sig.Op s)
      {ts ts' : (i : Sig.Arity op) → Tm Sig Γ (Sig.argSort op i)}
      (h : ∀ i, Derives E Γ (ts i) (ts' i)) :
      Derives E Γ (Tm.app op ts) (Tm.app op ts')
  /-- Substitution rule (`sub`): derivable equalities are preserved by parallel substitution. -/
  | sub {Γ Δ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t t' : Tm Sig Δ s}
      (h : Derives E Δ t t') (σ : Sub Sig Γ Δ) :
      Derives E Γ (t.subst σ) (t'.subst σ)
  /-- Reflexivity (`refl`). -/
  | refl {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (t : Tm Sig Γ s) :
      Derives E Γ t t
  /-- Symmetry (`sym`). -/
  | sym {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t t' : Tm Sig Γ s}
      (h : Derives E Γ t t') :
      Derives E Γ t' t
  /-- Transitivity (`trans`). -/
  | trans {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t₁ t₂ t₃ : Tm Sig Γ s}
      (h₁ : Derives E Γ t₁ t₂) (h₂ : Derives E Γ t₂ t₃) :
      Derives E Γ t₁ t₃

end Papers.arxiv_2111_07936

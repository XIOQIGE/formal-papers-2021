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

public import Papers.arxiv_2111_07936.Completeness

/-!
# Set-Model Semantics, Quotient Completeness, and Concrete Multi-Sorted Witnesses

This module connects the `SetModel` carrier from Section 3.1 of Andreas Abel, *"Birkhoff's
Completeness Theorem for Multi-Sorted Algebras Formalized in Agda"* (`arXiv:2111.07936`) to
the `SetoidModel` development via Lean 4 quotients, proving soundness and Birkhoff's
completeness theorem for ordinary multi-sorted algebras with propositional equality `=`.

It also provides concrete, non-degenerate multi-sorted and infinitary witnesses confirming
joint satisfiability, non-triviality, and consistency of the equational derivation system.

## Main definitions

* `Papers.arxiv_2111_07936.SetModel.eval`, `Papers.arxiv_2111_07936.SetModel.Satisfies`,
  `Papers.arxiv_2111_07936.SetModel.Entails`: Term evaluation, satisfaction, and semantic
  entailment for set models.
* `Papers.arxiv_2111_07936.SetModel.toSetoidModel`: Discrete setoid model associated with a
  set model.
* `Papers.arxiv_2111_07936.SetoidModel.toQuotientSetModel`: Quotient set model obtained by
  quotienting every sort carrier of a setoid model (for arbitrary infinitary arities, using
  `Quotient.out`).

## Main results

* `Papers.arxiv_2111_07936.SetModel.entails_iff_setoid_entails`: Semantic entailment over
  `SetModel` coincides with semantic entailment over `SetoidModel` at every universe level `uM`.
* `Papers.arxiv_2111_07936.SetModel.completeness`,
  `Papers.arxiv_2111_07936.SetModel.entails_iff_derives`: Soundness and Birkhoff's
  completeness theorem for multi-sorted `SetModel`s.
* `Papers.arxiv_2111_07936.monoidAction_witness`: Concrete non-commutative two-sorted monoid
  action witness exhibiting both a derivable/entailed equation and a non-entailed/non-derivable
  equation.
* `Papers.arxiv_2111_07936.infinitary_completeness_witness`: Concrete witness with a
  countably infinite arity (`ℕ`), illustrating the absence of finiteness restrictions.
-/

public section

namespace Papers.arxiv_2111_07936

universe uS uO uA uV uW uI uM

/-! ### Semantics for Set Models (`SetModel`) -/

namespace SetModel

/-- An environment for context `Γ` in a set model `M`. -/
abbrev Env {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    (Γ : Cxt.{uS, uO, uA, uV} Sig) : Type (max uS uV uM) :=
  ∀ s : Sig.Sorts, Γ s → M.Den s

/-- Interpretation of an open term `t : Tm Sig Γ s` in a set model `M` under environment `ρ`. -/
def eval {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} :
    ∀ {s : Sig.Sorts}, Tm Sig Γ s → M.Env Γ → M.Den s
  | s, IndexedW.sup (Sum.inl x) _, ρ => ρ s x
  | _, IndexedW.sup (Sum.inr op) args, ρ =>
    M.den ⟨op, fun i ↦ M.eval (args i) ρ⟩

/-- Evaluation of a raw variable term `var' x f` in a set model looks up `x`. -/
@[simp]
theorem eval_var' {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (x : Γ s)
    (f : (e : PEmpty.{uA + 1}) → Tm Sig Γ (PEmpty.elim e)) (ρ : M.Env Γ) :
    M.eval (Tm.var' x f) ρ = ρ s x := by
  rw [Tm.var'_eq_sup, SetModel.eval.eq_def]

/-- Evaluation of a canonical variable term `var x` in a set model looks up `x`. -/
@[simp]
theorem eval_var {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (x : Γ s) (ρ : M.Env Γ) :
    M.eval (Tm.var x) ρ = ρ s x :=
  M.eval_var' x (fun e ↦ PEmpty.elim e) ρ

/-- Evaluation of an operator application `app op args` in a set model applies `M.den`. -/
@[simp]
theorem eval_app {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (op : Sig.Op s)
    (args : (i : Sig.Arity op) → Tm Sig Γ (Sig.argSort op i)) (ρ : M.Env Γ) :
    M.eval (Tm.app op args) ρ = M.den ⟨op, fun i ↦ M.eval (args i) ρ⟩ := by
  rw [Tm.app_eq_sup, SetModel.eval.eq_def]

/-- Semantic equality of two terms in a set model `M` (using propositional equality `=`). -/
def Equal {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (t t' : Tm Sig Γ s) : Prop :=
  ∀ ρ : M.Env Γ, M.eval t ρ = M.eval t' ρ

/-- Explicit characterization of `SetModel.Equal`. -/
theorem equal_iff {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (t t' : Tm Sig Γ s) :
    M.Equal t t' ↔ ∀ ρ : M.Env Γ, M.eval t ρ = M.eval t' ρ :=
  Iff.rfl

/-- Satisfaction of an equation in a set model `M`. -/
def Satisfies {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    (eq : Equation.{uS, uO, uA, uV} Sig) : Prop :=
  M.Equal eq.lhs eq.rhs

/-- Explicit characterization of `SetModel.Satisfies`. -/
theorem satisfies_iff {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig)
    (eq : Equation.{uS, uO, uA, uV} Sig) :
    M.Satisfies eq ↔ M.Equal eq.lhs eq.rhs :=
  Iff.rfl

/-- Semantic entailment over all set models at carrier universe `uM`. -/
def Entails {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (eq : Equation.{uS, uO, uA, uW} Sig) : Prop :=
  ∀ (M : SetModel.{uS, uO, uA, uM} Sig), (∀ i, M.Satisfies (E i)) → M.Satisfies eq

/-- Explicit characterization of `SetModel.Entails`. -/
theorem entails_iff {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (eq : Equation.{uS, uO, uA, uW} Sig) :
    SetModel.Entails.{uS, uO, uA, uV, uW, uI, uM} E eq ↔
      ∀ (M : SetModel.{uS, uO, uA, uM} Sig), (∀ i, M.Satisfies (E i)) → M.Satisfies eq :=
  Iff.rfl

/-- View a `SetModel` as a `SetoidModel` with discrete (propositional) equality on every sort. -/
@[expose]
def toSetoidModel {Sig : Signature.{uS, uO, uA}} (M : SetModel.{uS, uO, uA, uM} Sig) :
    SetoidModel.{uS, uO, uA, uM} Sig where
  Den := M.Den
  setoid _ := ⟨Eq, eq_equivalence⟩
  den :=
    { toFun := M.den
      map_rel' := by
        rintro _ _ ⟨op, args, args', hargs⟩
        have hfun : args = args' := funext hargs
        subst hfun
        rfl }

/-- Evaluation in `M.toSetoidModel` agrees identically with evaluation in `M`. -/
theorem eval_toSetoidModel {Sig : Signature.{uS, uO, uA}}
    (M : SetModel.{uS, uO, uA, uM} Sig) {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts}
    (t : Tm Sig Γ s) (ρ : M.Env Γ) :
    M.toSetoidModel.eval t ρ = M.eval t ρ := by
  let ρ' : M.toSetoidModel.Env Γ := ρ
  change M.toSetoidModel.eval t ρ' = M.eval t ρ
  induction t using Tm.recOn' with
  | hvar x f =>
    rw [SetoidModel.eval_var', SetModel.eval_var']
  | happ op args ih =>
    rw [SetoidModel.eval_app, SetModel.eval_app]
    change M.den ⟨op, fun i ↦ M.toSetoidModel.eval (args i) ρ'⟩ =
      M.den ⟨op, fun i ↦ M.eval (args i) ρ⟩
    exact congrArg (fun f ↦ M.den ⟨op, f⟩) (funext ih)

/-- A set model satisfies an equation iff its discrete setoid model does. -/
theorem toSetoidModel_satisfies_iff {Sig : Signature.{uS, uO, uA}}
    (M : SetModel.{uS, uO, uA, uM} Sig) (eq : Equation.{uS, uO, uA, uV} Sig) :
    M.toSetoidModel.Satisfies eq ↔ M.Satisfies eq := by
  rw [SetoidModel.satisfies_iff, SetoidModel.equal_iff,
      SetModel.satisfies_iff, SetModel.equal_iff]
  constructor
  · intro h ρ
    have h' := h ρ
    change M.toSetoidModel.eval eq.lhs ρ = M.toSetoidModel.eval eq.rhs ρ at h'
    rw [eval_toSetoidModel, eval_toSetoidModel] at h'
    exact h'
  · intro h ρ
    let ρ' : M.Env eq.cxt := ρ
    change M.toSetoidModel.eval eq.lhs ρ' = M.toSetoidModel.eval eq.rhs ρ'
    rw [eval_toSetoidModel, eval_toSetoidModel]
    exact h ρ'

end SetModel

/-! ### Quotient Set Model of a Setoid Model -/

namespace SetoidModel

/-- Quotient set model `M.toQuotientSetModel` obtained by quotienting every sort carrier of a
`SetoidModel` by its equivalence relation. Uses `Quotient.out` to support arbitrary (possibly
infinitary) operator arities. -/
@[expose]
noncomputable def toQuotientSetModel {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) :
    SetModel.{uS, uO, uA, uM} Sig where
  Den s := Quotient (M.setoid s)
  den {s} x := Quotient.mk (M.setoid s) (M.den ⟨x.cmd, fun i ↦ (x.args i).out⟩)

/-- Evaluation in `M.toQuotientSetModel` commutes with `Quotient.mk` when evaluating on the
chosen representatives `fun s' x ↦ (ρ s' x).out`. -/
theorem eval_toQuotientSetModel {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts}
    (t : Tm Sig Γ s) (ρ : M.toQuotientSetModel.Env Γ) :
    M.toQuotientSetModel.eval t ρ =
      Quotient.mk (M.setoid s) (M.eval t (fun s' x ↦ (ρ s' x).out)) := by
  induction t using Tm.recOn' with
  | hvar x f =>
    rw [SetModel.eval_var', SetoidModel.eval_var']
    exact (Quotient.out_eq (ρ _ x)).symm
  | happ op args ih =>
    rw [SetModel.eval_app, SetoidModel.eval_app]
    change Quotient.mk (M.setoid _)
        (M.den ⟨op, fun i ↦ (M.toQuotientSetModel.eval (args i) ρ).out⟩) =
      Quotient.mk (M.setoid _)
        (M.den ⟨op, fun i ↦ M.eval (args i) (fun s' x ↦ (ρ s' x).out)⟩)
    apply Quotient.sound
    apply M.den.map_rel
    refine IndexedContainer.ExtRel.mk op _ _ (fun i ↦ ?_)
    rw [ih i]
    exact Quotient.mk_out (s := M.setoid _) _

/-- A setoid model satisfies an equation iff its quotient set model does. -/
theorem toQuotientSetModel_satisfies_iff {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) (eq : Equation.{uS, uO, uA, uV} Sig) :
    M.toQuotientSetModel.Satisfies eq ↔ M.Satisfies eq := by
  rw [SetModel.satisfies_iff, SetModel.equal_iff,
      SetoidModel.satisfies_iff, SetoidModel.equal_iff]
  constructor
  · intro h ρ
    let qρ : M.toQuotientSetModel.Env eq.cxt := fun s x ↦ Quotient.mk (M.setoid s) (ρ s x)
    let ρ' : M.Env eq.cxt := fun s x ↦ (qρ s x).out
    have hρ : (M.envSetoid eq.cxt).r ρ' ρ :=
      (M.envSetoid_rel_iff ρ' ρ).2 (fun s x ↦ Quotient.mk_out (s := M.setoid s) (ρ s x))
    have hq := h qρ
    rw [eval_toQuotientSetModel, eval_toQuotientSetModel] at hq
    have hmid : (M.setoid eq.srt).r (M.eval eq.lhs ρ') (M.eval eq.rhs ρ') :=
      Quotient.exact hq
    have hl : (M.setoid eq.srt).r (M.eval eq.lhs ρ) (M.eval eq.lhs ρ') :=
      (M.setoid eq.srt).symm (M.eval_congr eq.lhs hρ)
    have hr : (M.setoid eq.srt).r (M.eval eq.rhs ρ') (M.eval eq.rhs ρ) :=
      M.eval_congr eq.rhs hρ
    exact (M.setoid eq.srt).trans hl ((M.setoid eq.srt).trans hmid hr)
  · intro h ρ
    rw [eval_toQuotientSetModel, eval_toQuotientSetModel]
    exact Quotient.sound (h (fun s x ↦ (ρ s x).out))

end SetoidModel

/-! ### Birkhoff's Soundness and Completeness for Set Models -/

namespace SetModel

/-- Semantic entailment over `SetModel` is equivalent to semantic entailment over `SetoidModel`
at every carrier universe level `uM`. -/
theorem entails_iff_setoid_entails {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (eq : Equation.{uS, uO, uA, uW} Sig) :
    SetModel.Entails.{uS, uO, uA, uV, uW, uI, uM} E eq ↔
      Papers.arxiv_2111_07936.Entails.{uS, uO, uA, uV, uW, uI, uM} E eq := by
  rw [SetModel.entails_iff, Papers.arxiv_2111_07936.entails_iff]
  constructor
  · intro h M hM
    have hMq : ∀ i, M.toQuotientSetModel.Satisfies (E i) :=
      fun i ↦ (M.toQuotientSetModel_satisfies_iff (E i)).2 (hM i)
    exact (M.toQuotientSetModel_satisfies_iff eq).1 (h M.toQuotientSetModel hMq)
  · intro h M hM
    have hMs : ∀ i, M.toSetoidModel.Satisfies (E i) :=
      fun i ↦ (M.toSetoidModel_satisfies_iff (E i)).2 (hM i)
    exact (M.toSetoidModel_satisfies_iff eq).1 (h M.toSetoidModel hMs)

/-- Soundness of equational logic for set models. -/
theorem sound {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    {E : I → Equation.{uS, uO, uA, uV} Sig}
    {M : SetModel.{uS, uO, uA, uM} Sig} (hV : ∀ i, M.Satisfies (E i))
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t t' : Tm Sig Γ s}
    (h : Derives E Γ t t') :
    M.Equal t t' := by
  have hVs : ∀ i, M.toSetoidModel.Satisfies (E i) :=
    fun i ↦ (M.toSetoidModel_satisfies_iff (E i)).2 (hV i)
  have hsat : M.toSetoidModel.Satisfies ⟨Γ, s, t, t'⟩ := by
    rw [SetoidModel.satisfies_iff]
    exact Papers.arxiv_2111_07936.sound hVs h
  exact (M.toSetoidModel_satisfies_iff ⟨Γ, s, t, t'⟩).1 hsat

/-- Global soundness for set models at any carrier universe level `uM`. -/
theorem derives_implies_entails {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    {E : I → Equation.{uS, uO, uA, uV} Sig} {eq : Equation.{uS, uO, uA, uV} Sig}
    (h : Derives E eq.cxt eq.lhs eq.rhs) :
    SetModel.Entails.{uS, uO, uA, uV, uV, uI, uM} E eq := by
  rw [SetModel.entails_iff]
  intro M hV
  rw [SetModel.satisfies_iff]
  exact SetModel.sound hV h

/-- **Birkhoff's Completeness Theorem for Multi-Sorted Set Models**: any equation valid in all
`SetModel`s of size `max uS uO uA uV` satisfying `E` is derivable from `E`. -/
theorem completeness {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t t' : Tm Sig Γ s}
    (hV : SetModel.Entails.{uS, uO, uA, uV, uV, uI, max uS uO uA uV} E ⟨Γ, s, t, t'⟩) :
    Derives E Γ t t' :=
  Papers.arxiv_2111_07936.completeness E ((entails_iff_setoid_entails E _).1 hV)

/-- Birkhoff's completeness theorem for `SetModel`s at any carrier universe `max uS uO uA uV uM`. -/
theorem completeness_ulift {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t t' : Tm Sig Γ s}
    (hV : SetModel.Entails.{uS, uO, uA, uV, uV, uI, max uS uO uA uV uM} E ⟨Γ, s, t, t'⟩) :
    Derives E Γ t t' :=
  Papers.arxiv_2111_07936.completeness_ulift.{uS, uO, uA, uV, uI, uM} E
    ((entails_iff_setoid_entails E _).1 hV)

/-- Combined soundness and completeness for `SetModel`s at any universe `max uS uO uA uV uM`. -/
theorem entails_iff_derives {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (eq : Equation.{uS, uO, uA, uV} Sig) :
    SetModel.Entails.{uS, uO, uA, uV, uV, uI, max uS uO uA uV uM} E eq ↔
      Derives E eq.cxt eq.lhs eq.rhs :=
  ⟨fun hV ↦ SetModel.completeness_ulift.{uS, uO, uA, uV, uI, uM} E hV,
   fun h ↦ SetModel.derives_implies_entails h⟩

end SetModel

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Two-sorted signature of a monoid action (`false` = scalar monoid sort, `true` = state sort)
with nullary `one`, binary `mul : scalar × scalar → scalar`, and heterogeneous binary
`act : scalar × state → state`. -/
@[expose]
def monoidActionSig : Signature.{0, 0, 0} where
  Sorts := Bool
  Ops :=
    { Command := fun b ↦ match b with
        | false => Bool
        | true => Unit
      Response := fun {b} c ↦ match b, c with
        | false, false => PEmpty
        | false, true => Bool
        | true, () => Bool
      next := fun {b} c i ↦ match b, c, i with
        | false, false, e => PEmpty.elim e
        | false, true, _ => false
        | true, (), false => false
        | true, (), true => true }

/-- Variable context for the monoid-action witness: two scalar variables (`Fin 2`) and one state
variable (`Unit`). -/
abbrev monoidActionCxt : Cxt.{0, 0, 0, 0} monoidActionSig :=
  fun b ↦ match b with
    | false => Fin 2
    | true => Unit

private abbrev maOne {Γ : Cxt.{0, 0, 0, 0} monoidActionSig} :
    Tm monoidActionSig Γ false :=
  Tm.app false (fun e ↦ PEmpty.elim e)

private abbrev maMul {Γ : Cxt.{0, 0, 0, 0} monoidActionSig}
    (a b : Tm monoidActionSig Γ false) : Tm monoidActionSig Γ false :=
  Tm.app true (fun i ↦ match i with | false => a | true => b)

private abbrev maAct {Γ : Cxt.{0, 0, 0, 0} monoidActionSig}
    (m : Tm monoidActionSig Γ false) (x : Tm monoidActionSig Γ true) :
    Tm monoidActionSig Γ true :=
  Tm.app () (fun i ↦ match i with | false => m | true => x)

private abbrev maVarM0 : Tm monoidActionSig monoidActionCxt false := Tm.var (0 : Fin 2)
private abbrev maVarM1 : Tm monoidActionSig monoidActionCxt false := Tm.var (1 : Fin 2)
private abbrev maVarX : Tm monoidActionSig monoidActionCxt true := Tm.var ()

/-- Equational theory of a left monoid action (3 axioms across two distinct sorts):
`mul one m ≐ m`, `act one x ≐ x`, and `act (mul m₀ m₁) x ≐ act m₀ (act m₁ x)`. -/
def monoidActionTheory : Fin 3 → Equation.{0, 0, 0, 0} monoidActionSig
  | ⟨0, _⟩ => ⟨monoidActionCxt, false, maMul maOne maVarM0, maVarM0⟩
  | ⟨1, _⟩ => ⟨monoidActionCxt, true, maAct maOne maVarX, maVarX⟩
  | ⟨2, _⟩ => ⟨monoidActionCxt, true, maAct (maMul maVarM0 maVarM1) maVarX,
      maAct maVarM0 (maAct maVarM1 maVarX)⟩

/-- Derived left-unit action equation `act (mul one m₀) x ≐ act m₀ x`. -/
def monoidActionLeftUnitEq : Equation.{0, 0, 0, 0} monoidActionSig :=
  ⟨monoidActionCxt, true, maAct (maMul maOne maVarM0) maVarX, maAct maVarM0 maVarX⟩

/-- Action commutativity equation `act m₀ (act m₁ x) ≐ act m₁ (act m₀ x)` (unprovable in
`monoidActionTheory`). -/
def monoidActionCommEq : Equation.{0, 0, 0, 0} monoidActionSig :=
  ⟨monoidActionCxt, true, maAct maVarM0 (maAct maVarM1 maVarX),
    maAct maVarM1 (maAct maVarM0 maVarX)⟩

/-- Concrete non-commutative two-sorted set model of `monoidActionSig`: the 27-element
transformation monoid `Fin 3 → Fin 3` acting by evaluation on `Fin 3`. -/
def fin3ActionModel : SetModel.{0, 0, 0, 0} monoidActionSig where
  Den b := match b with
    | false => Fin 3 → Fin 3
    | true => Fin 3
  den {b} x := match b, x with
    | false, ⟨false, _⟩ => id
    | false, ⟨true, args⟩ => fun k ↦ args false (args true k)
    | true, ⟨(), args⟩ => args false (args true)

private theorem fin3ActionModel_satisfies :
    ∀ i : Fin 3, fin3ActionModel.Satisfies (monoidActionTheory i) := by
  intro i
  rw [SetModel.satisfies_iff, SetModel.equal_iff]
  intro ρ
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- Joint non-vacuity and sharpness witness for Birkhoff's completeness theorem on a genuine
non-commutative two-sorted algebra:
1. The theory `monoidActionTheory` has a concrete non-degenerate model (`fin3ActionModel`,
   whose carriers have cardinalities 27 and 3).
2. The derived equation `monoidActionLeftUnitEq` (`act (mul one m₀) x ≐ act m₀ x`) is both
   semantically entailed (over setoid models and set models) and derivable.
3. Action commutativity `monoidActionCommEq` (`act m₀ (act m₁ x) ≐ act m₁ (act m₀ x)`) is
   neither semantically entailed nor derivable, witnessing consistency and non-triviality. -/
theorem monoidAction_witness :
    (∀ i, fin3ActionModel.Satisfies (monoidActionTheory i)) ∧
    Entails.{0, 0, 0, 0, 0, 0, 0} monoidActionTheory monoidActionLeftUnitEq ∧
    SetModel.Entails.{0, 0, 0, 0, 0, 0, 0} monoidActionTheory monoidActionLeftUnitEq ∧
    Derives monoidActionTheory monoidActionLeftUnitEq.cxt
      monoidActionLeftUnitEq.lhs monoidActionLeftUnitEq.rhs ∧
    ¬ Entails.{0, 0, 0, 0, 0, 0, 0} monoidActionTheory monoidActionCommEq ∧
    ¬ SetModel.Entails.{0, 0, 0, 0, 0, 0, 0} monoidActionTheory monoidActionCommEq ∧
    ¬ Derives monoidActionTheory monoidActionCommEq.cxt
      monoidActionCommEq.lhs monoidActionCommEq.rhs := by
  have hderGood : Derives monoidActionTheory monoidActionLeftUnitEq.cxt
      monoidActionLeftUnitEq.lhs monoidActionLeftUnitEq.rhs := by
    refine Derives.app (Sig := monoidActionSig) (E := monoidActionTheory)
      (Γ := monoidActionCxt) (s := true) () (fun i ↦ ?_)
    match i with
    | false => exact Derives.hyp (E := monoidActionTheory) (0 : Fin 3)
    | true => exact Derives.refl maVarX
  have hentGood : Entails.{0, 0, 0, 0, 0, 0, 0} monoidActionTheory monoidActionLeftUnitEq :=
    derives_implies_entails hderGood
  have hsetGood :
      SetModel.Entails.{0, 0, 0, 0, 0, 0, 0} monoidActionTheory monoidActionLeftUnitEq :=
    SetModel.derives_implies_entails hderGood
  have hnotSetBad :
      ¬ SetModel.Entails.{0, 0, 0, 0, 0, 0, 0} monoidActionTheory monoidActionCommEq := by
    intro h
    rw [SetModel.entails_iff] at h
    have hsat := h fin3ActionModel fin3ActionModel_satisfies
    rw [SetModel.satisfies_iff, SetModel.equal_iff] at hsat
    let ρ : fin3ActionModel.Env monoidActionCxt := fun b ↦ match b with
      | false => fun k ↦ match k with
          | ⟨0, _⟩ => fun _ ↦ (0 : Fin 3)
          | ⟨1, _⟩ => fun _ ↦ (1 : Fin 3)
      | true => fun _ ↦ (0 : Fin 3)
    have h01 : (0 : Fin 3) = (1 : Fin 3) := hsat ρ
    exact absurd h01 (by decide)
  have hnotEntBad :
      ¬ Entails.{0, 0, 0, 0, 0, 0, 0} monoidActionTheory monoidActionCommEq :=
    fun h ↦ hnotSetBad
      ((SetModel.entails_iff_setoid_entails monoidActionTheory monoidActionCommEq).2 h)
  have hnotDerBad : ¬ Derives monoidActionTheory monoidActionCommEq.cxt
      monoidActionCommEq.lhs monoidActionCommEq.rhs :=
    fun h ↦ hnotEntBad (derives_implies_entails h)
  exact ⟨fin3ActionModel_satisfies, hentGood, hsetGood, hderGood,
    hnotEntBad, hnotSetBad, hnotDerBad⟩

/-- Infinitary signature with a single sort and a countably-many-ary (`ℕ`-indexed) operator,
illustrating the absence of finiteness restrictions on arities (Section 1, item 4). -/
@[expose]
def infinitarySig : Signature.{0, 0, 0} where
  Sorts := Unit
  Ops :=
    { Command := fun _ ↦ Unit
      Response := fun _ ↦ ℕ
      next := fun _ _ ↦ () }

private abbrev infOp {Γ : Cxt.{0, 0, 0, 0} infinitarySig}
    (args : ℕ → Tm infinitarySig Γ ()) : Tm infinitarySig Γ () :=
  Tm.app () args

/-- Single-variable context for the infinitary-arity witness. -/
abbrev infinitaryCxtOne : Cxt.{0, 0, 0, 0} infinitarySig := fun _ ↦ Unit

/-- Two-variable context for the infinitary-arity witness. -/
abbrev infinitaryCxtTwo : Cxt.{0, 0, 0, 0} infinitarySig := fun _ ↦ Bool

/-- Infinitary idempotence axiom `infOp (fun _ ↦ x) ≐ x`. -/
def infinitaryIdempTheory : Unit → Equation.{0, 0, 0, 0} infinitarySig :=
  fun _ ↦ ⟨infinitaryCxtOne, (), infOp (fun _ ↦ Tm.var ()), Tm.var ()⟩

/-- Iterated infinitary equation `infOp (fun _ ↦ infOp (fun _ ↦ x)) ≐ x`. -/
def infinitaryIterEq : Equation.{0, 0, 0, 0} infinitarySig :=
  ⟨infinitaryCxtOne, (), infOp (fun _ ↦ infOp (fun _ ↦ Tm.var ())), Tm.var ()⟩

/-- Equation equating two distinct variables `var false ≐ var true` in `infinitarySig`. -/
def infinitaryDistinctEq : Equation.{0, 0, 0, 0} infinitarySig :=
  ⟨infinitaryCxtTwo, (), Tm.var false, Tm.var true⟩

/-- Witness for Birkhoff's completeness on an infinitary (`ℕ`-ary) signature: given the
idempotence axiom `infinitaryIdempTheory`, the iterated equation `infinitaryIterEq` is
semantically entailed and derivable, whereas equating two distinct variables
(`infinitaryDistinctEq`) is neither entailed nor derivable (refuted on the diagonal algebra on
`ℕ → Bool`). -/
theorem infinitary_completeness_witness :
    Entails.{0, 0, 0, 0, 0, 0, 0} infinitaryIdempTheory infinitaryIterEq ∧
    Derives infinitaryIdempTheory infinitaryIterEq.cxt
      infinitaryIterEq.lhs infinitaryIterEq.rhs ∧
    ¬ Entails.{0, 0, 0, 0, 0, 0, 0} infinitaryIdempTheory infinitaryDistinctEq ∧
    ¬ Derives infinitaryIdempTheory infinitaryDistinctEq.cxt
      infinitaryDistinctEq.lhs infinitaryDistinctEq.rhs := by
  have hderIter : Derives infinitaryIdempTheory infinitaryIterEq.cxt
      infinitaryIterEq.lhs infinitaryIterEq.rhs := by
    have hstep : Derives infinitaryIdempTheory infinitaryCxtOne
        (infOp (fun _ ↦ infOp (fun _ ↦ Tm.var ())))
        (infOp (fun _ ↦ Tm.var ())) :=
      Derives.app (Sig := infinitarySig) (E := infinitaryIdempTheory)
        (Γ := infinitaryCxtOne) (s := ()) () (fun _ ↦ Derives.hyp ())
    exact Derives.trans hstep (Derives.hyp ())
  have hentIter : Entails.{0, 0, 0, 0, 0, 0, 0} infinitaryIdempTheory infinitaryIterEq :=
    derives_implies_entails hderIter
  have hnotEntDistinct :
      ¬ Entails.{0, 0, 0, 0, 0, 0, 0} infinitaryIdempTheory infinitaryDistinctEq := by
    intro h
    let M : SetModel.{0, 0, 0, 0} infinitarySig :=
      { Den := fun _ ↦ ℕ → Bool
        den := fun a n ↦ a.args n n }
    have hM : ∀ i, M.Satisfies (infinitaryIdempTheory i) := by
      intro i
      rw [SetModel.satisfies_iff, SetModel.equal_iff]
      intro ρ
      rfl
    have hset : SetModel.Entails.{0, 0, 0, 0, 0, 0, 0}
        infinitaryIdempTheory infinitaryDistinctEq :=
      (SetModel.entails_iff_setoid_entails infinitaryIdempTheory infinitaryDistinctEq).2 h
    rw [SetModel.entails_iff] at hset
    have hsat := hset M hM
    rw [SetModel.satisfies_iff, SetModel.equal_iff] at hsat
    let ρ : M.Env infinitaryCxtTwo := fun _ b _ ↦ b
    have hft : (fun _ : ℕ ↦ false) = (fun _ : ℕ ↦ true) := hsat ρ
    have h0 : false = true := congrFun hft 0
    exact Bool.noConfusion h0
  have hnotDerDistinct : ¬ Derives infinitaryIdempTheory infinitaryDistinctEq.cxt
      infinitaryDistinctEq.lhs infinitaryDistinctEq.rhs :=
    fun h ↦ hnotEntDistinct (derives_implies_entails h)
  exact ⟨hentIter, hderIter, hnotEntDistinct, hnotDerDistinct⟩

end Witnesses

end Papers.arxiv_2111_07936

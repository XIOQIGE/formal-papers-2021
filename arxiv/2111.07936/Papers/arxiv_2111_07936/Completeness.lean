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

public import Papers.arxiv_2111_07936.Semantics

/-!
# Universal Term Model and Birkhoff's Completeness Theorem

This module formalizes Section 7 of Andreas Abel, *"Birkhoff's Completeness Theorem for
Multi-Sorted Algebras Formalized in Agda"* (`arXiv:2111.07936`).

## Main definitions

* `Papers.arxiv_2111_07936.tmSetoid`, `Papers.arxiv_2111_07936.tmInterp`,
  `Papers.arxiv_2111_07936.termModel`: The universal (term) setoid model for a family of
  equations `E` and context `Γ`, interpreting each sort `s` by `Tm Sig Γ s` equipped with
  derivable equality `E ⊢ Γ ▷ _ ≡ _` (Section 7.1).
* `Papers.arxiv_2111_07936.idSub`: The identity substitution `σ₀` sending each variable `x`
  to `Tm.var x` (Section 7.1).
* `Papers.arxiv_2111_07936.SetoidModel.ulift`: Universe lifting of a `SetoidModel` preserving
  equational satisfaction.

## Main results

* `Papers.arxiv_2111_07936.subst_idSub`: `idSub` acts as the identity up to derivable
  equality (`identity`, Section 7.1).
* `Papers.arxiv_2111_07936.eval_termModel`: Evaluation in the term model agrees with
  parallel substitution up to derivable equality (`evaluation`, Section 7.1).
* `Papers.arxiv_2111_07936.termModel_satisfies`: The term model satisfies every equation in
  `E` (`valid`, Section 7.1).
* `Papers.arxiv_2111_07936.completeness`: Birkhoff's completeness theorem for multi-sorted
  algebras (Section 7.2): any equation semantically entailed over setoid models at the term
  universe is derivable in equational logic.
* `Papers.arxiv_2111_07936.completeness_ulift`,
  `Papers.arxiv_2111_07936.entails_iff_derives`: Universe-lifted completeness and full
  soundness-and-completeness equivalence.
-/

public section

namespace Papers.arxiv_2111_07936

universe uS uO uA uV uI uM uW

/-! ### Section 7.1: Universal (Term) Model -/

/-- Derivable equality `E ⊢ Γ ▷ _ ≡ _` is an equivalence relation on `Tm Sig Γ s`
(Section 7.1). -/
theorem derives_equivalence {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) (s : Sig.Sorts) :
    Equivalence (Derives E Γ (s := s)) where
  refl := Derives.refl
  symm := Derives.sym
  trans := Derives.trans

/-- The setoid of open terms `Tm Sig Γ s` quotiented by derivable equality `E ⊢ Γ ▷ _ ≡ _`
(`TmSetoid`, Section 7.1). -/
@[expose]
def tmSetoid {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) (s : Sig.Sorts) :
    Setoid (Tm Sig Γ s) where
  r := Derives E Γ
  iseqv := derives_equivalence E Γ s

/-- Interpretation of operators in the term model (`tmInterp`, Section 7.1): an operator is
interpreted by syntactic application `Tm.app`, which preserves derivable equality by the
congruence rule `Derives.app`. -/
def tmInterp {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) {s : Sig.Sorts} :
    (Sig.Ops.extSetoid (Tm Sig Γ) (tmSetoid E Γ) s).r →r (tmSetoid E Γ s).r where
  toFun x := Tm.app x.cmd x.args
  map_rel' := by
    rintro _ _ ⟨op, _, _, hargs⟩
    exact Derives.app op hargs

/-- Applying `tmInterp` yields syntactic operator application `Tm.app`. -/
@[simp]
theorem tmInterp_apply {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) {s : Sig.Sorts}
    (x : Sig.Ops.Ext (Tm Sig Γ) s) :
    tmInterp E Γ x = Tm.app x.cmd x.args := by
  rw [tmInterp]
  exact Eq.refl _

/-- The universal (term) setoid model `M Γ` for a family of equations `E` and context `Γ`
(Section 7.1). Its carrier universe is `max uS uO uA uV`, the universe of `Tm Sig Γ s`. -/
@[expose]
def termModel {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) :
    SetoidModel.{uS, uO, uA, max uS uO uA uV} Sig where
  Den := Tm Sig Γ
  setoid := tmSetoid E Γ
  den := tmInterp E Γ

/-- The identity substitution `σ₀ : Sub Sig Γ Γ` sending each variable to `Tm.var x`
(Section 7.1). -/
def idSub {Sig : Signature.{uS, uO, uA}} (Γ : Cxt.{uS, uO, uA, uV} Sig) : Sub Sig Γ Γ :=
  fun _ x ↦ Tm.var x

/-- Value of the identity substitution `idSub Γ` on a variable `x : Γ s`. -/
@[simp]
theorem idSub_apply {Sig : Signature.{uS, uO, uA}} (Γ : Cxt.{uS, uO, uA, uV} Sig)
    (s : Sig.Sorts) (x : Γ s) :
    idSub Γ s x = Tm.var x := by
  rw [idSub]

/-- `idSub` acts as the identity on terms up to derivable equality (`identity`, Section 7.1):
`E ⊢ Γ ▷ t [ σ₀ ] ≡ t`. -/
theorem subst_idSub {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts}
    (t : Tm Sig Γ s) :
    Derives E Γ (t.subst (idSub Γ)) t := by
  induction t using Tm.recOn' with
  | hvar x f =>
    simp only [Tm.subst_var', idSub_apply]
    exact Derives.base x (fun e ↦ PEmpty.elim e) f
  | happ op args ih =>
    simp only [Tm.subst_app]
    exact Derives.app op ih

/-- Evaluation in the term model equals parallel substitution up to derivable equality
(`evaluation`, Section 7.1): `E ⊢ Γ ▷ ⟦ t ⟧ (termModel E Γ) σ ≡ t [ σ ]`. -/
theorem eval_termModel {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig)
    {Γ Δ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts}
    (t : Tm Sig Δ s) (σ : Sub Sig Γ Δ) :
    Derives E Γ ((termModel E Γ).eval t σ) (t.subst σ) := by
  let ρ : (termModel E Γ).Env Δ := σ
  change Derives E Γ ((termModel E Γ).eval t ρ) (t.subst σ)
  induction t using Tm.recOn' with
  | hvar x f =>
    rw [SetoidModel.eval_var', Tm.subst_var']
    exact Derives.refl (σ _ x)
  | happ op args ih =>
    rw [SetoidModel.eval_app, Tm.subst_app]
    change Derives E Γ (tmInterp E Γ ⟨op, fun i ↦ (termModel E Γ).eval (args i) ρ⟩)
      (Tm.app op fun i ↦ (args i).subst σ)
    rw [tmInterp_apply]
    exact Derives.app op ih

/-- The universal term model satisfies every equation in `E` (`valid`, Section 7.1). -/
theorem termModel_satisfies {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) (i : I) :
    (termModel E Γ).Satisfies (E i) := by
  refine (SetoidModel.satisfies_iff _ _).2 ((SetoidModel.equal_iff _ _ _).2 (fun σ ↦ ?_))
  have h₁ : Derives E Γ ((termModel E Γ).eval (E i).lhs σ) ((E i).lhs.subst σ) :=
    eval_termModel E (E i).lhs σ
  have h₂ : Derives E Γ ((E i).lhs.subst σ) ((E i).rhs.subst σ) :=
    Derives.sub (Derives.hyp i) σ
  have h₃ : Derives E Γ ((E i).rhs.subst σ) ((termModel E Γ).eval (E i).rhs σ) :=
    Derives.sym (eval_termModel E (E i).rhs σ)
  exact Derives.trans h₁ (Derives.trans h₂ h₃)

/-! ### Section 7.2: Birkhoff's Completeness Theorem -/

/-- **Birkhoff's Completeness Theorem for Multi-Sorted Algebras** (Section 7.2): any equation
`t ≐ t'` that is valid in every `SetoidModel` of size `max uS uO uA uV` (the size of the term
model) satisfying `E` is derivable from `E` in equational logic (`E ⊢ Γ ▷ t ≡ t'`). -/
theorem completeness {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t t' : Tm Sig Γ s}
    (hV : Entails.{uS, uO, uA, uV, uV, uI, max uS uO uA uV} E ⟨Γ, s, t, t'⟩) :
    Derives E Γ t t' := by
  have hsat : (termModel E Γ).Equal t t' :=
    (SetoidModel.satisfies_iff _ _).1
      (((entails_iff E ⟨Γ, s, t, t'⟩).1 hV) (termModel E Γ) (termModel_satisfies E Γ))
  have h₁ : Derives E Γ t (t.subst (idSub Γ)) :=
    Derives.sym (subst_idSub E t)
  have h₂ : Derives E Γ (t.subst (idSub Γ)) ((termModel E Γ).eval t (idSub Γ)) :=
    Derives.sym (eval_termModel E t (idSub Γ))
  have h₃ : Derives E Γ ((termModel E Γ).eval t (idSub Γ))
      ((termModel E Γ).eval t' (idSub Γ)) :=
    (SetoidModel.equal_iff _ _ _).1 hsat (idSub Γ)
  have h₄ : Derives E Γ ((termModel E Γ).eval t' (idSub Γ)) (t'.subst (idSub Γ)) :=
    eval_termModel E t' (idSub Γ)
  have h₅ : Derives E Γ (t'.subst (idSub Γ)) t' :=
    subst_idSub E t'
  exact Derives.trans h₁ (Derives.trans h₂ (Derives.trans h₃ (Derives.trans h₄ h₅)))

/-- Combined soundness and completeness at the term-model universe `max uS uO uA uV`. -/
theorem entails_iff_derives_tm {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (eq : Equation.{uS, uO, uA, uV} Sig) :
    Entails.{uS, uO, uA, uV, uV, uI, max uS uO uA uV} E eq ↔
      Derives E eq.cxt eq.lhs eq.rhs :=
  ⟨fun hV ↦ completeness E hV, fun h ↦ derives_implies_entails h⟩

/-! ### Universe Lifting of Setoid Models -/

namespace SetoidModel

/-- Lift a `SetoidModel` from carrier universe `uM` to `max uM uW` via `ULift`. -/
@[expose]
def ulift {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig) :
    SetoidModel.{uS, uO, uA, max uM uW} Sig where
  Den s := ULift.{uW} (M.Den s)
  setoid s :=
    { r := fun a b ↦ (M.setoid s).r a.down b.down
      iseqv :=
        { refl := fun a ↦ (M.setoid s).refl a.down
          symm := fun h ↦ (M.setoid s).symm h
          trans := fun h₁ h₂ ↦ (M.setoid s).trans h₁ h₂ } }
  den :=
    { toFun := fun x ↦ ULift.up (M.den ⟨x.cmd, fun i ↦ (x.args i).down⟩)
      map_rel' := by
        rintro _ _ ⟨op, _, _, hargs⟩
        exact M.den.map_rel (IndexedContainer.ExtRel.mk op _ _ hargs) }

/-- Evaluation in `M.ulift` computes the lifted evaluation in `M`. -/
theorem eval_ulift {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (t : Tm Sig Γ s)
    (ρ : (SetoidModel.ulift.{uS, uO, uA, uM, uW} M).Env Γ) :
    ((SetoidModel.ulift.{uS, uO, uA, uM, uW} M).eval t ρ).down =
      M.eval t (fun s' x ↦ (ρ s' x).down) := by
  induction t using Tm.recOn' with
  | hvar x f =>
    rw [SetoidModel.eval_var', SetoidModel.eval_var']
  | happ op args ih =>
    rw [SetoidModel.eval_app, SetoidModel.eval_app]
    change M.den ⟨op, fun i ↦ ((SetoidModel.ulift.{uS, uO, uA, uM, uW} M).eval (args i) ρ).down⟩ =
      M.den ⟨op, fun i ↦ M.eval (args i) (fun s' x ↦ (ρ s' x).down)⟩
    congr 1
    exact congrArg (IndexedContainer.Ext.mk op) (funext ih)

/-- Universe lifting preserves equation satisfaction. -/
theorem ulift_satisfies_iff {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) (eq : Equation.{uS, uO, uA, uV} Sig) :
    (SetoidModel.ulift.{uS, uO, uA, uM, uW} M).Satisfies eq ↔ M.Satisfies eq := by
  rw [SetoidModel.satisfies_iff, SetoidModel.equal_iff,
      SetoidModel.satisfies_iff, SetoidModel.equal_iff]
  constructor
  · intro h ρ
    let ρ' : (SetoidModel.ulift.{uS, uO, uA, uM, uW} M).Env eq.cxt := fun s x ↦ ULift.up (ρ s x)
    have h' := h ρ'
    change (M.setoid eq.srt).r
      ((SetoidModel.ulift.{uS, uO, uA, uM, uW} M).eval eq.lhs ρ').down
      ((SetoidModel.ulift.{uS, uO, uA, uM, uW} M).eval eq.rhs ρ').down at h'
    rw [eval_ulift, eval_ulift] at h'
    exact h'
  · intro h ρ
    change (M.setoid eq.srt).r
      ((SetoidModel.ulift.{uS, uO, uA, uM, uW} M).eval eq.lhs ρ).down
      ((SetoidModel.ulift.{uS, uO, uA, uM, uW} M).eval eq.rhs ρ).down
    rw [eval_ulift, eval_ulift]
    exact h (fun s x ↦ (ρ s x).down)

end SetoidModel

/-- Birkhoff's completeness theorem at any carrier universe `max uS uO uA uV uM` at least as
large as the term-model universe. -/
theorem completeness_ulift {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t t' : Tm Sig Γ s}
    (hV : Entails.{uS, uO, uA, uV, uV, uI, max uS uO uA uV uM} E ⟨Γ, s, t, t'⟩) :
    Derives E Γ t t' := by
  rw [entails_iff] at hV
  refine completeness E ?_
  rw [entails_iff]
  intro M hM
  have hM' : ∀ i, (SetoidModel.ulift.{uS, uO, uA, max uS uO uA uV, uM} M).Satisfies (E i) :=
    fun i ↦ (SetoidModel.ulift_satisfies_iff.{uS, uO, uA, uV, max uS uO uA uV, uM} M (E i)).2 (hM i)
  exact (SetoidModel.ulift_satisfies_iff.{uS, uO, uA, uV, max uS uO uA uV, uM} M
    ⟨Γ, s, t, t'⟩).1 (hV (SetoidModel.ulift.{uS, uO, uA, max uS uO uA uV, uM} M) hM')

/-- Combined soundness and completeness at any carrier universe `max uS uO uA uV uM`. -/
theorem entails_iff_derives {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (eq : Equation.{uS, uO, uA, uV} Sig) :
    Entails.{uS, uO, uA, uV, uV, uI, max uS uO uA uV uM} E eq ↔
      Derives E eq.cxt eq.lhs eq.rhs :=
  ⟨fun hV ↦ completeness_ulift.{uS, uO, uA, uV, uI, uM} E hV,
   fun h ↦ derives_implies_entails h⟩

end Papers.arxiv_2111_07936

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

public import Papers.arxiv_2111_07936.Defs

/-!
# Semantics of Open Terms, Equational Logic, and Soundness

This module formalizes Sections 5 and 6 of Andreas Abel, *"Birkhoff's Completeness Theorem for
Multi-Sorted Algebras Formalized in Agda"* (`arXiv:2111.07936`).

## Main definitions

* `Papers.arxiv_2111_07936.SetoidModel.Env`,
  `Papers.arxiv_2111_07936.SetoidModel.envSetoid`: Environments mapping sorted variables to
  model elements, equipped with pointwise setoid equivalence (Section 5).
* `Papers.arxiv_2111_07936.SetoidModel.eval`: Interpretation `⟦ t ⟧` of an open term as a
  congruence-preserving homomorphism from `envSetoid` to the sort's setoid (Section 5).
* `Papers.arxiv_2111_07936.SetoidModel.Equal`,
  `Papers.arxiv_2111_07936.SetoidModel.Satisfies`,
  `Papers.arxiv_2111_07936.Entails`: Semantic equality, satisfaction `M ⊨ eq`,
  and semantic entailment `E ⊃ eq` (Sections 5 and 6).

## Main results

* `Papers.arxiv_2111_07936.SetoidModel.equal_equivalence`: Semantic equality in a model is
  an equivalence relation (Section 5).
* `Papers.arxiv_2111_07936.SetoidModel.eval_subst`: The substitution lemma
  `⟦ t [ σ ] ⟧ ρ ≈ ⟦ t ⟧ (⟦ σ ⟧s ρ)` (Section 5.1).
* `Papers.arxiv_2111_07936.sound`,
  `Papers.arxiv_2111_07936.derives_implies_entails`: Soundness of the equational inference
  rules in every satisfying setoid model at any universe level (Section 6.2).
-/

public section

namespace Papers.arxiv_2111_07936

universe uS uO uA uV uW uI uM

/-! ### Section 5: Interpretation of Terms in a Setoid Model -/

namespace SetoidModel

/-- An environment for context `Γ` in a setoid model `M` assigns to each variable `x : Γ s`
an element of `M.Den s` (Section 5). -/
abbrev Env {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    (Γ : Cxt.{uS, uO, uA, uV} Sig) : Type (max uS uV uM) :=
  ∀ s : Sig.Sorts, Γ s → M.Den s

/-- Pointwise setoid equivalence on environments `M.Env Γ` (Section 5). -/
def EnvRel {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    (Γ : Cxt.{uS, uO, uA, uV} Sig) (ρ ρ' : M.Env Γ) : Prop :=
  ∀ (s : Sig.Sorts) (x : Γ s), (M.setoid s).r (ρ s x) (ρ' s x)

/-- Pointwise environment equivalence is an equivalence relation (Section 5). -/
theorem envRel_equivalence {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) :
    Equivalence (M.EnvRel Γ) where
  refl ρ s x := (M.setoid s).refl (ρ s x)
  symm h s x := (M.setoid s).symm (h s x)
  trans h₁ h₂ s x := (M.setoid s).trans (h₁ s x) (h₂ s x)

/-- The setoid of environments for context `Γ` in model `M` (Section 5). -/
@[expose]
def envSetoid {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) :
    Setoid (M.Env Γ) where
  r := M.EnvRel Γ
  iseqv := M.envRel_equivalence Γ

/-- Explicit characterization of environment equivalence. -/
theorem envSetoid_rel_iff {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) {Γ : Cxt.{uS, uO, uA, uV} Sig}
    (ρ ρ' : M.Env Γ) :
    (M.envSetoid Γ).r ρ ρ' ↔ ∀ (s : Sig.Sorts) (x : Γ s), (M.setoid s).r (ρ s x) (ρ' s x) :=
  Iff.rfl

/-- Underlying evaluation function of a term `t : Tm Sig Γ s` in an environment `ρ : M.Env Γ`
(Section 5). -/
private def evalFun {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) {Γ : Cxt.{uS, uO, uA, uV} Sig} :
    ∀ {s : Sig.Sorts}, Tm Sig Γ s → M.Env Γ → M.Den s
  | s, IndexedW.sup (Sum.inl x) _, ρ => ρ s x
  | _, IndexedW.sup (Sum.inr op) args, ρ =>
    M.den ⟨op, fun i ↦ M.evalFun (args i) ρ⟩

private theorem evalFun_congr {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) {Γ : Cxt.{uS, uO, uA, uV} Sig} :
    ∀ {s : Sig.Sorts} (t : Tm Sig Γ s) {ρ ρ' : M.Env Γ},
      (M.envSetoid Γ).r ρ ρ' → (M.setoid s).r (M.evalFun t ρ) (M.evalFun t ρ')
  | s, IndexedW.sup (Sum.inl x) _, _, _, hρ => hρ s x
  | _, IndexedW.sup (Sum.inr op) args, _, _, hρ =>
    M.den.map_rel (IndexedContainer.ExtRel.mk op _ _ (fun i ↦ M.evalFun_congr (args i) hρ))

/-- Interpretation `⟦ t ⟧` of an open term `t : Tm Sig Γ s` as a setoid homomorphism
(`RelHom`, matching Agda's `Func`) from `M.envSetoid Γ` to `M.setoid s` (Section 5). -/
def eval {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (t : Tm Sig Γ s) :
    (M.envSetoid Γ).r →r (M.setoid s).r where
  toFun := M.evalFun t
  map_rel' hρ := M.evalFun_congr t hρ

/-- Evaluation of a raw variable term `var' x f` looks up `x` in the environment. -/
@[simp]
theorem eval_var' {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (x : Γ s)
    (f : (e : PEmpty.{uA + 1}) → Tm Sig Γ (PEmpty.elim e)) (ρ : M.Env Γ) :
    M.eval (Tm.var' x f) ρ = ρ s x := by
  rw [eval]
  exact Eq.refl _

/-- Evaluation of a canonical variable term `var x` looks up `x` in the environment. -/
@[simp]
theorem eval_var {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (x : Γ s) (ρ : M.Env Γ) :
    M.eval (Tm.var x) ρ = ρ s x :=
  M.eval_var' x (fun e ↦ PEmpty.elim e) ρ

/-- Evaluation of an operator application `app op args` applies `M.den` to the evaluated
arguments. -/
@[simp]
theorem eval_app {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (op : Sig.Op s)
    (args : (i : Sig.Arity op) → Tm Sig Γ (Sig.argSort op i)) (ρ : M.Env Γ) :
    M.eval (Tm.app op args) ρ = M.den ⟨op, fun i ↦ M.eval (args i) ρ⟩ := by
  rw [eval]
  exact Eq.refl _

/-- Term evaluation respects environment equivalence. -/
theorem eval_congr {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (t : Tm Sig Γ s)
    {ρ ρ' : M.Env Γ} (hρ : (M.envSetoid Γ).r ρ ρ') :
    (M.setoid s).r (M.eval t ρ) (M.eval t ρ') :=
  (M.eval t).map_rel hρ

/-- Semantic equality `Equal t t'` of two terms in a setoid model `M`: the two terms evaluate
to equivalent elements under every valuation of their free variables (Section 5). -/
def Equal {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (t t' : Tm Sig Γ s) : Prop :=
  ∀ ρ : M.Env Γ, (M.setoid s).r (M.eval t ρ) (M.eval t' ρ)

/-- Explicit characterization of semantic equality `M.Equal t t'`. -/
theorem equal_iff {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} (t t' : Tm Sig Γ s) :
    M.Equal t t' ↔ ∀ ρ : M.Env Γ, (M.setoid s).r (M.eval t ρ) (M.eval t' ρ) :=
  Iff.rfl

/-- Semantic equality in a setoid model is an equivalence relation (`isEquiv`, Section 5). -/
theorem equal_equivalence {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) (Γ : Cxt.{uS, uO, uA, uV} Sig) (s : Sig.Sorts) :
    Equivalence (M.Equal (Γ := Γ) (s := s)) where
  refl t ρ := (M.setoid s).refl (M.eval t ρ)
  symm h ρ := (M.setoid s).symm (h ρ)
  trans h₁ h₂ ρ := (M.setoid s).trans (h₁ ρ) (h₂ ρ)

/-! ### Section 5.1: Substitution Lemma -/

/-- Evaluation `⟦ σ ⟧s ρ` of a parallel substitution `σ : Sub Sig Γ Δ` in an environment
`ρ : M.Env Γ`, yielding an environment for `Δ` (Section 5.1). -/
def evalSub {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {Δ : Cxt.{uS, uO, uA, uW} Sig}
    (σ : Sub Sig Γ Δ) (ρ : M.Env Γ) : M.Env Δ :=
  fun s x ↦ M.eval (σ s x) ρ

/-- Value of `M.evalSub σ ρ` at sort `s` and variable `x`. -/
@[simp]
theorem evalSub_apply {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {Δ : Cxt.{uS, uO, uA, uW} Sig}
    (σ : Sub Sig Γ Δ) (ρ : M.Env Γ) (s : Sig.Sorts) (x : Δ s) :
    M.evalSub σ ρ s x = M.eval (σ s x) ρ := by
  rw [evalSub]

/-- Substitution lemma (Section 5.1): evaluating `t [ σ ]` in environment `ρ` is equivalent in
`M` to evaluating `t` in the substituted environment `⟦ σ ⟧s ρ`. -/
theorem eval_subst {Sig : Signature.{uS, uO, uA}} (M : SetoidModel.{uS, uO, uA, uM} Sig)
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {Δ : Cxt.{uS, uO, uA, uW} Sig}
    {s : Sig.Sorts} (t : Tm Sig Δ s) (σ : Sub Sig Γ Δ) (ρ : M.Env Γ) :
    (M.setoid s).r (M.eval (t.subst σ) ρ) (M.eval t (M.evalSub σ ρ)) := by
  induction t using Tm.recOn' with
  | hvar x f =>
    simp only [Tm.subst_var', eval_var', evalSub_apply]
    exact (M.setoid _).refl _
  | happ op args ih =>
    simp only [Tm.subst_app, eval_app]
    exact M.den.map_rel (IndexedContainer.ExtRel.mk op _ _ ih)

end SetoidModel

/-! ### Section 6: Satisfaction, Semantic Entailment, and Soundness -/

/-- Satisfaction `M ⊨ eq` of an equation `eq` in a setoid model `M` (Section 6). -/
def SetoidModel.Satisfies {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) (eq : Equation.{uS, uO, uA, uV} Sig) : Prop :=
  M.Equal eq.lhs eq.rhs

/-- Explicit characterization of equation satisfaction `M.Satisfies eq`. -/
theorem SetoidModel.satisfies_iff {Sig : Signature.{uS, uO, uA}}
    (M : SetoidModel.{uS, uO, uA, uM} Sig) (eq : Equation.{uS, uO, uA, uV} Sig) :
    M.Satisfies eq ↔ M.Equal eq.lhs eq.rhs :=
  Iff.rfl

/-- Semantic entailment `E ⊃ eq` over all setoid models at carrier universe `uM`: `eq` holds in
every `SetoidModel` of size `uM` that satisfies every equation in the family `E` (Section 6). -/
def Entails {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (eq : Equation.{uS, uO, uA, uW} Sig) : Prop :=
  ∀ (M : SetoidModel.{uS, uO, uA, uM} Sig), (∀ i, M.Satisfies (E i)) → M.Satisfies eq

/-- Explicit characterization of semantic entailment `Entails E eq`. -/
theorem entails_iff {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    (E : I → Equation.{uS, uO, uA, uV} Sig) (eq : Equation.{uS, uO, uA, uW} Sig) :
    Entails.{uS, uO, uA, uV, uW, uI, uM} E eq ↔
      ∀ (M : SetoidModel.{uS, uO, uA, uM} Sig), (∀ i, M.Satisfies (E i)) → M.Satisfies eq :=
  Iff.rfl

/-! ### Section 6.2: Soundness of the Inference Rules -/

/-- Soundness of equational logic (Section 6.2): in any setoid model `M` satisfying all
equations in `E`, every derivable equality `E ⊢ Γ ▷ t ≡ t'` holds semantically in `M`. -/
theorem sound {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    {E : I → Equation.{uS, uO, uA, uV} Sig}
    {M : SetoidModel.{uS, uO, uA, uM} Sig} (hV : ∀ i, M.Satisfies (E i))
    {Γ : Cxt.{uS, uO, uA, uV} Sig} {s : Sig.Sorts} {t t' : Tm Sig Γ s}
    (h : Derives E Γ t t') :
    M.Equal t t' := by
  induction h with
  | hyp i =>
    exact hV i
  | base x f f' =>
    intro ρ
    simp only [SetoidModel.eval_var']
    exact (M.setoid _).refl (ρ _ x)
  | app op _ ih =>
    intro ρ
    simp only [SetoidModel.eval_app]
    exact M.den.map_rel (IndexedContainer.ExtRel.mk op _ _ (fun i ↦ ih i ρ))
  | @sub Γ Δ s t t' _ σ ih =>
    intro ρ
    have h₁ := M.eval_subst t σ ρ
    have h₂ := ih (M.evalSub σ ρ)
    have h₃ := (M.setoid s).symm (M.eval_subst t' σ ρ)
    exact (M.setoid s).trans h₁ ((M.setoid s).trans h₂ h₃)
  | refl t =>
    exact (M.equal_equivalence _ _).refl t
  | sym _ ih =>
    exact (M.equal_equivalence _ _).symm ih
  | trans _ _ ih₁ ih₂ =>
    exact (M.equal_equivalence _ _).trans ih₁ ih₂

/-- Global soundness: every derivable equation is semantically entailed across all setoid models
at any carrier universe level `uM` (Section 6.2). -/
theorem derives_implies_entails {Sig : Signature.{uS, uO, uA}} {I : Type uI}
    {E : I → Equation.{uS, uO, uA, uV} Sig} {eq : Equation.{uS, uO, uA, uV} Sig}
    (h : Derives E eq.cxt eq.lhs eq.rhs) :
    Entails.{uS, uO, uA, uV, uV, uI, uM} E eq :=
  fun _ hV ↦ sound hV h

end Papers.arxiv_2111_07936

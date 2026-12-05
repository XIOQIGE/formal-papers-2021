module
/- Source paper attribution (adapted work):
   Authors: Chase Ford, Stefan Milius, and Lutz Schröder.
   Title: "Monads on Categories of Relational Structures", arXiv:2107.03880 (v1),
   https://arxiv.org/abs/2107.03880.
   Copyright © Matthew C. Ford and Stefan Milius and Lutz Schröder (2021),
   retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 disclaimer of warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2107_03880.AlgebraicTheories

/-!
# Relational Logic: Deduction System, Admissible Rules, and Soundness

We formalize the deduction system of relational logic for `κ`-ary relational algebraic theories
over an equality-expressing `λ`-ary Horn theory `H`, document and witness the statement
discrepancy in the literal `(RelAx)` rule on equality-concluding Horn axioms, repair the calculus
with `(RelAxEq)`, prove admissibility of `(Arity)`, `(Subterm)`, `(SubsR)`, and `(SubsD)`, and
establish soundness in every `A : Variety T`. The quotient free algebra `F X`, completeness
(`thm:free-alg`, `P:complete`), and cut admissibility are developed in `SyntacticFreeAlgebra`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `PaperRelDerivable`, `PaperDefDerivable`, `eqConclCounterHorn`, `unitEqModel`,
  `eqConclCounterTheory`, `nonempty_variety_eqConclCounterTheory`,
  `satisfiesJudgment_eqConclCounterTheory`, `not_paperRelDerivable_eqConclCounter`,
  `eqConclCounterTheory_refutes_literal_completeness`: literal 7-rule deduction system and
  non-vacuous counterexample on equality-concluding Horn axioms.
- `RelDerivable`, `DefDerivable`, `PaperRelDerivable.toRelDerivable`,
  `PaperDefDerivable.toDefDerivable`, `relDerivable_iff_paperRelDerivable`,
  `defDerivable_iff_paperDefDerivable`: repaired relational logic with `(RelAxEq)` and equivalence
  with the literal system when `H` has only relational conclusions.
- `DefDerivable.arity`, `DefDerivable.op_arg`, `DefDerivable.of_mem_subterms`,
  `RelDerivable.subterm`, `defDerivable_op_iff`, `RelDerivable.subst`, `DefDerivable.subst`,
  `RelDerivable.subst_hornModel`, `DefDerivable.subst_hornModel`: admissible arity, subterm, and
  substitution rules.
- `AlgSigma.SatisfiesJudgmentAt`, `RelDerivable.sound`, `DefDerivable.sound`: soundness of
  relational and definedness derivations in every `A : Variety T`.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 4 (`S:relational-logic`, `1561–1726`), Appendix C (`3357–3505`), and Appendix D
(`4027–4158`):
- `PaperRelDerivable`, `PaperDefDerivable`, `RelDerivable`, `DefDerivable` ↔ deduction rules of
  relational logic (`1585–1645`).
- `DefDerivable.arity`, `RelDerivable.subterm`, `defDerivable_op_iff` ↔ `L:admissible`
  (`1703–1726`, `3359–3379`) and `C:admissible` (`3381–3396`).
- `RelDerivable.subst`, `DefDerivable.subst`, `RelDerivable.subst_hornModel`,
  `DefDerivable.subst_hornModel` ↔ `P:substitution` (`3402–3504`).
- `RelDerivable.sound`, `DefDerivable.sound` ↔ soundness direction of `P:complete` (`4027–4158`).

## Formalization Notes

In `arXiv:2107.03880v1`, Definition 3.3 (`monad-presentations.tex:689–691`) permits `λ`-ary Horn
axioms `Φ ⇒ ψ` in `RelAx` whose conclusion `ψ` is either a `Π`-edge `α(f)` or a formal equality
`u = v` (used for antisymmetry in posets and `(Equal)` in metric spaces). However, the printed
rule `(RelAx)` (`monad-presentations.tex:1632–1639`) restricts to relational conclusions
`Φ ⇒ α(f) ∈ RelAx` and omits equality-concluding Horn axioms `Φ ⇒ (u = v) ∈ RelAx`. When `RelAx`
contains an equality-concluding Horn axiom `R(v₀, v₁) ⇒ v₀ = v₁` for a relation `R` outside
`Eq(x, y)`, the literal 7-rule system (`PaperRelDerivable`, `PaperDefDerivable`) cannot derive
`Eq(c(*), d(*))` from a variety axiom `R(c(*), d(*))` nor prove `H.IsModel` on the quotient term
structure `F X`, as witnessed below by `eqConclCounterTheory_refutes_literal_completeness`. Adding
the rule `(RelAxEq)` (`RelDerivable.relAxEq`), which derives `X ⊢ ψ(τ(u), τ(v))` for every
`ψ ∈ Eq(x, y)` whenever `Φ ⇒ (u = v) ∈ RelAx`, `X ⊢ τ · φ` (`φ ∈ Φ`), `X ⊢ τ(u)↓`, and
`X ⊢ τ(v)↓`, restores `thm:free-alg` and `P:complete` in full generality while agreeing with the
literal calculus whenever all axioms in `RelAx` have relational conclusions
(`relDerivable_iff_paperRelDerivable`).
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory

universe u

/-! ### 1. Literal 7-Rule Deduction System and Equality-Conclusion Counterexample -/

section LiteralSystem
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

mutual
/-- Literal relational derivability `X ⊢ e` using the 7 rules printed in `arXiv:2107.03880v1`. -/
inductive PaperRelDerivable (T : RelAlgTheory H κ) (X : RelStr sig) :
    RelEdge sig (Term T.signature X) → Prop where
  /-- `(Ctx)`: context edges hold over variable terms. -/
  | ctx {e : RelEdge sig X} (he : e ∈ X.edges) : PaperRelDerivable T X (e.map Term.var)
  /-- `(Mor)`: operation symbols preserve relations componentwise across their arities. -/
  | mor (α : sig.Symbol) (σ : T.signature.Op)
      (f : Fin (sig.arity α) → T.signature.arity σ → Term T.signature X) :
      (∀ j, PaperRelDerivable T X ⟨α, fun i ↦ f i j⟩) →
      (∀ i, PaperDefDerivable T X (.op σ (f i))) →
      PaperRelDerivable T X ⟨α, fun i ↦ .op σ (f i)⟩
  /-- `(I-Ar)`: implicit arity constraints inherited from subterms of variety axioms. -/
  | iar {ax : SigmaRelation T.signature} (hax : ax ∈ T.axioms) (σ : T.signature.Op)
      (h : T.signature.arity σ → Term T.signature ax.ctx)
      (hsub : Term.op σ h ∈ Term.tupleSubterms ax.edge.args)
      {b : RelEdge sig (T.signature.arity σ)} (hb : b ∈ (T.signature.arity σ).obj.edges)
      (τ : ax.ctx → Term T.signature X) :
      (∀ ⦃a : RelEdge sig ax.ctx⦄, a ∈ ax.ctx.obj.edges → PaperRelDerivable T X (a.map τ)) →
      (∀ y : ax.ctx, PaperDefDerivable T X (τ y)) →
      PaperRelDerivable T X (b.map (fun j ↦ (h j).subst τ))
  /-- Literal `(RelAx)`: instantiation of relational-concluding Horn axioms only. -/
  | relAx {Φ : Set (RelEdge sig lam.ord.ToType)} {hcard : Cardinal.mk Φ < lam}
      {c : RelEdge sig lam.ord.ToType} (hφ : ⟨Φ, hcard, .rel c⟩ ∈ H.axioms)
      (τ : lam.ord.ToType → Term T.signature X) :
      (∀ ⦃p⦄, p ∈ Φ → PaperRelDerivable T X (p.map τ)) →
      (∀ i, PaperDefDerivable T X (τ (c.args i))) →
      PaperRelDerivable T X (c.map τ)
  /-- `(Ax)`: instantiation of variety axioms of `T`. -/
  | ax {ax : SigmaRelation T.signature} (hax : ax ∈ T.axioms)
      (τ : ax.ctx → Term T.signature X) :
      (∀ ⦃a : RelEdge sig ax.ctx⦄, a ∈ ax.ctx.obj.edges → PaperRelDerivable T X (a.map τ)) →
      (∀ y : ax.ctx, PaperDefDerivable T X (τ y)) →
      PaperRelDerivable T X (ax.edge.map (Term.subst τ))

/-- Literal definedness derivability `X ⊢ t↓` using the 7 rules printed in `arXiv:2107.03880v1`. -/
inductive PaperDefDerivable (T : RelAlgTheory H κ) (X : RelStr sig) :
    Term T.signature X → Prop where
  /-- `(Var)`: every context variable is defined. -/
  | var (x : X) : PaperDefDerivable T X (.var x)
  /-- `(E-Ar)`: explicit arity introduction rule for operation terms `σ(f)`. -/
  | ear (σ : T.signature.Op) (f : T.signature.arity σ → Term T.signature X) :
      (∀ ⦃a : RelEdge sig (T.signature.arity σ)⦄,
        a ∈ (T.signature.arity σ).obj.edges → PaperRelDerivable T X (a.map f)) →
      (∀ i, PaperDefDerivable T X (f i)) →
      PaperDefDerivable T X (.op σ f)
end

end LiteralSystem

section Counterexample

/-- Singleton equality-edge set `{false(false, true)}` for `eqConclCounterHorn`. -/
@[expose] def eqConclEqEdges : Set (RelEdge (binRelSignature (ULift.{u} Bool)) Bool) :=
  {binRelEdge (ULift.up false) false true}

/-- `eqConclEqEdges` is finite. -/
instance instFiniteEqConclEqEdges : Finite eqConclEqEdges.{u} := Set.finite_singleton _

/-- Axiom scheme of `eqConclCounterHorn` with binary relations `false` (`≡`) and `true` (`R`),
including the equality-concluding Horn axiom `R(v₀, v₁) ⇒ v₀ = v₁`. -/
inductive EqConclCounterAxiom :
    HornFormula (binRelSignature (ULift.{u} Bool)) Cardinal.aleph0.{u} → Prop where
  /-- Reflexivity `⇒ v₀ ≡ v₀`. -/
  | refl : EqConclCounterAxiom ⟨∅, card_lt_of_finite_set _ _,
      .rel (binRelEdge (ULift.up false) (hornVar _ 0) (hornVar _ 0))⟩
  /-- Entailment of formal equality `v₀ ≡ v₁ ⇒ v₀ = v₁`. -/
  | eqOfEquiv : EqConclCounterAxiom
      ⟨{binRelEdge (ULift.up false) (hornVar _ 0) (hornVar _ 1)}, card_lt_of_finite_set _ _,
        .eq (hornVar _ 0) (hornVar _ 1)⟩
  /-- Explicit congruence for `≡` and `R` under `eqConclEqEdges`. -/
  | congr (α : (binRelSignature (ULift.{u} Bool)).Symbol) :
      EqConclCounterAxiom (congrHornFormula Cardinal.aleph0.{u} eqConclEqEdges.{u} α)
  /-- Equality-concluding Horn axiom `R(v₀, v₁) ⇒ v₀ = v₁`. -/
  | eqOfRel : EqConclCounterAxiom
      ⟨{binRelEdge (ULift.up true) (hornVar _ 0) (hornVar _ 1)}, card_lt_of_finite_set _ _,
        .eq (hornVar _ 0) (hornVar _ 1)⟩

/-- Concrete `ℵ₀`-ary Horn theory witnessing unprovability under the literal `(RelAx)` rule. -/
@[expose] def eqConclCounterHorn :
    HornTheory (binRelSignature (ULift.{u} Bool)) Cardinal.aleph0.{u} :=
  ⟨{φ | EqConclCounterAxiom φ}⟩

/-- `eqConclCounterHorn` expresses equality via `eqConclEqEdges = {v₀ ≡ v₁}`. -/
noncomputable instance instExpressesEqualityEqConclCounterHorn :
    eqConclCounterHorn.{u}.ExpressesEquality where
  eqEdges := eqConclEqEdges.{u}
  eqEdges_nonempty := ⟨_, rfl⟩
  card_eqEdges_lt := card_lt_of_finite_set eqConclEqEdges.{u} Cardinal.aleph0.{u}
  refl_axiom := by
    rintro ψ rfl
    have h : (binRelEdge (ULift.up false) false true).map
        (fun _ ↦ hornVar Cardinal.aleph0.{u} 0) =
        binRelEdge (ULift.up false) (hornVar _ 0) (hornVar _ 0) := by simp
    exact ⟨hornVar _ 0, card_lt_of_finite_set _ _, h ▸ EqConclCounterAxiom.refl⟩
  entails_eq x y := by
    let κ := evalHornVar Cardinal.aleph0.{u} x fun n ↦ if n = 1 then y else x
    simpa [κ] using HornEntails.step (H := eqConclCounterHorn.{u})
      (E := eqConclEqEdges.{u}.image (fun ψ ↦ ψ.map (substPair x y)))
      EqConclCounterAxiom.eqOfEquiv κ
      (by rintro _ rfl; exact HornEntails.base ⟨_, rfl, by simp [κ]⟩)
  congr_axiom α := ⟨congrVarLeft _ 2, congrVarRight _ 2,
    card_congrPremises_lt _ eqConclEqEdges.{u} α, injective_sumElim_congrVar _ 2,
    EqConclCounterAxiom.congr α⟩

/-- One-point model of `eqConclCounterHorn` with sole edge `* ≡ *`. -/
@[expose] def unitEqModel : HornModel eqConclCounterHorn.{u} where
  obj := ⟨PUnit.{u + 1}, {binRelEdge (ULift.up false) PUnit.unit PUnit.unit}⟩
  property := by
    let U : RelStr (binRelSignature (ULift.{u} Bool)) :=
      ⟨PUnit.{u + 1}, {binRelEdge (ULift.up false) PUnit.unit PUnit.unit}⟩
    change eqConclCounterHorn.{u}.IsModel U
    rw [HornTheory.isModel_def]
    rintro _ (_ | _ | ⟨α⟩ | _)
    · rw [RelStr.satisfiesFormula_def]; intro _ _
      exact (RelStr.models_iff U _).2 (by simp [U])
    · rw [RelStr.satisfiesFormula_def]; intro _ _
      exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    · exact satisfiesFormula_congrHornFormula (X := U)
        (fun _ _ _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _) α
    · rw [RelStr.satisfiesFormula_def]; intro _ _
      exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- `unitEqModel` is externally `ℵ₀`-presentable in `HornModel eqConclCounterHorn`. -/
instance instIsCardinalPresentableUnitEqModel :
    IsCardinalPresentable unitEqModel.{u} Cardinal.aleph0.{u} := by
  rw [isCardinalPresentable_hornModel_iff_card_lt_and_isCardinalGenerated]
  have _ : Finite unitEqModel.{u}.obj.edges := Set.finite_singleton _
  refine ⟨(hasCardinalLT_iff_cardinal_mk_lt PUnit.{u + 1} _).1
      (hasCardinalLT_of_finite PUnit.{u + 1} _ le_rfl),
    unitEqModel.{u}.obj.edges, Set.Subset.rfl,
    card_lt_of_finite_set unitEqModel.{u}.obj.edges Cardinal.aleph0.{u},
    fun _ he ↦ .base he⟩

/-- `unitEqModel` is internally `ℵ₀`-presentable in `HornModel eqConclCounterHorn`. -/
theorem isInternallyPresentable_unitEqModel :
    IsInternallyPresentable eqConclCounterHorn.{u} Cardinal.aleph0.{u} unitEqModel.{u} :=
  isInternallyPresentable_of_isCardinalPresentable eqConclCounterHorn.{u} unitEqModel.{u}

/-- Algebraic signature of `eqConclCounterTheory` with two operations `false`, `true` of arity
`unitEqModel`. -/
@[expose] def eqConclCounterSig : AlgSignature eqConclCounterHorn.{u} Cardinal.aleph0.{u} where
  Op := ULift.{u} Bool
  arity _ := unitEqModel.{u}
  isInternallyPresentable_arity _ := isInternallyPresentable_unitEqModel

/-- Single `Σ`-relation axiom `unitEqModel ⊢ R(c(*), d(*))` of `eqConclCounterTheory`. -/
@[expose] def eqConclCounterRel : SigmaRelation eqConclCounterSig.{u} where
  ctx := unitEqModel.{u}
  edge := binRelEdge (ULift.up true)
    (.op ⟨false⟩ (fun _ ↦ .var PUnit.unit)) (.op ⟨true⟩ (fun _ ↦ .var PUnit.unit))

/-- Relational algebraic theory over `eqConclCounterHorn` with `unitEqModel ⊢ R(c(*), d(*))`. -/
@[expose] def eqConclCounterTheory :
    RelAlgTheory eqConclCounterHorn.{u} Cardinal.aleph0.{u} where
  signature := eqConclCounterSig.{u}
  axioms := {eqConclCounterRel.{u}}
  isInternallyPresentable_ctx := by rintro _ rfl; exact isInternallyPresentable_unitEqModel

/-- Target equality judgment `c(*) ≡ d(*)` over `unitEqModel`. -/
@[expose] def eqConclCounterTarget :
    RelEdge (binRelSignature (ULift.{u} Bool))
      (Term eqConclCounterTheory.{u}.signature unitEqModel.{u}.obj) :=
  binRelEdge (ULift.up false)
    (.op ⟨false⟩ (fun _ ↦ .var PUnit.unit)) (.op ⟨true⟩ (fun _ ↦ .var PUnit.unit))

/-- Concrete inhabited algebra in `Variety eqConclCounterTheory` on `PUnit` with `Set.univ` edges,
witnessing non-vacuity of the counterexample variety. -/
theorem nonempty_variety_eqConclCounterTheory :
    ∃ A : Variety eqConclCounterTheory.{u}, Nonempty A := by
  let U : RelStr (binRelSignature (ULift.{u} Bool)) := ⟨PUnit.{u + 1}, Set.univ⟩
  let M : HornModel eqConclCounterHorn.{u} :=
    ⟨U, by
      rw [HornTheory.isModel_def]; rintro _ (_ | _ | ⟨α⟩ | _)
      · rw [RelStr.satisfiesFormula_def]; intro _ _; trivial
      · rw [RelStr.satisfiesFormula_def]; intro _ _
        exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
      · exact satisfiesFormula_congrHornFormula (X := U)
          (fun _ _ _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _) α
      · rw [RelStr.satisfiesFormula_def]; intro _ _
        exact Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩
  let A₀ : AlgSigma eqConclCounterSig.{u} :=
    ⟨M, fun _ ↦ ObjectProperty.homMk ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ trivial⟩⟩
  have hrel : A₀.Satisfies eqConclCounterRel.{u} := by
    rw [AlgSigma.satisfies_iff_exists_vals]
    intro v
    refine ⟨fun _ ↦ PUnit.unit, ?_, trivial⟩
    rintro ⟨i, hi⟩
    change i < 2 at hi
    rcases i with _ | _ | _
    · change Eval A₀ v.hom (.op (ULift.up false) _) PUnit.unit
      refine Eval.op (A := A₀) (e₀ := v.hom) (ULift.up false)
        (fun _ ↦ .var PUnit.unit) (fun _ ↦ PUnit.unit) ?_ (fun _ _ ↦ trivial)
      intro _; change Eval A₀ v.hom (.var PUnit.unit) (v.hom PUnit.unit)
      exact Eval.var PUnit.unit
    · change Eval A₀ v.hom (.op (ULift.up true) _) PUnit.unit
      refine Eval.op (A := A₀) (e₀ := v.hom) (ULift.up true)
        (fun _ ↦ .var PUnit.unit) (fun _ ↦ PUnit.unit) ?_ (fun _ _ ↦ trivial)
      intro _; change Eval A₀ v.hom (.var PUnit.unit) (v.hom PUnit.unit)
      exact Eval.var PUnit.unit
    · omega
  refine ⟨⟨A₀, (RelAlgTheory.isModel_iff eqConclCounterTheory.{u} A₀).2 ?_⟩, ⟨PUnit.unit⟩⟩
  rintro _ rfl
  exact hrel

/-- Every `A : Variety eqConclCounterTheory` semantically satisfies `unitEqModel ⊢ c(*) ≡ d(*)`. -/
theorem satisfiesJudgment_eqConclCounterTheory (A : Variety eqConclCounterTheory.{u}) :
    A.obj.SatisfiesJudgment unitEqModel.{u}.obj eqConclCounterTarget.{u} := by
  rw [AlgSigma.satisfiesJudgment_def]
  intro v
  have hsat := ((RelAlgTheory.isModel_iff eqConclCounterTheory.{u} A.obj).1 A.property) rfl
  obtain ⟨hdef, hedge⟩ := (AlgSigma.satisfies_iff A.obj eqConclCounterRel.{u}).1
    hsat (ObjectProperty.homMk v)
  refine ⟨hdef, ?_⟩
  let ac : A := evalVal A.obj v (eqConclCounterRel.{u}.edge.args 0) (hdef 0)
  let ad : A := evalVal A.obj v (eqConclCounterRel.{u}.edge.args 1) (hdef 1)
  have hR : binRelEdge (ULift.up true) ac ad ∈ A.obj.carrier.obj.edges := by
    convert hedge using 1
    exact RelEdge.mk_eq_mk_iff.2 (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  let κ := evalHornVar Cardinal.aleph0.{u} ac fun | 0 => ac | _ => ad
  have heq : ac = ad := by
    simpa [κ] using A.obj.carrier.satisfiesConcl_of_mem EqConclCounterAxiom.eqOfRel κ
      (by rintro _ rfl; simpa [κ] using hR)
  have hmod := (HornTheory.models_eqEdges_iff_eq eqConclCounterHorn.{u} A.obj.carrier ac ad).2 heq
    (binRelEdge (ULift.up false) false true) rfl
  rw [RelStr.models_iff, binRelEdge_map, substPair_false, substPair_true] at hmod
  convert hmod using 1
  exact RelEdge.mk_eq_mk_iff.2 (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private lemma paperRelDerivable_eqConclCounter_eq_args
    {e : RelEdge (binRelSignature (ULift.{u} Bool))
      (Term eqConclCounterTheory.{u}.signature unitEqModel.{u}.obj)}
    (h : PaperRelDerivable eqConclCounterTheory.{u} unitEqModel.{u}.obj e) :
    e.rel = ULift.up false → e.args 0 = e.args 1 := by
  refine @PaperRelDerivable.rec _ _ _ _ _ eqConclCounterTheory.{u} unitEqModel.{u}.obj
    (fun e _ ↦ e.rel = ULift.up false → e.args 0 = e.args 1) (fun _ _ ↦ True)
    ?ctx ?mor ?iar ?relAx ?ax ?var ?ear e h
  · rintro e₀ rfl _; rfl
  · intro α σ f _ _ ih_j _ hα
    exact congrArg (Term.op σ) (funext fun ⟨⟩ ↦ ih_j PUnit.unit hα)
  · intro _ _ _ _ _ b hb τ _ _ _ _ _
    have hb' : b = binRelEdge (ULift.up false) PUnit.unit PUnit.unit := hb
    rw [hb']; rfl
  · intro Φ hcard c hφ τ _ _ ih_p _ hc
    change EqConclCounterAxiom ⟨Φ, hcard, .rel c⟩ at hφ
    cases hφ with
    | refl => rfl
    | congr β =>
      have hβ : β = ULift.up false := hc
      subst hβ
      have hbase : τ (congrVarLeft _ 2 0) = τ (congrVarLeft _ 2 1) :=
        ih_p (Or.inr rfl) rfl
      have h0 : τ (congrVarLeft _ 2 0) = τ (congrVarRight _ 2 0) :=
        ih_p (Or.inl (Set.mem_iUnion.2 ⟨0, _, rfl, rfl⟩)) rfl
      have h1 : τ (congrVarLeft _ 2 1) = τ (congrVarRight _ 2 1) :=
        ih_p (Or.inl (Set.mem_iUnion.2 ⟨1, _, rfl, rfl⟩)) rfl
      exact h0.symm.trans (hbase.trans h1)
  · rintro ax rfl _ _ _ _ _ hrel
    cases ULift.up.inj hrel
  · intro _; trivial
  · intro _ _ _ _ _ _; trivial

/-- The semantically valid judgment `unitEqModel ⊢ c(*) ≡ d(*)` is unprovable in the literal 7-rule
system `PaperRelDerivable`. -/
theorem not_paperRelDerivable_eqConclCounter :
    ¬ PaperRelDerivable eqConclCounterTheory.{u} unitEqModel.{u}.obj eqConclCounterTarget.{u} := by
  intro h
  have heq := paperRelDerivable_eqConclCounter_eq_args h rfl
  cases heq

/-- Summary theorem witnessing that `eqConclCounterTheory` is non-vacuous, semantically entails
`unitEqModel ⊢ c(*) ≡ d(*)` in every algebra of the variety, yet cannot derive this judgment in the
literal 7-rule system without `(RelAxEq)`. -/
theorem eqConclCounterTheory_refutes_literal_completeness :
    (∃ A : Variety eqConclCounterTheory.{u}, Nonempty A) ∧
      (∀ A : Variety eqConclCounterTheory.{u},
        A.obj.SatisfiesJudgment unitEqModel.{u}.obj eqConclCounterTarget.{u}) ∧
      ¬ PaperRelDerivable eqConclCounterTheory.{u} unitEqModel.{u}.obj eqConclCounterTarget.{u} :=
  ⟨nonempty_variety_eqConclCounterTheory, satisfiesJudgment_eqConclCounterTheory,
    not_paperRelDerivable_eqConclCounter⟩

end Counterexample

/-! ### 2. Repaired Relational Logic with `(RelAxEq)` -/

section RepairedSystem
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  [H.ExpressesEquality] {κ : Cardinal.{u}} [Fact κ.IsRegular]

mutual
/-- Repaired relational derivability `X ⊢ e` over `T : RelAlgTheory H κ` and `X : RelStr sig`,
augmenting the 7 rules with `(RelAxEq)` for equality-concluding Horn axioms. -/
inductive RelDerivable (T : RelAlgTheory H κ) (X : RelStr sig) :
    RelEdge sig (Term T.signature X) → Prop where
  /-- `(Ctx)`: context edges hold over variable terms. -/
  | ctx {e : RelEdge sig X} (he : e ∈ X.edges) : RelDerivable T X (e.map Term.var)
  /-- `(Mor)`: operation symbols preserve relations componentwise across their arities. -/
  | mor (α : sig.Symbol) (σ : T.signature.Op)
      (f : Fin (sig.arity α) → T.signature.arity σ → Term T.signature X) :
      (∀ j, RelDerivable T X ⟨α, fun i ↦ f i j⟩) →
      (∀ i, DefDerivable T X (.op σ (f i))) →
      RelDerivable T X ⟨α, fun i ↦ .op σ (f i)⟩
  /-- `(I-Ar)`: implicit arity constraints inherited from subterms of variety axioms. -/
  | iar {ax : SigmaRelation T.signature} (hax : ax ∈ T.axioms) (σ : T.signature.Op)
      (h : T.signature.arity σ → Term T.signature ax.ctx)
      (hsub : Term.op σ h ∈ Term.tupleSubterms ax.edge.args)
      {b : RelEdge sig (T.signature.arity σ)} (hb : b ∈ (T.signature.arity σ).obj.edges)
      (τ : ax.ctx → Term T.signature X) :
      (∀ ⦃a : RelEdge sig ax.ctx⦄, a ∈ ax.ctx.obj.edges → RelDerivable T X (a.map τ)) →
      (∀ y : ax.ctx, DefDerivable T X (τ y)) →
      RelDerivable T X (b.map (fun j ↦ (h j).subst τ))
  /-- `(RelAx)`: instantiation of relational-concluding Horn axioms in `H.axioms`. -/
  | relAx {Φ : Set (RelEdge sig lam.ord.ToType)} {hcard : Cardinal.mk Φ < lam}
      {c : RelEdge sig lam.ord.ToType} (hφ : ⟨Φ, hcard, .rel c⟩ ∈ H.axioms)
      (τ : lam.ord.ToType → Term T.signature X) :
      (∀ ⦃p⦄, p ∈ Φ → RelDerivable T X (p.map τ)) →
      (∀ i, DefDerivable T X (τ (c.args i))) →
      RelDerivable T X (c.map τ)
  /-- `(RelAxEq)`: instantiation of equality-concluding Horn axioms `Φ ⇒ (lhs = rhs)` in
  `H.axioms`, yielding `X ⊢ ψ(τ(lhs), τ(rhs))` for every `ψ ∈ Eq(x, y)`. -/
  | relAxEq {Φ : Set (RelEdge sig lam.ord.ToType)} {hcard : Cardinal.mk Φ < lam}
      {lhs rhs : lam.ord.ToType} (hφ : ⟨Φ, hcard, .eq lhs rhs⟩ ∈ H.axioms)
      {ψ : RelEdge sig Bool} (hψ : ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H))
      (τ : lam.ord.ToType → Term T.signature X) :
      (∀ ⦃p⦄, p ∈ Φ → RelDerivable T X (p.map τ)) →
      DefDerivable T X (τ lhs) →
      DefDerivable T X (τ rhs) →
      RelDerivable T X (ψ.map (substPair (τ lhs) (τ rhs)))
  /-- `(Ax)`: instantiation of variety axioms of `T`. -/
  | ax {ax : SigmaRelation T.signature} (hax : ax ∈ T.axioms)
      (τ : ax.ctx → Term T.signature X) :
      (∀ ⦃a : RelEdge sig ax.ctx⦄, a ∈ ax.ctx.obj.edges → RelDerivable T X (a.map τ)) →
      (∀ y : ax.ctx, DefDerivable T X (τ y)) →
      RelDerivable T X (ax.edge.map (Term.subst τ))

/-- Repaired definedness derivability `X ⊢ t↓` over `T : RelAlgTheory H κ` and `X : RelStr sig`. -/
inductive DefDerivable (T : RelAlgTheory H κ) (X : RelStr sig) :
    Term T.signature X → Prop where
  /-- `(Var)`: every context variable is defined. -/
  | var (x : X) : DefDerivable T X (.var x)
  /-- `(E-Ar)`: explicit arity introduction rule for operation terms `σ(f)`. -/
  | ear (σ : T.signature.Op) (f : T.signature.arity σ → Term T.signature X) :
      (∀ ⦃a : RelEdge sig (T.signature.arity σ)⦄,
        a ∈ (T.signature.arity σ).obj.edges → RelDerivable T X (a.map f)) →
      (∀ i, DefDerivable T X (f i)) →
      DefDerivable T X (.op σ f)
end

/-- Every literal relational derivation lifts to the repaired system `RelDerivable`. -/
theorem PaperRelDerivable.toRelDerivable {T : RelAlgTheory H κ} {X : RelStr sig}
    {e : RelEdge sig (Term T.signature X)} (h : PaperRelDerivable T X e) : RelDerivable T X e := by
  refine @PaperRelDerivable.rec sig lam H κ _ T X
    (fun e _ ↦ RelDerivable T X e) (fun t _ ↦ DefDerivable T X t)
    ?ctx ?mor ?iar ?relAx ?ax ?var ?ear e h
  · intro _ he; exact .ctx he
  · intro α σ f _ _ ihj ihi; exact .mor α σ f ihj ihi
  · intro _ hax σ hf hsub _ hb τ _ _ iha ihy; exact .iar hax σ hf hsub hb τ iha ihy
  · intro _ _ _ hφ τ _ _ ihp ihc; exact .relAx hφ τ ihp ihc
  · intro _ hax τ _ _ iha ihy; exact .ax hax τ iha ihy
  · intro x; exact .var x
  · intro σ f _ _ iha ihf; exact .ear σ f iha ihf

/-- Every literal definedness derivation lifts to the repaired system `DefDerivable`. -/
theorem PaperDefDerivable.toDefDerivable {T : RelAlgTheory H κ} {X : RelStr sig}
    {t : Term T.signature X} (h : PaperDefDerivable T X t) : DefDerivable T X t := by
  induction t with
  | var x => exact .var x
  | op σ f ih =>
    cases h with | ear _ _ ha hf =>
      exact .ear σ f (fun _ hm ↦ (ha hm).toRelDerivable) fun i ↦ ih i (hf i)

private theorem RelDerivable.toPaperRelDerivable_of_no_eq {T : RelAlgTheory H κ} {X : RelStr sig}
    (hnoEq : ∀ φ ∈ H.axioms, ∃ c, φ.concl = .rel c)
    {e : RelEdge sig (Term T.signature X)} (h : RelDerivable T X e) :
    PaperRelDerivable T X e := by
  refine @RelDerivable.rec sig lam H _ κ _ T X
    (fun e _ ↦ PaperRelDerivable T X e) (fun t _ ↦ PaperDefDerivable T X t)
    ?ctx ?mor ?iar ?relAx ?relAxEq ?ax ?var ?ear e h
  · intro _ he; exact .ctx he
  · intro α σ f _ _ ihj ihi; exact .mor α σ f ihj ihi
  · intro _ hax σ hf hsub _ hb τ _ _ iha ihy; exact .iar hax σ hf hsub hb τ iha ihy
  · intro _ _ _ hφ τ _ _ ihp ihc; exact .relAx hφ τ ihp ihc
  · intro _ _ _ _ hφ _ _ _ _ _ _ _ _ _; obtain ⟨_, hc⟩ := hnoEq _ hφ; nomatch hc
  · intro _ hax τ _ _ iha ihy; exact .ax hax τ iha ihy
  · intro x; exact .var x
  · intro σ f _ _ iha ihf; exact .ear σ f iha ihf

private theorem DefDerivable.toPaperDefDerivable_of_no_eq {T : RelAlgTheory H κ} {X : RelStr sig}
    (hnoEq : ∀ φ ∈ H.axioms, ∃ c, φ.concl = .rel c)
    {t : Term T.signature X} (h : DefDerivable T X t) : PaperDefDerivable T X t := by
  induction t with
  | var x => exact .var x
  | op σ f ih =>
    cases h with | ear _ _ ha hf =>
      exact .ear σ f (fun _ hm ↦ (ha hm).toPaperRelDerivable_of_no_eq hnoEq) fun i ↦ ih i (hf i)

/-- Whenever `H` has no equality-concluding Horn axioms, `RelDerivable` coincides with
`PaperRelDerivable`. -/
theorem relDerivable_iff_paperRelDerivable {T : RelAlgTheory H κ} {X : RelStr sig}
    (hnoEq : ∀ φ ∈ H.axioms, ∃ c, φ.concl = .rel c) (e : RelEdge sig (Term T.signature X)) :
    RelDerivable T X e ↔ PaperRelDerivable T X e :=
  ⟨fun h ↦ h.toPaperRelDerivable_of_no_eq hnoEq, PaperRelDerivable.toRelDerivable⟩

/-- Whenever `H` has no equality-concluding Horn axioms, `DefDerivable` coincides with
`PaperDefDerivable`. -/
theorem defDerivable_iff_paperDefDerivable {T : RelAlgTheory H κ} {X : RelStr sig}
    (hnoEq : ∀ φ ∈ H.axioms, ∃ c, φ.concl = .rel c) (t : Term T.signature X) :
    DefDerivable T X t ↔ PaperDefDerivable T X t :=
  ⟨fun h ↦ h.toPaperDefDerivable_of_no_eq hnoEq, PaperDefDerivable.toDefDerivable⟩

/-! ### 3. Admissible Rules: `(Arity)`, `(Subterm)`, `C:admissible`, and Substitution -/

/-- Admissibility of `(Arity)`: if `X ⊢ σ(m)↓`, then `X ⊢ a.map m` for every edge `a` of
`arity(σ)`. -/
theorem DefDerivable.arity {T : RelAlgTheory H κ} {X : RelStr sig} {σ : T.signature.Op}
    {m : T.signature.arity σ → Term T.signature X} (h : DefDerivable T X (.op σ m)) :
    ∀ ⦃a : RelEdge sig (T.signature.arity σ)⦄,
      a ∈ (T.signature.arity σ).obj.edges → RelDerivable T X (a.map m) := by
  cases h with | ear _ _ ha _ => exact ha

/-- Inversion of `(E-Ar)` on arguments: if `X ⊢ σ(m)↓`, then `X ⊢ m(i)↓` for every `i`. -/
theorem DefDerivable.op_arg {T : RelAlgTheory H κ} {X : RelStr sig} {σ : T.signature.Op}
    {m : T.signature.arity σ → Term T.signature X} (h : DefDerivable T X (.op σ m))
    (i : T.signature.arity σ) : DefDerivable T X (m i) := by
  cases h with | ear _ _ _ hf => exact hf i

/-- Derivable definedness is inherited by all syntactic subterms. -/
theorem DefDerivable.of_mem_subterms {T : RelAlgTheory H κ} {X : RelStr sig}
    {t : Term T.signature X} (ht : DefDerivable T X t) :
    ∀ ⦃u₀ : Term T.signature X⦄, u₀ ∈ t.subterms → DefDerivable T X u₀ := by
  induction t with
  | var _ =>
    intro u₀ hu
    rw [Term.subterms_var, Set.mem_singleton_iff] at hu
    exact hu ▸ ht
  | op _ _ ih =>
    intro u₀ hu
    rw [Term.subterms_op] at hu
    exact hu.elim (fun h ↦ h ▸ ht) fun hu' ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.1 hu'; ih i (ht.op_arg i) hi

/-- Substituted subterms of any variety axiom `ax ∈ T.axioms` are derivably defined under any
context-preserving defined substitution `τ`. -/
theorem defDerivable_subst_of_mem_axiom_subterms {T : RelAlgTheory H κ} {X : RelStr sig}
    {ax : SigmaRelation T.signature} (hax : ax ∈ T.axioms)
    {τ : ax.ctx → Term T.signature X}
    (hedges : ∀ ⦃a : RelEdge sig ax.ctx⦄, a ∈ ax.ctx.obj.edges → RelDerivable T X (a.map τ))
    (hdef : ∀ y : ax.ctx, DefDerivable T X (τ y))
    {r₀ : Term T.signature ax.ctx} (hr₀ : r₀ ∈ Term.tupleSubterms ax.edge.args) :
    DefDerivable T X (r₀.subst τ) := by
  induction r₀ with
  | var y => rw [Term.subst_var]; exact hdef y
  | op σ h ih =>
    rw [Term.subst_op]
    obtain ⟨k, hk⟩ := (Term.mem_tupleSubterms_iff _ _).1 hr₀
    refine DefDerivable.ear σ (fun j ↦ (h j).subst τ)
      (fun b hb ↦ RelDerivable.iar hax σ h hr₀ hb τ hedges hdef) fun j ↦
      ih j ((Term.mem_tupleSubterms_iff _ _).2
        ⟨k, Term.subterms_trans (Term.mem_subterms_op_arg σ h j) hk⟩)

private lemma RelDerivable.arg_defDerivable {T : RelAlgTheory H κ} {X : RelStr sig}
    {e : RelEdge sig (Term T.signature X)} (h : RelDerivable T X e)
    (i : Fin (sig.arity e.rel)) : DefDerivable T X (e.args i) := by
  cases h with
  | ctx _ => exact .var _
  | mor _ _ _ _ hdef => exact hdef i
  | iar hax σ hf hsub _ τ ha hy =>
    obtain ⟨k, hk⟩ := (Term.mem_tupleSubterms_iff _ _).1 hsub
    exact defDerivable_subst_of_mem_axiom_subterms hax ha hy
      ((Term.mem_tupleSubterms_iff _ _).2
        ⟨k, Term.subterms_trans (Term.mem_subterms_op_arg σ hf _) hk⟩)
  | relAx _ _ _ hc => exact hc i
  | @relAxEq _ _ _ _ _ ψ _ τ _ hdu hdv =>
    change DefDerivable T X (substPair (τ _) (τ _) (ψ.args i))
    cases ψ.args i <;> assumption
  | ax hax τ ha hy =>
    exact defDerivable_subst_of_mem_axiom_subterms hax ha hy
      ((Term.mem_tupleSubterms_iff _ _).2 ⟨i, Term.mem_subterms_self _⟩)

/-- Admissibility of `(Subterm)`: if `X ⊢ e` is derivable, then `X ⊢ u₀↓` is derivable for every
subterm `u₀ ∈ Term.tupleSubterms e.args`. -/
theorem RelDerivable.subterm {T : RelAlgTheory H κ} {X : RelStr sig}
    {e : RelEdge sig (Term T.signature X)} (h : RelDerivable T X e) :
    ∀ ⦃u₀ : Term T.signature X⦄, u₀ ∈ Term.tupleSubterms e.args → DefDerivable T X u₀ := by
  intro u₀ hu
  obtain ⟨i, hi⟩ := (Term.mem_tupleSubterms_iff _ _).1 hu
  exact (h.arg_defDerivable i).of_mem_subterms hi

private lemma mem_edges_eqEdges_self (M : HornModel H) (x : M) {ψ : RelEdge sig Bool}
    (hψ : ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H)) :
    ψ.map (substPair x x) ∈ M.obj.edges := by
  obtain ⟨v, _, hax⟩ := HornTheory.ExpressesEquality.refl_axiom (H := H) ψ hψ
  have hm := M.satisfiesConcl_of_mem hax (fun _ ↦ x) (by rintro _ ⟨⟩)
  have hmap : (ψ.map (fun _ ↦ v)).map (fun _ ↦ x) = ψ.map (substPair x x) := by
    rw [RelEdge.map_comp, substPair_self]; rfl
  simpa [HornConcl.map_rel, RelStr.models_iff, hmap] using hm

/-- Characterization of derivable definedness of operation terms `σ(m)` solely via arity edges. -/
theorem defDerivable_op_iff {T : RelAlgTheory H κ} {X : RelStr sig} (σ : T.signature.Op)
    (m : T.signature.arity σ → Term T.signature X) :
    DefDerivable T X (.op σ m) ↔
      ∀ ⦃a : RelEdge sig (T.signature.arity σ)⦄,
        a ∈ (T.signature.arity σ).obj.edges → RelDerivable T X (a.map m) := by
  refine ⟨DefDerivable.arity, fun hm ↦ .ear σ m hm fun i ↦ ?_⟩
  obtain ⟨ψ₀, hψ₀⟩ := HornTheory.ExpressesEquality.eqEdges_nonempty (H := H)
  have hedge := hm (mem_edges_eqEdges_self (T.signature.arity σ) i hψ₀)
  let k₀ : Fin (sig.arity ψ₀.rel) := ⟨0, sig.arity_pos ψ₀.rel⟩
  have hsub : m i ∈ Term.tupleSubterms ((ψ₀.map (substPair i i)).map m).args := by
    refine (Term.mem_tupleSubterms_iff _ _).2 ⟨k₀, ?_⟩
    have harg : ((ψ₀.map (substPair i i)).map m).args k₀ = m i := by simp
    rw [harg]
    exact Term.mem_subterms_self (m i)
  exact hedge.subterm hsub

/-- Admissibility of `(SubsR)`: relational derivations are closed under substitutions `τ` whose
variable images are defined and preserve context edges. -/
theorem RelDerivable.subst {T : RelAlgTheory H κ} {X Y : RelStr sig}
    {τ : Y → Term T.signature X}
    (hrel : ∀ ⦃a : RelEdge sig Y⦄, a ∈ Y.edges → RelDerivable T X (a.map τ))
    (hdef : ∀ y : Y, DefDerivable T X (τ y))
    {e : RelEdge sig (Term T.signature Y)} (h : RelDerivable T Y e) :
    RelDerivable T X (e.map (Term.subst τ)) := by
  refine @RelDerivable.rec sig lam H _ κ _ T Y
    (fun e _ ↦ RelDerivable T X (e.map (Term.subst τ)))
    (fun t _ ↦ DefDerivable T X (t.subst τ))
    ?ctx ?mor ?iar ?relAx ?relAxEq ?ax ?var ?ear e h
  · intro e₀ he
    have hmap : (e₀.map Term.var).map (Term.subst τ) = e₀.map τ := by
      rw [RelEdge.map_comp]
      exact RelEdge.map_congr fun i ↦ Term.subst_var τ (e₀.args i)
    rw [hmap]
    exact hrel he
  · intro α σ f _ _ ihj ihi
    have hconcl : (⟨α, fun i ↦ Term.op σ (f i)⟩ : RelEdge sig (Term T.signature Y)).map
        (Term.subst τ) = ⟨α, fun i ↦ Term.op σ fun j ↦ (f i j).subst τ⟩ :=
      RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ Term.subst_op τ σ (f i))
    rw [hconcl]
    exact .mor α σ (fun i j ↦ (f i j).subst τ) ihj fun i ↦ by
      have hi' := ihi i; rwa [Term.subst_op] at hi'
  · intro ax hax σ hf hsub b hb τ' _ _ iha ihy
    let τ'' : ax.ctx → Term T.signature X := fun z ↦ (τ' z).subst τ
    have hstep := RelDerivable.iar hax σ hf hsub hb τ''
      (fun a hm ↦ by have ha' := iha hm; rwa [RelEdge.map_comp] at ha') ihy
    have hmap : (b.map fun j ↦ (hf j).subst τ').map (Term.subst τ) =
        b.map fun j ↦ (hf j).subst τ'' := by
      rw [RelEdge.map_comp]
      exact RelEdge.map_congr fun i ↦ Term.subst_comp τ' τ (hf (b.args i))
    rwa [hmap]
  · intro Φ hcard c hφ τ' _ _ ihp ihc
    let τ'' : lam.ord.ToType → Term T.signature X := fun z ↦ (τ' z).subst τ
    have hstep := RelDerivable.relAx hφ τ''
      (fun p hm ↦ by have hp' := ihp hm; rwa [RelEdge.map_comp] at hp') ihc
    rwa [RelEdge.map_comp]
  · intro Φ hcard lhs rhs hφ ψ hψ τ' _ _ _ ihp ihu ihv
    let τ'' : lam.ord.ToType → Term T.signature X := fun z ↦ (τ' z).subst τ
    have hstep := RelDerivable.relAxEq hφ hψ τ''
      (fun p hm ↦ by have hp' := ihp hm; rwa [RelEdge.map_comp] at hp') ihu ihv
    rwa [RelEdge.map_comp, comp_substPair]
  · intro ax hax τ' _ _ iha ihy
    let τ'' : ax.ctx → Term T.signature X := fun z ↦ (τ' z).subst τ
    have hstep := RelDerivable.ax hax τ''
      (fun a hm ↦ by have ha' := iha hm; rwa [RelEdge.map_comp] at ha') ihy
    have hmap : (ax.edge.map (Term.subst τ')).map (Term.subst τ) =
        ax.edge.map (Term.subst τ'') := by
      rw [RelEdge.map_comp]
      exact RelEdge.map_congr fun i ↦ Term.subst_comp τ' τ (ax.edge.args i)
    rwa [hmap]
  · intro y; rw [Term.subst_var]; exact hdef y
  · intro σ f _ _ iha ihf
    rw [Term.subst_op]
    exact .ear σ (fun i ↦ (f i).subst τ)
      (fun a hm ↦ by have ha' := iha hm; rwa [RelEdge.map_comp] at ha') ihf

/-- Admissibility of `(SubsD)`: definedness derivations are closed under substitutions `τ` whose
variable images are defined and preserve context edges. -/
theorem DefDerivable.subst {T : RelAlgTheory H κ} {X Y : RelStr sig}
    {τ : Y → Term T.signature X}
    (hrel : ∀ ⦃a : RelEdge sig Y⦄, a ∈ Y.edges → RelDerivable T X (a.map τ))
    (hdef : ∀ y : Y, DefDerivable T X (τ y))
    {t : Term T.signature Y} (h : DefDerivable T Y t) :
    DefDerivable T X (t.subst τ) := by
  induction t with
  | var y => rw [Term.subst_var]; exact hdef y
  | op σ f ih =>
    rw [Term.subst_op]
    cases h with | ear _ _ ha hf =>
      refine .ear σ (fun i ↦ (f i).subst τ) (fun a hm ↦ ?_) fun i ↦ ih i (hf i)
      have hstep := (ha hm).subst hrel hdef
      rwa [RelEdge.map_comp] at hstep

/-- Specialization of `(SubsR)` to Horn-model contexts `X, Y : HornModel H`. -/
theorem RelDerivable.subst_hornModel {T : RelAlgTheory H κ} {X Y : HornModel H}
    {τ : Y → Term T.signature X}
    (hrel : ∀ ⦃a : RelEdge sig Y⦄, a ∈ Y.obj.edges → RelDerivable T X.obj (a.map τ))
    (hdef : ∀ y : Y, DefDerivable T X.obj (τ y))
    {e : RelEdge sig (Term T.signature Y)} (h : RelDerivable T Y.obj e) :
    RelDerivable T X.obj (e.map (Term.subst τ)) :=
  h.subst hrel hdef

/-- Specialization of `(SubsD)` to Horn-model contexts `X, Y : HornModel H`. -/
theorem DefDerivable.subst_hornModel {T : RelAlgTheory H κ} {X Y : HornModel H}
    {τ : Y → Term T.signature X}
    (hrel : ∀ ⦃a : RelEdge sig Y⦄, a ∈ Y.obj.edges → RelDerivable T X.obj (a.map τ))
    (hdef : ∀ y : Y, DefDerivable T X.obj (τ y))
    {t : Term T.signature Y} (h : DefDerivable T Y.obj t) :
    DefDerivable T X.obj (t.subst τ) :=
  h.subst hrel hdef

end RepairedSystem

/-! ### 4. Soundness of Relational Logic -/

section Soundness
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Pointwise semantic satisfaction of a relational judgment `e_edge` in `A : AlgSigma S₀` at a
valuation `v : X ⟶ A.carrier.obj`. -/
def AlgSigma.SatisfiesJudgmentAt {S₀ : AlgSignature H κ} (A : AlgSigma S₀) {X : RelStr sig}
    (v : X ⟶ A.carrier.obj) (e_edge : RelEdge sig (Term S₀ X)) : Prop :=
  ∃ hdef : ∀ i, EvalDefined A v (e_edge.args i),
    (⟨e_edge.rel, fun i ↦ evalVal A v (e_edge.args i) (hdef i)⟩ : RelEdge sig A) ∈
      A.carrier.obj.edges

lemma AlgSigma.satisfiesJudgmentAt_def {S₀ : AlgSignature H κ} (A : AlgSigma S₀) {X : RelStr sig}
    (v : X ⟶ A.carrier.obj) (e_edge : RelEdge sig (Term S₀ X)) :
    A.SatisfiesJudgmentAt v e_edge ↔
      ∃ hdef : ∀ i, EvalDefined A v (e_edge.args i),
        (⟨e_edge.rel, fun i ↦ evalVal A v (e_edge.args i) (hdef i)⟩ : RelEdge sig A) ∈
          A.carrier.obj.edges := by rfl

@[simp, grind =] lemma AlgSigma.satisfiesJudgment_iff_forall_satisfiesJudgmentAt
    {S₀ : AlgSignature H κ} (A : AlgSigma S₀) (X : RelStr sig)
    (e_edge : RelEdge sig (Term S₀ X)) :
    A.SatisfiesJudgment X e_edge ↔ ∀ v : X ⟶ A.carrier.obj, A.SatisfiesJudgmentAt v e_edge := by
  rw [AlgSigma.satisfiesJudgment_def]; rfl

lemma AlgSigma.SatisfiesJudgmentAt.evalDefined {S₀ : AlgSignature H κ} {A : AlgSigma S₀}
    {X : RelStr sig} {v : X ⟶ A.carrier.obj} {e_edge : RelEdge sig (Term S₀ X)}
    (h : A.SatisfiesJudgmentAt v e_edge) (i : Fin (sig.arity e_edge.rel)) :
    EvalDefined A v (e_edge.args i) := by
  rw [AlgSigma.satisfiesJudgmentAt_def] at h; exact h.1 i

lemma AlgSigma.SatisfiesJudgmentAt.mem_edges {S₀ : AlgSignature H κ} {A : AlgSigma S₀}
    {X : RelStr sig} {v : X ⟶ A.carrier.obj} {e_edge : RelEdge sig (Term S₀ X)}
    (h : A.SatisfiesJudgmentAt v e_edge)
    (hdef : ∀ i, EvalDefined A v (e_edge.args i) := h.evalDefined) :
    (⟨e_edge.rel, fun i ↦ evalVal A v (e_edge.args i) (hdef i)⟩ : RelEdge sig A) ∈
      A.carrier.obj.edges := by
  rw [AlgSigma.satisfiesJudgmentAt_def] at h
  have heq : hdef = h.1 := Subsingleton.elim _ _
  exact heq ▸ h.2

variable [H.ExpressesEquality]

private theorem relDerivable_and_defDerivable_sound {T : RelAlgTheory H κ} {X : RelStr sig}
    (A : Variety T) (v : X ⟶ A.obj.carrier.obj) :
    (∀ ⦃e⦄, RelDerivable T X e → A.obj.SatisfiesJudgmentAt v e) ∧
      (∀ ⦃t⦄, DefDerivable T X t → EvalDefined A.obj v t) := by
  classical
  have hrel : ∀ ⦃e⦄, RelDerivable T X e → A.obj.SatisfiesJudgmentAt v e := fun e h ↦ by
    refine @RelDerivable.rec sig lam H _ κ _ T X
      (fun e _ ↦ A.obj.SatisfiesJudgmentAt v e)
      (fun t _ ↦ EvalDefined A.obj v t)
      ?ctx ?mor ?iar ?relAx ?relAxEq ?ax ?var ?ear e h
    · intro e₀ he
      have hdef : ∀ i, EvalDefined A.obj v ((e₀.map Term.var).args i) :=
        fun i ↦ evalDefined_var A.obj v (e₀.args i)
      refine ⟨hdef, ?_⟩
      have hval : (⟨(e₀.map Term.var).rel,
          fun i ↦ evalVal A.obj v ((e₀.map Term.var).args i) (hdef i)⟩ : RelEdge sig A) =
          e₀.map v :=
        RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ evalVal_var A.obj v (e₀.args i) (hdef i))
      rw [hval]
      exact v.map_edges he
    · intro α σ f _ _ ih_j ih_i
      refine ⟨ih_i, ?_⟩
      let g (i : Fin (sig.arity α)) : (T.signature.arity σ).obj ⟶ A.obj.carrier.obj :=
        ⟨fun j ↦ evalVal A.obj v (f i j) ((ih_i i).op_arg j), (ih_i i).op_edges⟩
      have hg : (⟨α, g⟩ : RelEdge sig
          (relInternalHom (T.signature.arity σ).obj A.obj.carrier.obj)) ∈
          (relInternalHom (T.signature.arity σ).obj A.obj.carrier.obj).edges :=
        (mem_relInternalHom_edges_iff _ _ _).2 fun j ↦
          (ih_j j).mem_edges (fun i ↦ (ih_i i).op_arg j)
      have himg := (A.obj.interp σ).hom.map_edges hg
      have heval : (⟨α, fun i ↦ evalVal A.obj v (.op σ (f i)) (ih_i i)⟩ : RelEdge sig A) =
          (⟨α, g⟩ : RelEdge sig _).map (A.obj.interp σ).hom :=
        RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ evalVal_op A.obj v σ (f i) (ih_i i))
      rwa [heval]
    · intro ax hax σ hf hsub b hb τ _ _ ih_a ih_y
      let v_τ : ax.ctx.obj ⟶ A.obj.carrier.obj :=
        ⟨fun y ↦ evalVal A.obj v (τ y) (ih_y y),
          fun a hm ↦ (ih_a hm).mem_edges (fun k ↦ ih_y (a.args k))⟩
      have hsat_ax := ((RelAlgTheory.isModel_iff T A.obj).1 A.property) hax
      obtain ⟨hdef_ax, _⟩ := (AlgSigma.satisfies_iff A.obj ax).1 hsat_ax (ObjectProperty.homMk v_τ)
      obtain ⟨k, hk⟩ := (Term.mem_tupleSubterms_iff _ _).1 hsub
      have hop : EvalDefined A.obj v_τ (.op σ hf) := (hdef_ax k).of_mem_subterms hk
      have hsub_def : ∀ j, EvalDefined A.obj v ((hf j).subst τ) :=
        fun j ↦ (evalDefined_subst_iff A.obj v τ ih_y (hf j)).2 (hop.op_arg j)
      refine ⟨fun i ↦ hsub_def (b.args i), ?_⟩
      exact (mem_edges_evalVal_subst_iff A.obj v τ ih_y b.rel (fun i ↦ hf (b.args i))
        (fun i ↦ hsub_def (b.args i)) (fun i ↦ hop.op_arg (b.args i))).2 (hop.op_edges hb)
    · intro Φ hcard c hφ τ _ _ ih_p ih_c
      let i₀ : Fin (sig.arity c.rel) := ⟨0, sig.arity_pos c.rel⟩
      let d : A := evalVal A.obj v (τ (c.args i₀)) (ih_c i₀)
      let κ₀ : lam.ord.ToType → A := fun z ↦
        if hz : EvalDefined A.obj v (τ z) then evalVal A.obj v (τ z) hz else d
      have hprem : ∀ p ∈ Φ, p.map κ₀ ∈ A.obj.carrier.obj.edges := by
        intro p hm
        have hp_sat := ih_p hm
        have hmap : p.map κ₀ =
            ⟨p.rel, fun k ↦ evalVal A.obj v (τ (p.args k)) (hp_sat.evalDefined k)⟩ :=
          RelEdge.mk_eq_mk_iff.2 (funext fun k ↦ dite_eq_left (hp_sat.evalDefined k))
        rw [hmap]
        exact hp_sat.mem_edges
      have hconcl : c.map κ₀ ∈ A.obj.carrier.obj.edges := by
        simpa [RelStr.models_iff] using A.obj.carrier.satisfiesConcl_of_mem hφ κ₀ hprem
      refine ⟨ih_c, ?_⟩
      have hc_map : (⟨(c.map τ).rel, fun i ↦ evalVal A.obj v ((c.map τ).args i) (ih_c i)⟩ :
          RelEdge sig A) = c.map κ₀ :=
        RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ (dite_eq_left (ih_c i)).symm)
      rwa [hc_map]
    · intro Φ hcard lhs rhs hφ ψ hψ τ _ _ _ ih_p ih_u ih_v
      let d : A := evalVal A.obj v (τ lhs) ih_u
      let κ₀ : lam.ord.ToType → A := fun z ↦
        if hz : EvalDefined A.obj v (τ z) then evalVal A.obj v (τ z) hz else d
      have hprem : ∀ p ∈ Φ, p.map κ₀ ∈ A.obj.carrier.obj.edges := by
        intro p hm
        have hp_sat := ih_p hm
        have hmap : p.map κ₀ =
            ⟨p.rel, fun k ↦ evalVal A.obj v (τ (p.args k)) (hp_sat.evalDefined k)⟩ :=
          RelEdge.mk_eq_mk_iff.2 (funext fun k ↦ dite_eq_left (hp_sat.evalDefined k))
        rw [hmap]
        exact hp_sat.mem_edges
      have heq_κ : κ₀ lhs = κ₀ rhs := A.obj.carrier.satisfiesConcl_of_mem hφ κ₀ hprem
      have heq_val : evalVal A.obj v (τ lhs) ih_u = evalVal A.obj v (τ rhs) ih_v := by
        have h1 : κ₀ lhs = evalVal A.obj v (τ lhs) ih_u := dite_eq_left ih_u
        have h2 : κ₀ rhs = evalVal A.obj v (τ rhs) ih_v := dite_eq_left ih_v
        exact h1.symm.trans (heq_κ.trans h2)
      have harg_def : ∀ i, EvalDefined A.obj v ((ψ.map (substPair (τ lhs) (τ rhs))).args i) := by
        intro i; change EvalDefined A.obj v (substPair (τ lhs) (τ rhs) (ψ.args i))
        cases ψ.args i <;> assumption
      refine ⟨harg_def, ?_⟩
      have hedge := mem_edges_eqEdges_self A.obj.carrier (evalVal A.obj v (τ lhs) ih_u) hψ
      have harg_eq : ∀ (b : Bool) (hb : EvalDefined A.obj v (substPair (τ lhs) (τ rhs) b)),
          evalVal A.obj v (substPair (τ lhs) (τ rhs) b) hb =
            substPair (evalVal A.obj v (τ lhs) ih_u) (evalVal A.obj v (τ lhs) ih_u) b := by
        rintro (_ | _) hb
        · exact (evalVal_spec A.obj v (τ lhs) ih_u).evalVal_eq
        · exact ((evalVal_spec A.obj v (τ rhs) ih_v).evalVal_eq).trans heq_val.symm
      have hmap : (⟨(ψ.map (substPair (τ lhs) (τ rhs))).rel,
          fun i ↦ evalVal A.obj v ((ψ.map (substPair (τ lhs) (τ rhs))).args i) (harg_def i)⟩ :
          RelEdge sig A) = ψ.map (substPair (evalVal A.obj v (τ lhs) ih_u)
            (evalVal A.obj v (τ lhs) ih_u)) :=
        RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ harg_eq (ψ.args i) (harg_def i))
      rwa [hmap]
    · intro ax hax τ _ _ ih_a ih_y
      let v_τ : ax.ctx.obj ⟶ A.obj.carrier.obj :=
        ⟨fun y ↦ evalVal A.obj v (τ y) (ih_y y),
          fun a hm ↦ (ih_a hm).mem_edges (fun k ↦ ih_y (a.args k))⟩
      have hsat_ax := ((RelAlgTheory.isModel_iff T A.obj).1 A.property) hax
      obtain ⟨hdef_ax, hedge_ax⟩ :=
        (AlgSigma.satisfies_iff A.obj ax).1 hsat_ax (ObjectProperty.homMk v_τ)
      have hdef_sub : ∀ i, EvalDefined A.obj v ((ax.edge.args i).subst τ) :=
        fun i ↦ (evalDefined_subst_iff A.obj v τ ih_y _).2 (hdef_ax i)
      exact ⟨hdef_sub,
        (mem_edges_evalVal_subst_iff A.obj v τ ih_y _ _ hdef_sub hdef_ax).2 hedge_ax⟩
    · intro x; exact evalDefined_var A.obj v x
    · intro σ f _ _ ih_a ih_f
      exact EvalDefined.op ih_f fun a hm ↦ (ih_a hm).mem_edges (fun k ↦ ih_f (a.args k))
  refine ⟨hrel, fun t ht ↦ ?_⟩
  cases ht with
  | var x => exact evalDefined_var A.obj v x
  | ear σ f ha hf =>
    have hf_def : ∀ i, EvalDefined A.obj v (f i) := by
      intro i
      obtain ⟨ψ₀, hψ₀⟩ := HornTheory.ExpressesEquality.eqEdges_nonempty (H := H)
      have hsat := hrel (ha (mem_edges_eqEdges_self (T.signature.arity σ) i hψ₀))
      have harg := hsat.evalDefined ⟨0, sig.arity_pos ψ₀.rel⟩
      simpa using harg
    exact EvalDefined.op hf_def fun a hm ↦
      (hrel (ha hm)).mem_edges (fun k ↦ hf_def (a.args k))

/-- Soundness of relational derivations: if `X ⊢ e` is derivable, then every `A : Variety T`
satisfies `e` at every relation-preserving valuation `v : X ⟶ A.obj.carrier.obj`. -/
theorem RelDerivable.sound {T : RelAlgTheory H κ} {X : RelStr sig}
    {e : RelEdge sig (Term T.signature X)} (h : RelDerivable T X e)
    (A : Variety T) (v : X ⟶ A.obj.carrier.obj) :
    A.obj.SatisfiesJudgmentAt v e :=
  (relDerivable_and_defDerivable_sound A v).1 h

/-- Soundness of definedness derivations: if `X ⊢ t↓` is derivable, then `t` evaluates to a
defined element in every `A : Variety T` under every `v : X ⟶ A.obj.carrier.obj`. -/
theorem DefDerivable.sound {T : RelAlgTheory H κ} {X : RelStr sig}
    {t : Term T.signature X} (h : DefDerivable T X t)
    (A : Variety T) (v : X ⟶ A.obj.carrier.obj) :
    EvalDefined A.obj v t :=
  (relDerivable_and_defDerivable_sound A v).2 h

end Soundness

end Papers.arxiv_2107_03880
end

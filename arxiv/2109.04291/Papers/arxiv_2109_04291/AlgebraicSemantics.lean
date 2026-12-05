module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Syntax and Consequence
   Relations -- A Categorical Perspective", arXiv:2109.04291, https://arxiv.org/abs/2109.04291.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.TypeQuotient
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Papers.arxiv_2109_04291.SupLattice
public import Papers.arxiv_2109_04291.SyntacticMonad

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Algebraically Induced Consequence Relations and Lindenbaum–Tarski Algebras

This module formalizes Section 4 ("Algebraically Induced Consequence Relations") of Lingyuan Ye,
*Syntax and Consequence Relations — A Categorical Perspective* (`arXiv:2109.04291`), in Lean with
standard axioms.

Given an algebraic signature `S : AlgSignature.{u}`, we develop the categorical algebraic semantics
of `Formula S X` over Eilenberg–Moore algebras of `syntacticMonad S`:

1. **Free syntactic algebra extension, algebraic models, and equational satisfaction**:
   For any `(syntacticMonad S).Algebra` `𝔸` and variable valuation `e : X → 𝔸.A`, the uniquely
   induced Eilenberg–Moore algebra morphism `evalAlgHom 𝔸 e : (syntacticMonad S).free.obj X ⟶ 𝔸`
   with underlying map `(syntacticMonad S).map (↾e) ≫ 𝔸.a`, bundled algebraic models
   `AlgebraicModel S X`, formula evaluation `AlgebraicModel.eval` and its agreement with
   `SigmaAlg.evalWith` and `FirstOrder.Language.Term.realize`, satisfaction of formula pairs
   `SatisfiesPair` and sets of pairs `SatisfiesSet`, and functorial substitution `substEqPair` and
   `substEqSet` on `eqFunctor S ⋙ freeSupLat.{u}`.
2. **Semantic entailment, substitution lemma, and structural consequence relations**:
   Semantic consequence `AlgEntails 𝒦 X E F` and validity `AlgValid` / `AlgValidPair` relative to a
   subclass `𝒦 : Set ((syntacticMonad S).Algebra)`, the substitution evaluation identity
   `eval_substMap` (`⟦φ^f⟧^e = ⟦φ⟧^{f ≫ e}`), componentwise suplattice consequence relations
   `algSupConsequenceRel 𝒦 X`, substitution invariance along `(eqFunctor S ⋙ freeSupLat.{u}).map f`,
   and the subfunctor inclusion `algConsequenceSubfunctorIncl 𝒦` into `P Eq × P Eq`.
3. **Monad morphisms, Street's duality, varieties, and quotient monads**:
   Compatibility of `Monad.algebraFunctorOfMonadHom` with forgetful functors, Street's bijection
   `streetMonadHomEquiv` between monad morphisms `T ⟶ K` on `Type u` and functors
   `K.Algebra ⥤ T.Algebra` strictly commuting with forgetful functors, equational varieties
   `IsAlgVariety` and their equivalence with `FirstOrder.Language.IsEquationalVariety` and Birkhoff
   `HSP` closure, quotient monads `MonadQuotient (syntacticMonad S)`, the variety quotient monad
   `varietyMonad 𝒦`, and the bijective correspondence `monadQuotientEquivAlgVariety` between
   quotient monads of `syntacticMonad S` and equational varieties in `(syntacticMonad S).Algebra`.
4. **Categorical Lindenbaum–Tarski theorem and the variety of Boolean algebras**:
   Initiality of `lam.app X` for algebra homomorphisms into the image of `algebraFunctorOfMonadHom`,
   semantic completeness of the free algebra `lindenbaumTarskiModel lam X` (`AlgValidPair` iff
   satisfaction in `(K X, η_{K, X})`), and the concrete variety `boolAlgVariety` of Boolean algebras
   over `propSignature` (matching Mathlib's `BooleanAlgebra` class) with non-degenerate separation
   in its free Lindenbaum–Tarski algebra.

## Main declarations

- `Papers.arxiv_2109_04291.monadFreeLift`, `Papers.arxiv_2109_04291.evalAlgHom`,
  `Papers.arxiv_2109_04291.AlgebraicModel`, `Papers.arxiv_2109_04291.AlgebraicModel.eval`,
  `Papers.arxiv_2109_04291.AlgebraicModel.SatisfiesPair`,
  `Papers.arxiv_2109_04291.AlgebraicModel.SatisfiesSet`
- `Papers.arxiv_2109_04291.substEqPair`, `Papers.arxiv_2109_04291.substEqSet`,
  `Papers.arxiv_2109_04291.AlgEntails`, `Papers.arxiv_2109_04291.AlgValid`,
  `Papers.arxiv_2109_04291.AlgValidPair`, `Papers.arxiv_2109_04291.eval_substMap`
- `Papers.arxiv_2109_04291.algSupConsequenceRel`,
  `Papers.arxiv_2109_04291.algConsequenceFunctor`
- `Papers.arxiv_2109_04291.streetMonadHomEquiv`, `Papers.arxiv_2109_04291.IsAlgVariety`,
  `Papers.arxiv_2109_04291.isAlgVariety_iff_isEquationalVariety`,
  `Papers.arxiv_2109_04291.isAlgVariety_iff_hsp_closed`, `Papers.arxiv_2109_04291.MonadQuotient`
- `Papers.arxiv_2109_04291.varietyMonad`, `Papers.arxiv_2109_04291.toVarietyMonad`,
  `Papers.arxiv_2109_04291.monadQuotientEquivAlgVariety`,
  `Papers.arxiv_2109_04291.lindenbaumTarskiModel`,
  `Papers.arxiv_2109_04291.algValidPair_range_iff_lindenbaumTarski`
- `Papers.arxiv_2109_04291.BoolAlgAxiom`, `Papers.arxiv_2109_04291.boolAlgVariety`,
  `Papers.arxiv_2109_04291.booleanAlgebraOfMemBoolAlgVariety`,
  `Papers.arxiv_2109_04291.monadAlgOfBooleanAlgebra`, `Papers.arxiv_2109_04291.freeBoolLTModel`

## Source correspondence

- Free algebra extension & Definition 4.1 (`algebraisation.tex` lines 529–559): `monadFreeLift`,
  `evalAlgHom`, `AlgebraicModel`, `AlgebraicModel.eval`, `AlgebraicModel.SatisfiesPair`,
  `AlgebraicModel.SatisfiesSet`, `substEqPair`, `substEqSet`.
- Fact 4.2 (`lem:funcass`, lines 567–575): `eval_substMap`, `satisfiesPair_substEqPair_iff`,
  `satisfiesSet_substEqSet_iff`.
- Proposition 4.3 (`prop:algecons`, lines 560–565 & 577–598): `AlgEntails`, `AlgValid`,
  `AlgValidPair`, `algSupConsequenceRel`, `AlgEntails.subst`, `algSupConsequenceRel_map`,
  `eqPowProdFunctor`, `algConsequenceFunctor`, `algConsequenceSubfunctorIncl`.
- Monad morphisms & Street's duality (lines 600–644): `algebraFunctorOfMonadHom_comp_forget`,
  `streetMonadHomApp_eq_evalAlgHom`, `streetMonadHomEquiv`.
- Lemma 4.4 (`lem:quomonadfullsub`, lines 645–672): `IsAlgVariety`,
  `isAlgVariety_iff_isEquationalVariety`, `isAlgVariety_iff_hsp_closed`, `MonadQuotient`,
  `varietyMonad`, `toVarietyMonad`, `quotientMonad_algebraFunctor_full_faithful_injective`,
  `isAlgVariety_range_algebraFunctorOfMonadHom`, `monadQuotientEquivAlgVariety`.
- Proposition 4.5 (`prop:ltalge`, lines 674–724): `monadHomAlgHom`,
  `evalAlgHom_algebraFunctorOfMonadHom`, `lindenbaumTarskiModel`,
  `algValidPair_range_iff_lindenbaumTarski`, `algValidPair_iff_varietyLindenbaumTarski`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_04291

open CategoryTheory

universe u

/-! ### 1. Free Syntactic Algebra Extension, Algebraic Models, and Equational Satisfaction -/

/-- For any monad `T` on `Type u`, Eilenberg–Moore algebra `B : T.Algebra`, and function
`e : X → B.A`, the uniquely induced `T`-algebra homomorphism `T.free.obj X ⟶ B` with underlying
carrier map `T.map (↾e) ≫ B.a`. -/
@[expose]
def monadFreeLift {T : CategoryTheory.Monad (Type u)} (B : T.Algebra) {X : Type u}
    (e : X → B.A) : T.free.obj X ⟶ B where
  f := T.map (↾e) ≫ B.a
  h := by simp [← B.assoc, ← T.μ.naturality_assoc]

/-- The underlying morphism of `monadFreeLift B e` is `T.map (↾e) ≫ B.a`. -/
theorem monadFreeLift_f {T : CategoryTheory.Monad (Type u)} (B : T.Algebra) {X : Type u}
    (e : X → B.A) : (monadFreeLift B e).f = T.map (↾e) ≫ B.a := rfl
/-- Pointwise evaluation of `(monadFreeLift B e).f` at `t : T.obj X`. -/
@[simp, grind =] theorem monadFreeLift_f_apply {T : CategoryTheory.Monad (Type u)} (B : T.Algebra)
    {X : Type u} (e : X → B.A) (t : T.obj X) :
    (dsimp% (monadFreeLift B e).f t) = B.a (T.map (↾e) t) := rfl
/-- Precomposing `(monadFreeLift B e).f` with the monad unit `T.η.app X` recovers `↾e`. -/
@[simp] theorem monadFreeLift_comp_unit {T : CategoryTheory.Monad (Type u)} (B : T.Algebra)
    {X : Type u} (e : X → B.A) : T.η.app X ≫ (monadFreeLift B e).f = ↾e := by
  change T.η.app X ≫ T.map (↾e) ≫ B.a = ↾e
  rw [← T.η.naturality_assoc (↾e), B.unit]; simp
/-- Pointwise unit compatibility `(monadFreeLift B e).f (T.η.app X x) = e x`. -/
theorem monadFreeLift_unit_apply {T : CategoryTheory.Monad (Type u)} (B : T.Algebra) {X : Type u}
    (e : X → B.A) (x : X) : (monadFreeLift B e).f (T.η.app X x) = e x :=
  types_congr_hom (monadFreeLift_comp_unit B e) x

/-- Characterization of `monadFreeLift B e` as the unique `T`-algebra morphism extending `e` along
`T.η.app X`. -/
theorem eq_monadFreeLift_iff {T : CategoryTheory.Monad (Type u)} {B : T.Algebra} {X : Type u}
    {g : T.free.obj X ⟶ B} {e : X → B.A} :
    g = monadFreeLift B e ↔ T.η.app X ≫ g.f = ↾e := by
  refine ⟨fun h ↦ h ▸ monadFreeLift_comp_unit B e, fun hg ↦ Monad.Algebra.Hom.ext ?_⟩
  change g.f = T.map (↾e) ≫ B.a
  rw [← hg, T.toFunctor.map_comp, Category.assoc, g.h]
  change g.f = T.map (T.η.app X) ≫ T.μ.app X ≫ g.f
  rw [← Category.assoc, T.right_unit X]; simp

/-- Universal existence and uniqueness of `monadFreeLift B e` among `T`-algebra homomorphisms
extending `e` along `T.η.app X`. -/
theorem existsUnique_monadFreeLift {T : CategoryTheory.Monad (Type u)} (B : T.Algebra)
    {X : Type u} (e : X → B.A) :
    ∃! g : T.free.obj X ⟶ B, T.η.app X ≫ g.f = ↾e :=
  ⟨monadFreeLift B e, monadFreeLift_comp_unit B e, fun _ hg ↦ eq_monadFreeLift_iff.mpr hg⟩

/-- Uniquely induced `(syntacticMonad S)`-algebra morphism `ẽ : (syntacticMonad S).free.obj X ⟶ 𝔸`
from a variable valuation `e : X → 𝔸.A`, with underlying function `F e ≫ α`. -/
@[expose]
def evalAlgHom {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra) {X : Type u}
    (e : X → 𝔸.A) : (syntacticMonad S).free.obj X ⟶ 𝔸 :=
  monadFreeLift 𝔸 e

/-- The underlying morphism of `evalAlgHom 𝔸 e` is `(syntacticMonad S).map (↾e) ≫ 𝔸.a`. -/
theorem evalAlgHom_f {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra) {X : Type u}
    (e : X → 𝔸.A) : (evalAlgHom 𝔸 e).f = (syntacticMonad S).map (↾e) ≫ 𝔸.a := rfl
/-- Evaluating `(evalAlgHom 𝔸 e).f` on `φ : Formula S X` applies `𝔸.a` to `φ.substMap e`. -/
@[simp, grind =] theorem evalAlgHom_f_apply {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra)
    {X : Type u} (e : X → 𝔸.A) (φ : Formula S X) :
    (dsimp% (evalAlgHom 𝔸 e).f φ) = 𝔸.a (φ.substMap e) := rfl
/-- Precomposing `(evalAlgHom 𝔸 e).f` with `(syntacticUnit S).app X` recovers `↾e`. -/
theorem evalAlgHom_comp_unit {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra)
    {X : Type u} (e : X → 𝔸.A) : (syntacticUnit S).app X ≫ (evalAlgHom 𝔸 e).f = ↾e :=
  monadFreeLift_comp_unit 𝔸 e
/-- Evaluating `evalAlgHom 𝔸 e` on a variable `Formula.var x` returns `e x`. -/
theorem evalAlgHom_var {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra) {X : Type u}
    (e : X → 𝔸.A) (x : X) : (evalAlgHom 𝔸 e).f (Formula.var x) = e x :=
  monadFreeLift_unit_apply 𝔸 e x
/-- Characterization of `evalAlgHom 𝔸 e` by its restriction along `syntacticUnit S`. -/
theorem eq_evalAlgHom_iff {S : AlgSignature.{u}} {𝔸 : (syntacticMonad S).Algebra} {X : Type u}
    {g : (syntacticMonad S).free.obj X ⟶ 𝔸} {e : X → 𝔸.A} :
    g = evalAlgHom 𝔸 e ↔ (syntacticUnit S).app X ≫ g.f = ↾e := eq_monadFreeLift_iff
/-- Existence and uniqueness of `evalAlgHom 𝔸 e` among `(syntacticMonad S)`-algebra morphisms
extending `e` along `syntacticUnit S`. -/
theorem existsUnique_evalAlgHom {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra)
    {X : Type u} (e : X → 𝔸.A) :
    ∃! g : (syntacticMonad S).free.obj X ⟶ 𝔸, (syntacticUnit S).app X ≫ g.f = ↾e :=
  existsUnique_monadFreeLift 𝔸 e

/-- An algebraic model `⟨𝔸, e⟩` of `Formula S X`, consisting of an Eilenberg–Moore algebra
`alg : (syntacticMonad S).Algebra` together with a valuation `val : X → alg.A` of variables. -/
structure AlgebraicModel (S : AlgSignature.{u}) (X : Type u) : Type (u + 1) where
  /-- Underlying `(syntacticMonad S)`-algebra `𝕊` with structure map `α : F 𝕊 → 𝕊`. -/
  alg : (syntacticMonad S).Algebra
  /-- Variable assignment `e : X → 𝕊`. -/
  val : X → alg.A

namespace AlgebraicModel

/-- Formula evaluation `⟦φ⟧^e = ẽ(φ)` in an algebraic model `M = ⟨𝔸, e⟩`. -/
@[expose]
def eval {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X) (φ : Formula S X) :
    M.alg.A := (evalAlgHom M.alg M.val).f φ

/-- Definitional unfolding of `AlgebraicModel.eval`. -/
theorem eval_def {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X) (φ : Formula S X) :
    M.eval φ = (evalAlgHom M.alg M.val).f φ := rfl
/-- Explicit formula `M.eval φ = M.alg.a (φ.substMap M.val)` via substitution and `M.alg.a`. -/
theorem eval_eq_a_substMap {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (φ : Formula S X) : M.eval φ = M.alg.a (φ.substMap M.val) := rfl
/-- `AlgebraicModel.eval` agrees with `SigmaAlg.evalWith` under `monadAlgToSigmaAlg`. -/
theorem eval_eq_evalWith {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (φ : Formula S X) : M.eval φ = ((monadAlgToSigmaAlg S).obj M.alg).evalWith M.val φ :=
  (monadAlgToSigmaAlg_eval S M.alg (φ.substMap M.val)).symm
/-- `AlgebraicModel.eval` agrees with first-order `Term.realize` across `Formula.equivTerm`. -/
theorem eval_eq_realize {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (φ : Formula S X) :
    M.eval φ =
      @FirstOrder.Language.Term.realize S.toLanguage M.alg.A
        ((monadAlgToSigmaAlg S).obj M.alg).toFirstOrderStructure X M.val
        (Formula.equivTerm S X φ) :=
  (M.eval_eq_evalWith φ).trans
    (SigmaAlg.evalWith_eq_realize ((monadAlgToSigmaAlg S).obj M.alg) M.val φ)

/-- Evaluating `Formula.var x` in `M` returns `M.val x`. -/
@[simp, grind =] theorem eval_var {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (x : X) : M.eval (Formula.var x) = M.val x := evalAlgHom_var M.alg M.val x
/-- Evaluating `Formula.app op φs` in `M` applies the operation of `(monadAlgToSigmaAlg S).obj` to
the recursively evaluated subformulas. -/
@[simp, grind =] theorem eval_app {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (op : S.Op) (φs : Fin (S.arity op) → Formula S X) :
    M.eval (Formula.app op φs) =
      ((monadAlgToSigmaAlg S).obj M.alg).interp op (fun i ↦ M.eval (φs i)) :=
  (M.eval_eq_evalWith (Formula.app op φs)).trans
    ((SigmaAlg.evalWith_app ((monadAlgToSigmaAlg S).obj M.alg) M.val op φs).trans
      (congrArg (((monadAlgToSigmaAlg S).obj M.alg).interp op)
        (funext fun i ↦ (M.eval_eq_evalWith (φs i)).symm)))
/-- Evaluating `φ : Formula S 𝔸.A` under `id : 𝔸.A → 𝔸.A` computes `𝔸.a φ`. -/
@[simp, grind =] theorem eval_id {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra)
    (φ : Formula S 𝔸.A) : (AlgebraicModel.mk 𝔸 id).eval φ = 𝔸.a φ :=
  congrArg 𝔸.a (Formula.substMap_id φ)

/-- Evaluating a flattened formula substitution `(Θ.substMap σ).flatten` in `⟨𝔸, e⟩` equals
evaluating `Θ` under the induced valuation `y ↦ ⟦σ y⟧^e`. -/
theorem eval_flatten_substMap {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra)
    {X Y : Type u} (e : X → 𝔸.A) (σ : Y → Formula S X) (Θ : Formula S Y) :
    (AlgebraicModel.mk 𝔸 e).eval (Θ.substMap σ).flatten =
      (AlgebraicModel.mk 𝔸 (fun y ↦ (AlgebraicModel.mk 𝔸 e).eval (σ y))).eval Θ := by
  have h1 : ((Θ.substMap σ).flatten).substMap e =
      (Θ.substMap (fun y ↦ (σ y).substMap e)).flatten :=
    (Formula.flatten_substMap e (Θ.substMap σ)).symm.trans
      (congrArg Formula.flatten (Formula.substMap_comp σ (Formula.substMap e) Θ))
  have h2 : 𝔸.a ((Θ.substMap (fun y ↦ (σ y).substMap e)).flatten) =
      𝔸.a ((Θ.substMap (fun y ↦ (σ y).substMap e)).substMap 𝔸.a) :=
    types_congr_hom 𝔸.assoc (Θ.substMap (fun y ↦ (σ y).substMap e))
  exact (congrArg 𝔸.a h1).trans (h2.trans (congrArg 𝔸.a (Formula.substMap_comp _ _ Θ)))

/-- Equational satisfaction `𝕊, e ⊨_X φ ≈ ψ` of a pair `p = (φ, ψ)` in an algebraic model `M`. -/
@[expose]
def SatisfiesPair {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (p : Formula S X × Formula S X) : Prop := M.eval p.1 = M.eval p.2

/-- Definitional unfolding of `AlgebraicModel.SatisfiesPair`. -/
theorem satisfiesPair_def {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (p : Formula S X × Formula S X) : M.SatisfiesPair p = (M.eval p.1 = M.eval p.2) := rfl
/-- `M` satisfies `(φ, ψ)` iff `M.eval φ = M.eval ψ`. -/
@[simp, grind =] theorem satisfiesPair_iff {S : AlgSignature.{u}} {X : Type u}
    (M : AlgebraicModel S X) (p : Formula S X × Formula S X) :
    M.SatisfiesPair p ↔ M.eval p.1 = M.eval p.2 := Iff.rfl

/-- Equational satisfaction `𝕊, e ⊨_X E` of a set of formula pairs `E ⊆ Formula S X × Formula S X`.
-/
@[expose]
def SatisfiesSet {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (E : Set (Formula S X × Formula S X)) : Prop := ∀ p ∈ E, M.SatisfiesPair p

/-- Definitional unfolding of `AlgebraicModel.SatisfiesSet`. -/
theorem satisfiesSet_def {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (E : Set (Formula S X × Formula S X)) : M.SatisfiesSet E = ∀ p ∈ E, M.SatisfiesPair p := rfl
/-- Membership characterization for `AlgebraicModel.SatisfiesSet`. -/
@[grind =] theorem satisfiesSet_iff {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (E : Set (Formula S X × Formula S X)) : M.SatisfiesSet E ↔ ∀ p ∈ E, M.eval p.1 = M.eval p.2 :=
  Iff.rfl
/-- Every algebraic model satisfies the empty set of equations. -/
@[simp] theorem satisfiesSet_empty {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X) :
    M.SatisfiesSet ∅ := fun _ hp ↦ False.elim hp
/-- Satisfaction of a singleton `{p}` reduces to `M.SatisfiesPair p`. -/
@[simp] theorem satisfiesSet_singleton {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (p : Formula S X × Formula S X) : M.SatisfiesSet {p} ↔ M.SatisfiesPair p :=
  Set.forall_mem_singleton
/-- Satisfaction of a binary union `E₁ ∪ E₂` splits into a conjunction. -/
theorem satisfiesSet_union {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (E₁ E₂ : Set (Formula S X × Formula S X)) :
    M.SatisfiesSet (E₁ ∪ E₂) ↔ M.SatisfiesSet E₁ ∧ M.SatisfiesSet E₂ :=
  ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
   fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p)⟩
/-- Satisfaction of an arbitrary union `⋃₀ 𝒜` holds iff every `E ∈ 𝒜` is satisfied. -/
theorem satisfiesSet_sUnion {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    (𝒜 : Set (Set (Formula S X × Formula S X))) :
    M.SatisfiesSet (⋃₀ 𝒜) ↔ ∀ E ∈ 𝒜, M.SatisfiesSet E :=
  ⟨fun h E hE p hp ↦ h p ⟨E, hE, hp⟩, fun h p ⟨E, hE, hp⟩ ↦ h E hE p hp⟩
/-- `SatisfiesSet` is antitone in the set of equations. -/
theorem satisfiesSet_anti {S : AlgSignature.{u}} {X : Type u} (M : AlgebraicModel S X)
    {E₁ E₂ : Set (Formula S X × Formula S X)} (h : E₁ ⊆ E₂) (h₂ : M.SatisfiesSet E₂) :
    M.SatisfiesSet E₁ := fun p hp ↦ h₂ p (h hp)

end AlgebraicModel

/-- Simultaneous substitution `(φ ≈ ψ)^f = (φ^f, ψ^f)` on a pair of formulas along `f : X → Y`. -/
@[expose]
def substEqPair {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (p : Formula S X × Formula S X) : Formula S Y × Formula S Y :=
  (Formula.substMap f p.1, Formula.substMap f p.2)

/-- Definitional unfolding of `substEqPair`. -/
theorem substEqPair_def {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (p : Formula S X × Formula S X) :
    substEqPair f p = (Formula.substMap f p.1, Formula.substMap f p.2) := rfl
/-- First projection of `substEqPair f p`. -/
@[simp, grind =] theorem substEqPair_fst {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (p : Formula S X × Formula S X) : (substEqPair f p).1 = p.1.substMap f := rfl
/-- Second projection of `substEqPair f p`. -/
@[simp, grind =] theorem substEqPair_snd {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (p : Formula S X × Formula S X) : (substEqPair f p).2 = p.2.substMap f := rfl
/-- Evaluating `substEqPair f` on `(φ, ψ)`. -/
@[simp, grind =] theorem substEqPair_mk {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (φ ψ : Formula S X) : substEqPair f (φ, ψ) = (φ.substMap f, ψ.substMap f) := rfl
/-- Identity law for `substEqPair`. -/
@[simp, grind =] theorem substEqPair_id {S : AlgSignature.{u}} {X : Type u}
    (p : Formula S X × Formula S X) : substEqPair id p = p :=
  Prod.ext (Formula.substMap_id p.1) (Formula.substMap_id p.2)
/-- Composition law for `substEqPair`. -/
theorem substEqPair_comp {S : AlgSignature.{u}} {X Y Z : Type u} (f : X → Y) (g : Y → Z)
    (p : Formula S X × Formula S X) :
    substEqPair g (substEqPair f p) = substEqPair (g ∘ f) p :=
  Prod.ext (Formula.substMap_comp f g p.1) (Formula.substMap_comp f g p.2)
/-- Morphism action of `eqFunctor S` on `f : X ⟶ Y` agrees with `substEqPair f`. -/
theorem eqFunctor_map_apply {S : AlgSignature.{u}} {X Y : Type u} (f : X ⟶ Y)
    (p : Formula S X × Formula S X) : (eqFunctor S).map f p = substEqPair f p := rfl

/-- Direct image `E^f = { φ^f ≈ ψ^f | φ ≈ ψ ∈ E }` of a set of formula pairs along `f : X → Y`. -/
@[expose]
def substEqSet {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (E : Set (Formula S X × Formula S X)) : Set (Formula S Y × Formula S Y) := substEqPair f '' E

/-- Definitional unfolding of `substEqSet`. -/
theorem substEqSet_def {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (E : Set (Formula S X × Formula S X)) : substEqSet f E = substEqPair f '' E := rfl
/-- Membership characterization for `substEqSet f E`. -/
@[simp, grind =] theorem mem_substEqSet_iff {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (E : Set (Formula S X × Formula S X)) (q : Formula S Y × Formula S Y) :
    q ∈ substEqSet f E ↔ ∃ p ∈ E, substEqPair f p = q := Iff.rfl
/-- Identity law for `substEqSet`. -/
@[simp, grind =] theorem substEqSet_id {S : AlgSignature.{u}} {X : Type u}
    (E : Set (Formula S X × Formula S X)) : substEqSet id E = E := by ext ⟨φ, ψ⟩; simp [substEqSet]
/-- Composition law for `substEqSet`. -/
theorem substEqSet_comp {S : AlgSignature.{u}} {X Y Z : Type u} (f : X → Y) (g : Y → Z)
    (E : Set (Formula S X × Formula S X)) :
    substEqSet (g ∘ f) E = substEqSet g (substEqSet f E) := by
  rw [substEqSet, substEqSet, substEqSet, ← Set.image_comp]
  exact congrArg (· '' E) (funext fun p ↦ (substEqPair_comp f g p).symm)
/-- `substEqSet` preserves the empty set. -/
@[simp] theorem substEqSet_empty {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y) :
    substEqSet f (∅ : Set (Formula S X × Formula S X)) = ∅ := Set.image_empty _
/-- `substEqSet` on a singleton `{p}` yields `{substEqPair f p}`. -/
@[simp] theorem substEqSet_singleton {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (p : Formula S X × Formula S X) : substEqSet f {p} = {substEqPair f p} := Set.image_singleton
/-- Morphism action of `eqFunctor S ⋙ freeSupLat.{u}` on `f : X ⟶ Y` agrees with `substEqSet f`. -/
@[simp, grind =] theorem eqFunctor_freeSupLat_map_apply {S : AlgSignature.{u}} {X Y : Type u}
    (f : X ⟶ Y) (E : Set (Formula S X × Formula S X)) :
    (dsimp% (eqFunctor S ⋙ freeSupLat.{u}).map f E) = substEqSet f E := rfl

/-! ### 2. Semantic Consequence, Substitution Lemma, and Functorial Consequence Relations -/

/-- Semantic equational consequence `E ⊨_{𝒦, X} F` generated by a class `𝒦` of
`(syntacticMonad S)`-algebras over variable set `X`. -/
@[expose]
def AlgEntails {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u)
    (E F : Set (Formula S X × Formula S X)) : Prop :=
  ∀ 𝔸 ∈ 𝒦, ∀ e : X → 𝔸.A,
    (AlgebraicModel.mk 𝔸 e).SatisfiesSet E → (AlgebraicModel.mk 𝔸 e).SatisfiesSet F

/-- Definitional unfolding of `AlgEntails`. -/
theorem algEntails_def {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u)
    (E F : Set (Formula S X × Formula S X)) :
    AlgEntails 𝒦 X E F =
      ∀ 𝔸 ∈ 𝒦, ∀ e : X → 𝔸.A,
        (AlgebraicModel.mk 𝔸 e).SatisfiesSet E → (AlgebraicModel.mk 𝔸 e).SatisfiesSet F := rfl
/-- Logical equivalence unfolding `AlgEntails`. -/
@[grind =] theorem algEntails_iff {S : AlgSignature.{u}} {𝒦 : Set ((syntacticMonad S).Algebra)}
    {X : Type u} {E F : Set (Formula S X × Formula S X)} :
    AlgEntails 𝒦 X E F ↔
      ∀ 𝔸 ∈ 𝒦, ∀ e : X → 𝔸.A,
        (AlgebraicModel.mk 𝔸 e).SatisfiesSet E → (AlgebraicModel.mk 𝔸 e).SatisfiesSet F := Iff.rfl

/-- Semantic validity `⊨_{𝒦, X} F` of a set of formula pairs `F` across all models in `𝒦`,
defined as `AlgEntails 𝒦 X ∅ F`. -/
@[expose]
def AlgValid {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u)
    (F : Set (Formula S X × Formula S X)) : Prop := AlgEntails 𝒦 X ∅ F

/-- Definitional unfolding of `AlgValid`. -/
theorem algValid_def {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u)
    (F : Set (Formula S X × Formula S X)) : AlgValid 𝒦 X F = AlgEntails 𝒦 X ∅ F := rfl
/-- `AlgValid 𝒦 X F` holds iff every model in `𝒦` satisfies `F`. -/
@[simp, grind =] theorem algValid_iff {S : AlgSignature.{u}} {𝒦 : Set ((syntacticMonad S).Algebra)}
    {X : Type u} {F : Set (Formula S X × Formula S X)} :
    AlgValid 𝒦 X F ↔ ∀ 𝔸 ∈ 𝒦, ∀ e : X → 𝔸.A, (AlgebraicModel.mk 𝔸 e).SatisfiesSet F :=
  ⟨fun h 𝔸 h𝔸 e ↦ h 𝔸 h𝔸 e (AlgebraicModel.satisfiesSet_empty _), fun h 𝔸 h𝔸 e _ ↦ h 𝔸 h𝔸 e⟩

/-- Single-pair semantic validity `⊨_{𝒦, X} φ ≈ ψ`, defined as `AlgValid 𝒦 X {(φ, ψ)}`. -/
@[expose]
def AlgValidPair {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u)
    (φ ψ : Formula S X) : Prop := AlgValid 𝒦 X {(φ, ψ)}

/-- Definitional unfolding of `AlgValidPair`. -/
theorem algValidPair_def {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u)
    (φ ψ : Formula S X) : AlgValidPair 𝒦 X φ ψ = AlgValid 𝒦 X {(φ, ψ)} := rfl
/-- `AlgValidPair 𝒦 X φ ψ` holds iff `φ` and `ψ` evaluate identically in every model of `𝒦`. -/
@[simp, grind =] theorem algValidPair_iff {S : AlgSignature.{u}}
    {𝒦 : Set ((syntacticMonad S).Algebra)} {X : Type u} {φ ψ : Formula S X} :
    AlgValidPair 𝒦 X φ ψ ↔
      ∀ 𝔸 ∈ 𝒦, ∀ e : X → 𝔸.A,
        (AlgebraicModel.mk 𝔸 e).eval φ = (AlgebraicModel.mk 𝔸 e).eval ψ := by simp [AlgValidPair]

/-- Functorial substitution law for formula evaluation: for any `(syntacticMonad S)`-algebra `𝔸`,
valuation `e : X → 𝔸.A`, variable map `f : Y → X`, and formula `φ : Formula S Y`,
`⟦φ^f⟧^e = ⟦φ⟧^{e ∘ f}`. -/
theorem eval_substMap {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra) {X Y : Type u}
    (e : X → 𝔸.A) (f : Y → X) (φ : Formula S Y) :
    (AlgebraicModel.mk 𝔸 e).eval (Formula.substMap f φ) =
      (AlgebraicModel.mk 𝔸 (e ∘ f)).eval φ := congrArg 𝔸.a (Formula.substMap_comp f e φ)

/-- Diagrammatic form of `eval_substMap` for morphisms `f : Y ⟶ X` and `e : X ⟶ 𝔸.A` in `Type u`:
`⟦(F f) φ⟧^e = ⟦φ⟧^{f ≫ e}`. -/
theorem eval_substMap_types_comp {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra)
    {X Y : Type u} (e : X ⟶ 𝔸.A) (f : Y ⟶ X) (φ : Formula S Y) :
    (AlgebraicModel.mk 𝔸 e).eval ((syntacticFunctor S).map f φ) =
      (AlgebraicModel.mk 𝔸 (f ≫ e)).eval φ := eval_substMap 𝔸 e f φ

/-- Pairwise satisfaction of `substEqPair f p` under `e` is equivalent to satisfaction of `p` under
`e ∘ f`. -/
@[grind =] theorem satisfiesPair_substEqPair_iff {S : AlgSignature.{u}}
    (𝔸 : (syntacticMonad S).Algebra) {X Y : Type u} (e : X → 𝔸.A) (f : Y → X)
    (p : Formula S Y × Formula S Y) :
    (AlgebraicModel.mk 𝔸 e).SatisfiesPair (substEqPair f p) ↔
      (AlgebraicModel.mk 𝔸 (e ∘ f)).SatisfiesPair p := by
  rw [AlgebraicModel.satisfiesPair_iff, AlgebraicModel.satisfiesPair_iff,
    substEqPair_fst, substEqPair_snd, eval_substMap, eval_substMap]

/-- Set-level substitution equivalence: `𝔸, e ⊨_X E^f ↔ 𝔸, e ∘ f ⊨_Y E`. -/
@[simp, grind =] theorem satisfiesSet_substEqSet_iff {S : AlgSignature.{u}}
    (𝔸 : (syntacticMonad S).Algebra) {X Y : Type u} (e : X → 𝔸.A) (f : Y → X)
    (E : Set (Formula S Y × Formula S Y)) :
    (AlgebraicModel.mk 𝔸 e).SatisfiesSet (substEqSet f E) ↔
      (AlgebraicModel.mk 𝔸 (e ∘ f)).SatisfiesSet E :=
  ⟨fun h p hp ↦ (satisfiesPair_substEqPair_iff 𝔸 e f p).mp (h _ ⟨p, hp, rfl⟩),
   by rintro h _ ⟨p, hp, rfl⟩; exact (satisfiesPair_substEqPair_iff 𝔸 e f p).mpr (h p hp)⟩

/-- Diagrammatic `Type u` form of `satisfiesSet_substEqSet_iff` along
`(eqFunctor S ⋙ freeSupLat.{u}).map f`. -/
theorem satisfiesSet_map_iff {S : AlgSignature.{u}} (𝔸 : (syntacticMonad S).Algebra)
    {X Y : Type u} (e : X ⟶ 𝔸.A) (f : Y ⟶ X) (E : (eqFunctor S ⋙ freeSupLat.{u}).obj Y) :
    (AlgebraicModel.mk 𝔸 e).SatisfiesSet ((eqFunctor S ⋙ freeSupLat.{u}).map f E) ↔
      (AlgebraicModel.mk 𝔸 (f ≫ e)).SatisfiesSet E := satisfiesSet_substEqSet_iff 𝔸 e f E

/-- Componentwise abstract consequence relation `⊨_{𝒦, X}` on the suplattice
`(eqFunctor S ⋙ freeSupLat.{u}).obj X = SupLat.of (Set (Formula S X × Formula S X))` induced by a
class `𝒦` of `(syntacticMonad S)`-algebras. -/
@[expose]
def algSupConsequenceRel {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra))
    (X : Type u) : SupConsequenceRel ((eqFunctor S ⋙ freeSupLat.{u}).obj X) where
  rel := AlgEntails 𝒦 X
  refl _ _ _ _ h := h
  trans h₁ h₂ 𝔸 h𝔸 e hE := h₂ 𝔸 h𝔸 e (h₁ 𝔸 h𝔸 e hE)
  ge_sub hle _ _ _ hE := AlgebraicModel.satisfiesSet_anti _ hle hE
  sSup_closed _ 𝔸 h𝔸 e hE :=
    (AlgebraicModel.satisfiesSet_sUnion _ _).mpr fun _ hF ↦ hF 𝔸 h𝔸 e hE

/-- The underlying relation of `algSupConsequenceRel 𝒦 X` is `AlgEntails 𝒦 X`. -/
@[simp, grind =] theorem algSupConsequenceRel_rel {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) (E F : Set (Formula S X × Formula S X)) :
    (algSupConsequenceRel 𝒦 X).rel E F ↔ AlgEntails 𝒦 X E F := Iff.rfl

/-- Substitution invariance of semantic consequence: `E ⊨_{𝒦, Y} F` implies `E^f ⊨_{𝒦, X} F^f` for
every function `f : Y → X`. -/
theorem AlgEntails.subst {S : AlgSignature.{u}} {𝒦 : Set ((syntacticMonad S).Algebra)}
    {Y X : Type u} (f : Y → X) {E F : Set (Formula S Y × Formula S Y)}
    (h : AlgEntails 𝒦 Y E F) : AlgEntails 𝒦 X (substEqSet f E) (substEqSet f F) := by
  intro 𝔸 h𝔸 e hEf; rw [satisfiesSet_substEqSet_iff] at hEf ⊢; exact h 𝔸 h𝔸 (e ∘ f) hEf

/-- Substitution invariance of `AlgValid`: `⊨_{𝒦, Y} F` implies `⊨_{𝒦, X} F^f`. -/
theorem AlgValid.subst {S : AlgSignature.{u}} {𝒦 : Set ((syntacticMonad S).Algebra)}
    {Y X : Type u} (f : Y → X) {F : Set (Formula S Y × Formula S Y)}
    (h : AlgValid 𝒦 Y F) : AlgValid 𝒦 X (substEqSet f F) := by
  simpa [AlgValid] using AlgEntails.subst f h

/-- Substitution invariance of `AlgValidPair`: `⊨_{𝒦, Y} φ ≈ ψ` implies `⊨_{𝒦, X} φ^f ≈ ψ^f`. -/
theorem AlgValidPair.subst {S : AlgSignature.{u}} {𝒦 : Set ((syntacticMonad S).Algebra)}
    {Y X : Type u} (f : Y → X) {φ ψ : Formula S Y}
    (h : AlgValidPair 𝒦 Y φ ψ) : AlgValidPair 𝒦 X (φ.substMap f) (ψ.substMap f) := by
  simpa [AlgValidPair] using AlgValid.subst f h

/-- Functoriality of `algSupConsequenceRel 𝒦` along morphisms `f : Y ⟶ X` in `Type u` with respect
to `(eqFunctor S ⋙ freeSupLat.{u}).map f`, witnessing that `⊨_𝒦` constitutes a structural
consequence relation on `eqFunctor S ⋙ freeSupLat.{u}`. -/
theorem algSupConsequenceRel_map {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra))
    {Y X : Type u} (f : Y ⟶ X) {E F : (eqFunctor S ⋙ freeSupLat.{u}).obj Y}
    (h : (algSupConsequenceRel 𝒦 Y).Entails E F) :
    (algSupConsequenceRel 𝒦 X).Entails
      ((eqFunctor S ⋙ freeSupLat.{u}).map f E) ((eqFunctor S ⋙ freeSupLat.{u}).map f F) :=
  AlgEntails.subst f h

/-- Ambient product endofunctor `P Eq × P Eq : Type u ⥤ Type u` sending `X` to pairs of subsets of
`Formula S X × Formula S X` and acting componentwise by `substEqSet`. -/
@[expose, simps]
def eqPowProdFunctor (S : AlgSignature.{u}) : Type u ⥤ Type u where
  obj X :=
    (eqFunctor S ⋙ freeSupLat.{u} ⋙ forgetSupLat.{u}).obj X ×
      (eqFunctor S ⋙ freeSupLat.{u} ⋙ forgetSupLat.{u}).obj X
  map f := ↾fun p ↦
    ((eqFunctor S ⋙ freeSupLat.{u} ⋙ forgetSupLat.{u}).map f p.1,
     (eqFunctor S ⋙ freeSupLat.{u} ⋙ forgetSupLat.{u}).map f p.2)
  map_id _ := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext p
    exact Prod.ext (substEqSet_id p.1) (substEqSet_id p.2)
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext p
    exact Prod.ext (substEqSet_comp f g p.1) (substEqSet_comp f g p.2)

/-- The semantic consequence functor `⊨_𝒦 : Type u ⥤ Type u` sending `X` to the subtype of pairs
`(E, F)` satisfying `AlgEntails 𝒦 X E F`, with morphism action restricted from `eqPowProdFunctor S`.
-/
@[expose, simps]
def algConsequenceFunctor {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) :
    Type u ⥤ Type u where
  obj X := {p : (eqPowProdFunctor S).obj X // AlgEntails 𝒦 X p.1 p.2}
  map f := ↾fun p ↦ ⟨(eqPowProdFunctor S).map f p.1, AlgEntails.subst f p.2⟩
  map_id _ := by ext p; exact types_congr_hom ((eqPowProdFunctor S).map_id _) p.1
  map_comp f g := by ext p; exact types_congr_hom ((eqPowProdFunctor S).map_comp f g) p.1

/-- Canonical subfunctor inclusion `⊨_𝒦 ↪ P Eq × P Eq` in `Type u ⥤ Type u`. -/
@[expose, simps]
def algConsequenceSubfunctorIncl {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) :
    algConsequenceFunctor 𝒦 ⟶ eqPowProdFunctor S where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

/-- Every component of `algConsequenceSubfunctorIncl 𝒦` is injective. -/
theorem algConsequenceSubfunctorIncl_app_injective {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) :
    Function.Injective ((algConsequenceSubfunctorIncl 𝒦).app X) := Subtype.val_injective

/-- `algConsequenceSubfunctorIncl 𝒦` is a monomorphism in `Type u ⥤ Type u`, exhibiting
`algConsequenceFunctor 𝒦` as a subfunctor of `eqPowProdFunctor S`. -/
instance instMonoAlgConsequenceSubfunctorIncl {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) : Mono (algConsequenceSubfunctorIncl 𝒦) :=
  (NatTrans.mono_iff_mono_app _).mpr fun X ↦
    (mono_iff_injective _).mpr (algConsequenceSubfunctorIncl_app_injective 𝒦 X)

/-! ### 3. Monad Morphisms, Street's Duality, Equational Varieties, and Quotient Monads -/

/-- Compatibility of the monadic pullback functor `λ^* = Monad.algebraFunctorOfMonadHom lam` with
the Eilenberg–Moore forgetful functors: `λ^* ⋙ T.forget = K.forget`. -/
theorem algebraFunctorOfMonadHom_comp_forget {T K : CategoryTheory.Monad (Type u)} (lam : T ⟶ K) :
    Monad.algebraFunctorOfMonadHom lam ⋙ T.forget = K.forget := rfl

private theorem type_eqToHom_apply {X Y : Type u} (h : X = Y) (x : X) :
    (eqToHom h : X ⟶ Y) x = cast h x := by subst h; rfl

private theorem monadAlg_eq_of_hom_eqToHom {T : CategoryTheory.Monad (Type u)}
    {A B : T.Algebra} (hA : A.A = B.A) (u : A ⟶ B) (hu : u.f = eqToHom hA) : A = B := by
  rcases A with ⟨X, a, u₁, as₁⟩; rcases B with ⟨Y, b, u₂, as₂⟩
  dsimp at hA hu; subst hA
  have h1 := u.h
  rw [hu.trans (eqToHom_refl X rfl), T.toFunctor.map_id, Category.id_comp, Category.comp_id] at h1
  subst h1; rfl

/-- Street's reconstruction formula for functors `G : K.Algebra ⥤ (syntacticMonad S).Algebra`
strictly commuting with the forgetful functors (`hG : G ⋙ (syntacticMonad S).forget = K.forget`):
at each `X : Type u`, `(Monad.monadHomOfAlgebraFunctorOverForget G (eqToIso hG)).app X` equals the
induced evaluation map `evalAlgHom` on `G.obj (K.free.obj X)` postcomposed with the carrier
equality transport. -/
theorem streetMonadHomApp_eq_evalAlgHom {S : AlgSignature.{u}} {K : CategoryTheory.Monad (Type u)}
    (G : K.Algebra ⥤ (syntacticMonad S).Algebra)
    (hG : G ⋙ (syntacticMonad S).forget = K.forget) (X : Type u) :
    (Monad.monadHomOfAlgebraFunctorOverForget G (eqToIso hG)).app X =
      (evalAlgHom (G.obj (K.free.obj X))
        (K.η.app X ≫ eqToHom (Functor.congr_obj hG.symm (K.free.obj X)))).f ≫
        eqToHom (Functor.congr_obj hG (K.free.obj X)) := by
  ext φ; rw [Monad.monadHomOfAlgebraFunctorOverForget_app]
  simp only [eqToIso.inv, eqToIso.hom, eqToHom_app, evalAlgHom_f]
  have hcomp : (syntacticMonad S).map (K.η.app X) ≫
      (syntacticMonad S).map (eqToHom (Functor.congr_obj hG (K.free.obj X)).symm) =
      (syntacticMonad S).map
        (K.η.app X ≫ eqToHom (Functor.congr_obj hG.symm (K.free.obj X))) :=
    ((syntacticMonad S).toFunctor.map_comp _ _).symm
  exact types_congr_hom (by rw [← Category.assoc, hcomp]; simp only [Category.assoc]; rfl) φ

/-- **Street's bijection over `Type u`**: monad morphisms `T ⟶ K` in `Monad (Type u)` correspond
bijectively to functors `G : K.Algebra ⥤ T.Algebra` strictly commuting with the forgetful functors
(`G ⋙ T.forget = K.forget`), via `Monad.algebraFunctorOfMonadHom` and
`Monad.monadHomOfAlgebraFunctorOverForget`. -/
def streetMonadHomEquiv (T K : CategoryTheory.Monad (Type u)) :
    (T ⟶ K) ≃ {G : K.Algebra ⥤ T.Algebra // G ⋙ T.forget = K.forget} where
  toFun lam := ⟨Monad.algebraFunctorOfMonadHom lam, rfl⟩
  invFun G := Monad.monadHomOfAlgebraFunctorOverForget G.1 (eqToIso G.2)
  left_inv lam := Monad.monadHomOfAlgebraFunctorOverForget_algebraFunctorOfMonadHom lam
  right_inv := by
    rintro ⟨G, hG⟩; dsimp only; apply Subtype.ext
    let δ : T ⟶ K := Monad.monadHomOfAlgebraFunctorOverForget G (eqToIso hG)
    let iso := Monad.algebraFunctorOfMonadHomOverForgetIso G (eqToIso hG)
    have hobj : ∀ A : K.Algebra, (Monad.algebraFunctorOfMonadHom δ).obj A = G.obj A := fun A ↦
      monadAlg_eq_of_hom_eqToHom (Functor.congr_obj hG A).symm (iso.hom.app A)
        ((Monad.algebraFunctorOfMonadHomOverForgetIso_hom_app_f G (eqToIso hG) A).trans
          (by simp only [eqToIso.inv, eqToHom_app]; rfl))
    refine CategoryTheory.Functor.ext hobj fun A B f ↦ Monad.Algebra.Hom.ext ?_
    ext x
    have hf := types_congr_hom (Functor.congr_hom hG.symm f) x
    have heqA : ((Monad.Algebra.Hom.f (eqToHom (hobj A))) x : (G.obj A).A) =
        cast (Functor.congr_obj hG.symm A) x :=
      (types_congr_hom (eqToHom_map T.forget (hobj A)) x).trans (type_eqToHom_apply _ x)
    have heqB : ((Monad.Algebra.Hom.f (eqToHom (hobj B).symm))
        ((G.map f).f ((Monad.Algebra.Hom.f (eqToHom (hobj A))) x)) : B.A) =
        cast (Functor.congr_obj hG B)
          ((G.map f).f ((Monad.Algebra.Hom.f (eqToHom (hobj A))) x)) :=
      (types_congr_hom (eqToHom_map T.forget (hobj B).symm) _).trans (type_eqToHom_apply _ _)
    change f.f x =
      (Monad.Algebra.Hom.f (eqToHom (hobj B).symm))
        ((G.map f).f ((Monad.Algebra.Hom.f (eqToHom (hobj A))) x))
    rw [heqB, heqA]
    refine hf.trans ?_
    change (eqToHom (Functor.congr_obj hG B))
        ((G.map f).f ((eqToHom (Functor.congr_obj hG.symm A)) x)) =
      cast (Functor.congr_obj hG B) ((G.map f).f (cast (Functor.congr_obj hG.symm A) x))
    rw [type_eqToHom_apply]
    exact congrArg (fun z ↦ cast _ ((G.map f).f z)) (type_eqToHom_apply _ x)

/-- Exact factorization criterion for quotient monad morphisms: given a quotient monad morphism
`π : T ⟶ K` on `Type u`, a `T`-algebra `A` lies in the strict object image of
`Monad.algebraFunctorOfMonadHom π` if and only if `A.a` respects the kernel of `π.app A.A`. -/
theorem exists_algebraFunctorOfMonadHom_eq_iff {T K : CategoryTheory.Monad (Type u)} {π : T ⟶ K}
    (hπ : Monad.IsQuotientMonadHom π) (A : T.Algebra) :
    (∃ B : K.Algebra, (Monad.algebraFunctorOfMonadHom π).obj B = A) ↔
      ∀ t₁ t₂ : T.obj A.A, π.app A.A t₁ = π.app A.A t₂ → A.a t₁ = A.a t₂ := by
  constructor
  · rintro ⟨B, rfl⟩ t₁ t₂ ht; exact congrArg B.a ht
  · intro hwell
    let a' : K.obj A.A ⟶ A.A := ↾fun s ↦ A.a (hπ A.A s).choose
    have hπa : π.app A.A ≫ a' = A.a := by
      ext t; exact hwell (hπ A.A (π.app A.A t)).choose t (hπ A.A (π.app A.A t)).choose_spec
    have hunit : K.η.app A.A ≫ a' = 𝟙 A.A := by rw [← π.app_η A.A, Category.assoc, hπa, A.unit]
    have hassoc : K.μ.app A.A ≫ a' = K.map a' ≫ a' := by
      let p := T.map (π.app A.A) ≫ π.app (K.obj A.A)
      have : Epi p := (epi_iff_surjective _).mpr
        ((hπ (K.obj A.A)).comp (Monad.map_surjective_of_surjective T (hπ A.A)))
      refine (cancel_epi p).mp ?_
      calc
        p ≫ K.μ.app A.A ≫ a' = (p ≫ K.μ.app A.A) ≫ a' := (Category.assoc _ _ _).symm
        _ = (T.μ.app A.A ≫ π.app A.A) ≫ a' := by rw [← π.app_μ A.A]
        _ = T.μ.app A.A ≫ A.a := by rw [Category.assoc, hπa]
        _ = T.map A.a ≫ A.a := A.assoc
        _ = T.map (π.app A.A ≫ a') ≫ π.app A.A ≫ a' := by rw [hπa]
        _ = T.map (π.app A.A) ≫ T.map a' ≫ π.app A.A ≫ a' := by
              rw [T.toFunctor.map_comp, Category.assoc]
        _ = p ≫ K.map a' ≫ a' := by rw [π.toNatTrans.naturality_assoc a', Category.assoc]
    refine ⟨⟨A.A, a', hunit, hassoc⟩, ?_⟩
    rcases A with ⟨X, a, u, as⟩; dsimp only [Monad.algebraFunctorOfMonadHom]; congr 1

/-- A class `𝒦 : Set ((syntacticMonad S).Algebra)` is an *equational variety* if it is cut out by
an indexed family of formal identities `(eqs i : Formula S (V i) × Formula S (V i))` (`i : I`,
`I : Type u`, `V : I → Type u`). -/
@[expose]
def IsAlgVariety {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) : Prop :=
  ∃ (I : Type u) (V : I → Type u) (eqs : ∀ i : I, Formula S (V i) × Formula S (V i)),
    𝒦 = {𝔸 : (syntacticMonad S).Algebra |
      ∀ (i : I) (e : V i → 𝔸.A), (AlgebraicModel.mk 𝔸 e).SatisfiesPair (eqs i)}

/-- Definitional unfolding of `IsAlgVariety`. -/
theorem isAlgVariety_def {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra)) :
    IsAlgVariety 𝒦 =
      ∃ (I : Type u) (V : I → Type u) (eqs : ∀ i : I, Formula S (V i) × Formula S (V i)),
        𝒦 = {𝔸 : (syntacticMonad S).Algebra |
          ∀ (i : I) (e : V i → 𝔸.A), (AlgebraicModel.mk 𝔸 e).SatisfiesPair (eqs i)} := rfl
/-- Logical equivalence unfolding `IsAlgVariety`. -/
@[grind =] theorem isAlgVariety_iff {S : AlgSignature.{u}} {𝒦 : Set ((syntacticMonad S).Algebra)} :
    IsAlgVariety 𝒦 ↔
      ∃ (I : Type u) (V : I → Type u) (eqs : ∀ i : I, Formula S (V i) × Formula S (V i)),
        𝒦 = {𝔸 : (syntacticMonad S).Algebra |
          ∀ (i : I) (e : V i → 𝔸.A), (AlgebraicModel.mk 𝔸 e).SatisfiesPair (eqs i)} := Iff.rfl
/-- The full class `Set.univ` of all `(syntacticMonad S)`-algebras is an equational variety. -/
@[simp] theorem isAlgVariety_univ (S : AlgSignature.{u}) :
    IsAlgVariety (Set.univ : Set ((syntacticMonad S).Algebra)) :=
  ⟨PEmpty.{u + 1}, PEmpty.elim, fun i ↦ PEmpty.elim i, by ext; simp⟩

/-- Strict object-level bijection between `(syntacticMonad S).Algebra` and bundled first-order
structures `CategoryTheory.Bundled.{u} S.toLanguage.Structure`. -/
@[expose]
def monadAlgObjEquivBundledStructure (S : AlgSignature.{u}) :
    (syntacticMonad S).Algebra ≃ CategoryTheory.Bundled.{u} S.toLanguage.Structure where
  toFun 𝔸 := SigmaAlg.equivBundledStructure S ((monadAlgToSigmaAlg S).obj 𝔸)
  invFun M := (sigmaAlgToMonadAlg S).obj ((SigmaAlg.equivBundledStructure S).symm M)
  left_inv 𝔸 := sigmaAlgToMonadAlg_obj_monadAlgToSigmaAlg_obj S 𝔸
  right_inv M := by
    dsimp only; rw [monadAlgToSigmaAlg_obj_sigmaAlgToMonadAlg_obj, Equiv.apply_symm_apply]

/-- Carrier of `monadAlgObjEquivBundledStructure S 𝔸` is `𝔸.A`. -/
@[simp, grind =] theorem monadAlgObjEquivBundledStructure_coe (S : AlgSignature.{u})
    (𝔸 : (syntacticMonad S).Algebra) : (monadAlgObjEquivBundledStructure S 𝔸).α = 𝔸.A := rfl

/-- Satisfaction of `(φ, ψ)` across all valuations into `𝔸` is equivalent to
`FirstOrder.Language.SatisfiesEquation` on `monadAlgObjEquivBundledStructure S 𝔸`. -/
theorem forall_satisfiesPair_iff_satisfiesEquation {S : AlgSignature.{u}}
    (𝔸 : (syntacticMonad S).Algebra) {X : Type u} (φ ψ : Formula S X) :
    (∀ e : X → 𝔸.A, (AlgebraicModel.mk 𝔸 e).SatisfiesPair (φ, ψ)) ↔
      FirstOrder.Language.SatisfiesEquation (monadAlgObjEquivBundledStructure S 𝔸)
        (Formula.equivTerm S X φ) (Formula.equivTerm S X ψ) :=
  forall_congr' fun e ↦ by
    rw [AlgebraicModel.satisfiesPair_iff, AlgebraicModel.eval_eq_realize,
      AlgebraicModel.eval_eq_realize]; rfl

/-- Semantic correspondence between `AlgValidPair 𝒦 X φ ψ` and `equationalCongruence` on the image
class of bundled `S.toLanguage`-structures. -/
theorem algValidPair_iff_equationalCongruence {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) (φ ψ : Formula S X) :
    AlgValidPair 𝒦 X φ ψ ↔
      FirstOrder.Language.equationalCongruence (monadAlgObjEquivBundledStructure S '' 𝒦) X
        (Formula.equivTerm S X φ) (Formula.equivTerm S X ψ) := by
  rw [FirstOrder.Language.equationalCongruence_rel, algValidPair_iff]
  exact ⟨fun h _ ⟨𝔸, h𝔸, hEq⟩ ↦ hEq ▸
      (forall_satisfiesPair_iff_satisfiesEquation 𝔸 φ ψ).mp (h 𝔸 h𝔸),
    fun h 𝔸 h𝔸 e ↦
      (forall_satisfiesPair_iff_satisfiesEquation 𝔸 φ ψ).mpr (h _ ⟨𝔸, h𝔸, rfl⟩) e⟩

/-- Equivalence between `IsAlgVariety 𝒦` on `(syntacticMonad S).Algebra` and
`FirstOrder.Language.IsEquationalVariety` on `Bundled.{u} S.toLanguage.Structure`. -/
theorem isAlgVariety_iff_isEquationalVariety {S : AlgSignature.{u}}
    {𝒦 : Set ((syntacticMonad S).Algebra)} :
    IsAlgVariety 𝒦 ↔
      FirstOrder.Language.IsEquationalVariety (monadAlgObjEquivBundledStructure S '' 𝒦) := by
  let ev := monadAlgObjEquivBundledStructure S
  constructor
  · rintro ⟨I, V, eqs, h𝒦⟩
    rw [FirstOrder.Language.isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory]
    refine Set.Subset.antisymm
      (FirstOrder.Language.subset_modelsFinEquations_finEquationalTheory (ev '' 𝒦)) fun M hM ↦ ?_
    rw [FirstOrder.Language.mem_modelsFinEquations_finEquationalTheory_iff.{u, 0, u, u}] at hM
    let 𝔸 : (syntacticMonad S).Algebra := ev.symm M
    have hM_eq : ev 𝔸 = M := ev.apply_symm_apply M
    refine ⟨𝔸, ?_, hM_eq⟩; rw [h𝒦]; intro i e
    have hcong : FirstOrder.Language.equationalCongruence (ev '' 𝒦) (V i)
        (Formula.equivTerm S (V i) (eqs i).1) (Formula.equivTerm S (V i) (eqs i).2) := by
      rw [FirstOrder.Language.equationalCongruence_rel]; rintro _ ⟨𝔹, h𝔹, rfl⟩
      rw [← forall_satisfiesPair_iff_satisfiesEquation]; rw [h𝒦] at h𝔹; exact h𝔹 i
    exact (forall_satisfiesPair_iff_satisfiesEquation 𝔸 (eqs i).1 (eqs i).2).mpr
      (hM_eq.symm ▸ hM (V i) _ _ hcong) e
  · rintro ⟨E, hE⟩
    refine ⟨↥E, fun d ↦ ULift.{u} (Fin d.1.1), fun d ↦
      ((Formula.equivTerm S (ULift.{u} (Fin d.1.1))).symm (d.1.2.1.relabel ULift.up),
       (Formula.equivTerm S (ULift.{u} (Fin d.1.1))).symm (d.1.2.2.relabel ULift.up)), ?_⟩
    ext 𝔸
    have hmem : 𝔸 ∈ 𝒦 ↔ ev 𝔸 ∈ FirstOrder.Language.modelsFinEquations E := by
      rw [← hE]; exact ⟨fun h ↦ ⟨𝔸, h, rfl⟩, fun ⟨𝔹, h𝔹, hEq⟩ ↦ ev.injective hEq ▸ h𝔹⟩
    rw [hmem, FirstOrder.Language.mem_modelsFinEquations_iff]
    refine ⟨fun h d e ↦ (forall_satisfiesPair_iff_satisfiesEquation 𝔸 _ _).mpr ?_ e,
      fun h d hd ↦ ?_⟩
    · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (h d.1 d.2).relabel ULift.up
    · have hsat := (forall_satisfiesPair_iff_satisfiesEquation 𝔸 _ _).mp (h ⟨d, hd⟩)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hsat
      simpa only [FirstOrder.Language.Term.relabel_relabel,
        show (ULift.down ∘ ULift.up : Fin d.1 → Fin d.1) = id from rfl,
        FirstOrder.Language.Term.relabel_id] using hsat.relabel ULift.down

/-- **Birkhoff's `HSP` Identity for `IsAlgVariety`**: `𝒦` is an equational variety in
`(syntacticMonad S).Algebra` iff its corresponding class of `S.toLanguage`-structures equals its
`classHSP` closure. -/
theorem isAlgVariety_iff_eq_classHSP {S : AlgSignature.{u}}
    {𝒦 : Set ((syntacticMonad S).Algebra)} :
    IsAlgVariety 𝒦 ↔
      monadAlgObjEquivBundledStructure S '' 𝒦 =
        FirstOrder.Language.classHSP (monadAlgObjEquivBundledStructure S '' 𝒦) :=
  isAlgVariety_iff_isEquationalVariety.trans
    (FirstOrder.Language.isEquationalVariety_iff_eq_classHSP.{u, 0, u} (L := S.toLanguage))

/-- **Birkhoff's Closure Characterization for `IsAlgVariety`**: `𝒦` is an equational variety in
`(syntacticMonad S).Algebra` iff its corresponding class of `S.toLanguage`-structures is closed
under homomorphic images (`classH`), substructures (`classS`), and direct products (`classP`). -/
theorem isAlgVariety_iff_hsp_closed {S : AlgSignature.{u}}
    {𝒦 : Set ((syntacticMonad S).Algebra)} :
    IsAlgVariety 𝒦 ↔
      FirstOrder.Language.classH (monadAlgObjEquivBundledStructure S '' 𝒦) ⊆
          monadAlgObjEquivBundledStructure S '' 𝒦 ∧
        FirstOrder.Language.classS (monadAlgObjEquivBundledStructure S '' 𝒦) ⊆
          monadAlgObjEquivBundledStructure S '' 𝒦 ∧
        FirstOrder.Language.classP (monadAlgObjEquivBundledStructure S '' 𝒦) ⊆
          monadAlgObjEquivBundledStructure S '' 𝒦 :=
  isAlgVariety_iff_isEquationalVariety.trans
    (FirstOrder.Language.isEquationalVariety_iff_closed.{u, 0, u} (L := S.toLanguage))

/-- Equational closure characterization of `IsAlgVariety`: `𝒦` is an equational variety iff every
`(syntacticMonad S)`-algebra `𝔸` satisfying all valid pairs `AlgValidPair 𝒦 X φ ψ` belongs to `𝒦`.
-/
theorem isAlgVariety_iff_forall_algValidPair {S : AlgSignature.{u}}
    {𝒦 : Set ((syntacticMonad S).Algebra)} :
    IsAlgVariety 𝒦 ↔
      ∀ 𝔸 : (syntacticMonad S).Algebra,
        (∀ (X : Type u) (φ ψ : Formula S X), AlgValidPair 𝒦 X φ ψ →
          ∀ e : X → 𝔸.A, (AlgebraicModel.mk 𝔸 e).SatisfiesPair (φ, ψ)) → 𝔸 ∈ 𝒦 := by
  constructor
  · rintro ⟨I, V, eqs, h𝒦⟩ 𝔸 h𝔸; rw [h𝒦]; intro i e
    refine h𝔸 (V i) (eqs i).1 (eqs i).2 (algValidPair_iff.mpr fun 𝔹 h𝔹 u ↦ ?_) e
    rw [h𝒦] at h𝔹; exact h𝔹 i u
  · intro hclosed
    rw [isAlgVariety_iff_isEquationalVariety,
      FirstOrder.Language.isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory]
    let ev := monadAlgObjEquivBundledStructure S
    refine Set.Subset.antisymm
      (FirstOrder.Language.subset_modelsFinEquations_finEquationalTheory (ev '' 𝒦)) fun M hM ↦ ?_
    rw [FirstOrder.Language.mem_modelsFinEquations_finEquationalTheory_iff.{u, 0, u, u}] at hM
    let 𝔸 : (syntacticMonad S).Algebra := ev.symm M
    have hM_eq : ev 𝔸 = M := ev.apply_symm_apply M
    refine ⟨𝔸, hclosed 𝔸 fun X φ ψ hvalid e ↦ ?_, hM_eq⟩
    have hcong := (algValidPair_iff_equationalCongruence 𝒦 X φ ψ).mp hvalid
    exact (forall_satisfiesPair_iff_satisfiesEquation 𝔸 φ ψ).mpr (hM_eq.symm ▸ hM X _ _ hcong) e

/-- Raw representative of a quotient monad of `T : Monad (Type u)`: a target monad `K` equipped with
a componentwise surjective monad morphism `hom : T ⟶ K`. -/
structure MonadQuotientOut (T : CategoryTheory.Monad (Type u)) : Type (u + 1) where
  /-- Quotient monad `K : Monad (Type u)`. -/
  K : CategoryTheory.Monad (Type u)
  /-- Surjective monad morphism `λ : T ⟶ K`. -/
  hom : T ⟶ K
  /-- Proof that `hom` is componentwise surjective. -/
  isQuotient : Monad.IsQuotientMonadHom hom

/-- Equivalence relation on `MonadQuotientOut T` identifying quotient monad morphisms intertwined by
a monad isomorphism `e : q₁.K ≅ q₂.K` under `T`. -/
@[expose] def MonadQuotientOut.EquivRel {T : CategoryTheory.Monad (Type u)}
    (q₁ q₂ : MonadQuotientOut T) : Prop := ∃ e : q₁.K ≅ q₂.K, q₁.hom ≫ e.hom = q₂.hom

/-- Setoid structure on `MonadQuotientOut T` modulo isomorphism under `T`. -/
instance monadQuotientOutSetoid (T : CategoryTheory.Monad (Type u)) :
    Setoid (MonadQuotientOut T) where
  r := MonadQuotientOut.EquivRel
  iseqv :=
    { refl := fun q ↦ ⟨Iso.refl q.K, Category.comp_id q.hom⟩
      symm := fun ⟨e, h⟩ ↦ ⟨e.symm, by
        rw [← h, Category.assoc, Iso.symm_hom, e.hom_inv_id, Category.comp_id]⟩
      trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁.trans e₂, by
        rw [Iso.trans_hom, ← Category.assoc, h₁, h₂]⟩ }

/-- A quotient monad of `T : Monad (Type u)`: an isomorphism class of quotient monad morphisms out
of `T`. -/
@[expose] def MonadQuotient (T : CategoryTheory.Monad (Type u)) : Type (u + 1) :=
  Quotient (monadQuotientOutSetoid T)
/-- Construct a `MonadQuotient T` from `hom : T ⟶ K` and `Monad.IsQuotientMonadHom hom`. -/
@[expose] def MonadQuotient.mk {T K : CategoryTheory.Monad (Type u)} (hom : T ⟶ K)
    (hq : Monad.IsQuotientMonadHom hom) : MonadQuotient T :=
  Quotient.mk (monadQuotientOutSetoid T) ⟨K, hom, hq⟩
/-- Two quotient monad morphisms determine the same `MonadQuotient T` iff they are intertwined by a
monad isomorphism under `T`. -/
@[simp] theorem MonadQuotient.mk_eq_mk_iff {T K₁ K₂ : CategoryTheory.Monad (Type u)}
    (h₁ : T ⟶ K₁) (hq₁ : Monad.IsQuotientMonadHom h₁)
    (h₂ : T ⟶ K₂) (hq₂ : Monad.IsQuotientMonadHom h₂) :
    MonadQuotient.mk h₁ hq₁ = MonadQuotient.mk h₂ hq₂ ↔ ∃ e : K₁ ≅ K₂, h₁ ≫ e.hom = h₂ :=
  Quotient.eq

/-! ### 4. Categorical Lindenbaum–Tarski Theorem and the Quotient–Variety Bijection -/

/-- For any monad morphism `lam : syntacticMonad S ⟶ K` and variable set `X`, `lam.app X` defines
an `(syntacticMonad S)`-algebra morphism from `(syntacticMonad S).free.obj X` to the pulled-back
free `K`-algebra `(Monad.algebraFunctorOfMonadHom lam).obj (K.free.obj X)`. -/
@[expose, simps] def monadHomAlgHom {S : AlgSignature.{u}} {K : CategoryTheory.Monad (Type u)}
    (lam : syntacticMonad S ⟶ K) (X : Type u) :
    (syntacticMonad S).free.obj X ⟶ (Monad.algebraFunctorOfMonadHom lam).obj (K.free.obj X) where
  f := lam.app X
  h := (lam.app_μ X).symm
/-- `monadHomAlgHom lam X` coincides with the uniquely induced evaluation homomorphism
`evalAlgHom ((Monad.algebraFunctorOfMonadHom lam).obj (K.free.obj X)) (K.η.app X)`. -/
theorem monadHomAlgHom_eq_evalAlgHom {S : AlgSignature.{u}} {K : CategoryTheory.Monad (Type u)}
    (lam : syntacticMonad S ⟶ K) (X : Type u) :
    monadHomAlgHom lam X =
      evalAlgHom ((Monad.algebraFunctorOfMonadHom lam).obj (K.free.obj X)) (K.η.app X) :=
  eq_evalAlgHom_iff.mpr (lam.app_η X)

/-- Universal initiality factorization of `monadHomAlgHom lam X`: for every `K`-algebra `𝔹` and
valuation `e : X → 𝔹.A`, `evalAlgHom ((Monad.algebraFunctorOfMonadHom lam).obj 𝔹) e` factors
through `lam.app X` via `monadFreeLift 𝔹 e`. -/
theorem evalAlgHom_algebraFunctorOfMonadHom {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} (lam : syntacticMonad S ⟶ K) (𝔹 : K.Algebra) {X : Type u}
    (e : X → 𝔹.A) :
    evalAlgHom ((Monad.algebraFunctorOfMonadHom lam).obj 𝔹) e =
      monadHomAlgHom lam X ≫ (Monad.algebraFunctorOfMonadHom lam).map (monadFreeLift 𝔹 e) := by
  refine (eq_evalAlgHom_iff.mpr ?_).symm
  change (syntacticMonad S).η.app X ≫ lam.app X ≫ (monadFreeLift 𝔹 e).f = ↾e
  rw [← Category.assoc, lam.app_η X, monadFreeLift_comp_unit]
/-- Pointwise factorization of formula evaluation in `(Monad.algebraFunctorOfMonadHom lam).obj 𝔹`
through `lam.app X`. -/
theorem eval_algebraFunctorOfMonadHom {S : AlgSignature.{u}} {K : CategoryTheory.Monad (Type u)}
    (lam : syntacticMonad S ⟶ K) (𝔹 : K.Algebra) {X : Type u} (e : X → 𝔹.A) (φ : Formula S X) :
    (AlgebraicModel.mk ((Monad.algebraFunctorOfMonadHom lam).obj 𝔹) e).eval φ =
      (monadFreeLift 𝔹 e).f (lam.app X φ) :=
  types_congr_hom (congrArg Monad.Algebra.Hom.f (evalAlgHom_algebraFunctorOfMonadHom lam 𝔹 e)) φ

/-- The categorical Lindenbaum–Tarski algebraic model `⟨λ^*(K.free.obj X), η_{K, X}⟩` associated to
a monad morphism `lam : syntacticMonad S ⟶ K` and variable set `X`. -/
@[expose] def lindenbaumTarskiModel {S : AlgSignature.{u}} {K : CategoryTheory.Monad (Type u)}
    (lam : syntacticMonad S ⟶ K) (X : Type u) : AlgebraicModel S X where
  alg := (Monad.algebraFunctorOfMonadHom lam).obj (K.free.obj X)
  val := K.η.app X
/-- Formula evaluation in `lindenbaumTarskiModel lam X` coincides with `lam.app X`. -/
@[simp, grind =] theorem lindenbaumTarskiModel_eval {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} (lam : syntacticMonad S ⟶ K) (X : Type u)
    (φ : Formula S X) : (lindenbaumTarskiModel lam X).eval φ = lam.app X φ :=
  types_congr_hom (congrArg Monad.Algebra.Hom.f (monadHomAlgHom_eq_evalAlgHom lam X).symm) φ
/-- Pair satisfaction in `lindenbaumTarskiModel lam X` is equivalent to `lam.app X p.1 =
lam.app X p.2`. -/
@[grind =] theorem lindenbaumTarskiModel_satisfiesPair_iff {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} (lam : syntacticMonad S ⟶ K) (X : Type u)
    (p : Formula S X × Formula S X) :
    (lindenbaumTarskiModel lam X).SatisfiesPair p ↔ lam.app X p.1 = lam.app X p.2 := by
  rw [AlgebraicModel.satisfiesPair_iff, lindenbaumTarskiModel_eval, lindenbaumTarskiModel_eval]
  exact Iff.rfl

/-- **Categorical Lindenbaum–Tarski Theorem**: for any monad morphism `lam : syntacticMonad S ⟶ K`
with algebra class `𝒦 = Set.range (Monad.algebraFunctorOfMonadHom lam).obj`, a formula pair
`φ ≈ ψ` over `X` is semantically valid in `𝒦` if and only if it is satisfied in the free algebra
model `lindenbaumTarskiModel lam X = ⟨λ^*(K X), η_{K, X}⟩`. -/
theorem algValidPair_range_iff_lindenbaumTarski {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} (lam : syntacticMonad S ⟶ K) (X : Type u)
    (φ ψ : Formula S X) :
    AlgValidPair (Set.range (Monad.algebraFunctorOfMonadHom lam).obj) X φ ψ ↔
      (lindenbaumTarskiModel lam X).SatisfiesPair (φ, ψ) := by
  refine ⟨fun h ↦ algValidPair_iff.mp h _ ⟨K.free.obj X, rfl⟩ (K.η.app X), fun h ↦ ?_⟩
  have hEq := (lindenbaumTarskiModel_satisfiesPair_iff lam X (φ, ψ)).mp h
  refine algValidPair_iff.mpr ?_; rintro _ ⟨𝔹, rfl⟩ e
  exact (eval_algebraFunctorOfMonadHom lam 𝔹 e φ).trans
    ((congrArg (monadFreeLift 𝔹 e).f hEq).trans (eval_algebraFunctorOfMonadHom lam 𝔹 e ψ).symm)

/-- Kernel characterization of `AlgValidPair` for the algebra image of `lam : syntacticMonad S ⟶ K`:
`⊨_{𝒦, X} φ ≈ ψ ↔ lam.app X φ = lam.app X ψ`. -/
theorem algValidPair_range_iff_eq {S : AlgSignature.{u}} {K : CategoryTheory.Monad (Type u)}
    (lam : syntacticMonad S ⟶ K) (X : Type u) (φ ψ : Formula S X) :
    AlgValidPair (Set.range (Monad.algebraFunctorOfMonadHom lam).obj) X φ ψ ↔
      lam.app X φ = lam.app X ψ :=
  (algValidPair_range_iff_lindenbaumTarski lam X φ ψ).trans
    (lindenbaumTarskiModel_satisfiesPair_iff lam X (φ, ψ))

/-- Set-level Lindenbaum–Tarski theorem: `⊨_{𝒦, X} F ↔ K X, η_{K, X} ⊨_X F`. -/
theorem algValid_range_iff_lindenbaumTarski {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} (lam : syntacticMonad S ⟶ K) (X : Type u)
    (F : Set (Formula S X × Formula S X)) :
    AlgValid (Set.range (Monad.algebraFunctorOfMonadHom lam).obj) X F ↔
      (lindenbaumTarskiModel lam X).SatisfiesSet F := by
  rw [algValid_iff]
  refine ⟨fun h ↦ h (lindenbaumTarskiModel lam X).alg ⟨K.free.obj X, rfl⟩ (K.η.app X),
    fun h 𝔸 h𝔸 e p hp ↦ algValidPair_iff.mp
      ((algValidPair_range_iff_lindenbaumTarski lam X p.1 p.2).mpr (h p hp)) 𝔸 h𝔸 e⟩

/-- Equational congruence setoid on `Formula S X` determined by semantic validity `AlgValidPair 𝒦 X`
across a class `𝒦 : Set ((syntacticMonad S).Algebra)`. -/
@[expose]
def algEquationalSetoid {S : AlgSignature.{u}} (𝒦 : Set ((syntacticMonad S).Algebra))
    (X : Type u) : Setoid (Formula S X) where
  r := AlgValidPair 𝒦 X
  iseqv :=
    { refl := fun _ ↦ algValidPair_iff.mpr fun _ _ _ ↦ rfl
      symm := fun h ↦ algValidPair_iff.mpr fun 𝔸 h𝔸 e ↦ (algValidPair_iff.mp h 𝔸 h𝔸 e).symm
      trans := fun h₁ h₂ ↦ algValidPair_iff.mpr fun 𝔸 h𝔸 e ↦
        (algValidPair_iff.mp h₁ 𝔸 h𝔸 e).trans (algValidPair_iff.mp h₂ 𝔸 h𝔸 e) }

private theorem algValidPair_flatten_substMap {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) {X Y : Type u}
    {Θ₁ Θ₂ : Formula S Y} (hΘ : AlgValidPair 𝒦 Y Θ₁ Θ₂)
    {σ₁ σ₂ : Y → Formula S X} (hσ : ∀ y : Y, AlgValidPair 𝒦 X (σ₁ y) (σ₂ y)) :
    AlgValidPair 𝒦 X (Θ₁.substMap σ₁).flatten (Θ₂.substMap σ₂).flatten := by
  refine algValidPair_iff.mpr fun 𝔸 h𝔸 e ↦ ?_
  rw [AlgebraicModel.eval_flatten_substMap, AlgebraicModel.eval_flatten_substMap]
  have hu : (fun y : Y ↦ (AlgebraicModel.mk 𝔸 e).eval (σ₁ y)) =
      (fun y : Y ↦ (AlgebraicModel.mk 𝔸 e).eval (σ₂ y)) :=
    funext fun y ↦ algValidPair_iff.mp (hσ y) 𝔸 h𝔸 e
  rw [hu]; exact algValidPair_iff.mp hΘ 𝔸 h𝔸 _

private noncomputable def varietyMonadMulApp {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) :
    Quotient (algEquationalSetoid 𝒦 (Quotient (algEquationalSetoid 𝒦 X))) →
      Quotient (algEquationalSetoid 𝒦 X) :=
  Quotient.lift
    (fun Θ ↦ Quotient.mk (algEquationalSetoid 𝒦 X) (Θ.substMap Quotient.out).flatten)
    (fun _ _ hΘ ↦ Quotient.sound
      (algValidPair_flatten_substMap 𝒦 hΘ fun _ ↦ (algEquationalSetoid 𝒦 X).refl _))

private theorem varietyMonadMulApp_mk_substMap {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) (Ψ : Formula S (Formula S X)) :
    varietyMonadMulApp 𝒦 X
      (Quotient.mk _ (Ψ.substMap (Quotient.mk (algEquationalSetoid 𝒦 X)))) =
      Quotient.mk (algEquationalSetoid 𝒦 X) Ψ.flatten := by
  change Quotient.mk (algEquationalSetoid 𝒦 X)
      (((Ψ.substMap (Quotient.mk (algEquationalSetoid 𝒦 X))).substMap Quotient.out).flatten) =
    Quotient.mk (algEquationalSetoid 𝒦 X) Ψ.flatten
  rw [Formula.substMap_comp]; apply Quotient.sound
  have hid : Ψ.flatten = (Ψ.substMap id).flatten := by rw [Formula.substMap_id]
  rw [hid]
  exact algValidPair_flatten_substMap 𝒦 ((algEquationalSetoid 𝒦 (Formula S X)).refl Ψ) fun φ ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk (algEquationalSetoid 𝒦 X) φ))

private theorem substMap_surjective_of_surjective {S : AlgSignature.{u}} {X Y : Type u}
    {q : X → Y} (hq : Function.Surjective q) :
    Function.Surjective (Formula.substMap (S := S) q) := fun φ ↦ by
  choose sec hsec using hq
  exact ⟨φ.substMap sec, by
    rw [Formula.substMap_comp, show q ∘ sec = id from funext hsec, Formula.substMap_id]⟩

/-- The Lindenbaum–Tarski quotient monad `varietyMonad 𝒦` on `Type u` associated to a class
`𝒦 : Set ((syntacticMonad S).Algebra)`, sending `X` to `Quotient (algEquationalSetoid 𝒦 X)` with
functorial substitution, variable-class unit, and substitution-flattening multiplication. -/
noncomputable def varietyMonad {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) : CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj X := Quotient (algEquationalSetoid 𝒦 X)
      map {X Y} f := ↾Quotient.lift
        (fun φ ↦ Quotient.mk (algEquationalSetoid 𝒦 Y) (φ.substMap f))
        (fun _ _ h ↦ Quotient.sound (AlgValidPair.subst f h))
      map_id _ := by
        ext q; exact Quotient.inductionOn q fun φ ↦ congrArg (Quotient.mk _) (Formula.substMap_id φ)
      map_comp f g := by
        ext q; exact Quotient.inductionOn q fun φ ↦
          congrArg (Quotient.mk _) (Formula.substMap_types_comp f g φ) }
  η := { app X := ↾fun x ↦ Quotient.mk (algEquationalSetoid 𝒦 X) (Formula.var x) }
  μ :=
    { app X := ↾varietyMonadMulApp 𝒦 X
      naturality X Y f := by
        ext q; refine Quotient.inductionOn q fun Θ ↦ ?_
        obtain ⟨Ψ, rfl⟩ := substMap_surjective_of_surjective Quotient.mk_surjective Θ
        let qX := Quotient.mk (algEquationalSetoid 𝒦 X)
        let qY := Quotient.mk (algEquationalSetoid 𝒦 Y)
        let mf : Quotient (algEquationalSetoid 𝒦 X) → Quotient (algEquationalSetoid 𝒦 Y) :=
          Quotient.lift (fun φ ↦ qY (φ.substMap f))
            (fun _ _ h ↦ Quotient.sound (AlgValidPair.subst f h))
        change varietyMonadMulApp 𝒦 Y (Quotient.mk _ ((Ψ.substMap qX).substMap mf)) =
          mf (varietyMonadMulApp 𝒦 X (Quotient.mk _ (Ψ.substMap qX)))
        have hmf : mf ∘ qX = qY ∘ Formula.substMap f := rfl
        rw [Formula.substMap_comp, hmf, ← Formula.substMap_comp,
          varietyMonadMulApp_mk_substMap, varietyMonadMulApp_mk_substMap]
        exact congrArg qY (Formula.flatten_substMap f Ψ) }
  assoc X := by
    ext q; refine Quotient.inductionOn q fun Θ₂ ↦ ?_
    let qX := Quotient.mk (algEquationalSetoid 𝒦 X)
    let qQX := Quotient.mk (algEquationalSetoid 𝒦 (Quotient (algEquationalSetoid 𝒦 X)))
    obtain ⟨Θ₁, rfl⟩ := substMap_surjective_of_surjective Quotient.mk_surjective Θ₂
    obtain ⟨Ξ, rfl⟩ :=
      substMap_surjective_of_surjective (substMap_surjective_of_surjective Quotient.mk_surjective)
        Θ₁
    change varietyMonadMulApp 𝒦 X
        (qQX (((Ξ.substMap (Formula.substMap qX)).substMap qQX).substMap
          (varietyMonadMulApp 𝒦 X))) =
      varietyMonadMulApp 𝒦 X (varietyMonadMulApp 𝒦 (Quotient (algEquationalSetoid 𝒦 X))
        (Quotient.mk _ ((Ξ.substMap (Formula.substMap qX)).substMap qQX)))
    have h1 : (varietyMonadMulApp 𝒦 X ∘ qQX) ∘ Formula.substMap qX = qX ∘ Formula.flatten :=
      funext fun Ψ ↦ varietyMonadMulApp_mk_substMap 𝒦 X Ψ
    rw [Formula.substMap_comp, Formula.substMap_comp, h1, ← Formula.substMap_comp,
      varietyMonadMulApp_mk_substMap, varietyMonadMulApp_mk_substMap,
      Formula.flatten_substMap qX Ξ, varietyMonadMulApp_mk_substMap, Formula.flatten_flatten]
  left_unit X := by
    ext q; exact Quotient.inductionOn q fun φ ↦ varietyMonadMulApp_mk_substMap 𝒦 X (Formula.var φ)
  right_unit X := by
    ext q; refine Quotient.inductionOn q fun φ ↦ ?_
    let qX := Quotient.mk (algEquationalSetoid 𝒦 X)
    have hvar : (φ.substMap fun x ↦ qX (Formula.var x)) =
        (φ.substMap Formula.var).substMap qX := (Formula.substMap_comp _ _ φ).symm
    change varietyMonadMulApp 𝒦 X (Quotient.mk _ (φ.substMap fun x ↦ qX (Formula.var x))) = qX φ
    rw [hvar, varietyMonadMulApp_mk_substMap, Formula.flatten_substMap_var]

/-- Canonical quotient monad morphism `syntacticMonad S ⟶ varietyMonad 𝒦` sending each formula
`φ : Formula S X` to its semantic equivalence class `⟦φ⟧` modulo `algEquationalSetoid 𝒦 X`. -/
noncomputable def toVarietyMonad {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) : syntacticMonad S ⟶ varietyMonad 𝒦 where
  app X := ↾Quotient.mk (algEquationalSetoid 𝒦 X)
  app_μ X := by ext Ψ; exact (varietyMonadMulApp_mk_substMap 𝒦 X Ψ).symm

/-- `toVarietyMonad 𝒦` is a quotient monad morphism. -/
theorem isQuotientMonadHom_toVarietyMonad {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    Monad.IsQuotientMonadHom (toVarietyMonad 𝒦) := fun _ ↦ Quotient.mk_surjective

/-- Two formulas map to equal elements under `(toVarietyMonad 𝒦).app X` iff `AlgValidPair 𝒦 X φ ψ`.
-/
@[simp, grind =] theorem toVarietyMonad_app_eq_iff {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) (φ ψ : Formula S X) :
    (toVarietyMonad 𝒦).app X φ = (toVarietyMonad 𝒦).app X ψ ↔ AlgValidPair 𝒦 X φ ψ :=
  Quotient.eq

/-- **Lindenbaum–Tarski Theorem for Arbitrary Algebra Classes**: for any class
`𝒦 : Set ((syntacticMonad S).Algebra)`, variable set `X`, and formulas `φ, ψ : Formula S X`,
`⊨_{𝒦, X} φ ≈ ψ` iff `(φ, ψ)` is satisfied in `lindenbaumTarskiModel (toVarietyMonad 𝒦) X`. -/
theorem algValidPair_iff_varietyLindenbaumTarski {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u) (φ ψ : Formula S X) :
    AlgValidPair 𝒦 X φ ψ ↔ (lindenbaumTarskiModel (toVarietyMonad 𝒦) X).SatisfiesPair (φ, ψ) := by
  rw [lindenbaumTarskiModel_satisfiesPair_iff, toVarietyMonad_app_eq_iff]

/-- Every quotient monad morphism `lam : syntacticMonad S ⟶ K` induces a fully faithful and
object-injective pullback functor `K.Algebra ⥤ (syntacticMonad S).Algebra`. -/
theorem quotientMonad_algebraFunctor_full_faithful_injective {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} {lam : syntacticMonad S ⟶ K}
    (hlam : Monad.IsQuotientMonadHom lam) :
    Nonempty (Monad.algebraFunctorOfMonadHom lam).Full ∧
      Nonempty (Monad.algebraFunctorOfMonadHom lam).Faithful ∧
      Function.Injective (Monad.algebraFunctorOfMonadHom lam).obj :=
  ⟨⟨Monad.full_algebraFunctorOfMonadHom_of_isQuotient hlam⟩,
   ⟨Monad.instFaithfulAlgebraFunctorOfMonadHom lam⟩,
   Monad.algebraFunctorOfMonadHom_obj_injective_of_isQuotient hlam⟩

/-- For any quotient monad morphism `lam : syntacticMonad S ⟶ K`, the strict object image
`Set.range (Monad.algebraFunctorOfMonadHom lam).obj` is an equational variety in
`(syntacticMonad S).Algebra`. -/
theorem isAlgVariety_range_algebraFunctorOfMonadHom {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} {lam : syntacticMonad S ⟶ K}
    (hlam : Monad.IsQuotientMonadHom lam) :
    IsAlgVariety (Set.range (Monad.algebraFunctorOfMonadHom lam).obj) := by
  rw [isAlgVariety_iff_forall_algValidPair]; intro 𝔸 h𝔸
  rw [Set.mem_range, exists_algebraFunctorOfMonadHom_eq_iff hlam]; intro φ ψ hEq
  have hsat := h𝔸 𝔸.A φ ψ ((algValidPair_range_iff_eq lam 𝔸.A φ ψ).mpr hEq) id
  rwa [AlgebraicModel.satisfiesPair_iff, AlgebraicModel.eval_id, AlgebraicModel.eval_id] at hsat

/-- An `(syntacticMonad S)`-algebra `𝔸` lies in the strict image of
`Monad.algebraFunctorOfMonadHom (toVarietyMonad 𝒦)` iff `𝔸` satisfies every valid pair of `𝒦`. -/
theorem mem_range_algebraFunctorOfMonadHom_toVarietyMonad_iff {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (𝔸 : (syntacticMonad S).Algebra) :
    𝔸 ∈ Set.range (Monad.algebraFunctorOfMonadHom (toVarietyMonad 𝒦)).obj ↔
      ∀ (X : Type u) (φ ψ : Formula S X), AlgValidPair 𝒦 X φ ψ →
        ∀ e : X → 𝔸.A, (AlgebraicModel.mk 𝔸 e).SatisfiesPair (φ, ψ) := by
  rw [Set.mem_range, exists_algebraFunctorOfMonadHom_eq_iff (isQuotientMonadHom_toVarietyMonad 𝒦)]
  refine ⟨fun h X φ ψ hvalid e ↦ h (φ.substMap e) (ψ.substMap e)
      ((toVarietyMonad_app_eq_iff 𝒦 𝔸.A _ _).mpr (AlgValidPair.subst e hvalid)),
    fun h φ ψ hEq ↦ ?_⟩
  have hsat := h 𝔸.A φ ψ ((toVarietyMonad_app_eq_iff 𝒦 𝔸.A φ ψ).mp hEq) id
  rwa [AlgebraicModel.satisfiesPair_iff, AlgebraicModel.eval_id, AlgebraicModel.eval_id] at hsat

/-- The strict image `Set.range (Monad.algebraFunctorOfMonadHom (toVarietyMonad 𝒦)).obj` equals `𝒦`
if and only if `𝒦` is an equational variety (`IsAlgVariety 𝒦`). -/
theorem range_algebraFunctorOfMonadHom_toVarietyMonad_eq_iff {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    Set.range (Monad.algebraFunctorOfMonadHom (toVarietyMonad 𝒦)).obj = 𝒦 ↔ IsAlgVariety 𝒦 := by
  refine ⟨fun h ↦ h ▸ isAlgVariety_range_algebraFunctorOfMonadHom
      (isQuotientMonadHom_toVarietyMonad 𝒦), fun h𝒦 ↦ ?_⟩
  ext 𝔸; rw [mem_range_algebraFunctorOfMonadHom_toVarietyMonad_iff]
  exact ⟨isAlgVariety_iff_forall_algValidPair.mp h𝒦 𝔸,
    fun h𝔸 _ _ _ hvalid e ↦ algValidPair_iff.mp hvalid 𝔸 h𝔸 e⟩

/-- Whenever `𝒦` is an equational variety, the algebra image of `toVarietyMonad 𝒦` recovers `𝒦`. -/
theorem range_algebraFunctorOfMonadHom_toVarietyMonad {S : AlgSignature.{u}}
    {𝒦 : Set ((syntacticMonad S).Algebra)} (h𝒦 : IsAlgVariety 𝒦) :
    Set.range (Monad.algebraFunctorOfMonadHom (toVarietyMonad 𝒦)).obj = 𝒦 :=
  (range_algebraFunctorOfMonadHom_toVarietyMonad_eq_iff 𝒦).mpr h𝒦

/-- Whenever `𝒦` is an equational variety, the underlying algebra of the Lindenbaum–Tarski model
`lindenbaumTarskiModel (toVarietyMonad 𝒦) X` belongs to `𝒦`. -/
theorem lindenbaumTarskiModel_alg_mem_of_isAlgVariety {S : AlgSignature.{u}}
    {𝒦 : Set ((syntacticMonad S).Algebra)} (h𝒦 : IsAlgVariety 𝒦) (X : Type u) :
    (lindenbaumTarskiModel (toVarietyMonad 𝒦) X).alg ∈ 𝒦 := by
  have hmem : (lindenbaumTarskiModel (toVarietyMonad 𝒦) X).alg ∈
      Set.range (Monad.algebraFunctorOfMonadHom (toVarietyMonad 𝒦)).obj :=
    ⟨(varietyMonad 𝒦).free.obj X, rfl⟩
  rwa [range_algebraFunctorOfMonadHom_toVarietyMonad h𝒦] at hmem

private noncomputable def varietyMonadComparisonHom {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} (lam : syntacticMonad S ⟶ K) :
    varietyMonad (Set.range (Monad.algebraFunctorOfMonadHom lam).obj) ⟶ K :=
  let 𝒦 := Set.range (Monad.algebraFunctorOfMonadHom lam).obj
  have hwd : ∀ (X : Type u) (φ ψ : Formula S X),
      @Setoid.r _ (algEquationalSetoid 𝒦 X) φ ψ → lam.app X φ = lam.app X ψ := fun X φ ψ h ↦
    (algValidPair_range_iff_eq lam X φ ψ).mp h
  { app X := ↾Quotient.lift (s := algEquationalSetoid 𝒦 X) (lam.app X) (hwd X)
    naturality X Y g := by
      ext q; refine Quotient.inductionOn (s := algEquationalSetoid 𝒦 X) q fun φ ↦ ?_
      exact types_congr_hom (lam.toNatTrans.naturality g) φ
    app_η X := by ext x; exact types_congr_hom (lam.app_η X) x
    app_μ X := by
      ext q
      refine Quotient.inductionOn
        (s := algEquationalSetoid 𝒦 (Quotient (algEquationalSetoid 𝒦 X))) q fun Θ ↦ ?_
      obtain ⟨Ψ, rfl⟩ := substMap_surjective_of_surjective Quotient.mk_surjective Θ
      let qX := Quotient.mk (algEquationalSetoid 𝒦 X)
      let fX := Quotient.lift (s := algEquationalSetoid 𝒦 X) (lam.app X) (hwd X)
      have hcomp : ((varietyMonad 𝒦).map (↾fX) (Quotient.mk _ (Ψ.substMap qX))) =
          Quotient.mk _ (Ψ.substMap (lam.app X)) := by
        change Quotient.mk _ ((Ψ.substMap qX).substMap fX) =
          Quotient.mk _ (Ψ.substMap (lam.app X))
        rw [Formula.substMap_comp]; rfl
      change fX (varietyMonadMulApp 𝒦 X (Quotient.mk _ (Ψ.substMap qX))) =
        K.μ.app X (Quotient.lift (s := algEquationalSetoid 𝒦 (K.obj X))
          (lam.app (K.obj X)) (hwd (K.obj X))
          ((varietyMonad 𝒦).map (↾fX) (Quotient.mk _ (Ψ.substMap qX))))
      rw [varietyMonadMulApp_mk_substMap, hcomp]
      exact types_congr_hom (lam.app_μ X) Ψ }

/-- Canonical monad isomorphism `varietyMonad (Set.range (algebraFunctorOfMonadHom lam).obj) ≅ K`
commuting with `toVarietyMonad` and any quotient monad morphism `lam : syntacticMonad S ⟶ K`. -/
noncomputable def varietyMonadIsoOfQuotient {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} (lam : syntacticMonad S ⟶ K)
    (hlam : Monad.IsQuotientMonadHom lam) :
    varietyMonad (Set.range (Monad.algebraFunctorOfMonadHom lam).obj) ≅ K := by
  let 𝒦 := Set.range (Monad.algebraFunctorOfMonadHom lam).obj
  have hf_surj : Monad.IsQuotientMonadHom (varietyMonadComparisonHom lam) := fun X y ↦ by
    obtain ⟨φ, rfl⟩ := hlam X y; exact ⟨Quotient.mk _ φ, rfl⟩
  have hf_inj : ∀ X : Type u, Function.Injective ((varietyMonadComparisonHom lam).app X) :=
    fun X q₁ q₂ hq ↦
      Quotient.inductionOn₂ (s₁ := algEquationalSetoid 𝒦 X) (s₂ := algEquationalSetoid 𝒦 X)
        q₁ q₂ (fun φ ψ h ↦ Quotient.sound ((algValidPair_range_iff_eq lam X φ ψ).mpr h)) hq
  have : IsIso (varietyMonadComparisonHom lam) :=
    Monad.isIso_of_isQuotientMonadHom_of_injective hf_surj hf_inj
  exact asIso (varietyMonadComparisonHom lam)

/-- `toVarietyMonad` followed by `(varietyMonadIsoOfQuotient lam hlam).hom` equals `lam`. -/
@[simp] theorem toVarietyMonad_comp_varietyMonadIsoOfQuotient_hom {S : AlgSignature.{u}}
    {K : CategoryTheory.Monad (Type u)} (lam : syntacticMonad S ⟶ K)
    (hlam : Monad.IsQuotientMonadHom lam) :
    toVarietyMonad (Set.range (Monad.algebraFunctorOfMonadHom lam).obj) ≫
      (varietyMonadIsoOfQuotient lam hlam).hom = lam := by
  dsimp only [varietyMonadIsoOfQuotient]; rw [asIso_hom]; ext X φ; rfl

private theorem range_algebraFunctorOfMonadHom_eq_of_iso {T K₁ K₂ : CategoryTheory.Monad (Type u)}
    {h₁ : T ⟶ K₁} {h₂ : T ⟶ K₂} (e : K₁ ≅ K₂) (he : h₁ ≫ e.hom = h₂) :
    Set.range (Monad.algebraFunctorOfMonadHom h₁).obj =
      Set.range (Monad.algebraFunctorOfMonadHom h₂).obj := by
  have hcomp : ∀ (M₁ M₂ M₃ : CategoryTheory.Monad (Type u)) (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
      (B : M₃.Algebra),
      (Monad.algebraFunctorOfMonadHom (f ≫ g)).obj B =
        (Monad.algebraFunctorOfMonadHom f).obj ((Monad.algebraFunctorOfMonadHom g).obj B) := by
    intro _ _ _ _ _ _; dsimp only [Monad.algebraFunctorOfMonadHom]; congr 1
  ext A; constructor
  · rintro ⟨B₁, rfl⟩
    have he' : h₂ ≫ e.inv = h₁ := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact ⟨(Monad.algebraFunctorOfMonadHom e.inv).obj B₁, (hcomp T K₂ K₁ h₂ e.inv B₁).symm.trans
      (congrArg (fun φ ↦ (Monad.algebraFunctorOfMonadHom φ).obj B₁) he')⟩
  · rintro ⟨B₂, rfl⟩
    exact ⟨(Monad.algebraFunctorOfMonadHom e.hom).obj B₂, (hcomp T K₁ K₂ h₁ e.hom B₂).symm.trans
      (congrArg (fun φ ↦ (Monad.algebraFunctorOfMonadHom φ).obj B₂) he)⟩

/-- Well-defined equational variety associated to a quotient monad `q : MonadQuotient _`. -/
def MonadQuotient.toAlgVariety {S : AlgSignature.{u}} (q : MonadQuotient (syntacticMonad S)) :
    {𝒦 : Set ((syntacticMonad S).Algebra) // IsAlgVariety 𝒦} :=
  Quotient.liftOn q
    (fun r ↦ ⟨Set.range (Monad.algebraFunctorOfMonadHom r.hom).obj,
      isAlgVariety_range_algebraFunctorOfMonadHom r.isQuotient⟩)
    (fun _ _ ⟨e, he⟩ ↦ Subtype.ext (range_algebraFunctorOfMonadHom_eq_of_iso e he))

/-- **Bijective Correspondence between Quotient Monads and Equational Varieties**: quotient monads
of `syntacticMonad S` correspond bijectively to equational varieties `IsAlgVariety` in
`(syntacticMonad S).Algebra`. -/
noncomputable def monadQuotientEquivAlgVariety (S : AlgSignature.{u}) :
    MonadQuotient (syntacticMonad S) ≃
      {𝒦 : Set ((syntacticMonad S).Algebra) // IsAlgVariety 𝒦} where
  toFun := MonadQuotient.toAlgVariety
  invFun 𝒦 := MonadQuotient.mk (toVarietyMonad 𝒦.1) (isQuotientMonadHom_toVarietyMonad 𝒦.1)
  left_inv q := Quotient.inductionOn q fun r ↦ (MonadQuotient.mk_eq_mk_iff _ _ _ _).mpr
    ⟨varietyMonadIsoOfQuotient r.hom r.isQuotient,
     toVarietyMonad_comp_varietyMonadIsoOfQuotient_hom r.hom r.isQuotient⟩
  right_inv 𝒦 := Subtype.ext (range_algebraFunctorOfMonadHom_toVarietyMonad 𝒦.2)

/-! ### 5. Concrete Benchmark: The Variety of Boolean Algebras over `propSignature` -/

/-- Enumeration of the thirteen standard equational axioms of Boolean algebras over `propSignature`
in three variables `Fin 3`. -/
inductive BoolAlgAxiom : Type
  | conjComm | disjComm | conjAssoc | disjAssoc | conjAbsorb | disjAbsorb
  | conjDistrib | disjDistrib | conjTop | disjBot | conjNeg | disjNeg | impDef
  deriving DecidableEq, Repr

/-- The formal equation `Formula propSignature (Fin 3) × Formula propSignature (Fin 3)` associated
to each `BoolAlgAxiom`. -/
@[expose]
def BoolAlgAxiom.equation :
    BoolAlgAxiom → Formula propSignature (Fin 3) × Formula propSignature (Fin 3) :=
  let x₀ : Formula propSignature (Fin 3) := Formula.var 0
  let x₁ : Formula propSignature (Fin 3) := Formula.var 1
  let x₂ : Formula propSignature (Fin 3) := Formula.var 2
  fun
  | .conjComm => (propConj x₀ x₁, propConj x₁ x₀)
  | .disjComm => (propDisj x₀ x₁, propDisj x₁ x₀)
  | .conjAssoc => (propConj (propConj x₀ x₁) x₂, propConj x₀ (propConj x₁ x₂))
  | .disjAssoc => (propDisj (propDisj x₀ x₁) x₂, propDisj x₀ (propDisj x₁ x₂))
  | .conjAbsorb => (propConj x₀ (propDisj x₀ x₁), x₀)
  | .disjAbsorb => (propDisj x₀ (propConj x₀ x₁), x₀)
  | .conjDistrib => (propConj x₀ (propDisj x₁ x₂), propDisj (propConj x₀ x₁) (propConj x₀ x₂))
  | .disjDistrib => (propDisj x₀ (propConj x₁ x₂), propConj (propDisj x₀ x₁) (propDisj x₀ x₂))
  | .conjTop => (propConj x₀ (propTop (Fin 3)), x₀)
  | .disjBot => (propDisj x₀ (propBot (Fin 3)), x₀)
  | .conjNeg => (propConj x₀ (propNeg x₀), propBot (Fin 3))
  | .disjNeg => (propDisj x₀ (propNeg x₀), propTop (Fin 3))
  | .impDef => (propImp x₀ x₁, propDisj (propNeg x₀) x₁)

/-- The equational variety of Boolean algebras in `(syntacticMonad propSignature).Algebra`. -/
@[expose]
def boolAlgVariety : Set ((syntacticMonad propSignature).Algebra) :=
  {𝔸 | ∀ (ax : BoolAlgAxiom) (e : Fin 3 → 𝔸.A),
    (AlgebraicModel.mk 𝔸 e).SatisfiesPair ax.equation}

/-- `boolAlgVariety` is an equational variety (`IsAlgVariety`). -/
theorem isAlgVariety_boolAlgVariety : IsAlgVariety boolAlgVariety :=
  ⟨BoolAlgAxiom, fun _ ↦ Fin 3, BoolAlgAxiom.equation, rfl⟩

/-- Canonical `propSignature`-algebra structure on any Mathlib `BooleanAlgebra B`. -/
@[expose]
def sigmaAlgOfBooleanAlgebra (B : Type) [BooleanAlgebra B] : SigmaAlg propSignature where
  Carrier := B
  interp
    | .bot, _ => ⊥
    | .top, _ => ⊤
    | .neg, xs => (xs ⟨0, Nat.zero_lt_one⟩)ᶜ
    | .conj, xs => xs ⟨0, by decide⟩ ⊓ xs ⟨1, by decide⟩
    | .disj, xs => xs ⟨0, by decide⟩ ⊔ xs ⟨1, by decide⟩
    | .imp, xs => xs ⟨0, by decide⟩ ⇨ xs ⟨1, by decide⟩

/-- Every Mathlib `BooleanAlgebra B` induces a canonical `(syntacticMonad propSignature)`-algebra on
`B` belonging to `boolAlgVariety`. -/
@[expose]
def monadAlgOfBooleanAlgebra (B : Type) [BooleanAlgebra B] :
    (syntacticMonad propSignature).Algebra :=
  (sigmaAlgToMonadAlg propSignature).obj (sigmaAlgOfBooleanAlgebra B)

/-- Every `monadAlgOfBooleanAlgebra B` belongs to `boolAlgVariety`. -/
theorem monadAlgOfBooleanAlgebra_mem_boolAlgVariety (B : Type) [BooleanAlgebra B] :
    monadAlgOfBooleanAlgebra B ∈ boolAlgVariety := by
  intro ax e
  have heval := fun φ : Formula propSignature (Fin 3) ↦
    (AlgebraicModel.mk (monadAlgOfBooleanAlgebra B) e).eval_eq_evalWith φ
  rw [AlgebraicModel.satisfiesPair_iff, heval, heval]
  let eB : Fin 3 → (sigmaAlgOfBooleanAlgebra B).Carrier := e
  change (sigmaAlgOfBooleanAlgebra B).evalWith eB ax.equation.1 =
    (sigmaAlgOfBooleanAlgebra B).evalWith eB ax.equation.2
  let a : B := eB 0; let b : B := eB 1; let c : B := eB 2
  cases ax
  · exact inf_comm a b
  · exact sup_comm a b
  · exact inf_assoc a b c
  · exact sup_assoc a b c
  · exact (inf_sup_self : a ⊓ (a ⊔ b) = a)
  · exact (sup_inf_self : a ⊔ a ⊓ b = a)
  · exact inf_sup_left a b c
  · exact sup_inf_left a b c
  · exact inf_top_eq a
  · exact sup_bot_eq a
  · exact (inf_compl_eq_bot : a ⊓ aᶜ = ⊥)
  · exact (sup_compl_eq_top : a ⊔ aᶜ = ⊤)
  · exact (himp_eq : a ⇨ b = b ⊔ aᶜ).trans (sup_comm b aᶜ)

/-- Conversely, every `(syntacticMonad propSignature)`-algebra `𝔸 ∈ boolAlgVariety` carries a
canonical Mathlib `BooleanAlgebra` structure on `𝔸.A` matching its signature operations. -/
@[instance_reducible]
def booleanAlgebraOfMemBoolAlgVariety {𝔸 : (syntacticMonad propSignature).Algebra}
    (h𝔸 : 𝔸 ∈ boolAlgVariety) : BooleanAlgebra 𝔸.A := by
  let A : SigmaAlg propSignature := (monadAlgToSigmaAlg propSignature).obj 𝔸
  let mk3 (x y z : A.Carrier) : Fin 3 → A.Carrier :=
    fun i ↦ if i.1 = 0 then x else if i.1 = 1 then y else z
  let bBot : A.Carrier := A.interp .bot Fin.elim0; let bTop : A.Carrier := A.interp .top Fin.elim0
  let bNeg (x : A.Carrier) : A.Carrier := A.interp .neg (fun _ ↦ x)
  let bConj (x y : A.Carrier) : A.Carrier := A.interp .conj (fun i ↦ if i.1 = 0 then x else y)
  let bDisj (x y : A.Carrier) : A.Carrier := A.interp .disj (fun i ↦ if i.1 = 0 then x else y)
  let bImp (x y : A.Carrier) : A.Carrier := A.interp .imp (fun i ↦ if i.1 = 0 then x else y)
  have hev (e : Fin 3 → A.Carrier) (ax : BoolAlgAxiom) :
      A.evalWith e ax.equation.1 = A.evalWith e ax.equation.2 :=
    ((AlgebraicModel.mk 𝔸 e).eval_eq_evalWith ax.equation.1).symm.trans
      ((h𝔸 ax e).trans ((AlgebraicModel.mk 𝔸 e).eval_eq_evalWith ax.equation.2))
  have hvar (e : Fin 3 → A.Carrier) (i : Fin 3) : A.evalWith e (Formula.var i) = e i := rfl
  have hbot (e : Fin 3 → A.Carrier) : A.evalWith e (propBot (Fin 3)) = bBot :=
    congrArg (A.interp .bot) (funext fun i ↦ Fin.elim0 i)
  have htop (e : Fin 3 → A.Carrier) : A.evalWith e (propTop (Fin 3)) = bTop :=
    congrArg (A.interp .top) (funext fun i ↦ Fin.elim0 i)
  have hneg (e : Fin 3 → A.Carrier) (φ) : A.evalWith e (propNeg φ) = bNeg (A.evalWith e φ) := rfl
  have hconj (e : Fin 3 → A.Carrier) (φ ψ) :
      A.evalWith e (propConj φ ψ) = bConj (A.evalWith e φ) (A.evalWith e ψ) := by
    refine congrArg (A.interp .conj) (funext fun i ↦ ?_)
    change A.eval ((if i.1 = 0 then φ else ψ).substMap e) = _
    split_ifs <;> rfl
  have hdisj (e : Fin 3 → A.Carrier) (φ ψ) :
      A.evalWith e (propDisj φ ψ) = bDisj (A.evalWith e φ) (A.evalWith e ψ) := by
    refine congrArg (A.interp .disj) (funext fun i ↦ ?_)
    change A.eval ((if i.1 = 0 then φ else ψ).substMap e) = _
    split_ifs <;> rfl
  have himp (e : Fin 3 → A.Carrier) (φ ψ) :
      A.evalWith e (propImp φ ψ) = bImp (A.evalWith e φ) (A.evalWith e ψ) := by
    refine congrArg (A.interp .imp) (funext fun i ↦ ?_)
    change A.eval ((if i.1 = 0 then φ else ψ).substMap e) = _
    split_ifs <;> rfl
  have hsc (x y) : bDisj x y = bDisj y x := by
    simpa [BoolAlgAxiom.equation, hdisj, hvar, mk3] using hev (mk3 x y x) .disjComm
  have hsa (x y z) : bDisj (bDisj x y) z = bDisj x (bDisj y z) := by
    simpa [BoolAlgAxiom.equation, hdisj, hvar, mk3] using hev (mk3 x y z) .disjAssoc
  have hic (x y) : bConj x y = bConj y x := by
    simpa [BoolAlgAxiom.equation, hconj, hvar, mk3] using hev (mk3 x y x) .conjComm
  have hia (x y z) : bConj (bConj x y) z = bConj x (bConj y z) := by
    simpa [BoolAlgAxiom.equation, hconj, hvar, mk3] using hev (mk3 x y z) .conjAssoc
  have hsi (x y) : bDisj x (bConj x y) = x := by
    simpa [BoolAlgAxiom.equation, hdisj, hconj, hvar, mk3] using hev (mk3 x y x) .disjAbsorb
  have his (x y) : bConj x (bDisj x y) = x := by
    simpa [BoolAlgAxiom.equation, hdisj, hconj, hvar, mk3] using hev (mk3 x y x) .conjAbsorb
  have hdd (x y z) : bDisj x (bConj y z) = bConj (bDisj x y) (bDisj x z) := by
    simpa [BoolAlgAxiom.equation, hdisj, hconj, hvar, mk3] using hev (mk3 x y z) .disjDistrib
  have hct (x) : bConj x bTop = x := by
    simpa [BoolAlgAxiom.equation, hconj, htop, hvar, mk3] using hev (mk3 x x x) .conjTop
  have hdb (x) : bDisj x bBot = x := by
    simpa [BoolAlgAxiom.equation, hdisj, hbot, hvar, mk3] using hev (mk3 x x x) .disjBot
  have hcn (x) : bConj x (bNeg x) = bBot := by
    simpa [BoolAlgAxiom.equation, hconj, hneg, hbot, hvar, mk3] using hev (mk3 x x x) .conjNeg
  have hdn (x) : bDisj x (bNeg x) = bTop := by
    simpa [BoolAlgAxiom.equation, hdisj, hneg, htop, hvar, mk3] using hev (mk3 x x x) .disjNeg
  have hid (x y) : bImp x y = bDisj (bNeg x) y := by
    simpa [BoolAlgAxiom.equation, himp, hdisj, hneg, hvar, mk3] using hev (mk3 x y x) .impDef
  let _ : Max A.Carrier := ⟨bDisj⟩; let _ : Min A.Carrier := ⟨bConj⟩
  let lat : Lattice A.Carrier := Lattice.mk' hsc hsa hic hia hsi his
  exact { lat with
    compl := bNeg, top := bTop, bot := bBot, sdiff := fun x y ↦ bConj x (bNeg y), himp := bImp
    le_sup_inf := fun x y z ↦ by let _ := lat; exact (hdd x y z).ge
    inf_compl_le_bot := fun x ↦ by let _ := lat; exact (hcn x).le
    top_le_sup_compl := fun x ↦ by let _ := lat; exact (hdn x).ge
    le_top := fun x ↦ by let _ := lat; exact inf_eq_left.mp (hct x)
    bot_le := fun x ↦ by let _ := lat; exact sup_eq_right.mp ((hsc bBot x).trans (hdb x))
    sdiff_eq := fun _ _ ↦ rfl, himp_eq := fun x y ↦ (hid x y).trans (hsc (bNeg x) y) }

/-- The two-element Boolean `(syntacticMonad propSignature)`-algebra induced by `boolPropAlg`. -/
@[expose] def boolPropMonadAlg : (syntacticMonad propSignature).Algebra :=
  (sigmaAlgToMonadAlg propSignature).obj boolPropAlg

/-- `boolPropMonadAlg` coincides with `monadAlgOfBooleanAlgebra Bool`. -/
theorem boolPropMonadAlg_eq_monadAlgOfBooleanAlgebra :
    boolPropMonadAlg = monadAlgOfBooleanAlgebra Bool := by
  refine congrArg (sigmaAlgToMonadAlg propSignature).obj (congrArg (SigmaAlg.mk Bool) ?_)
  funext op xs; cases op <;> first | rfl | exact Bool.or_comm _ _

/-- `boolPropMonadAlg` belongs to `boolAlgVariety`. -/
theorem boolPropMonadAlg_mem_boolAlgVariety : boolPropMonadAlg ∈ boolAlgVariety :=
  boolPropMonadAlg_eq_monadAlgOfBooleanAlgebra ▸ monadAlgOfBooleanAlgebra_mem_boolAlgVariety Bool

/-- The free Boolean Lindenbaum–Tarski model on variable set `X` over `propSignature`. -/
noncomputable def freeBoolLTModel (X : Type) : AlgebraicModel propSignature X :=
  lindenbaumTarskiModel (toVarietyMonad boolAlgVariety) X

/-- The underlying algebra of `freeBoolLTModel X` belongs to `boolAlgVariety`. -/
theorem freeBoolLTModel_alg_mem (X : Type) : (freeBoolLTModel X).alg ∈ boolAlgVariety :=
  lindenbaumTarskiModel_alg_mem_of_isAlgVariety isAlgVariety_boolAlgVariety X

/-- Commutativity `p ∧ q ≈ q ∧ p` holds in the two-generator free Boolean Lindenbaum–Tarski model
`freeBoolLTModel Bool`. -/
theorem freeBoolLTModel_satisfies_conj_comm :
    (freeBoolLTModel Bool).SatisfiesPair
      (propConj (Formula.var true) (Formula.var false),
       propConj (Formula.var false) (Formula.var true)) := by
  rw [freeBoolLTModel, ← algValidPair_iff_varietyLindenbaumTarski]
  have hvalid : AlgValidPair boolAlgVariety (Fin 3)
      BoolAlgAxiom.conjComm.equation.1 BoolAlgAxiom.conjComm.equation.2 :=
    algValidPair_iff.mpr fun 𝔸 h𝔸 u ↦ h𝔸 .conjComm u
  let f : Fin 3 → Bool := fun i ↦ if i.1 = 0 then true else false
  have hf := AlgValidPair.subst f hvalid
  have hL : BoolAlgAxiom.conjComm.equation.1.substMap f =
      propConj (Formula.var true) (Formula.var false) := by
    refine congrArg (Formula.app (S := propSignature) PropOp.conj) (funext fun i ↦ ?_)
    change (if i.1 = 0 then Formula.var 0 else Formula.var 1).substMap f = _
    split_ifs <;> rfl
  have hR : BoolAlgAxiom.conjComm.equation.2.substMap f =
      propConj (Formula.var false) (Formula.var true) := by
    refine congrArg (Formula.app (S := propSignature) PropOp.conj) (funext fun i ↦ ?_)
    change (if i.1 = 0 then Formula.var 1 else Formula.var 0).substMap f = _
    split_ifs <;> rfl
  rwa [hL, hR] at hf

/-- Distinct propositional variables `p` and `q` are not identified in `freeBoolLTModel Bool`,
witnessing non-degeneracy of `boolAlgVariety` and its Lindenbaum–Tarski quotient monad. -/
theorem freeBoolLTModel_not_satisfies_vars :
    ¬ (freeBoolLTModel Bool).SatisfiesPair (Formula.var true, Formula.var false) := by
  rw [freeBoolLTModel, ← algValidPair_iff_varietyLindenbaumTarski, algValidPair_iff]; intro h
  have hbool := h boolPropMonadAlg boolPropMonadAlg_mem_boolAlgVariety id
  rw [AlgebraicModel.eval_var, AlgebraicModel.eval_var] at hbool
  exact Bool.false_ne_true hbool.symm

end Papers.arxiv_2109_04291

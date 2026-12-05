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

public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.ModelTheory.Bundled

/-!
# The Syntactic Monad and Algebraic Signatures

This module formalizes Section 2 ("Syntactic Monad") of Lingyuan Ye, *Syntax and Consequence
Relations — A Categorical Perspective* (`arXiv:2109.04291`), under standard Lean axioms.

Over an algebraic (propositional) signature `S : AlgSignature.{u}` assigning a natural-number arity
to each connective, syntax is modeled functorially as a monad `syntacticMonad S` on `Type u`:

1. **Algebraic signatures, formulas, and functorial substitution**: `AlgSignature`, inductive
   well-formed formulas `Formula S X`, variable substitution `Formula.substMap` and subset image
   `substSet`, the syntactic endofunctor `syntacticFunctor S : Type u ⥤ Type u`, and the canonical
   first-order language bridge `AlgSignature.toLanguage` with term equivalence `Formula.equivTerm`.
2. **Substitution monoid actions**: Endomorphism monoid actions of `Function.End X` and
   `CategoryTheory.End X` on `Formula S X`, together with the diagrammatic substitution laws for
   identity and morphism composition `f ≫ g`.
3. **The syntactic monad and Eilenberg–Moore algebras**: Variable inclusion unit `syntacticUnit`,
   recursive flattening multiplication `Formula.flatten` and `syntacticMul`, the monad
   `syntacticMonad S : CategoryTheory.Monad (Type u)`, and its free–forgetful Eilenberg–Moore
   adjunction.
4. **`S`-algebras and equivalence with monad algebras**: The category `SigmaAlg S` of `S`-algebras,
   its strict bijection with bundled first-order structures over `S.toLanguage`, and mutually
   inverse functors `sigmaAlgToMonadAlg` and `monadAlgToSigmaAlg` establishing both strict
   isomorphism in `Cat` and categorical equivalence
   `monadAlgEquivSigmaAlg : (syntacticMonad S).Algebra ≌ SigmaAlg S` over `Type u`.
5. **Polynomial signature endofunctors and the free-monad universal property**: The polynomial
   endofunctor `sigPolyFunctor S` as a coproduct of arity-indexed power functors, equivalences and
   strict isomorphisms among `(syntacticMonad S).Algebra`, `SigmaAlg S`, and
   `Endofunctor.Algebra (sigPolyFunctor S)`, and the free-monad universal bijection
   `(syntacticMonad S ⟶ M) ≃ (sigPolyFunctor S ⟶ M.toFunctor)` for every monad `M` on `Type u`.
6. **Finite products, formula pairs, sequents, and propositional logic**: Tuple endofunctors
   `formulaTupleFunctor S n` as categorical `n`-fold products of `(syntacticMonad S).toFunctor`,
   equation-pair functor `eqFunctor S`, `(n, m)`-sequent functor
   `sequentFunctor S n m ≅ formulaTupleFunctor S (n + m)`, and the concrete propositional signature
   `propSignature` with its standard two-valued Boolean `S`-algebra `boolPropAlg`.

## Main declarations

- `Papers.arxiv_2109_04291.AlgSignature`, `Papers.arxiv_2109_04291.AlgSignature.toLanguage`
- `Papers.arxiv_2109_04291.Formula`, `Papers.arxiv_2109_04291.Formula.substMap`,
  `Papers.arxiv_2109_04291.Formula.equivTerm`, `Papers.arxiv_2109_04291.substSet`
- `Papers.arxiv_2109_04291.syntacticFunctor`, `Papers.arxiv_2109_04291.syntacticUnit`,
  `Papers.arxiv_2109_04291.Formula.flatten`, `Papers.arxiv_2109_04291.syntacticMul`,
  `Papers.arxiv_2109_04291.syntacticMonad`
- `Papers.arxiv_2109_04291.SigmaAlg`, `Papers.arxiv_2109_04291.SigmaAlg.Hom`,
  `Papers.arxiv_2109_04291.SigmaAlg.equivBundledStructure`,
  `Papers.arxiv_2109_04291.sigmaAlgToMonadAlg`, `Papers.arxiv_2109_04291.monadAlgToSigmaAlg`,
  `Papers.arxiv_2109_04291.monadAlgEquivSigmaAlg`,
  `Papers.arxiv_2109_04291.monadAlgCatIsoSigmaAlg`
- `Papers.arxiv_2109_04291.sigPolyFunctor`, `Papers.arxiv_2109_04291.sigmaAlgEquivPolyAlg`,
  `Papers.arxiv_2109_04291.monadAlgEquivPolyAlg`, `Papers.arxiv_2109_04291.sigPolyToSyntactic`,
  `Papers.arxiv_2109_04291.syntacticMonadLift`,
  `Papers.arxiv_2109_04291.syntacticMonadHomEquiv`
- `Papers.arxiv_2109_04291.formulaTupleFunctor`,
  `Papers.arxiv_2109_04291.formulaTupleFanIsLimit`, `Papers.arxiv_2109_04291.eqFunctor`,
  `Papers.arxiv_2109_04291.sequentFunctor`, `Papers.arxiv_2109_04291.sequentFunctorIsoTuple`
- `Papers.arxiv_2109_04291.PropOp`, `Papers.arxiv_2109_04291.propSignature`,
  `Papers.arxiv_2109_04291.boolPropAlg`

## Source correspondence

- Notation (`algebraisation.tex` lines 43–45): `Formula.substMap_types_comp`, `substSet_types_comp`.
- Section 2 (`sec:synmonad`, lines 51–58): `AlgSignature`, `Formula`, `Formula.substMap`,
  `substSet`, `syntacticFunctor`, `Formula.equivTerm`.
- Remark 2.1 (`rem:synmonsubst`, lines 59–69): `endMonoidIsoFunctionEnd`,
  `Formula.instMulActionFunctionEnd`, `Formula.instMulActionCatEnd`, `Formula.subst_types_id`,
  `Formula.subst_types_comp`.
- Monad structure and unlabeled Lemma (lines 71–105): `syntacticUnit`, `Formula.flatten`,
  `syntacticMul`, `syntacticMonad`, `syntacticMul_var`, `syntacticMul_app`.
- Eilenberg–Moore algebras and adjunction (lines 107–128): `SyntacticAlgebra`,
  `syntacticFreeFunctor`, `syntacticForgetFunctor`, `syntacticAdjunction`,
  `syntacticAdjunction_toMonad_iso`.
- `Σ`-algebras and Lemma 2.3 (`lem:fsigalg`, lines 129–152): `SigmaAlg`, `SigmaAlg.Hom`,
  `SigmaAlg.eval`, `sigmaAlgToMonadAlg`, `monadAlgToSigmaAlg`,
  `monadAlgToSigmaAlg_obj_sigmaAlgToMonadAlg_obj`,
  `sigmaAlgToMonadAlg_obj_monadAlgToSigmaAlg_obj`, `monadAlgCatIsoSigmaAlg`,
  `monadAlgEquivSigmaAlg`, `SigmaAlg.free`, `SigmaAlg.adj`.
- Remark 2.4 (`rem:synpolymonad`, lines 153–162): `sigPolyFunctor`, `arityPowerFunctor`,
  `sigPolyCofanIsColimit`, `sigmaAlgToPolyAlg`, `polyAlgToSigmaAlg`, `sigmaAlgEquivPolyAlg`,
  `monadAlgEquivPolyAlg`, `sigPolyToSyntactic`, `syntacticMonadLift`, `syntacticMonadHomEquiv`.
- Finite products and sequents (lines 164–178): `tupleSubstMap`, `formulaTupleFunctor`,
  `formulaTupleFan`, `formulaTupleFanIsLimit`, `formulaTupleIsoPiObj`, `eqFunctor`,
  `eqBinaryFanIsLimit`, `sequentFunctor`, `sequentFunctorIsoTuple`, `sequentZeroOneIso`,
  `sequentOneOneIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04291

open CategoryTheory

universe u

/-! ### 1. Algebraic Signatures, Well-Formed Formulas, and Functorial Substitution -/

/-- An algebraic (propositional) signature consisting of connectives `Op` and an arity map
`arity : Op → ℕ`. Connectives of arity zero represent propositional constants. -/
structure AlgSignature : Type (u + 1) where
  /-- The type of connectives (function symbols) in the signature. -/
  Op : Type u
  /-- The natural-number arity assigned to each connective. -/
  arity : Op → ℕ

/-- Canonical purely algebraic `FirstOrder.Language` associated to an algebraic signature `S`,
with `n`-ary function symbols `{ op : S.Op // S.arity op = n }` and no relation symbols. -/
def AlgSignature.toLanguage (S : AlgSignature.{u}) : FirstOrder.Language.{u, 0} where
  Functions n := { op : S.Op // S.arity op = n }
  Relations _ := Empty

/-- Definitional unfolding of `AlgSignature.toLanguage`. -/
theorem AlgSignature.toLanguage_def (S : AlgSignature.{u}) :
    S.toLanguage = ⟨fun n => { op : S.Op // S.arity op = n }, fun _ => Empty⟩ := rfl

/-- The first-order language `S.toLanguage` has no relation symbols and is algebraic. -/
instance AlgSignature.instIsAlgebraicToLanguage (S : AlgSignature.{u}) :
    S.toLanguage.IsAlgebraic := fun _ => ⟨Empty.elim⟩

/-- Well-formed formulas (`S`-terms) over an algebraic signature `S` and variable set `X`,
generated inductively from variables in `X` and applications of connectives in `S.Op`. -/
inductive Formula (S : AlgSignature.{u}) (X : Type u) : Type u
  | var : X → Formula S X
  | app (op : S.Op) : (Fin (S.arity op) → Formula S X) → Formula S X

/-- Variable inclusion `Formula.var : X → Formula S X` is injective. -/
theorem Formula.var_injective {S : AlgSignature.{u}} {X : Type u} :
    Function.Injective (Formula.var (S := S) (X := X)) := by intro _ _ h; cases h; rfl

/-- Whenever `X` is inhabited, `Formula S X` is inhabited. -/
instance Formula.instInhabited {S : AlgSignature.{u}} {X : Type u} [Inhabited X] :
    Inhabited (Formula S X) := ⟨Formula.var default⟩

/-- Whenever `X` is nontrivial, `Formula S X` is nontrivial. -/
instance Formula.instNontrivial {S : AlgSignature.{u}} {X : Type u} [Nontrivial X] :
    Nontrivial (Formula S X) := Formula.var_injective.nontrivial

/-- A variable formula is distinct from any connective application formula. -/
theorem Formula.var_ne_app {S : AlgSignature.{u}} {X : Type u} (x : X) (op : S.Op)
    (φs : Fin (S.arity op) → Formula S X) : Formula.var x ≠ Formula.app op φs := by
  intro h; cases h

/-- Uniform simultaneous variable substitution `φ^f` on formulas along `f : X → Y`. -/
def Formula.substMap {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y) :
    Formula S X → Formula S Y
  | .var x => .var (f x)
  | .app op φs => .app op (fun i => (φs i).substMap f)

/-- Substituting along `f` on `Formula.var x` yields `Formula.var (f x)`. -/
@[simp, grind =] theorem Formula.substMap_var {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (x : X) : (Formula.var (S := S) x).substMap f = Formula.var (f x) := rfl

/-- Substituting along `f` commutes with connective application. -/
@[simp, grind =] theorem Formula.substMap_app {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (op : S.Op) (φs : Fin (S.arity op) → Formula S X) :
    (Formula.app op φs).substMap f = Formula.app op (fun i => (φs i).substMap f) := rfl

/-- Substituting along `id` leaves every formula unchanged. -/
@[simp, grind =] theorem Formula.substMap_id {S : AlgSignature.{u}} {X : Type u}
    (φ : Formula S X) : φ.substMap id = φ := by
  induction φ with
  | var _ => rfl
  | app _ _ ih => simp [ih]

/-- Function-level identity law for `Formula.substMap`. -/
@[simp] theorem Formula.substMap_id_eq {S : AlgSignature.{u}} {X : Type u} :
    (Formula.substMap (S := S) (id : X → X)) = id := funext Formula.substMap_id

/-- Sequential substitution along `f` then `g` agrees with substitution along `g ∘ f`. -/
@[simp, grind =] theorem Formula.substMap_comp {S : AlgSignature.{u}} {X Y Z : Type u}
    (f : X → Y) (g : Y → Z) (φ : Formula S X) :
    (φ.substMap f).substMap g = φ.substMap (g ∘ f) := by
  induction φ with
  | var _ => rfl
  | app _ _ ih => simp [ih]

/-- Function-level composition law for `Formula.substMap`. -/
theorem Formula.substMap_comp_eq {S : AlgSignature.{u}} {X Y Z : Type u} (f : X → Y) (g : Y → Z) :
    (Formula.substMap (S := S) (g ∘ f)) = Formula.substMap g ∘ Formula.substMap f :=
  funext fun φ => (Formula.substMap_comp f g φ).symm

/-- Diagrammatic identity substitution law for morphisms in `Type u`. -/
@[simp] theorem Formula.substMap_types_id {S : AlgSignature.{u}} {X : Type u} (φ : Formula S X) :
    φ.substMap (𝟙 X : X ⟶ X) = φ := Formula.substMap_id φ

/-- Diagrammatic composition substitution law `φ^{f ≫ g} = (φ^f)^g` for morphisms in `Type u`. -/
theorem Formula.substMap_types_comp {S : AlgSignature.{u}} {X Y Z : Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) (φ : Formula S X) :
    φ.substMap (f ≫ g : X ⟶ Z) = (φ.substMap f).substMap g :=
  (Formula.substMap_comp f g φ).symm

/-- Translation from well-formed formulas `Formula S X` to first-order terms
`S.toLanguage.Term X`. -/
def Formula.toTerm {S : AlgSignature.{u}} {X : Type u} : Formula S X → S.toLanguage.Term X
  | .var x => .var x
  | .app op φs => .func (L := S.toLanguage) ⟨op, rfl⟩ (fun i => (φs i).toTerm)

/-- Translation from first-order terms `S.toLanguage.Term X` to well-formed formulas
`Formula S X`. -/
def Formula.ofTerm {S : AlgSignature.{u}} {X : Type u} : S.toLanguage.Term X → Formula S X
  | .var x => .var x
  | @FirstOrder.Language.Term.func _ _ _ ⟨op, h⟩ ts =>
      Formula.app op (fun i => Formula.ofTerm (ts (Fin.cast h i)))

/-- Canonical bijection between `Formula S X` and first-order terms `S.toLanguage.Term X`. -/
def Formula.equivTerm (S : AlgSignature.{u}) (X : Type u) :
    Formula S X ≃ S.toLanguage.Term X where
  toFun := Formula.toTerm
  invFun := Formula.ofTerm
  left_inv φ := by
    induction φ with
    | var _ => rfl
    | app _ _ ih => dsimp [Formula.toTerm, Formula.ofTerm]; congr 1; funext i; exact ih i
  right_inv t := by
    induction t with
    | var _ => rfl
    | @func _ f _ ih =>
        rcases f with ⟨op, h⟩; subst h
        dsimp [Formula.toTerm, Formula.ofTerm]; congr 1; funext i; exact ih i

/-- `Formula.equivTerm` maps `Formula.var x` to `FirstOrder.Language.Term.var x`. -/
@[simp, grind =] theorem Formula.equivTerm_var (S : AlgSignature.{u}) (X : Type u) (x : X) :
    Formula.equivTerm S X (Formula.var x) = FirstOrder.Language.Term.var x := rfl

/-- `Formula.equivTerm` maps `Formula.app op φs` to `FirstOrder.Language.Term.func ⟨op, rfl⟩`. -/
@[simp, grind =] theorem Formula.equivTerm_app (S : AlgSignature.{u}) (X : Type u) (op : S.Op)
    (φs : Fin (S.arity op) → Formula S X) :
    Formula.equivTerm S X (Formula.app op φs) =
      FirstOrder.Language.Term.func (L := S.toLanguage) ⟨op, rfl⟩
        (fun i => Formula.equivTerm S X (φs i)) := rfl

/-- `(Formula.equivTerm S X).symm` maps `FirstOrder.Language.Term.var x` to `Formula.var x`. -/
@[simp, grind =] theorem Formula.equivTerm_symm_var (S : AlgSignature.{u}) (X : Type u) (x : X) :
    (Formula.equivTerm S X).symm (FirstOrder.Language.Term.var x) = Formula.var x := rfl

/-- `Formula.equivTerm` intertwines `Formula.substMap` with `FirstOrder.Language.Term.relabel`. -/
theorem Formula.equivTerm_substMap {S : AlgSignature.{u}} {X Y : Type u}
    (f : X → Y) (φ : Formula S X) :
    Formula.equivTerm S Y (φ.substMap f) = (Formula.equivTerm S X φ).relabel f := by
  induction φ with
  | var _ => rfl
  | app _ _ ih => simp [ih]

/-- Image `Φ^f = { φ^f | φ ∈ Φ }` of a set of formulas under uniform substitution along `f`. -/
def substSet {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y) (Φ : Set (Formula S X)) :
    Set (Formula S Y) := Formula.substMap f '' Φ

/-- Definitional unfolding of `substSet`. -/
theorem substSet_def {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y) (Φ : Set (Formula S X)) :
    substSet f Φ = Formula.substMap f '' Φ := rfl

/-- Membership characterization for `substSet f Φ`. -/
@[simp, grind =] theorem mem_substSet_iff {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (Φ : Set (Formula S X)) (ψ : Formula S Y) :
    ψ ∈ substSet f Φ ↔ ∃ φ ∈ Φ, φ.substMap f = ψ := Iff.rfl

/-- Subset substitution along `id` is the identity on `Set (Formula S X)`. -/
@[simp, grind =] theorem substSet_id {S : AlgSignature.{u}} {X : Type u} (Φ : Set (Formula S X)) :
    substSet id Φ = Φ := by simp [substSet]

/-- Subset substitution along `g ∘ f` equals sequential subset substitution along `f` then `g`. -/
theorem substSet_comp {S : AlgSignature.{u}} {X Y Z : Type u}
    (f : X → Y) (g : Y → Z) (Φ : Set (Formula S X)) :
    substSet (g ∘ f) Φ = substSet g (substSet f Φ) := by
  rw [substSet, substSet, substSet, ← Set.image_comp, Formula.substMap_comp_eq]

/-- Diagrammatic subset substitution law `Φ^{f ≫ g} = (Φ^f)^g` for morphisms in `Type u`. -/
theorem substSet_types_comp {S : AlgSignature.{u}} {X Y Z : Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) (Φ : Set (Formula S X)) :
    substSet (f ≫ g : X ⟶ Z) Φ = substSet g (substSet f Φ) := substSet_comp f g Φ

/-- Subset substitution preserves the empty set. -/
@[simp] theorem substSet_empty {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y) :
    substSet f (∅ : Set (Formula S X)) = ∅ := Set.image_empty _
/-- Subset substitution on a singleton `{φ}` yields `{φ.substMap f}`. -/
@[simp] theorem substSet_singleton {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (φ : Formula S X) : substSet f ({φ} : Set (Formula S X)) = {φ.substMap f} :=
  Set.image_singleton
/-- Subset substitution distributes over binary unions. -/
theorem substSet_union {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (Φ Ψ : Set (Formula S X)) : substSet f (Φ ∪ Ψ) = substSet f Φ ∪ substSet f Ψ :=
  Set.image_union _ _ _
/-- Subset substitution distributes over indexed unions. -/
theorem substSet_iUnion {S : AlgSignature.{u}} {X Y : Type u} {ι : Sort*} (f : X → Y)
    (Φ : ι → Set (Formula S X)) : substSet f (⋃ i, Φ i) = ⋃ i, substSet f (Φ i) :=
  Set.image_iUnion

/-- The syntactic endofunctor `F : Type u ⥤ Type u` sending each variable set `X` to `Formula S X`
and each map `f : X ⟶ Y` to uniform variable substitution `Formula.substMap f`. -/
@[simps]
def syntacticFunctor (S : AlgSignature.{u}) : Type u ⥤ Type u where
  obj X := Formula S X
  map f := TypeCat.ofHom (Formula.substMap f)
  map_id _ := by ext φ; exact Formula.substMap_id φ
  map_comp f g := by ext φ; exact (Formula.substMap_comp f g φ).symm

/-- Applying `(syntacticFunctor S).map f` to `φ` computes `φ.substMap f`. -/
@[simp, grind =] theorem syntacticFunctor_map_apply {S : AlgSignature.{u}} {X Y : Type u}
    (f : X ⟶ Y) (φ : Formula S X) : (syntacticFunctor S).map f φ = φ.substMap f := rfl

/-! ### 2. Substitution Monoid Action on Formulas -/

/-- Multiplicative isomorphism between `CategoryTheory.End X` in `Type u` and `Function.End X`. -/
@[simps]
def endMonoidIsoFunctionEnd (X : Type u) : CategoryTheory.End X ≃* Function.End X where
  toFun σ := (σ.asHom : X → X)
  invFun σ := CategoryTheory.End.of (TypeCat.ofHom σ)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Left monoid action of `Function.End X` on `Formula S X` via `σ • φ = φ.substMap σ`. -/
instance Formula.instMulActionFunctionEnd (S : AlgSignature.{u}) (X : Type u) :
    MulAction (Function.End X) (Formula S X) where
  smul σ φ := φ.substMap σ
  one_smul := Formula.substMap_id
  mul_smul σ τ φ := (Formula.substMap_comp τ σ φ).symm

/-- Scalar multiplication by `σ : Function.End X` on `Formula S X` is `φ.substMap σ`. -/
@[simp, grind =] theorem Formula.smul_functionEnd_apply {S : AlgSignature.{u}} {X : Type u}
    (σ : Function.End X) (φ : Formula S X) : σ • φ = φ.substMap σ := rfl

/-- Left monoid action of `CategoryTheory.End X` on `Formula S X` via `(syntacticFunctor S).map`. -/
instance Formula.instMulActionCatEnd (S : AlgSignature.{u}) (X : Type u) :
    MulAction (CategoryTheory.End X) (Formula S X) where
  smul σ φ := (syntacticFunctor S).map σ.asHom φ
  one_smul := Formula.substMap_id
  mul_smul σ τ φ := (Formula.substMap_comp τ.asHom σ.asHom φ).symm

/-- Scalar multiplication by `σ : CategoryTheory.End X` on `Formula S X` applies `σ.asHom`. -/
@[simp, grind =] theorem Formula.smul_catEnd_apply {S : AlgSignature.{u}} {X : Type u}
    (σ : CategoryTheory.End X) (φ : Formula S X) : σ • φ = φ.substMap σ.asHom := rfl

/-- Functorial identity law `φ^{\mathrm{id}_X} = (F \mathrm{id}_X)(\varphi) = \varphi`. -/
theorem Formula.subst_types_id {S : AlgSignature.{u}} {X : Type u} (φ : Formula S X) :
    (syntacticFunctor S).map (𝟙 X) φ = φ := Formula.substMap_id φ

/-- Functorial diagrammatic composition law `φ^{\sigma ≫ \tau} = (\varphi^\sigma)^\tau` for
endo-substitutions `σ, τ : X ⟶ X` in `Type u`. -/
theorem Formula.subst_types_comp {S : AlgSignature.{u}} {X : Type u}
    (σ τ : X ⟶ X) (φ : Formula S X) :
    (syntacticFunctor S).map (σ ≫ τ) φ =
      (syntacticFunctor S).map τ ((syntacticFunctor S).map σ φ) :=
  (Formula.substMap_comp σ τ φ).symm

/-! ### 3. The Syntactic Monad and Its Eilenberg–Moore Algebras -/

/-- Unit natural transformation `η_F : 𝟭 (Type u) ⟶ syntacticFunctor S` given by `Formula.var`. -/
@[simps]
def syntacticUnit (S : AlgSignature.{u}) : 𝟭 (Type u) ⟶ syntacticFunctor S where
  app _ := TypeCat.ofHom Formula.var
  naturality _ _ _ := rfl

/-- Evaluating `syntacticUnit` at `x : X` returns `Formula.var x`. -/
@[simp, grind =] theorem syntacticUnit_app_apply {S : AlgSignature.{u}} {X : Type u} (x : X) :
    (dsimp% (syntacticUnit S).app X x) = Formula.var x := rfl

/-- Every component `(syntacticUnit S).app X : X ⟶ Formula S X` is injective. -/
theorem syntacticUnit_app_injective (S : AlgSignature.{u}) (X : Type u) :
    Function.Injective ((syntacticUnit S).app X) := Formula.var_injective

/-- Every component `(syntacticUnit S).app X` is a monomorphism in `Type u`. -/
instance syntacticUnit_app_mono (S : AlgSignature.{u}) (X : Type u) :
    Mono ((syntacticUnit S).app X) :=
  (mono_iff_injective ((syntacticUnit S).app X)).2 (syntacticUnit_app_injective S X)

/-- Recursive formula flattening `μ_{F,X} : Formula S (Formula S X) → Formula S X`. -/
def Formula.flatten {S : AlgSignature.{u}} {X : Type u} :
    Formula S (Formula S X) → Formula S X
  | .var φ => φ
  | .app op ψs => .app op (fun i => (ψs i).flatten)

/-- Flattening `Formula.var φ` returns `φ`. -/
@[simp, grind =] theorem Formula.flatten_var {S : AlgSignature.{u}} {X : Type u}
    (φ : Formula S X) : (Formula.var φ).flatten = φ := rfl

/-- Flattening commutes with connective application. -/
@[simp, grind =] theorem Formula.flatten_app {S : AlgSignature.{u}} {X : Type u} (op : S.Op)
    (ψs : Fin (S.arity op) → Formula S (Formula S X)) :
    (Formula.app op ψs).flatten = Formula.app op (fun i => (ψs i).flatten) := rfl

/-- Naturality of `Formula.flatten` with respect to substitution along `f : X → Y`. -/
theorem Formula.flatten_substMap {S : AlgSignature.{u}} {X Y : Type u}
    (f : X → Y) (Ψ : Formula S (Formula S X)) :
    (Ψ.substMap (Formula.substMap f)).flatten = Ψ.flatten.substMap f := by
  induction Ψ with
  | var _ => rfl
  | app _ _ ih => simp [ih]

/-- Right unit law for `Formula.flatten`: `(φ.substMap Formula.var).flatten = φ`. -/
@[simp, grind =] theorem Formula.flatten_substMap_var {S : AlgSignature.{u}} {X : Type u}
    (φ : Formula S X) : (φ.substMap Formula.var).flatten = φ := by
  induction φ with
  | var _ => rfl
  | app _ _ ih => simp [ih]

/-- Associativity law for `Formula.flatten` on `Formula S (Formula S (Formula S X))`. -/
theorem Formula.flatten_flatten {S : AlgSignature.{u}} {X : Type u}
    (Ξ : Formula S (Formula S (Formula S X))) :
    (Ξ.substMap Formula.flatten).flatten = Ξ.flatten.flatten := by
  induction Ξ with
  | var _ => rfl
  | app _ _ ih => simp [ih]

/-- Simultaneous formula substitution via `substMap` and `flatten` agrees with `Term.subst` under
`Formula.equivTerm`. -/
theorem Formula.equivTerm_flatten_substMap {S : AlgSignature.{u}} {X Y : Type u}
    (σ : X → Formula S Y) (φ : Formula S X) :
    Formula.equivTerm S Y (φ.substMap σ).flatten =
      (Formula.equivTerm S X φ).subst (fun x => Formula.equivTerm S Y (σ x)) := by
  induction φ with
  | var _ => rfl
  | app _ _ ih => simp [ih]

/-- Multiplication natural transformation `μ_F` given componentwise by `Formula.flatten`. -/
def syntacticMul (S : AlgSignature.{u}) :
    syntacticFunctor S ⋙ syntacticFunctor S ⟶ syntacticFunctor S where
  app _ := TypeCat.ofHom Formula.flatten
  naturality _ _ f := by ext Ψ; exact Formula.flatten_substMap f Ψ

/-- Evaluating `syntacticMul` on `Formula.var φ` returns `φ`. -/
@[simp, grind =] theorem syntacticMul_var {S : AlgSignature.{u}} {X : Type u} (φ : Formula S X) :
    (dsimp% (syntacticMul S).app X (Formula.var φ)) = φ := rfl

/-- Evaluating `syntacticMul` on `Formula.app op ψs` applies `syntacticMul` recursively. -/
@[simp, grind =] theorem syntacticMul_app {S : AlgSignature.{u}} {X : Type u} (op : S.Op)
    (ψs : Fin (S.arity op) → Formula S (Formula S X)) :
    (dsimp% (syntacticMul S).app X (Formula.app op ψs)) =
      Formula.app op (fun i => (dsimp% (syntacticMul S).app X (ψs i))) := rfl

/-- The syntactic monad `(F, η_F, μ_F)` on `Type u` over an algebraic signature `S`. -/
@[simps! obj map η μ]
def syntacticMonad (S : AlgSignature.{u}) : CategoryTheory.Monad (Type u) where
  toFunctor := syntacticFunctor S
  η := syntacticUnit S
  μ := syntacticMul S
  assoc _ := by ext Ξ; exact Formula.flatten_flatten Ξ
  left_unit _ := rfl
  right_unit _ := by ext φ; exact Formula.flatten_substMap_var φ

/-- Category of Eilenberg–Moore algebras `Set^F` for `syntacticMonad S`. -/
abbrev SyntacticAlgebra (S : AlgSignature.{u}) : Type (u + 1) := (syntacticMonad S).Algebra

/-- Free Eilenberg–Moore algebra functor `Type u ⥤ SyntacticAlgebra S`. -/
abbrev syntacticFreeFunctor (S : AlgSignature.{u}) : Type u ⥤ SyntacticAlgebra S :=
  (syntacticMonad S).free

/-- Forgetful functor `SyntacticAlgebra S ⥤ Type u` sending each `F`-algebra to its carrier. -/
abbrev syntacticForgetFunctor (S : AlgSignature.{u}) : SyntacticAlgebra S ⥤ Type u :=
  (syntacticMonad S).forget

/-- Free–forgetful adjunction `syntacticFreeFunctor S ⊣ syntacticForgetFunctor S`. -/
abbrev syntacticAdjunction (S : AlgSignature.{u}) :
    syntacticFreeFunctor S ⊣ syntacticForgetFunctor S := (syntacticMonad S).adj

/-- The monad induced by `syntacticAdjunction S` is canonically isomorphic to `syntacticMonad S`. -/
def syntacticAdjunction_toMonad_iso (S : AlgSignature.{u}) :
    (syntacticAdjunction S).toMonad ≅ syntacticMonad S :=
  CategoryTheory.Adjunction.adjToMonadIso (syntacticMonad S)

/-! ### 4. `S`-Algebras, First-Order Structure Bridge, and Equivalence with `F`-Algebras -/

/-- An `S`-algebra over an algebraic signature `S`, consisting of a carrier type in `Type u`
equipped with an `S.arity op`-ary operation for each connective `op : S.Op`. -/
structure SigmaAlg (S : AlgSignature.{u}) : Type (u + 1) where
  /-- The underlying carrier set of the `S`-algebra. -/
  Carrier : Type u
  /-- Interpretation `op^Carrier : (Fin (S.arity op) → Carrier) → Carrier` of each connective. -/
  interp : ∀ op : S.Op, (Fin (S.arity op) → Carrier) → Carrier

namespace SigmaAlg

/-- Nullary constant element in `A : SigmaAlg S` associated to `op` of arity `0`. -/
def const {S : AlgSignature.{u}} (A : SigmaAlg S) (op : S.Op) (h : S.arity op = 0) : A.Carrier :=
  A.interp op (fun i => Fin.elim0 (Fin.cast h i))

/-- Definitional unfolding of `SigmaAlg.const`. -/
theorem const_def {S : AlgSignature.{u}} (A : SigmaAlg S) (op : S.Op) (h : S.arity op = 0) :
    A.const op h = A.interp op (fun i => Fin.elim0 (Fin.cast h i)) := rfl

/-- A homomorphism of `S`-algebras `A → B` preserving every operation in `S`. -/
@[ext]
structure Hom {S : AlgSignature.{u}} (A B : SigmaAlg S) : Type u where
  /-- Underlying function between carriers. -/
  toFun : A.Carrier → B.Carrier
  /-- Compatibility with all signature operations. -/
  map_interp : ∀ (op : S.Op) (xs : Fin (S.arity op) → A.Carrier),
    toFun (A.interp op xs) = B.interp op (fun i => toFun (xs i)) := by cat_disch

/-- Large category structure on `SigmaAlg S` with `SigmaAlg.Hom` as morphisms. -/
instance instLargeCategory (S : AlgSignature.{u}) : LargeCategory (SigmaAlg S) where
  Hom := Hom
  id _ := { toFun := id, map_interp := fun _ _ => rfl }
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      map_interp := fun op xs => by dsimp; rw [f.map_interp, g.map_interp] }

/-- Extensionality for morphisms in `SigmaAlg S`. -/
@[ext] theorem hom_ext {S : AlgSignature.{u}} {A B : SigmaAlg S} {f g : A ⟶ B}
    (h : f.toFun = g.toFun) : f = g := Hom.ext h

/-- Underlying function of the identity morphism in `SigmaAlg S`. -/
@[simp, grind =] theorem id_toFun {S : AlgSignature.{u}} (A : SigmaAlg S) :
    (𝟙 A : A ⟶ A).toFun = id := rfl

/-- Underlying function of `f ≫ g` in `SigmaAlg S`. -/
@[simp, grind =] theorem comp_toFun {S : AlgSignature.{u}} {A B C : SigmaAlg S}
    (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Every `S`-algebra homomorphism preserves nullary constants. -/
@[simp] theorem Hom.map_const {S : AlgSignature.{u}} {A B : SigmaAlg S} (f : A ⟶ B)
    (op : S.Op) (h : S.arity op = 0) : f.toFun (A.const op h) = B.const op h := by
  rw [const_def, f.map_interp, const_def]; congr 1; funext i; exact Fin.elim0 (Fin.cast h i)

/-- Construct an isomorphism in `SigmaAlg S` from a carrier isomorphism commuting with all
operations. -/
@[simps]
def isoMk {S : AlgSignature.{u}} {A B : SigmaAlg S} (e : A.Carrier ≅ B.Carrier)
    (h : ∀ (op : S.Op) (xs : Fin (S.arity op) → A.Carrier),
      e.hom (A.interp op xs) = B.interp op (fun i => e.hom (xs i)) := by cat_disch) : A ≅ B where
  hom := { toFun := e.hom, map_interp := h }
  inv :=
    { toFun := e.inv
      map_interp := fun op ys => by
        apply e.toEquiv.injective
        change e.hom (e.inv (B.interp op ys)) = e.hom (A.interp op (fun i => e.inv (ys i)))
        rw [h]
        have he : ∀ z : B.Carrier, e.hom (e.inv z) = z := e.toEquiv.right_inv
        rw [he]; congr 1; funext i; exact (he (ys i)).symm }
  hom_inv_id := hom_ext (funext e.toEquiv.left_inv)
  inv_hom_id := hom_ext (funext e.toEquiv.right_inv)

/-- Forgetful functor `SigmaAlg S ⥤ Type u` sending each `S`-algebra to its carrier. -/
@[simps]
def forget (S : AlgSignature.{u}) : SigmaAlg S ⥤ Type u where
  obj A := A.Carrier
  map f := TypeCat.ofHom f.toFun

/-- `SigmaAlg.forget S` is faithful. -/
instance instFaithfulForget (S : AlgSignature.{u}) : (forget S).Faithful where
  map_injective h := hom_ext (funext fun x => CategoryTheory.types_congr_hom h x)

/-- `SigmaAlg.forget S` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget (S : AlgSignature.{u}) :
    (forget S).ReflectsIsomorphisms where
  reflects f hf := (isoMk (@asIso _ _ _ _ ((forget S).map f) hf) f.map_interp).isIso_hom

/-- Canonical first-order `S.toLanguage.Structure` on the carrier of `A : SigmaAlg S`. -/
@[instance_reducible]
def toFirstOrderStructure {S : AlgSignature.{u}} (A : SigmaAlg S) :
    S.toLanguage.Structure A.Carrier where
  funMap := fun ⟨op, h⟩ xs => A.interp op (fun i => xs (Fin.cast h i))
  RelMap r := r.elim

/-- Reconstruct an `S`-algebra from any `S.toLanguage.Structure` on `M : Type u`. -/
def ofFirstOrderStructure {S : AlgSignature.{u}} (M : Type u) [S.toLanguage.Structure M] :
    SigmaAlg S where
  Carrier := M
  interp op xs := FirstOrder.Language.Structure.funMap (L := S.toLanguage) ⟨op, rfl⟩ xs

/-- Strict bijection between `SigmaAlg S` and `CategoryTheory.Bundled.{u} S.toLanguage.Structure`.
-/
def equivBundledStructure (S : AlgSignature.{u}) :
    SigmaAlg S ≃ CategoryTheory.Bundled.{u} S.toLanguage.Structure where
  toFun A := ⟨A.Carrier, A.toFirstOrderStructure⟩
  invFun M := @ofFirstOrderStructure S M.α M.str
  left_inv _ := rfl
  right_inv M := by
    rcases M with ⟨Carrier, str⟩
    dsimp [ofFirstOrderStructure]; congr 1
    exact @FirstOrder.Language.Structure.ext S.toLanguage Carrier
      (@toFirstOrderStructure S (@ofFirstOrderStructure S Carrier str)) str
      (funext fun _ => funext fun ⟨op, h⟩ => by subst h; rfl)
      (funext fun _ => funext fun r => r.elim)

/-- Carrier of `SigmaAlg.equivBundledStructure S A` is `A.Carrier`. -/
@[simp, grind =] theorem equivBundledStructure_coe (S : AlgSignature.{u}) (A : SigmaAlg S) :
    (equivBundledStructure S A).α = A.Carrier := rfl

/-- Bijection between `S`-algebra morphisms `A ⟶ B` and first-order homomorphisms
`A →[S.toLanguage] B`. -/
def homEquivFirstOrderHom {S : AlgSignature.{u}} (A B : SigmaAlg S) :
    (A ⟶ B) ≃
      @FirstOrder.Language.Hom S.toLanguage A.Carrier B.Carrier
        A.toFirstOrderStructure B.toFirstOrderStructure where
  toFun f :=
    @FirstOrder.Language.Hom.mk S.toLanguage A.Carrier B.Carrier
      A.toFirstOrderStructure B.toFirstOrderStructure f.toFun
      (fun {_} ⟨op, h⟩ xs => by subst h; exact f.map_interp op xs) (fun {_} r => r.elim)
  invFun g :=
    { toFun := @FirstOrder.Language.Hom.toFun S.toLanguage A.Carrier B.Carrier
        A.toFirstOrderStructure B.toFirstOrderStructure g
      map_interp := fun op xs =>
        @FirstOrder.Language.Hom.map_fun' S.toLanguage A.Carrier B.Carrier
          A.toFirstOrderStructure B.toFirstOrderStructure g (S.arity op) ⟨op, rfl⟩ xs }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection between `S`-algebra isomorphisms `A ≅ B` and first-order structure equivalences
`A ≃[S.toLanguage] B`. -/
def isoEquivFirstOrderEquiv {S : AlgSignature.{u}} (A B : SigmaAlg S) :
    (A ≅ B) ≃
      @FirstOrder.Language.Equiv S.toLanguage A.Carrier B.Carrier
        A.toFirstOrderStructure B.toFirstOrderStructure where
  toFun e :=
    @FirstOrder.Language.Equiv.mk S.toLanguage A.Carrier B.Carrier
      A.toFirstOrderStructure B.toFirstOrderStructure
      { toFun := e.hom.toFun
        invFun := e.inv.toFun
        left_inv := fun x => congrFun (congrArg Hom.toFun e.hom_inv_id) x
        right_inv := fun y => congrFun (congrArg Hom.toFun e.inv_hom_id) y }
      (fun {_} ⟨op, h⟩ xs => by subst h; exact e.hom.map_interp op xs) (fun {_} r => r.elim)
  invFun e :=
    isoMk
      (@Equiv.toIso A.Carrier B.Carrier
        (@FirstOrder.Language.Equiv.toEquiv S.toLanguage A.Carrier B.Carrier
          A.toFirstOrderStructure B.toFirstOrderStructure e))
      (fun op xs =>
        @FirstOrder.Language.Equiv.map_fun' S.toLanguage A.Carrier B.Carrier
          A.toFirstOrderStructure B.toFirstOrderStructure e (S.arity op) ⟨op, rfl⟩ xs)
  left_inv _ := by ext; rfl
  right_inv e := by cases e; rfl

/-- Recursive evaluation `γ : Formula S A.Carrier → A.Carrier` induced by `A : SigmaAlg S`. -/
def eval {S : AlgSignature.{u}} (A : SigmaAlg S) : Formula S A.Carrier → A.Carrier
  | .var x => x
  | .app op φs => A.interp op (fun i => A.eval (φs i))

/-- Evaluating `A.eval` on `Formula.var x` returns `x`. -/
@[simp, grind =] theorem eval_var {S : AlgSignature.{u}} (A : SigmaAlg S) (x : A.Carrier) :
    A.eval (Formula.var x) = x := rfl

/-- Evaluating `A.eval` on `Formula.app op φs` applies `A.interp op` to the evaluated arguments. -/
@[simp, grind =] theorem eval_app {S : AlgSignature.{u}} (A : SigmaAlg S) (op : S.Op)
    (φs : Fin (S.arity op) → Formula S A.Carrier) :
    A.eval (Formula.app op φs) = A.interp op (fun i => A.eval (φs i)) := rfl

/-- Monad-algebra associativity identity `μ_{F,X} ≫ γ = Fγ ≫ γ` for `SigmaAlg.eval`. -/
theorem eval_flatten {S : AlgSignature.{u}} (A : SigmaAlg S)
    (Ψ : Formula S (Formula S A.Carrier)) : A.eval Ψ.flatten = A.eval (Ψ.substMap A.eval) := by
  induction Ψ with
  | var _ => rfl
  | app _ _ ih => simp [ih]

/-- Homomorphisms of `S`-algebras commute with `SigmaAlg.eval` and `Formula.substMap`. -/
theorem Hom.map_eval {S : AlgSignature.{u}} {A B : SigmaAlg S} (f : A ⟶ B)
    (φ : Formula S A.Carrier) : f.toFun (A.eval φ) = B.eval (φ.substMap f.toFun) := by
  induction φ with
  | var _ => rfl
  | app _ _ ih => simp [f.map_interp, ih]

/-- Valuation of `φ : Formula S X` in `A : SigmaAlg S` under `v : X → A.Carrier`. -/
def evalWith {S : AlgSignature.{u}} (A : SigmaAlg S) {X : Type u}
    (v : X → A.Carrier) (φ : Formula S X) : A.Carrier := A.eval (φ.substMap v)

/-- Valuation of `Formula.var x` under `v` returns `v x`. -/
@[simp, grind =] theorem evalWith_var {S : AlgSignature.{u}} (A : SigmaAlg S) {X : Type u}
    (v : X → A.Carrier) (x : X) : A.evalWith v (Formula.var x) = v x := rfl

/-- Valuation of `Formula.app op φs` under `v` applies `A.interp op` to valued subformulas. -/
@[simp, grind =] theorem evalWith_app {S : AlgSignature.{u}} (A : SigmaAlg S) {X : Type u}
    (v : X → A.Carrier) (op : S.Op) (φs : Fin (S.arity op) → Formula S X) :
    A.evalWith v (Formula.app op φs) = A.interp op (fun i => A.evalWith v (φs i)) := rfl

/-- `SigmaAlg.evalWith` agrees with first-order `Term.realize` across `Formula.equivTerm`. -/
theorem evalWith_eq_realize {S : AlgSignature.{u}} (A : SigmaAlg S) {X : Type u}
    (v : X → A.Carrier) (φ : Formula S X) :
    A.evalWith v φ =
      @FirstOrder.Language.Term.realize S.toLanguage A.Carrier A.toFirstOrderStructure X v
        (Formula.equivTerm S X φ) := by
  induction φ with
  | var _ => rfl
  | app op φs ih =>
      change A.interp op (fun i => A.evalWith v (φs i)) =
        A.interp op (fun i =>
          @FirstOrder.Language.Term.realize S.toLanguage A.Carrier A.toFirstOrderStructure X v
            (Formula.equivTerm S X (φs i)))
      congr 1; funext i; exact ih i

end SigmaAlg

/-- Functor converting each `S`-algebra `A` into the Eilenberg–Moore algebra `(A.Carrier, A.eval)`
for `syntacticMonad S`. -/
@[simps]
def sigmaAlgToMonadAlg (S : AlgSignature.{u}) : SigmaAlg S ⥤ (syntacticMonad S).Algebra where
  obj A :=
    { A := A.Carrier
      a := TypeCat.ofHom A.eval
      unit := rfl
      assoc := by ext Ψ; exact A.eval_flatten Ψ }
  map f :=
    { f := TypeCat.ofHom f.toFun
      h := by ext φ; exact (f.map_eval φ).symm }

/-- Functor converting each Eilenberg–Moore algebra `α` of `syntacticMonad S` into an `S`-algebra
with `op^X_α(x_1, …, x_n) := α(op(η(x_1), …, η(x_n)))`. -/
@[simps]
def monadAlgToSigmaAlg (S : AlgSignature.{u}) : (syntacticMonad S).Algebra ⥤ SigmaAlg S where
  obj α :=
    { Carrier := α.A
      interp := fun op xs => α.a (Formula.app op (fun i => Formula.var (xs i))) }
  map g :=
    { toFun := g.f
      map_interp := fun op xs =>
        (CategoryTheory.types_congr_hom g.h (Formula.app op (fun i => Formula.var (xs i)))).symm }

/-- Strict object round-trip from `SigmaAlg S` to `(syntacticMonad S).Algebra` and back. -/
@[simp, grind =] theorem monadAlgToSigmaAlg_obj_sigmaAlgToMonadAlg_obj (S : AlgSignature.{u})
    (A : SigmaAlg S) : (monadAlgToSigmaAlg S).obj ((sigmaAlgToMonadAlg S).obj A) = A := rfl

/-- Evaluating `(monadAlgToSigmaAlg S).obj α` on any formula `φ` agrees with `α.a φ`. -/
@[simp, grind =] theorem monadAlgToSigmaAlg_eval (S : AlgSignature.{u})
    (α : (syntacticMonad S).Algebra) (φ : Formula S α.A) :
    ((monadAlgToSigmaAlg S).obj α).eval φ = α.a φ := by
  induction φ with
  | var x => exact (CategoryTheory.types_congr_hom α.unit x).symm
  | app op φs ih =>
      have h1 : ((monadAlgToSigmaAlg S).obj α).eval (Formula.app op φs) =
          α.a (Formula.app op (fun i => Formula.var (α.a (φs i)))) := by
        change α.a (Formula.app op (fun i => Formula.var (((monadAlgToSigmaAlg S).obj α).eval
          (φs i)))) = α.a (Formula.app op (fun i => Formula.var (α.a (φs i))))
        congr 2; funext i; rw [ih i]
      have hassoc : α.a (Formula.app op φs) =
          α.a (Formula.app op (fun i => Formula.var (α.a (φs i)))) :=
        CategoryTheory.types_congr_hom α.assoc (Formula.app op (fun i => Formula.var (φs i)))
      exact h1.trans hassoc.symm

/-- Strict object round-trip from `(syntacticMonad S).Algebra` to `SigmaAlg S` and back. -/
@[simp, grind =] theorem sigmaAlgToMonadAlg_obj_monadAlgToSigmaAlg_obj (S : AlgSignature.{u})
    (α : (syntacticMonad S).Algebra) :
    (sigmaAlgToMonadAlg S).obj ((monadAlgToSigmaAlg S).obj α) = α := by
  rcases α with ⟨A, a, hunit, hassoc⟩
  have ha : TypeCat.ofHom (((monadAlgToSigmaAlg S).obj ⟨A, a, hunit, hassoc⟩).eval) = a := by
    ext φ; exact monadAlgToSigmaAlg_eval S ⟨A, a, hunit, hassoc⟩ φ
  have hb : ∀ (a' : (syntacticMonad S).obj A ⟶ A)
      (u' : (syntacticMonad S).η.app A ≫ a' = 𝟙 A)
      (s' : (syntacticMonad S).μ.app A ≫ a' = (syntacticMonad S).map a' ≫ a'),
      a' = a → Monad.Algebra.mk A a' u' s' = Monad.Algebra.mk A a hunit hassoc := by
    rintro _ _ _ rfl; rfl
  exact hb _ _ _ ha

private theorem monadAlg_eqToHom_apply {S : AlgSignature.{u}}
    {α β : (syntacticMonad S).Algebra} (h : α = β) (x : α.A) :
    Monad.Algebra.Hom.f (eqToHom h) x = cast (congrArg Monad.Algebra.A h) x := by subst h; rfl

/-- Strict functorial identity `sigmaAlgToMonadAlg S ⋙ monadAlgToSigmaAlg S = 𝟭 (SigmaAlg S)`. -/
theorem sigmaAlgToMonadAlg_comp_monadAlgToSigmaAlg (S : AlgSignature.{u}) :
    sigmaAlgToMonadAlg S ⋙ monadAlgToSigmaAlg S = 𝟭 (SigmaAlg S) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by ext; rfl)

/-- Strict functorial identity `monadAlgToSigmaAlg S ⋙ sigmaAlgToMonadAlg S =
𝟭 ((syntacticMonad S).Algebra)`. -/
theorem monadAlgToSigmaAlg_comp_sigmaAlgToMonadAlg (S : AlgSignature.{u}) :
    monadAlgToSigmaAlg S ⋙ sigmaAlgToMonadAlg S = 𝟭 ((syntacticMonad S).Algebra) := by
  refine CategoryTheory.Functor.ext
    (fun α => sigmaAlgToMonadAlg_obj_monadAlgToSigmaAlg_obj S α) (fun α β g => ?_)
  apply Monad.Algebra.Hom.ext; ext x
  have hα := sigmaAlgToMonadAlg_obj_monadAlgToSigmaAlg_obj S α
  have hβ := sigmaAlgToMonadAlg_obj_monadAlgToSigmaAlg_obj S β
  change g.f x =
    Monad.Algebra.Hom.f (eqToHom hβ.symm) (g.f (Monad.Algebra.Hom.f (eqToHom hα) x))
  rw [monadAlg_eqToHom_apply, monadAlg_eqToHom_apply]; rfl

/-- Strict isomorphism in `Cat` between `(syntacticMonad S).Algebra` and `SigmaAlg S`. -/
@[simps]
def monadAlgCatIsoSigmaAlg (S : AlgSignature.{u}) :
    Cat.of ((syntacticMonad S).Algebra) ≅ Cat.of (SigmaAlg S) where
  hom := (monadAlgToSigmaAlg S).toCatHom
  inv := (sigmaAlgToMonadAlg S).toCatHom
  hom_inv_id := Cat.ext (monadAlgToSigmaAlg_comp_sigmaAlgToMonadAlg S)
  inv_hom_id := Cat.ext (sigmaAlgToMonadAlg_comp_monadAlgToSigmaAlg S)

/-- Categorical equivalence `(syntacticMonad S).Algebra ≌ SigmaAlg S`. -/
@[simps!]
def monadAlgEquivSigmaAlg (S : AlgSignature.{u}) :
    (syntacticMonad S).Algebra ≌ SigmaAlg S where
  functor := monadAlgToSigmaAlg S
  inverse := sigmaAlgToMonadAlg S
  unitIso := NatIso.ofComponents
    (fun α => Monad.Algebra.isoMk (A := α)
      (B := (monadAlgToSigmaAlg S ⋙ sigmaAlgToMonadAlg S).obj α) (Iso.refl α.A)
      (by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext (φ : Formula S α.A)
        have h1 : (((syntacticMonad S).map (Iso.refl α.A).hom ≫
            ((monadAlgToSigmaAlg S ⋙ sigmaAlgToMonadAlg S).obj α).a) φ) =
            ((monadAlgToSigmaAlg S).obj α).eval
              (Formula.substMap (id : α.A → α.A) φ) := rfl
        have h1' : ((monadAlgToSigmaAlg S).obj α).eval
            (Formula.substMap (id : α.A → α.A) φ) = α.a φ :=
          (congrArg (((monadAlgToSigmaAlg S).obj α).eval) (Formula.substMap_id φ)).trans
            (monadAlgToSigmaAlg_eval S α φ)
        have h2 : ((α.a ≫ (Iso.refl α.A).hom) φ) = α.a φ := rfl
        exact (h1.trans h1').trans h2.symm))
    (fun _ => by ext; rfl)
  counitIso := NatIso.ofComponents
    (fun A => SigmaAlg.isoMk (A := (sigmaAlgToMonadAlg S ⋙ monadAlgToSigmaAlg S).obj A) (B := A)
      (Iso.refl A.Carrier) (fun _ _ => rfl))
    (fun _ => by ext; rfl)
  functor_unitIso_comp _ := by ext; rfl

/-- `monadAlgToSigmaAlg S` commutes with the forgetful functors to `Type u`. -/
@[simp] theorem monadAlgToSigmaAlg_comp_forget (S : AlgSignature.{u}) :
    monadAlgToSigmaAlg S ⋙ SigmaAlg.forget S = (syntacticMonad S).forget :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by ext; rfl)

/-- `sigmaAlgToMonadAlg S` commutes with the forgetful functors to `Type u`. -/
@[simp] theorem sigmaAlgToMonadAlg_comp_forget (S : AlgSignature.{u}) :
    sigmaAlgToMonadAlg S ⋙ (syntacticMonad S).forget = SigmaAlg.forget S :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by ext; rfl)

/-- Free `S`-algebra functor `Type u ⥤ SigmaAlg S` sending `X` to the term algebra `Formula S X`. -/
@[simps!]
def SigmaAlg.free (S : AlgSignature.{u}) : Type u ⥤ SigmaAlg S :=
  (syntacticMonad S).free ⋙ monadAlgToSigmaAlg S

/-- Universal mapping bijection `((SigmaAlg.free S).obj X ⟶ A) ≃ (X → A.Carrier)` for the free
`S`-algebra `Formula S X`. -/
def SigmaAlg.freeHomEquiv (S : AlgSignature.{u}) (X : Type u) (A : SigmaAlg S) :
    ((SigmaAlg.free S).obj X ⟶ A) ≃ (X → A.Carrier) where
  toFun f x := f.toFun (Formula.var x)
  invFun v :=
    { toFun := A.evalWith v
      map_interp := fun op φs => by
        change A.eval ((Formula.app op (fun i => Formula.var (φs i))).flatten.substMap v) =
          A.interp op (fun i => A.eval ((φs i).substMap v))
        rfl }
  left_inv f := by
    ext (φ : Formula S X)
    change A.eval (φ.substMap (fun x => f.toFun (Formula.var x))) = f.toFun φ
    induction φ with
    | var _ => rfl
    | app op φs ih =>
        have hf : f.toFun (Formula.app op φs) = A.interp op (fun i => f.toFun (φs i)) :=
          f.map_interp op φs
        exact (congrArg (A.interp op) (funext ih)).trans hf.symm
  right_inv _ := rfl

/-- Free–forgetful adjunction `SigmaAlg.free S ⊣ SigmaAlg.forget S` exhibiting `Formula S X` as the
free `S`-algebra on `X`. -/
def SigmaAlg.adj (S : AlgSignature.{u}) : SigmaAlg.free S ⊣ SigmaAlg.forget S :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A => (SigmaAlg.freeHomEquiv S X A).trans TypeCat.homEquiv.symm
      homEquiv_naturality_left_symm := fun {X' _ A} f g => by
        apply SigmaAlg.hom_ext; funext (φ : Formula S X')
        exact congrArg A.eval (Formula.substMap_comp f g φ).symm
      homEquiv_naturality_right := fun _ _ => by ext; rfl }

/-! ### 5. Polynomial Signature Functor, `H`-Algebras, and Free Monad Universal Property -/

/-- The polynomial endofunctor `H = ∑_{op ∈ S} y^{arity(op)} : Type u ⥤ Type u` sending `X` to
`Σ op : S.Op, (Fin (S.arity op) → X)`. -/
@[simps]
def sigPolyFunctor (S : AlgSignature.{u}) : Type u ⥤ Type u where
  obj X := Σ op : S.Op, (Fin (S.arity op) → X)
  map f := TypeCat.ofHom (fun p => ⟨p.1, fun i => f (p.2 i)⟩)

/-- Arity-power endofunctor `y^{arity(op)} : Type u ⥤ Type u` sending `X` to
`Fin (S.arity op) → X`. -/
@[simps]
def arityPowerFunctor (S : AlgSignature.{u}) (op : S.Op) : Type u ⥤ Type u where
  obj X := Fin (S.arity op) → X
  map f := TypeCat.ofHom (fun xs i => f (xs i))

/-- Coproduct cofan exhibiting `sigPolyFunctor S` as `∑_{op ∈ S} y^{arity(op)}` in
`Type u ⥤ Type u`. -/
@[simps!]
def sigPolyCofan (S : AlgSignature.{u}) :
    Limits.Cofan (fun op : S.Op => arityPowerFunctor S op) :=
  Limits.Cofan.mk (sigPolyFunctor S) (fun op =>
    { app := fun _ => TypeCat.ofHom (fun xs => ⟨op, xs⟩) })

/-- `sigPolyCofan S` is a colimit cofan in `Type u ⥤ Type u`. -/
def sigPolyCofanIsColimit (S : AlgSignature.{u}) :
    Limits.IsColimit (sigPolyCofan S) :=
  Limits.Cofan.IsColimit.mk (sigPolyCofan S)
    (fun s =>
      { app := fun X => TypeCat.ofHom (fun p => (s.inj p.1).app X p.2)
        naturality := fun _ _ f => by
          ext p; exact CategoryTheory.types_congr_hom ((s.inj p.1).naturality f) p.2 })
    (fun _ _ => by ext _ _; rfl)
    (fun s m hm => by
      ext X p; exact CategoryTheory.types_congr_hom (NatTrans.congr_app (hm p.1) X) p.2)

/-- Functor converting each `S`-algebra into an algebra of `sigPolyFunctor S`. -/
@[simps!]
def sigmaAlgToPolyAlg (S : AlgSignature.{u}) :
    SigmaAlg S ⥤ Endofunctor.Algebra (sigPolyFunctor S) where
  obj A := { a := A.Carrier, str := TypeCat.ofHom (fun p => A.interp p.1 p.2) }
  map f :=
    { f := TypeCat.ofHom f.toFun
      h := by ext p; exact (f.map_interp p.1 p.2).symm }

/-- Functor converting each algebra of `sigPolyFunctor S` into an `S`-algebra. -/
@[simps!]
def polyAlgToSigmaAlg (S : AlgSignature.{u}) :
    Endofunctor.Algebra (sigPolyFunctor S) ⥤ SigmaAlg S where
  obj P := { Carrier := P.a, interp := fun op xs => P.str ⟨op, xs⟩ }
  map g :=
    { toFun := g.f
      map_interp := fun op xs => (CategoryTheory.types_congr_hom g.h ⟨op, xs⟩).symm }

/-- Strict object round-trip from `SigmaAlg S` to `Endofunctor.Algebra (sigPolyFunctor S)` and
back. -/
@[simp, grind =] theorem polyAlgToSigmaAlg_obj_sigmaAlgToPolyAlg_obj (S : AlgSignature.{u})
    (A : SigmaAlg S) : (polyAlgToSigmaAlg S).obj ((sigmaAlgToPolyAlg S).obj A) = A := by
  cases A; rfl

/-- Strict object round-trip from `Endofunctor.Algebra (sigPolyFunctor S)` to `SigmaAlg S` and
back. -/
@[simp, grind =] theorem sigmaAlgToPolyAlg_obj_polyAlgToSigmaAlg_obj (S : AlgSignature.{u})
    (P : Endofunctor.Algebra (sigPolyFunctor S)) :
    (sigmaAlgToPolyAlg S).obj ((polyAlgToSigmaAlg S).obj P) = P := by
  rcases P with ⟨a, str⟩
  exact congrArg (Endofunctor.Algebra.mk a) (by ext ⟨_, _⟩; rfl)

private theorem polyAlg_eqToHom_apply {S : AlgSignature.{u}}
    {P Q : Endofunctor.Algebra (sigPolyFunctor S)} (h : P = Q) (x : P.a) :
    Endofunctor.Algebra.Hom.f (eqToHom h) x = cast (congrArg Endofunctor.Algebra.a h) x := by
  subst h; rfl

private theorem sigmaAlg_eqToHom_apply {S : AlgSignature.{u}}
    {A B : SigmaAlg S} (h : A = B) (x : A.Carrier) :
    SigmaAlg.Hom.toFun (eqToHom h) x = cast (congrArg SigmaAlg.Carrier h) x := by subst h; rfl

/-- Strict functorial identity `sigmaAlgToPolyAlg S ⋙ polyAlgToSigmaAlg S = 𝟭 (SigmaAlg S)`. -/
theorem sigmaAlgToPolyAlg_comp_polyAlgToSigmaAlg (S : AlgSignature.{u}) :
    sigmaAlgToPolyAlg S ⋙ polyAlgToSigmaAlg S = 𝟭 (SigmaAlg S) := by
  refine CategoryTheory.Functor.ext
    (fun A => polyAlgToSigmaAlg_obj_sigmaAlgToPolyAlg_obj S A) (fun A B f => ?_)
  apply SigmaAlg.hom_ext; funext x
  have hA := polyAlgToSigmaAlg_obj_sigmaAlgToPolyAlg_obj S A
  have hB := polyAlgToSigmaAlg_obj_sigmaAlgToPolyAlg_obj S B
  change f.toFun x =
    SigmaAlg.Hom.toFun (eqToHom hB.symm) (f.toFun (SigmaAlg.Hom.toFun (eqToHom hA) x))
  rw [sigmaAlg_eqToHom_apply, sigmaAlg_eqToHom_apply]; rfl

/-- Strict functorial identity `polyAlgToSigmaAlg S ⋙ sigmaAlgToPolyAlg S =
𝟭 (Endofunctor.Algebra (sigPolyFunctor S))`. -/
theorem polyAlgToSigmaAlg_comp_sigmaAlgToPolyAlg (S : AlgSignature.{u}) :
    polyAlgToSigmaAlg S ⋙ sigmaAlgToPolyAlg S =
      𝟭 (Endofunctor.Algebra (sigPolyFunctor S)) := by
  refine CategoryTheory.Functor.ext
    (fun P => sigmaAlgToPolyAlg_obj_polyAlgToSigmaAlg_obj S P) (fun P Q g => ?_)
  apply Endofunctor.Algebra.Hom.ext; ext x
  have hP := sigmaAlgToPolyAlg_obj_polyAlgToSigmaAlg_obj S P
  have hQ := sigmaAlgToPolyAlg_obj_polyAlgToSigmaAlg_obj S Q
  change g.f x =
    Endofunctor.Algebra.Hom.f (eqToHom hQ.symm)
      (g.f (Endofunctor.Algebra.Hom.f (eqToHom hP) x))
  rw [polyAlg_eqToHom_apply, polyAlg_eqToHom_apply]; rfl

/-- Strict isomorphism in `Cat` between `SigmaAlg S` and `Endofunctor.Algebra (sigPolyFunctor S)`.
-/
@[simps]
def sigmaAlgCatIsoPolyAlg (S : AlgSignature.{u}) :
    Cat.of (SigmaAlg S) ≅ Cat.of (Endofunctor.Algebra (sigPolyFunctor S)) where
  hom := (sigmaAlgToPolyAlg S).toCatHom
  inv := (polyAlgToSigmaAlg S).toCatHom
  hom_inv_id := Cat.ext (sigmaAlgToPolyAlg_comp_polyAlgToSigmaAlg S)
  inv_hom_id := Cat.ext (polyAlgToSigmaAlg_comp_sigmaAlgToPolyAlg S)

/-- Categorical equivalence `SigmaAlg S ≌ Endofunctor.Algebra (sigPolyFunctor S)`. -/
@[simps!]
def sigmaAlgEquivPolyAlg (S : AlgSignature.{u}) :
    SigmaAlg S ≌ Endofunctor.Algebra (sigPolyFunctor S) where
  functor := sigmaAlgToPolyAlg S
  inverse := polyAlgToSigmaAlg S
  unitIso := NatIso.ofComponents
    (fun A => SigmaAlg.isoMk (A := A) (B := (sigmaAlgToPolyAlg S ⋙ polyAlgToSigmaAlg S).obj A)
      (Iso.refl A.Carrier) (fun _ _ => rfl))
    (fun _ => by ext; rfl)
  counitIso := NatIso.ofComponents
    (fun P => Endofunctor.Algebra.isoMk
      (A₀ := (polyAlgToSigmaAlg S ⋙ sigmaAlgToPolyAlg S).obj P) (A₁ := P)
      (Iso.refl P.a) (by ext p; cases p; rfl))
    (fun _ => by ext; rfl)
  functor_unitIso_comp _ := by ext; rfl

/-- Strict isomorphism in `Cat` between `(syntacticMonad S).Algebra` and
`Endofunctor.Algebra (sigPolyFunctor S)`. -/
def monadAlgCatIsoPolyAlg (S : AlgSignature.{u}) :
    Cat.of ((syntacticMonad S).Algebra) ≅ Cat.of (Endofunctor.Algebra (sigPolyFunctor S)) :=
  monadAlgCatIsoSigmaAlg S ≪≫ sigmaAlgCatIsoPolyAlg S

/-- Categorical equivalence `(syntacticMonad S).Algebra ≌ Endofunctor.Algebra (sigPolyFunctor S)`.
-/
@[simps! functor inverse]
def monadAlgEquivPolyAlg (S : AlgSignature.{u}) :
    (syntacticMonad S).Algebra ≌ Endofunctor.Algebra (sigPolyFunctor S) :=
  (monadAlgEquivSigmaAlg S).trans (sigmaAlgEquivPolyAlg S)

/-- `sigmaAlgToPolyAlg S` commutes with the forgetful functors to `Type u`. -/
@[simp] theorem sigmaAlgToPolyAlg_comp_forget (S : AlgSignature.{u}) :
    sigmaAlgToPolyAlg S ⋙ Endofunctor.Algebra.forget (sigPolyFunctor S) = SigmaAlg.forget S :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by ext; rfl)

/-- `monadAlgEquivPolyAlg S` commutes with the forgetful functors to `Type u`. -/
theorem monadAlgEquivPolyAlg_functor_comp_forget (S : AlgSignature.{u}) :
    (monadAlgEquivPolyAlg S).functor ⋙ Endofunctor.Algebra.forget (sigPolyFunctor S) =
      (syntacticMonad S).forget := by
  change (monadAlgToSigmaAlg S ⋙ sigmaAlgToPolyAlg S) ⋙
    Endofunctor.Algebra.forget (sigPolyFunctor S) = (syntacticMonad S).forget
  rw [CategoryTheory.Functor.assoc, sigmaAlgToPolyAlg_comp_forget, monadAlgToSigmaAlg_comp_forget]

/-- Universal natural transformation `sigPolyFunctor S ⟶ (syntacticMonad S).toFunctor` embedding
depth-one connective tuples `⟨op, xs⟩` as `Formula.app op (Formula.var ∘ xs)`. -/
@[simps]
def sigPolyToSyntactic (S : AlgSignature.{u}) :
    sigPolyFunctor S ⟶ (syntacticMonad S).toFunctor where
  app _ := TypeCat.ofHom (fun p => Formula.app p.1 (fun i => Formula.var (p.2 i)))
  naturality _ _ _ := rfl

/-- Componentwise recursive lift of `α : sigPolyFunctor S ⟶ M.toFunctor` to `Formula S X → M.obj X`.
-/
def syntacticMonadLiftMap {S : AlgSignature.{u}} (M : CategoryTheory.Monad (Type u))
    (α : sigPolyFunctor S ⟶ M.toFunctor) (X : Type u) : Formula S X → M.obj X
  | .var x => M.η.app X x
  | .app op φs =>
      M.μ.app X (α.app (M.obj X) ⟨op, fun i => syntacticMonadLiftMap M α X (φs i)⟩)

/-- Naturality of `syntacticMonadLiftMap` with respect to substitution along `f : X ⟶ Y`. -/
theorem syntacticMonadLiftMap_naturality {S : AlgSignature.{u}}
    (M : CategoryTheory.Monad (Type u)) (α : sigPolyFunctor S ⟶ M.toFunctor)
    {X Y : Type u} (f : X ⟶ Y) (φ : Formula S X) :
    M.map f (syntacticMonadLiftMap M α X φ) = syntacticMonadLiftMap M α Y (φ.substMap f) := by
  induction φ with
  | var x => exact (CategoryTheory.types_congr_hom (M.η.naturality f) x).symm
  | app op φs ih =>
      let u : Fin (S.arity op) → M.obj X := fun i => syntacticMonadLiftMap M α X (φs i)
      have hμ : M.μ.app Y (M.map (M.map f) (α.app (M.obj X) ⟨op, u⟩)) =
          M.map f (M.μ.app X (α.app (M.obj X) ⟨op, u⟩)) :=
        CategoryTheory.types_congr_hom (M.μ.naturality f) (α.app (M.obj X) ⟨op, u⟩)
      have hα : α.app (M.obj Y) ⟨op, fun i => M.map f (u i)⟩ =
          M.map (M.map f) (α.app (M.obj X) ⟨op, u⟩) :=
        CategoryTheory.types_congr_hom (α.naturality (M.map f)) ⟨op, u⟩
      have hih : (⟨op, fun i => M.map f (u i)⟩ : Σ op : S.Op, Fin (S.arity op) → M.obj Y) =
          ⟨op, fun i => syntacticMonadLiftMap M α Y ((φs i).substMap f)⟩ := by
        congr 1; funext i; exact ih i
      exact hμ.symm.trans (congrArg (M.μ.app Y) (hα.symm.trans (congrArg (α.app (M.obj Y)) hih)))

/-- Compatibility of `syntacticMonadLiftMap` with `Formula.flatten` and `M.μ`. -/
theorem syntacticMonadLiftMap_flatten {S : AlgSignature.{u}}
    (M : CategoryTheory.Monad (Type u)) (α : sigPolyFunctor S ⟶ M.toFunctor)
    (X : Type u) (Ψ : Formula S (Formula S X)) :
    syntacticMonadLiftMap M α X Ψ.flatten =
      M.μ.app X (syntacticMonadLiftMap M α (M.obj X)
        (Ψ.substMap (syntacticMonadLiftMap M α X))) := by
  induction Ψ with
  | var φ =>
      exact (CategoryTheory.types_congr_hom (M.left_unit X)
        (syntacticMonadLiftMap M α X φ)).symm
  | app op ψs ih =>
      let g : Fin (S.arity op) → M.obj (M.obj X) :=
        fun i => syntacticMonadLiftMap M α (M.obj X)
          ((ψs i).substMap (syntacticMonadLiftMap M α X))
      have hg : (⟨op, fun i => syntacticMonadLiftMap M α X (ψs i).flatten⟩ :
          Σ op : S.Op, Fin (S.arity op) → M.obj X) = ⟨op, fun i => M.μ.app X (g i)⟩ := by
        congr 1; funext i; exact ih i
      have hα : α.app (M.obj X) ⟨op, fun i => M.μ.app X (g i)⟩ =
          M.map (M.μ.app X) (α.app (M.obj (M.obj X)) ⟨op, g⟩) :=
        CategoryTheory.types_congr_hom (α.naturality (M.μ.app X)) ⟨op, g⟩
      have hassoc : M.μ.app X (M.map (M.μ.app X) (α.app (M.obj (M.obj X)) ⟨op, g⟩)) =
          M.μ.app X (M.μ.app (M.obj X) (α.app (M.obj (M.obj X)) ⟨op, g⟩)) :=
        CategoryTheory.types_congr_hom (M.assoc X) (α.app (M.obj (M.obj X)) ⟨op, g⟩)
      exact (congrArg (fun p => M.μ.app X (α.app (M.obj X) p)) hg).trans
        ((congrArg (M.μ.app X) hα).trans hassoc)

/-- Universal monad morphism `syntacticMonad S ⟶ M` induced by `α : sigPolyFunctor S ⟶ M.toFunctor`.
-/
@[simps!]
def syntacticMonadLift (S : AlgSignature.{u}) (M : CategoryTheory.Monad (Type u))
    (α : sigPolyFunctor S ⟶ M.toFunctor) : syntacticMonad S ⟶ M where
  app X := TypeCat.ofHom (syntacticMonadLiftMap M α X)
  naturality _ _ f := by ext φ; exact (syntacticMonadLiftMap_naturality M α f φ).symm
  app_η _ := rfl
  app_μ X := by ext Ψ; exact syntacticMonadLiftMap_flatten M α X Ψ

/-- Evaluating `syntacticMonadLift` on `Formula.var x` returns `M.η.app X x`. -/
@[simp, grind =] theorem syntacticMonadLift_var (S : AlgSignature.{u})
    (M : CategoryTheory.Monad (Type u)) (α : sigPolyFunctor S ⟶ M.toFunctor) (X : Type u)
    (x : X) : (syntacticMonadLift S M α).app X (Formula.var x) = M.η.app X x := rfl

/-- Evaluating `syntacticMonadLift` on `Formula.app op φs` applies `α` and `M.μ`. -/
@[simp, grind =] theorem syntacticMonadLift_app (S : AlgSignature.{u})
    (M : CategoryTheory.Monad (Type u)) (α : sigPolyFunctor S ⟶ M.toFunctor) (X : Type u)
    (op : S.Op) (φs : Fin (S.arity op) → Formula S X) :
    (syntacticMonadLift S M α).app X (Formula.app op φs) =
      M.μ.app X (α.app (M.obj X)
        ⟨op, fun i => (syntacticMonadLift S M α).app X (φs i)⟩) := rfl

/-- Precomposing `(syntacticMonadLift S M α).toNatTrans` with `sigPolyToSyntactic S` recovers `α`.
-/
@[simp, grind =] theorem sigPolyToSyntactic_comp_lift (S : AlgSignature.{u})
    (M : CategoryTheory.Monad (Type u)) (α : sigPolyFunctor S ⟶ M.toFunctor) :
    sigPolyToSyntactic S ≫ (syntacticMonadLift S M α).toNatTrans = α := by
  ext X p; rcases p with ⟨op, xs⟩
  change M.μ.app X (α.app (M.obj X) ⟨op, fun i => M.η.app X (xs i)⟩) = α.app X ⟨op, xs⟩
  have hα : α.app (M.obj X) ⟨op, fun i => M.η.app X (xs i)⟩ =
      M.map (M.η.app X) (α.app X ⟨op, xs⟩) :=
    CategoryTheory.types_congr_hom (α.naturality (M.η.app X)) ⟨op, xs⟩
  have hru : M.μ.app X (M.map (M.η.app X) (α.app X ⟨op, xs⟩)) = α.app X ⟨op, xs⟩ :=
    CategoryTheory.types_congr_hom (M.right_unit X) (α.app X ⟨op, xs⟩)
  exact (congrArg (M.μ.app X) hα).trans hru

/-- Every monad morphism `θ : syntacticMonad S ⟶ M` equals the lift of its restriction along
`sigPolyToSyntactic S`. -/
@[simp] theorem syntacticMonadLift_comp_sigPolyToSyntactic (S : AlgSignature.{u})
    (M : CategoryTheory.Monad (Type u)) (θ : syntacticMonad S ⟶ M) :
    syntacticMonadLift S M (sigPolyToSyntactic S ≫ θ.toNatTrans) = θ := by
  apply MonadHom.ext; ext X (φ : Formula S X)
  change syntacticMonadLiftMap M (sigPolyToSyntactic S ≫ θ.toNatTrans) X φ = θ.app X φ
  induction φ with
  | var x => exact (CategoryTheory.types_congr_hom (θ.app_η X) x).symm
  | app op φs ih =>
      have hsub : (fun i : Fin (S.arity op) =>
          syntacticMonadLiftMap M (sigPolyToSyntactic S ≫ θ.toNatTrans) X (φs i)) =
          (fun i : Fin (S.arity op) => θ.app X (φs i)) := funext ih
      have h1 : syntacticMonadLiftMap M (sigPolyToSyntactic S ≫ θ.toNatTrans) X
          (Formula.app op φs) =
          M.μ.app X (θ.app (M.obj X) (Formula.app op (fun i => Formula.var (θ.app X (φs i))))) :=
        congrArg
          (fun g : Fin (S.arity op) → M.obj X =>
            M.μ.app X (θ.app (M.obj X) (Formula.app op (fun i => Formula.var (g i))))) hsub
      have hμ : θ.app X (Formula.app op φs) =
          M.μ.app X (θ.app (M.obj X) (Formula.app op (fun i => Formula.var (θ.app X (φs i))))) :=
        CategoryTheory.types_congr_hom (θ.app_μ X)
          (Formula.app op (fun i => Formula.var (φs i)))
      exact h1.trans hμ.symm

/-- Free-monad universal bijection `(syntacticMonad S ⟶ M) ≃ (sigPolyFunctor S ⟶ M.toFunctor)`
for any monad `M` on `Type u`. -/
@[simps]
def syntacticMonadHomEquiv (S : AlgSignature.{u}) (M : CategoryTheory.Monad (Type u)) :
    (syntacticMonad S ⟶ M) ≃ (sigPolyFunctor S ⟶ M.toFunctor) where
  toFun θ := sigPolyToSyntactic S ≫ θ.toNatTrans
  invFun α := syntacticMonadLift S M α
  left_inv θ := syntacticMonadLift_comp_sigPolyToSyntactic S M θ
  right_inv α := sigPolyToSyntactic_comp_lift S M α

/-- Naturality of `syntacticMonadHomEquiv` along monad morphisms `g : M ⟶ N`. -/
theorem syntacticMonadHomEquiv_naturality (S : AlgSignature.{u})
    {M N : CategoryTheory.Monad (Type u)} (θ : syntacticMonad S ⟶ M) (g : M ⟶ N) :
    syntacticMonadHomEquiv S N (θ ≫ g) =
      syntacticMonadHomEquiv S M θ ≫ g.toNatTrans := by ext; rfl

/-! ### 6. Finite Products of `F`, Formula Pairs, Sequents, and Propositional Benchmark -/

/-- Pointwise variable substitution `(φ_1, …, φ_n)^f = (φ_1^f, …, φ_n^f)` on formula `n`-tuples. -/
def tupleSubstMap {S : AlgSignature.{u}} {n : ℕ} {X Y : Type u} (f : X → Y)
    (φs : Fin n → Formula S X) : Fin n → Formula S Y := fun i => (φs i).substMap f

/-- Evaluating `tupleSubstMap f φs` at `i` substitutes `f` into `φs i`. -/
@[simp, grind =] theorem tupleSubstMap_apply {S : AlgSignature.{u}} {n : ℕ} {X Y : Type u}
    (f : X → Y) (φs : Fin n → Formula S X) (i : Fin n) :
    tupleSubstMap f φs i = (φs i).substMap f := rfl

/-- Identity law for `tupleSubstMap`. -/
@[simp, grind =] theorem tupleSubstMap_id {S : AlgSignature.{u}} {n : ℕ} {X : Type u}
    (φs : Fin n → Formula S X) : tupleSubstMap id φs = φs :=
  funext fun i => Formula.substMap_id (φs i)

/-- Composition law for `tupleSubstMap`. -/
@[simp, grind =] theorem tupleSubstMap_comp {S : AlgSignature.{u}} {n : ℕ} {X Y Z : Type u}
    (f : X → Y) (g : Y → Z) (φs : Fin n → Formula S X) :
    tupleSubstMap g (tupleSubstMap f φs) = tupleSubstMap (g ∘ f) φs :=
  funext fun i => Formula.substMap_comp f g (φs i)

/-- The `n`-tuple formula endofunctor `F^n : Type u ⥤ Type u` sending `X` to `Fin n → Formula S X`
with componentwise substitution. -/
@[simps!]
def formulaTupleFunctor (S : AlgSignature.{u}) (n : ℕ) : Type u ⥤ Type u where
  obj X := Fin n → Formula S X
  map f := TypeCat.ofHom (tupleSubstMap f)
  map_id _ := by ext φs i; exact Formula.substMap_id (φs i)
  map_comp f g := by ext φs i; exact (Formula.substMap_comp f g (φs i)).symm

/-- Product fan exhibiting `formulaTupleFunctor S n` with coordinate projections to
`(syntacticMonad S).toFunctor`. -/
@[simps!]
def formulaTupleFan (S : AlgSignature.{u}) (n : ℕ) :
    Limits.Fan (fun _ : Fin n => (syntacticMonad S).toFunctor) :=
  Limits.Fan.mk (formulaTupleFunctor S n) (fun i =>
    { app := fun X => TypeCat.ofHom (fun φs : Fin n → Formula S X => φs i)
      naturality := fun _ _ _ => rfl })

/-- `formulaTupleFan S n` is a limit fan in `Type u ⥤ Type u`, exhibiting `formulaTupleFunctor S n`
as the `n`-fold categorical product `F^n` of `(syntacticMonad S).toFunctor`. -/
def formulaTupleFanIsLimit (S : AlgSignature.{u}) (n : ℕ) :
    Limits.IsLimit (formulaTupleFan S n) :=
  Limits.Fan.IsLimit.mk (formulaTupleFan S n)
    (fun s =>
      { app := fun X => TypeCat.ofHom (fun z =>
          (fun i : Fin n => (s.proj i).app X z : Fin n → Formula S X))
        naturality := fun _ _ f => by
          ext z; funext (i : Fin n)
          exact CategoryTheory.types_congr_hom ((s.proj i).naturality f) z })
    (fun _ _ => by ext _ _; rfl)
    (fun s m hm => by
      ext X z; funext (i : Fin n)
      exact CategoryTheory.types_congr_hom (NatTrans.congr_app (hm i) X) z)

/-- Canonical natural isomorphism between `formulaTupleFunctor S n` and
`∏ᶜ (fun _ : Fin n => (syntacticMonad S).toFunctor)`. -/
noncomputable def formulaTupleIsoPiObj (S : AlgSignature.{u}) (n : ℕ)
    [Limits.HasProduct (fun _ : Fin n => (syntacticMonad S).toFunctor)] :
    formulaTupleFunctor S n ≅ ∏ᶜ (fun _ : Fin n => (syntacticMonad S).toFunctor) :=
  Limits.IsLimit.conePointUniqueUpToIso (formulaTupleFanIsLimit S n) (Limits.limit.isLimit _)

/-- The formula-pair (equation) endofunctor `Eq = F × F : Type u ⥤ Type u` sending `X` to
`Formula S X × Formula S X` with componentwise substitution. -/
@[simps!]
def eqFunctor (S : AlgSignature.{u}) : Type u ⥤ Type u where
  obj X := Formula S X × Formula S X
  map f := TypeCat.ofHom (fun p => (p.1.substMap f, p.2.substMap f))
  map_id _ := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨φ, ψ⟩
    exact Prod.ext (Formula.substMap_id φ) (Formula.substMap_id ψ)
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨φ, ψ⟩
    exact Prod.ext (Formula.substMap_types_comp f g φ) (Formula.substMap_types_comp f g ψ)

/-- First projection natural transformation `eqFunctor S ⟶ (syntacticMonad S).toFunctor`. -/
@[simps]
def eqFunctorFst (S : AlgSignature.{u}) : eqFunctor S ⟶ (syntacticMonad S).toFunctor where
  app X := TypeCat.ofHom (@Prod.fst (Formula S X) (Formula S X))
  naturality _ _ _ := rfl

/-- Second projection natural transformation `eqFunctor S ⟶ (syntacticMonad S).toFunctor`. -/
@[simps]
def eqFunctorSnd (S : AlgSignature.{u}) : eqFunctor S ⟶ (syntacticMonad S).toFunctor where
  app X := TypeCat.ofHom (@Prod.snd (Formula S X) (Formula S X))
  naturality _ _ _ := rfl

/-- Binary product fan exhibiting `eqFunctor S` as `F × F` in `Type u ⥤ Type u`. -/
@[simps!]
def eqBinaryFan (S : AlgSignature.{u}) :
    Limits.BinaryFan (syntacticMonad S).toFunctor (syntacticMonad S).toFunctor :=
  Limits.BinaryFan.mk (eqFunctorFst S) (eqFunctorSnd S)

/-- `eqBinaryFan S` is a binary product limit cone in `Type u ⥤ Type u`. -/
def eqBinaryFanIsLimit (S : AlgSignature.{u}) :
    Limits.IsLimit (eqBinaryFan S) :=
  Limits.BinaryFan.IsLimit.mk (eqBinaryFan S)
    (fun fst snd =>
      { app := fun X => TypeCat.ofHom (fun z =>
          ((fst.app X z, snd.app X z) : Formula S X × Formula S X))
        naturality := fun _ _ f => by
          ext z
          exact Prod.ext (CategoryTheory.types_congr_hom (fst.naturality f) z)
            (CategoryTheory.types_congr_hom (snd.naturality f) z) })
    (fun _ _ => by ext _ _; rfl) (fun _ _ => by ext _ _; rfl)
    (fun _ _ _ h1 h2 => by
      ext X z
      exact Prod.ext (CategoryTheory.types_congr_hom (NatTrans.congr_app h1 X) z)
        (CategoryTheory.types_congr_hom (NatTrans.congr_app h2 X) z))

/-- Canonical natural isomorphism between `eqFunctor S` and
`(syntacticMonad S).toFunctor ⨯ (syntacticMonad S).toFunctor`. -/
noncomputable def eqFunctorIsoProd (S : AlgSignature.{u})
    [Limits.HasBinaryProduct (syntacticMonad S).toFunctor (syntacticMonad S).toFunctor] :
    eqFunctor S ≅ (syntacticMonad S).toFunctor ⨯ (syntacticMonad S).toFunctor :=
  Limits.IsLimit.conePointUniqueUpToIso (eqBinaryFanIsLimit S) (Limits.limit.isLimit _)

/-- The `(n, m)`-sequent endofunctor `Seq_{n,m} : Type u ⥤ Type u` sending `X` to
`(Fin n → Formula S X) × (Fin m → Formula S X)` with componentwise substitution. -/
@[simps!]
def sequentFunctor (S : AlgSignature.{u}) (n m : ℕ) : Type u ⥤ Type u where
  obj X := (Fin n → Formula S X) × (Fin m → Formula S X)
  map f := TypeCat.ofHom (fun s => (tupleSubstMap f s.1, tupleSubstMap f s.2))
  map_id _ := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨u, v⟩
    exact Prod.ext (tupleSubstMap_id u) (tupleSubstMap_id v)
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨u, v⟩
    exact Prod.ext (tupleSubstMap_comp f g u).symm (tupleSubstMap_comp f g v).symm

/-- First projection natural transformation `sequentFunctor S n m ⟶ formulaTupleFunctor S n`. -/
@[simps]
def sequentFunctorFst (S : AlgSignature.{u}) (n m : ℕ) :
    sequentFunctor S n m ⟶ formulaTupleFunctor S n where
  app X := TypeCat.ofHom (@Prod.fst (Fin n → Formula S X) (Fin m → Formula S X))
  naturality _ _ _ := rfl

/-- Second projection natural transformation `sequentFunctor S n m ⟶ formulaTupleFunctor S m`. -/
@[simps]
def sequentFunctorSnd (S : AlgSignature.{u}) (n m : ℕ) :
    sequentFunctor S n m ⟶ formulaTupleFunctor S m where
  app X := TypeCat.ofHom (@Prod.snd (Fin n → Formula S X) (Fin m → Formula S X))
  naturality _ _ _ := rfl

/-- Binary product fan exhibiting `sequentFunctor S n m` as the categorical product of
`formulaTupleFunctor S n` and `formulaTupleFunctor S m`. -/
@[simps!]
def sequentBinaryFan (S : AlgSignature.{u}) (n m : ℕ) :
    Limits.BinaryFan (formulaTupleFunctor S n) (formulaTupleFunctor S m) :=
  Limits.BinaryFan.mk (sequentFunctorFst S n m) (sequentFunctorSnd S n m)

/-- `sequentBinaryFan S n m` is a binary product limit cone in `Type u ⥤ Type u`. -/
def sequentBinaryFanIsLimit (S : AlgSignature.{u}) (n m : ℕ) :
    Limits.IsLimit (sequentBinaryFan S n m) :=
  Limits.BinaryFan.IsLimit.mk (sequentBinaryFan S n m)
    (fun fst snd =>
      { app := fun X => TypeCat.ofHom (fun z =>
          ((fst.app X z, snd.app X z) : (Fin n → Formula S X) × (Fin m → Formula S X)))
        naturality := fun _ _ f => by
          ext z
          exact Prod.ext (CategoryTheory.types_congr_hom (fst.naturality f) z)
            (CategoryTheory.types_congr_hom (snd.naturality f) z) })
    (fun _ _ => by ext _ _; rfl) (fun _ _ => by ext _ _; rfl)
    (fun _ _ _ h1 h2 => by
      ext X z
      exact Prod.ext (CategoryTheory.types_congr_hom (NatTrans.congr_app h1 X) z)
        (CategoryTheory.types_congr_hom (NatTrans.congr_app h2 X) z))

/-- Natural isomorphism `Seq_{n,m} ≅ F^{n+m}` identifying `(n, m)`-sequents with `(n + m)`-tuples
of formulas via `Fin.append`. -/
@[simps!]
def sequentFunctorIsoTuple (S : AlgSignature.{u}) (n m : ℕ) :
    sequentFunctor S n m ≅ formulaTupleFunctor S (n + m) :=
  NatIso.ofComponents
    (fun X =>
      ({ toFun := fun s : (Fin n → Formula S X) × (Fin m → Formula S X) => Fin.append s.1 s.2
         invFun := fun t : Fin (n + m) → Formula S X =>
           (fun i => t (Fin.castAdd m i), fun j => t (Fin.natAdd n j))
         left_inv := fun ⟨u, v⟩ =>
           Prod.ext (funext (Fin.append_left u v)) (funext (Fin.append_right u v))
         right_inv := fun t => funext fun k =>
           Fin.addCases
             (fun i => Fin.append_left (fun i' => t (Fin.castAdd m i'))
               (fun j' => t (Fin.natAdd n j')) i)
             (fun j => Fin.append_right (fun i' => t (Fin.castAdd m i'))
               (fun j' => t (Fin.natAdd n j')) j) k } :
        (sequentFunctor S n m).obj X ≃ (formulaTupleFunctor S (n + m)).obj X).toIso)
    (fun {_ _} f => by
      ext s; funext (k : Fin (n + m))
      change (Fin.append (tupleSubstMap f s.1) (tupleSubstMap f s.2)) k =
        tupleSubstMap f (Fin.append s.1 s.2) k
      dsimp [tupleSubstMap]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
        simp [Fin.append_left, Fin.append_right])

/-- Natural isomorphism identifying `(0, 1)`-sequents with `(syntacticMonad S).toFunctor`. -/
@[simps!]
def sequentZeroOneIso (S : AlgSignature.{u}) :
    sequentFunctor S 0 1 ≅ (syntacticMonad S).toFunctor :=
  NatIso.ofComponents
    (fun X =>
      ({ toFun := fun s : (Fin 0 → Formula S X) × (Fin 1 → Formula S X) => s.2 0
         invFun := fun φ : Formula S X => (Fin.elim0, fun _ => φ)
         left_inv := fun ⟨_, _⟩ =>
           Prod.ext (funext fun i => Fin.elim0 i) (funext fun j => by fin_cases j; rfl)
         right_inv := fun _ => rfl } :
        (sequentFunctor S 0 1).obj X ≃ (syntacticMonad S).obj X).toIso)
    (fun _ => rfl)

/-- Natural isomorphism identifying `(1, 1)`-sequents with `eqFunctor S`. -/
@[simps!]
def sequentOneOneIso (S : AlgSignature.{u}) :
    sequentFunctor S 1 1 ≅ eqFunctor S :=
  NatIso.ofComponents
    (fun X =>
      ({ toFun := fun s : (Fin 1 → Formula S X) × (Fin 1 → Formula S X) => (s.1 0, s.2 0)
         invFun := fun p : Formula S X × Formula S X => (fun _ => p.1, fun _ => p.2)
         left_inv := fun ⟨_, _⟩ => Prod.ext
           (funext fun i => by fin_cases i; rfl) (funext fun j => by fin_cases j; rfl)
         right_inv := fun ⟨_, _⟩ => rfl } :
        (sequentFunctor S 1 1).obj X ≃ (eqFunctor S).obj X).toIso)
    (fun _ => rfl)

/-- Connectives of propositional logic: constants `⊥`, `⊤` (arity 0), negation `¬` (arity 1), and
binary connectives `∧`, `∨`, `→` (arity 2). -/
inductive PropOp : Type
  | bot | top | neg | conj | disj | imp
  deriving DecidableEq, Repr

/-- Arity of each standard propositional connective in `PropOp`. -/
def PropOp.arity : PropOp → ℕ
  | .bot | .top => 0
  | .neg => 1
  | .conj | .disj | .imp => 2

/-- Standard truth-table Boolean interpretation of each connective in `PropOp`. -/
def PropOp.evalBool : ∀ op : PropOp, (Fin op.arity → Bool) → Bool
  | .bot, _ => false
  | .top, _ => true
  | .neg, xs => !(xs ⟨0, Nat.zero_lt_one⟩)
  | .conj, xs => xs ⟨0, by decide⟩ && xs ⟨1, by decide⟩
  | .disj, xs => xs ⟨0, by decide⟩ || xs ⟨1, by decide⟩
  | .imp, xs => !(xs ⟨0, by decide⟩) || xs ⟨1, by decide⟩

/-- Standard algebraic signature `propSignature : AlgSignature.{0}` of propositional logic. -/
def propSignature : AlgSignature.{0} where
  Op := PropOp
  arity := PropOp.arity

/-- Propositional constant `⊥` in `Formula propSignature X`. -/
def propBot (X : Type) : Formula propSignature X := Formula.app .bot Fin.elim0
/-- Propositional constant `⊤` in `Formula propSignature X`. -/
def propTop (X : Type) : Formula propSignature X := Formula.app .top Fin.elim0
/-- Propositional negation `¬φ` in `Formula propSignature X`. -/
def propNeg {X : Type} (φ : Formula propSignature X) : Formula propSignature X :=
  Formula.app .neg (fun _ => φ)
/-- Propositional conjunction `φ ∧ ψ` in `Formula propSignature X`. -/
def propConj {X : Type} (φ ψ : Formula propSignature X) : Formula propSignature X :=
  Formula.app .conj (fun i => if i.1 = 0 then φ else ψ)
/-- Propositional disjunction `φ ∨ ψ` in `Formula propSignature X`. -/
def propDisj {X : Type} (φ ψ : Formula propSignature X) : Formula propSignature X :=
  Formula.app .disj (fun i => if i.1 = 0 then φ else ψ)
/-- Propositional implication `φ → ψ` in `Formula propSignature X`. -/
def propImp {X : Type} (φ ψ : Formula propSignature X) : Formula propSignature X :=
  Formula.app .imp (fun i => if i.1 = 0 then φ else ψ)

/-- For every variable type `X`, `Formula propSignature X` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialFormulaPropSignature (X : Type) :
    Nontrivial (Formula propSignature X) := ⟨⟨propBot X, propTop X, fun h => by cases h⟩⟩

/-- Explicit non-degeneracy witness for `Formula propSignature Bool`. -/
theorem formula_propSignature_bool_nontrivial :
    (Formula.var true : Formula propSignature Bool) ≠ Formula.var false :=
  fun h => Bool.noConfusion (Formula.var_injective h)

/-- Standard two-valued truth-table `propSignature`-algebra on `Bool`. -/
def boolPropAlg : SigmaAlg propSignature where
  Carrier := Bool
  interp := PropOp.evalBool

/-- Carrier of `boolPropAlg` is `Bool`. -/
@[simp, grind =] theorem boolPropAlg_carrier : boolPropAlg.Carrier = Bool := rfl
/-- `boolPropAlg` evaluates `⊥` to `false`. -/
@[simp, grind =] theorem boolPropAlg_evalWith_bot {X : Type} (v : X → Bool) :
    boolPropAlg.evalWith v (propBot X) = false := rfl
/-- `boolPropAlg` evaluates `⊤` to `true`. -/
@[simp, grind =] theorem boolPropAlg_evalWith_top {X : Type} (v : X → Bool) :
    boolPropAlg.evalWith v (propTop X) = true := rfl
/-- `boolPropAlg` evaluates `¬φ` via Boolean negation `!`. -/
@[simp, grind =] theorem boolPropAlg_evalWith_neg {X : Type} (v : X → Bool)
    (φ : Formula propSignature X) :
    boolPropAlg.evalWith v (propNeg φ) = !(boolPropAlg.evalWith v φ) := rfl
/-- `boolPropAlg` evaluates `φ ∧ ψ` via Boolean `&&`. -/
@[simp, grind =] theorem boolPropAlg_evalWith_conj {X : Type} (v : X → Bool)
    (φ ψ : Formula propSignature X) :
    boolPropAlg.evalWith v (propConj φ ψ) =
      (boolPropAlg.evalWith v φ && boolPropAlg.evalWith v ψ) := rfl
/-- `boolPropAlg` evaluates `φ ∨ ψ` via Boolean `||`. -/
@[simp, grind =] theorem boolPropAlg_evalWith_disj {X : Type} (v : X → Bool)
    (φ ψ : Formula propSignature X) :
    boolPropAlg.evalWith v (propDisj φ ψ) =
      (boolPropAlg.evalWith v φ || boolPropAlg.evalWith v ψ) := rfl
/-- `boolPropAlg` evaluates `φ → ψ` via `!(v φ) || (v ψ)`. -/
@[simp, grind =] theorem boolPropAlg_evalWith_imp {X : Type} (v : X → Bool)
    (φ ψ : Formula propSignature X) :
    boolPropAlg.evalWith v (propImp φ ψ) =
      (!(boolPropAlg.evalWith v φ) || boolPropAlg.evalWith v ψ) := rfl

end Papers.arxiv_2109_04291

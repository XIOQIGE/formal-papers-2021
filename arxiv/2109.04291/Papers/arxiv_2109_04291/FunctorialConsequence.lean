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

public import Mathlib.CategoryTheory.Yoneda
public import Papers.arxiv_2109_04291.SupLattice
public import Papers.arxiv_2109_04291.SyntacticMonad

/-!
# Functorial Consequence Relations and Suplattice Functor Quotients

This module formalizes the second half of Section 3 ("Abstract Consequence Relations and
Suplattices", lines 325–524 of `algebraisation.tex`) of Lingyuan Ye, *Syntax and Consequence
Relations — A Categorical Perspective* (`arXiv:2109.04291`), under standard Lean axioms.

To study structural consequence relations (invariance under uniform variable substitution) across
all variable contexts simultaneously, consequence relations are lifted from an isolated suplattice
to functors `𝒜 : Type u ⥤ SupLat.{u}`:

1. **Suplattice-valued functors and internal posets in `Type u ⥤ Type u`**: The underlying
   `Type u`-valued functor `underlyingSetFunctor 𝒜 = 𝒜 ⋙ forgetSupLat`, categorical binary
   products `diagProdFunctor C` and internal binary relations `InternalBinRel C` as monomorphic
   subfunctors of `C × C`, the equivalence between categorical internal relation properties
   (reflexivity, symmetry, antisymmetry, asymmetry, transitivity, preorder, partial order) and
   componentwise relation properties, and the canonical internal partial orders `internalLE 𝒜`
   (`≼`) and `internalGE 𝒜` (`≽`).
2. **Power-formula functors and inverse substitution**: The composite functors
   `powerFormulaFunctor S = syntacticFunctor S ⋙ freeSupLat`, `powerEqFunctor S`,
   `powerTupleFunctor S n`, and `powerSequentFunctor S n m`, explicit formulas for direct-image
   substitution `Φ ↦ substSet f Φ` and right-adjoint inverse substitution
   `Ψ ↦ ⋃₀ {Φ | substSet f Φ ⊆ Ψ} = Formula.substMap f ⁻¹' Ψ`, and the empty-signature trivial
   language isomorphism `powerFormulaFunctor emptyAlgSignature ≅ freeSupLat`.
3. **Functorial surjections, injections, quotients, and structural consequence relations**:
   Componentwise surjections `IsFuncSurjection` and injections `IsFuncInjection` in
   `Type u ⥤ SupLat.{u}` and their exact equivalence with categorical epimorphisms and
   monomorphisms (`isFuncSurjection_iff_epi`, `isFuncInjection_iff_mono`), isomorphism classes of
   surjections `FuncQuotient 𝒜`, and `StructuralConsequenceRel 𝒜` together with its subfunctor
   characterization as an internal preorder extending `internalGE 𝒜`.
4. **Closure under inverse substitution and the functorial quotient bijection**: Preservation of
   closed theories along right-adjoint inverse substitution `f_*`, construction of the closed-theory
   quotient functor `closedTheoriesFunctor C` and canonical surjection `closedTheoriesNatTrans C`,
   and the mutually inverse bijection `structuralConsequenceRelEquivFuncQuotient :
   StructuralConsequenceRel 𝒜 ≃ FuncQuotient 𝒜`.
5. **Adjoining generalized elements, Yoneda axiom schemes, and propositional benchmarks**:
   Extension `StructuralConsequenceRel.adjoinGenElem` of a structural consequence relation along a
   generalized element `a : p ⟶ underlyingSetFunctor 𝒜`, specialization via the Yoneda bijection
   to representable axiom schemes `StructuralConsequenceRel.adjoinAxiomScheme`, and a concrete
   strict chain of structural consequence relations on `powerFormulaFunctor propSignature`.

## Main declarations

- `Papers.arxiv_2109_04291.underlyingSetFunctor`, `Papers.arxiv_2109_04291.diagProdFunctor`,
  `Papers.arxiv_2109_04291.InternalBinRel`, `Papers.arxiv_2109_04291.internalLE`,
  `Papers.arxiv_2109_04291.internalGE`
- `Papers.arxiv_2109_04291.powerFormulaFunctor`, `Papers.arxiv_2109_04291.powerEqFunctor`,
  `Papers.arxiv_2109_04291.powerSequentFunctor`,
  `Papers.arxiv_2109_04291.powerFormula_homRightAdj_eq_sUnion`,
  `Papers.arxiv_2109_04291.powerFormula_homRightAdj_apply`,
  `Papers.arxiv_2109_04291.emptyAlgSignature`,
  `Papers.arxiv_2109_04291.powerFormulaEmptyIsoFreeSupLat`
- `Papers.arxiv_2109_04291.IsFuncSurjection`, `Papers.arxiv_2109_04291.IsFuncInjection`,
  `Papers.arxiv_2109_04291.isFuncSurjection_iff_epi`,
  `Papers.arxiv_2109_04291.isFuncInjection_iff_mono`,
  `Papers.arxiv_2109_04291.FuncQuotient`,
  `Papers.arxiv_2109_04291.StructuralConsequenceRel`
- `Papers.arxiv_2109_04291.StructuralConsequenceRel.isClosed_homRightAdj`,
  `Papers.arxiv_2109_04291.closedTheoriesFunctor`,
  `Papers.arxiv_2109_04291.closedTheoriesNatTrans`,
  `Papers.arxiv_2109_04291.surjectionNatIsoClosedTheories`,
  `Papers.arxiv_2109_04291.structuralConsequenceRelEquivFuncQuotient`
- `Papers.arxiv_2109_04291.StructuralConsequenceRel.adjoinGenElem`,
  `Papers.arxiv_2109_04291.yonedaGenElemEquiv`,
  `Papers.arxiv_2109_04291.StructuralConsequenceRel.adjoinAxiomScheme`,
  `Papers.arxiv_2109_04291.propAxiomScheme_strict_chain`

## Source correspondence

- Section 3 (`sec:acrsup`, `algebraisation.tex` lines 325–366): `underlyingSetFunctor`,
  `underlyingNatTrans`, `diagProdFunctor`, `diagProdBinaryFanIsLimit`, `InternalBinRel`,
  `InternalBinRel.instMonoInclusion`, `InternalBinRel.isInternalRefl_iff`,
  `InternalBinRel.isInternalSymm_iff`, `InternalBinRel.isInternalAntisymm_iff`,
  `InternalBinRel.isInternalAsymm_iff`, `InternalBinRel.isInternalTrans_iff`,
  `InternalBinRel.isInternalPreorder_iff`, `InternalBinRel.isInternalPartialOrder_iff`,
  `internalLE`, `internalGE`.
- Power-formula functor and trivial language (lines 367–379): `powerFormulaFunctor`,
  `powerEqFunctor`, `powerTupleFunctor`, `powerSequentFunctor`, `powerFormulaFunctor_map_apply`,
  `powerFormula_homRightAdj_eq_sUnion`, `powerFormula_homRightAdj_apply` (in line 376 the display
  omits `\bigcup` from the general right-adjoint join formula `f_*(y) = \bigvee \{x \mid f^*(x) \le
  y\}` on line 193; both the set union `⋃₀ {Φ | substSet f Φ ⊆ Ψ}` and its simplified preimage form
  `Formula.substMap f ⁻¹' Ψ` are proved), `emptyAlgSignature`, `syntacticFunctorEmptyIsoId`,
  `powerFormulaEmptyIsoFreeSupLat`.
- Functorial quotients and structural consequence relations (lines 380–400): `IsFuncSurjection`,
  `IsFuncInjection`, `isFuncSurjection_iff_epi`, `isFuncInjection_iff_mono`, `FuncSurjOut`,
  `FuncQuotient`, `StructuralConsequenceRel`, `StructuralConsequenceRel.toInternalBinRel`,
  `StructuralConsequenceRel.substSet_entails` (with target subscript `Y` as in line 435).
- Lemma 3.4 (`lem:closeinversesubst`, lines 406–424):
  `StructuralConsequenceRel.isClosed_homRightAdj`,
  `StructuralConsequenceRel.homRightAdj_eq_sSup_of_eq_sSup`.
- Proposition 3.5 (`prop:funcbij`, lines 427–496): `StructuralConsequenceRel.ofNatTrans`,
  `FuncQuotient.toStructuralConsequenceRel`, `closedTheoriesFunctor`, `closedTheoriesNatTrans`,
  `surjectionNatIsoClosedTheories`, `structuralConsequenceRelEquivFuncQuotient`.
- Example 3.6 (`exp:openquotient`, lines 498–520): `StructuralConsequenceRel.adjoinGenElem`,
  `yonedaGenElem`, `yonedaGenElemEquiv`, `StructuralConsequenceRel.adjoinAxiomScheme`,
  `StructuralConsequenceRel.adjoinAxiomScheme_entails_iff` (formalizing the well-typed context `Y`
  for the subscript typo in line 518 where `x, y \in A(Y)` and `\sigma : X \to Y`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04291

open CategoryTheory Order Function Set

universe u

/-! ### Part 1: Functors `Type u ⥤ SupLat.{u}` and Internal Posets in `Type u ⥤ Type u` -/

/-- Underlying `Type u`-valued functor `A = 𝒜 ⋙ forgetSupLat` of `𝒜 : Type u ⥤ SupLat.{u}`. -/
def underlyingSetFunctor (𝒜 : Type u ⥤ SupLat.{u}) : Type u ⥤ Type u :=
  𝒜 ⋙ forgetSupLat.{u}

/-- Definitional unfolding of `underlyingSetFunctor`. -/
theorem underlyingSetFunctor_def (𝒜 : Type u ⥤ SupLat.{u}) :
    underlyingSetFunctor 𝒜 = 𝒜 ⋙ forgetSupLat.{u} := rfl

/-- Object action of `underlyingSetFunctor 𝒜` returns `(𝒜.obj X).carrier`. -/
@[simp, grind =] theorem underlyingSetFunctor_obj (𝒜 : Type u ⥤ SupLat.{u}) (X : Type u) :
    (underlyingSetFunctor 𝒜).obj X = (𝒜.obj X).carrier := rfl

/-- Morphism action of `underlyingSetFunctor 𝒜` evaluates `𝒜.map f`. -/
@[simp, grind =] theorem underlyingSetFunctor_map_apply (𝒜 : Type u ⥤ SupLat.{u}) {X Y : Type u}
    (f : X ⟶ Y) (x : (𝒜.obj X).carrier) :
    (dsimp% (underlyingSetFunctor 𝒜).map f x) = (𝒜.map f) x := rfl

/-- Underlying natural transformation `underlyingSetFunctor 𝒜 ⟶ underlyingSetFunctor ℬ` induced
by a morphism `q : 𝒜 ⟶ ℬ` in `Type u ⥤ SupLat.{u}`. -/
def underlyingNatTrans {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ) :
    underlyingSetFunctor 𝒜 ⟶ underlyingSetFunctor ℬ :=
  Functor.whiskerRight q forgetSupLat.{u}

/-- Evaluating `underlyingNatTrans q` at `X` and `x` applies `q.app X`. -/
@[simp, grind =] theorem underlyingNatTrans_app_apply {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ)
    (X : Type u) (x : (𝒜.obj X).carrier) :
    (dsimp% (underlyingNatTrans q).app X x) = q.app X x := rfl

/-- Pointwise naturality `(ℬ.map f) (q.app X x) = q.app Y ((𝒜.map f) x)` in
`Type u ⥤ SupLat.{u}`. -/
theorem natTrans_map_app_apply {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ)
    {X Y : Type u} (f : X ⟶ Y) (x : 𝒜.obj X) :
    (ℬ.map f) (q.app X x) = q.app Y ((𝒜.map f) x) :=
  (ConcreteCategory.congr_hom (q.naturality f) x).symm

/-- Componentwise Galois connection `q.app X ⊣ SupLat.homRightAdj (q.app X)` (`q_X^* ⊣ q_{X,*}`). -/
theorem galoisConnection_app_homRightAdj {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ) (X : Type u) :
    GaloisConnection (q.app X) (SupLat.homRightAdj (q.app X)) :=
  SupLat.galoisConnection_homRightAdj (q.app X)

/-- Cartesian square endofunctor `C × C : Type u ⥤ Type u` sending `X` to `C.obj X × C.obj X`. -/
@[simps]
def diagProdFunctor (C : Type u ⥤ Type u) : Type u ⥤ Type u where
  obj X := C.obj X × C.obj X
  map f := TypeCat.ofHom (fun p => (C.map f p.1, C.map f p.2))
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨x, y⟩
    exact Prod.ext (CategoryTheory.types_congr_hom (C.map_id X) x)
      (CategoryTheory.types_congr_hom (C.map_id X) y)
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨x, y⟩
    exact Prod.ext (CategoryTheory.types_congr_hom (C.map_comp f g) x)
      (CategoryTheory.types_congr_hom (C.map_comp f g) y)

/-- First projection natural transformation `diagProdFunctor C ⟶ C`. -/
@[simps]
def diagProdFst (C : Type u ⥤ Type u) : diagProdFunctor C ⟶ C where
  app X := TypeCat.ofHom (@Prod.fst (C.obj X) (C.obj X))

/-- Second projection natural transformation `diagProdFunctor C ⟶ C`. -/
@[simps]
def diagProdSnd (C : Type u ⥤ Type u) : diagProdFunctor C ⟶ C where
  app X := TypeCat.ofHom (@Prod.snd (C.obj X) (C.obj X))

/-- Diagonal natural transformation `Δ : C ⟶ diagProdFunctor C` sending `x` to `(x, x)`. -/
@[simps]
def diagNatTrans (C : Type u ⥤ Type u) : C ⟶ diagProdFunctor C where
  app _ := TypeCat.ofHom (fun x => (x, x))

/-- Symmetry twist natural transformation `diagProdFunctor C ⟶ diagProdFunctor C`. -/
@[simps]
def swapNatTrans (C : Type u ⥤ Type u) : diagProdFunctor C ⟶ diagProdFunctor C where
  app _ := TypeCat.ofHom Prod.swap

/-- Binary product fan exhibiting `diagProdFunctor C` with its two projections to `C`. -/
@[simps!]
def diagProdBinaryFan (C : Type u ⥤ Type u) : Limits.BinaryFan C C :=
  Limits.BinaryFan.mk (diagProdFst C) (diagProdSnd C)

/-- `diagProdBinaryFan C` is a limit cone exhibiting `diagProdFunctor C` as `C ⨯ C`. -/
def diagProdBinaryFanIsLimit (C : Type u ⥤ Type u) : Limits.IsLimit (diagProdBinaryFan C) :=
  Limits.BinaryFan.IsLimit.mk (diagProdBinaryFan C)
    (fun fst snd =>
      { app := fun X => TypeCat.ofHom (fun z => ((fst.app X z, snd.app X z) : C.obj X × C.obj X))
        naturality := fun _ _ f => by
          apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z
          exact Prod.ext (CategoryTheory.types_congr_hom (fst.naturality f) z)
            (CategoryTheory.types_congr_hom (snd.naturality f) z) })
    (fun _ _ => by ext _ _; rfl) (fun _ _ => by ext _ _; rfl)
    (fun _ _ _ h1 h2 => by
      apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z
      exact Prod.ext (CategoryTheory.types_congr_hom (NatTrans.congr_app h1 X) z)
        (CategoryTheory.types_congr_hom (NatTrans.congr_app h2 X) z))

/-- An internal binary relation `R ↪ C × C` on `C : Type u ⥤ Type u`: a family of binary relations
`rel X` on `C.obj X` preserved functorially along every map `f : X ⟶ Y`. -/
@[ext]
structure InternalBinRel (C : Type u ⥤ Type u) : Type (u + 1) where
  /-- Componentwise binary relation `R_X` on `C.obj X`. -/
  rel : ∀ X : Type u, C.obj X → C.obj X → Prop
  /-- Functorial invariance of `rel` along morphisms `f : X ⟶ Y` in `Type u`. -/
  map_rel : ∀ {X Y : Type u} (f : X ⟶ Y) {x y : C.obj X},
    rel X x y → rel Y (C.map f x) (C.map f y)

namespace InternalBinRel

/-- Complete lattice on `InternalBinRel C`, ordered by subobject inclusion over `C × C`. -/
instance instCompleteLattice (C : Type u ⥤ Type u) : CompleteLattice (InternalBinRel C) where
  le R₁ R₂ := ∀ (X : Type u) (x y : C.obj X), R₁.rel X x y → R₂.rel X x y
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h₁ h₂ X x y h := h₂ X x y (h₁ X x y h)
  le_antisymm _ _ h₁ h₂ := by ext X x y; exact ⟨h₁ X x y, h₂ X x y⟩
  sup R₁ R₂ :=
    { rel := fun X x y => R₁.rel X x y ∨ R₂.rel X x y
      map_rel := fun {_ _} f {_ _} h => h.elim (fun h₁ => Or.inl (R₁.map_rel f h₁))
        (fun h₂ => Or.inr (R₂.map_rel f h₂)) }
  le_sup_left _ _ _ _ _ h := Or.inl h
  le_sup_right _ _ _ _ _ h := Or.inr h
  sup_le _ _ _ h₁ h₂ X x y h := h.elim (h₁ X x y) (h₂ X x y)
  inf R₁ R₂ :=
    { rel := fun X x y => R₁.rel X x y ∧ R₂.rel X x y
      map_rel := fun {_ _} f {_ _} h => ⟨R₁.map_rel f h.1, R₂.map_rel f h.2⟩ }
  inf_le_left _ _ _ _ _ h := h.1
  inf_le_right _ _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ X x y h := ⟨h₁ X x y h, h₂ X x y h⟩
  sSup S :=
    { rel := fun X x y => ∃ R ∈ S, R.rel X x y
      map_rel := fun {_ _} f {_ _} h => by
        rcases h with ⟨R, hRS, hR⟩; exact ⟨R, hRS, R.map_rel f hR⟩ }
  isLUB_sSup _ :=
    ⟨fun R hRS _ _ _ h => ⟨R, hRS, h⟩,
     fun _ hB X x y h => by rcases h with ⟨R, hRS, hR⟩; exact hB hRS X x y hR⟩
  sInf S :=
    { rel := fun X x y => ∀ R ∈ S, R.rel X x y
      map_rel := fun {_ _} f {_ _} h R hRS => R.map_rel f (h R hRS) }
  isGLB_sInf _ :=
    ⟨fun R hRS _ _ _ h => h R hRS, fun _ hB _ _ _ h R hRS => hB hRS _ _ _ h⟩
  top := { rel := fun _ _ _ => True, map_rel := fun {_ _} _ {_ _} _ => trivial }
  le_top _ _ _ _ _ := trivial
  bot := { rel := fun _ _ _ => False, map_rel := fun {_ _} _ {_ _} h => h.elim }
  bot_le _ _ _ _ h := h.elim

/-- Subobject ordering `R₁ ≤ R₂` on `InternalBinRel C` unfolds to componentwise implication. -/
theorem le_iff {C : Type u ⥤ Type u} {R₁ R₂ : InternalBinRel C} :
    R₁ ≤ R₂ ↔ ∀ (X : Type u) (x y : C.obj X), R₁.rel X x y → R₂.rel X x y := Iff.rfl

/-- Dual (converse) internal binary relation `R^op` swapping arguments in every component. -/
@[simps]
def dual {C : Type u ⥤ Type u} (R : InternalBinRel C) : InternalBinRel C where
  rel X x y := R.rel X y x
  map_rel {_ _} f {_ _} h := R.map_rel f h

/-- Subfunctor `R.toFunctor : Type u ⥤ Type u` of `diagProdFunctor C` carved out by `R`. -/
@[simps]
def toFunctor {C : Type u ⥤ Type u} (R : InternalBinRel C) : Type u ⥤ Type u where
  obj X := { p : C.obj X × C.obj X // R.rel X p.1 p.2 }
  map f := TypeCat.ofHom (fun p => ⟨(C.map f p.1.1, C.map f p.1.2), R.map_rel f p.2⟩)
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨⟨x, y⟩, _⟩; apply Subtype.ext
    exact Prod.ext (CategoryTheory.types_congr_hom (C.map_id X) x)
      (CategoryTheory.types_congr_hom (C.map_id X) y)
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨⟨x, y⟩, _⟩; apply Subtype.ext
    exact Prod.ext (CategoryTheory.types_congr_hom (C.map_comp f g) x)
      (CategoryTheory.types_congr_hom (C.map_comp f g) y)

/-- Canonical subfunctor inclusion `R.toFunctor ⟶ diagProdFunctor C`. -/
@[simps]
def inclusion {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.toFunctor ⟶ diagProdFunctor C where
  app _ := TypeCat.ofHom Subtype.val

/-- `R.inclusion : R.toFunctor ⟶ diagProdFunctor C` is a monomorphism in `Type u ⥤ Type u`. -/
instance instMonoInclusion {C : Type u ⥤ Type u} (R : InternalBinRel C) : Mono R.inclusion where
  right_cancellation _ _ h := by
    apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z
    exact Subtype.ext (CategoryTheory.types_congr_hom (NatTrans.congr_app h X) z)

/-- Inclusion morphism `R₁.toFunctor ⟶ R₂.toFunctor` witnessing `R₁ ≤ R₂` over `C × C`. -/
@[simps]
def homOfLE {C : Type u ⥤ Type u} {R₁ R₂ : InternalBinRel C} (h : R₁ ≤ R₂) :
    R₁.toFunctor ⟶ R₂.toFunctor where
  app X := TypeCat.ofHom (fun p => ⟨p.1, h X p.1.1 p.1.2 p.2⟩)

/-- Commutative subobject triangle `homOfLE h ≫ R₂.inclusion = R₁.inclusion` over `C × C`. -/
@[simp, reassoc]
theorem homOfLE_comp_inclusion {C : Type u ⥤ Type u} {R₁ R₂ : InternalBinRel C} (h : R₁ ≤ R₂) :
    homOfLE h ≫ R₂.inclusion = R₁.inclusion := by
  apply NatTrans.ext; funext _; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext _; rfl

/-- `InternalBinRel.homOfLE h` is a monomorphism in `Type u ⥤ Type u`. -/
instance instMonoHomOfLE {C : Type u ⥤ Type u} {R₁ R₂ : InternalBinRel C} (h : R₁ ≤ R₂) :
    Mono (homOfLE h) where
  right_cancellation _ _ hg := (cancel_mono R₁.inclusion).mp (by
    rw [← homOfLE_comp_inclusion h, ← Category.assoc, hg, Category.assoc])

/-- Image internal binary relation induced by any `m : F ⟶ diagProdFunctor C`. -/
def ofNatTrans {C F : Type u ⥤ Type u} (m : F ⟶ diagProdFunctor C) : InternalBinRel C where
  rel X x y := ∃ z : F.obj X, m.app X z = (x, y)
  map_rel {X Y} f {_ _} h := by
    rcases h with ⟨z, hz⟩
    refine ⟨F.map f z, ?_⟩
    have hnat := CategoryTheory.types_congr_hom (m.naturality f) z
    change m.app Y (F.map f z) = (C.map f (m.app X z).1, C.map f (m.app X z).2) at hnat
    rw [hnat, hz]

/-- Recovering `R` from its canonical monomorphism `R.inclusion : R.toFunctor ⟶ diagProdFunctor
C`. -/
@[simp] theorem ofNatTrans_inclusion {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    ofNatTrans R.inclusion = R := by
  ext X x y
  exact ⟨fun ⟨⟨⟨_, _⟩, hp⟩, hval⟩ => by cases hval; exact hp, fun h => ⟨⟨(x, y), h⟩, rfl⟩⟩

/-- Pullback functor `R ×_C R` of composable triples `(x, y, z)` with `R_X(x, y)`, `R_X(y, z)`. -/
@[simps]
def composableFunctor {C : Type u ⥤ Type u} (R : InternalBinRel C) : Type u ⥤ Type u where
  obj X := { t : C.obj X × C.obj X × C.obj X // R.rel X t.1 t.2.1 ∧ R.rel X t.2.1 t.2.2 }
  map f := TypeCat.ofHom (fun t =>
    ⟨(C.map f t.1.1, C.map f t.1.2.1, C.map f t.1.2.2),
      ⟨R.map_rel f t.2.1, R.map_rel f t.2.2⟩⟩)
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨⟨x, y, z⟩, _⟩; apply Subtype.ext
    exact Prod.ext (CategoryTheory.types_congr_hom (C.map_id X) x)
      (Prod.ext (CategoryTheory.types_congr_hom (C.map_id X) y)
        (CategoryTheory.types_congr_hom (C.map_id X) z))
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨⟨x, y, z⟩, _⟩; apply Subtype.ext
    exact Prod.ext (CategoryTheory.types_congr_hom (C.map_comp f g) x)
      (Prod.ext (CategoryTheory.types_congr_hom (C.map_comp f g) y)
        (CategoryTheory.types_congr_hom (C.map_comp f g) z))

/-- Outer-pair projection `R.composableFunctor ⟶ diagProdFunctor C` (`(x, y, z) ↦ (x, z)`). -/
@[simps]
def outerProj {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.composableFunctor ⟶ diagProdFunctor C where
  app _ := TypeCat.ofHom (fun t => (t.1.1, t.1.2.2))

/-- Categorical internal reflexivity of `R ↪ C × C`: `diagNatTrans C` factors through `R`. -/
def IsInternalRefl {C : Type u ⥤ Type u} (R : InternalBinRel C) : Prop :=
  ∃ d : C ⟶ R.toFunctor, d ≫ R.inclusion = diagNatTrans C

/-- Categorical internal symmetry of `R ↪ C × C`: `R.inclusion ≫ swap` factors through `R`. -/
def IsInternalSymm {C : Type u ⥤ Type u} (R : InternalBinRel C) : Prop :=
  ∃ s : R.toFunctor ⟶ R.toFunctor, s ≫ R.inclusion = R.inclusion ≫ swapNatTrans C

/-- Categorical internal antisymmetry: `R ∩ R^op` factors through `diagNatTrans C`. -/
def IsInternalAntisymm {C : Type u ⥤ Type u} (R : InternalBinRel C) : Prop :=
  ∃ a : (R ⊓ R.dual).toFunctor ⟶ C, (R ⊓ R.dual).inclusion = a ≫ diagNatTrans C

/-- Categorical internal asymmetry of `R ↪ C × C`: `R ∩ R^op` has empty components. -/
def IsInternalAsymm {C : Type u ⥤ Type u} (R : InternalBinRel C) : Prop :=
  ∀ X : Type u, IsEmpty (((R ⊓ R.dual).toFunctor).obj X)

/-- Categorical internal transitivity of `R ↪ C × C`: `R.outerProj` factors through `R`. -/
def IsInternalTrans {C : Type u ⥤ Type u} (R : InternalBinRel C) : Prop :=
  ∃ m : R.composableFunctor ⟶ R.toFunctor, m ≫ R.inclusion = R.outerProj

/-- An internal binary relation in `Type u ⥤ Type u` is an internal preorder when it is internally
reflexive and internally transitive. -/
def IsInternalPreorder {C : Type u ⥤ Type u} (R : InternalBinRel C) : Prop :=
  R.IsInternalRefl ∧ R.IsInternalTrans

/-- An internal binary relation in `Type u ⥤ Type u` is an internal partial order when it is an
internal preorder and internally antisymmetric. -/
def IsInternalPartialOrder {C : Type u ⥤ Type u} (R : InternalBinRel C) : Prop :=
  R.IsInternalPreorder ∧ R.IsInternalAntisymm

/-- `R` is internally reflexive iff every component `R.rel X` is reflexive (`Std.Refl`). -/
theorem isInternalRefl_iff {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.IsInternalRefl ↔ ∀ X : Type u, Std.Refl (R.rel X) := by
  constructor
  · rintro ⟨d, hd⟩ X
    refine ⟨fun x => ?_⟩
    have hx := CategoryTheory.types_congr_hom (NatTrans.congr_app hd X) x
    change (d.app X x).1 = (x, x) at hx
    have hp := (d.app X x).2
    rwa [hx] at hp
  · intro h
    refine ⟨{ app := fun X => TypeCat.ofHom (fun x => ⟨(x, x), (h X).refl x⟩) }, ?_⟩
    apply NatTrans.ext; funext _; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext _; rfl

/-- `R` is internally symmetric iff every component `R.rel X` is symmetric (`Std.Symm`). -/
theorem isInternalSymm_iff {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.IsInternalSymm ↔ ∀ X : Type u, Std.Symm (R.rel X) := by
  constructor
  · rintro ⟨s, hs⟩ X
    refine ⟨fun x y hxy => ?_⟩
    have hp := CategoryTheory.types_congr_hom (NatTrans.congr_app hs X) ⟨(x, y), hxy⟩
    change (s.app X ⟨(x, y), hxy⟩).1 = (y, x) at hp
    have hrel := (s.app X ⟨(x, y), hxy⟩).2
    rwa [hp] at hrel
  · intro h
    refine ⟨{ app := fun X => TypeCat.ofHom (fun p => ⟨(p.1.2, p.1.1), (h X).symm _ _ p.2⟩) }, ?_⟩
    apply NatTrans.ext; funext _; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext
    funext ⟨⟨_, _⟩, _⟩; rfl

/-- `R` is internally antisymmetric iff every component `R.rel X` satisfies `Std.Antisymm`. -/
theorem isInternalAntisymm_iff {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.IsInternalAntisymm ↔ ∀ X : Type u, Std.Antisymm (R.rel X) := by
  constructor
  · rintro ⟨a, ha⟩ X; refine ⟨fun x y hxy hyx => ?_⟩
    have hp := CategoryTheory.types_congr_hom (NatTrans.congr_app ha X) ⟨(x, y), ⟨hxy, hyx⟩⟩
    change (x, y) = (a.app X ⟨(x, y), ⟨hxy, hyx⟩⟩, a.app X ⟨(x, y), ⟨hxy, hyx⟩⟩) at hp
    exact (Prod.mk.inj hp).1.trans (Prod.mk.inj hp).2.symm
  · intro h; refine ⟨{ app := fun _ => TypeCat.ofHom (fun p => p.1.1) }, ?_⟩
    apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext
    funext ⟨⟨x, y⟩, ⟨hxy, hyx⟩⟩; exact Prod.ext rfl ((h X).antisymm x y hxy hyx).symm

/-- `R` is internally asymmetric iff every component `R.rel X` is asymmetric (`Std.Asymm`). -/
theorem isInternalAsymm_iff {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.IsInternalAsymm ↔ ∀ X : Type u, Std.Asymm (R.rel X) := by
  constructor
  · exact fun h X => ⟨fun x y hxy hyx => (h X).false ⟨(x, y), ⟨hxy, hyx⟩⟩⟩
  · exact fun h X => ⟨fun ⟨⟨x, y⟩, ⟨hxy, hyx⟩⟩ => (h X).asymm x y hxy hyx⟩

/-- `R` is internally transitive iff every component `R.rel X` is transitive (`IsTrans`). -/
theorem isInternalTrans_iff {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.IsInternalTrans ↔ ∀ X : Type u, IsTrans (C.obj X) (R.rel X) := by
  constructor
  · rintro ⟨m, hm⟩ X
    refine ⟨fun x y z hxy hyz => ?_⟩
    have hp := CategoryTheory.types_congr_hom (NatTrans.congr_app hm X) ⟨(x, y, z), ⟨hxy, hyz⟩⟩
    change (m.app X ⟨(x, y, z), ⟨hxy, hyz⟩⟩).1 = (x, z) at hp
    have hrel := (m.app X ⟨(x, y, z), ⟨hxy, hyz⟩⟩).2
    rwa [hp] at hrel
  · intro h
    refine ⟨{ app := fun X =>
      TypeCat.ofHom (fun t => ⟨(t.1.1, t.1.2.2), (h X).trans _ _ _ t.2.1 t.2.2⟩) }, ?_⟩
    apply NatTrans.ext; funext _; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext _; rfl

/-- `R` is an internal preorder in `Type u ⥤ Type u` iff every `R.rel X` defines a `Preorder` on
`C.obj X`. -/
theorem isInternalPreorder_iff {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.IsInternalPreorder ↔
      ∀ X : Type u, ∃ inst : Preorder (C.obj X),
        ∀ x y : C.obj X, @LE.le (C.obj X) inst.toLE x y ↔ R.rel X x y := by
  rw [IsInternalPreorder, isInternalRefl_iff, isInternalTrans_iff, ← forall_and]
  refine forall_congr' fun X => ⟨fun ⟨hrefl, htrans⟩ => ?_, fun ⟨inst, hiff⟩ => ?_⟩
  · exact ⟨{ le := R.rel X, le_refl := hrefl.refl, le_trans := htrans.trans },
      fun _ _ => Iff.rfl⟩
  · refine ⟨⟨fun x => (hiff x x).mp (inst.le_refl x)⟩,
      ⟨fun x y z hxy hyz => (hiff x z).mp
        (inst.le_trans x y z ((hiff x y).mpr hxy) ((hiff y z).mpr hyz))⟩⟩

/-- `R` is an internal partial order in `Type u ⥤ Type u` iff every `R.rel X` defines a
`PartialOrder` on `C.obj X`. -/
theorem isInternalPartialOrder_iff {C : Type u ⥤ Type u} (R : InternalBinRel C) :
    R.IsInternalPartialOrder ↔
      ∀ X : Type u, ∃ inst : PartialOrder (C.obj X),
        ∀ x y : C.obj X, @LE.le (C.obj X) inst.toLE x y ↔ R.rel X x y := by
  rw [IsInternalPartialOrder, IsInternalPreorder, isInternalRefl_iff, isInternalTrans_iff,
    isInternalAntisymm_iff, ← forall_and, ← forall_and]
  refine forall_congr' fun X => ⟨fun ⟨⟨hrefl, htrans⟩, hanti⟩ => ?_, fun ⟨inst, hiff⟩ => ?_⟩
  · exact ⟨{ le := R.rel X, le_refl := hrefl.refl, le_trans := htrans.trans,
             le_antisymm := hanti.antisymm }, fun _ _ => Iff.rfl⟩
  · refine ⟨⟨⟨fun x => (hiff x x).mp (inst.le_refl x)⟩,
      ⟨fun x y z hxy hyz => (hiff x z).mp
        (inst.le_trans x y z ((hiff x y).mpr hxy) ((hiff y z).mpr hyz))⟩⟩,
      ⟨fun x y hxy hyx => inst.le_antisymm x y ((hiff x y).mpr hxy) ((hiff y x).mpr hyx)⟩⟩

end InternalBinRel

/-- Canonical internal partial order `≼` on `underlyingSetFunctor 𝒜` defined componentwise by
`x ≤ y` in `𝒜.obj X`. -/
def internalLE (𝒜 : Type u ⥤ SupLat.{u}) : InternalBinRel (underlyingSetFunctor 𝒜) where
  rel X x y := @LE.le (𝒜.obj X) _ x y
  map_rel {_ _} f {_ _} hxy := SupLat.hom_monotone (𝒜.map f) hxy

/-- Component relation of `internalLE 𝒜` is `x ≤ y` in `𝒜.obj X`. -/
@[simp, grind =] theorem internalLE_rel (𝒜 : Type u ⥤ SupLat.{u}) (X : Type u)
    (x y : 𝒜.obj X) : (internalLE 𝒜).rel X x y ↔ x ≤ y := Iff.rfl

/-- Dual internal partial order `≽` on `underlyingSetFunctor 𝒜` defined componentwise by `y ≤ x`
(`x ≥ y`) in `𝒜.obj X`. -/
def internalGE (𝒜 : Type u ⥤ SupLat.{u}) : InternalBinRel (underlyingSetFunctor 𝒜) where
  rel X x y := @LE.le (𝒜.obj X) _ y x
  map_rel {_ _} f {_ _} hyx := SupLat.hom_monotone (𝒜.map f) hyx

/-- Component relation of `internalGE 𝒜` is `y ≤ x` in `𝒜.obj X`. -/
@[simp, grind =] theorem internalGE_rel (𝒜 : Type u ⥤ SupLat.{u}) (X : Type u)
    (x y : 𝒜.obj X) : (internalGE 𝒜).rel X x y ↔ y ≤ x := Iff.rfl

/-- `internalGE 𝒜` is the converse internal relation `(internalLE 𝒜).dual`. -/
theorem internalGE_eq_dual_internalLE (𝒜 : Type u ⥤ SupLat.{u}) :
    internalGE 𝒜 = (internalLE 𝒜).dual := by ext _ _ _; exact Iff.rfl

/-- `internalLE 𝒜` is an internal partial order in `Type u ⥤ Type u`. -/
theorem isInternalPartialOrder_internalLE (𝒜 : Type u ⥤ SupLat.{u}) :
    (internalLE 𝒜).IsInternalPartialOrder := by
  rw [InternalBinRel.isInternalPartialOrder_iff]
  exact fun X => ⟨(𝒜.obj X).str.toPartialOrder, fun _ _ => Iff.rfl⟩

/-- `internalGE 𝒜` is an internal partial order in `Type u ⥤ Type u`. -/
theorem isInternalPartialOrder_internalGE (𝒜 : Type u ⥤ SupLat.{u}) :
    (internalGE 𝒜).IsInternalPartialOrder := by
  rw [InternalBinRel.isInternalPartialOrder_iff]
  exact fun X => ⟨OrderDual.instPartialOrder (𝒜.obj X), fun _ _ => Iff.rfl⟩

/-! ### Part 2: Power-Formula Functors, Inverse Substitution, and Trivial Language -/

/-- The power-formula functor `𝒫𝐅 : Type u ⥤ SupLat.{u}` sending `X` to `SupLat.of (Set (Formula S
X))` and `f : X ⟶ Y` to direct-image substitution `substSet f`. -/
def powerFormulaFunctor (S : AlgSignature.{u}) : Type u ⥤ SupLat.{u} :=
  syntacticFunctor S ⋙ freeSupLat.{u}

/-- Definitional unfolding of `powerFormulaFunctor`. -/
theorem powerFormulaFunctor_def (S : AlgSignature.{u}) :
    powerFormulaFunctor S = syntacticFunctor S ⋙ freeSupLat.{u} := rfl

/-- Carrier of `(powerFormulaFunctor S).obj X` is `Set (Formula S X)`. -/
@[simp, grind =] theorem powerFormulaFunctor_obj_carrier (S : AlgSignature.{u}) (X : Type u) :
    ((powerFormulaFunctor S).obj X).carrier = Set (Formula S X) := rfl

/-- View `Φ : Set (Formula S X)` as an element of `(powerFormulaFunctor S).obj X`. -/
abbrev formulaSet {S : AlgSignature.{u}} {X : Type u} (Φ : Set (Formula S X)) :
    (powerFormulaFunctor S).obj X := Φ

/-- Morphism action of `powerFormulaFunctor S` along `f : X ⟶ Y` computes `substSet f Φ` (`Φ^f`). -/
@[simp, grind =] theorem powerFormulaFunctor_map_apply (S : AlgSignature.{u}) {X Y : Type u}
    (f : X ⟶ Y) (Φ : Set (Formula S X)) :
    (dsimp% (powerFormulaFunctor S).map f Φ) = substSet f Φ := rfl

/-- Pointwise formula-set substitution `(powerFormulaFunctor S).map f` preserves unions. -/
theorem powerFormulaFunctor_map_sUnion (S : AlgSignature.{u}) {X Y : Type u}
    (f : X ⟶ Y) (𝒜 : Set (Set (Formula S X))) :
    (dsimp% (powerFormulaFunctor S).map f (⋃₀ 𝒜)) = ⋃₀ (substSet f '' 𝒜) := Set.image_sUnion

/-- Induced Galois connection `f^* ⊣ f_*` on formula sets along `f : X ⟶ Y`. -/
theorem powerFormula_galoisConnection (S : AlgSignature.{u}) {X Y : Type u} (f : X ⟶ Y) :
    GaloisConnection ((powerFormulaFunctor S).map f)
      (SupLat.homRightAdj ((powerFormulaFunctor S).map f)) :=
  SupLat.galoisConnection_homRightAdj ((powerFormulaFunctor S).map f)

/-- Right-adjoint inverse substitution `f_*(Ψ) : Set (Formula S X)` induced by `f : X → Y`. -/
abbrev powerFormulaInverseSubst {S : AlgSignature.{u}} {X Y : Type u}
    (f : X → Y) (Ψ : Set (Formula S Y)) : Set (Formula S X) :=
  SupLat.homRightAdj ((powerFormulaFunctor S).map (TypeCat.ofHom f)) (formulaSet Ψ)

/-- Join description of inverse substitution `f_*(Ψ)` as the union of all formula sets
`Φ ⊆ Formula S X` whose substitution image `substSet f Φ` lies in `Ψ`. -/
theorem powerFormula_homRightAdj_eq_sUnion (S : AlgSignature.{u}) {X Y : Type u}
    (f : X ⟶ Y) (Ψ : Set (Formula S Y)) :
    (dsimp% SupLat.homRightAdj ((powerFormulaFunctor S).map f) Ψ) =
      ⋃₀ {Φ : Set (Formula S X) | substSet f Φ ⊆ Ψ} :=
  SupLat.homRightAdj_apply ((powerFormulaFunctor S).map f) Ψ

/-- The union `⋃₀ {Φ : Set (Formula S X) | substSet f Φ ⊆ Ψ}` equals `Formula.substMap f ⁻¹' Ψ`. -/
theorem sUnion_substSet_subset_eq_preimage {S : AlgSignature.{u}} {X Y : Type u}
    (f : X → Y) (Ψ : Set (Formula S Y)) :
    ⋃₀ {Φ : Set (Formula S X) | substSet f Φ ⊆ Ψ} = Formula.substMap f ⁻¹' Ψ := by
  ext φ
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
  refine ⟨fun ⟨Φ, hΦ, hφ⟩ => hΦ ((mem_substSet_iff f Φ (φ.substMap f)).mpr ⟨φ, hφ, rfl⟩),
    fun hφ => ⟨{φ}, ?_, Set.mem_singleton φ⟩⟩
  rw [substSet_singleton, Set.singleton_subset_iff]
  exact hφ

/-- Explicit preimage formula for inverse substitution `f_*(Ψ)` on `powerFormulaFunctor S`. -/
@[simp, grind =] theorem powerFormula_homRightAdj_apply (S : AlgSignature.{u}) {X Y : Type u}
    (f : X ⟶ Y) (Ψ : Set (Formula S Y)) :
    (dsimp% SupLat.homRightAdj ((powerFormulaFunctor S).map f) Ψ) = Formula.substMap f ⁻¹' Ψ :=
  (powerFormula_homRightAdj_eq_sUnion S f Ψ).trans (sUnion_substSet_subset_eq_preimage f Ψ)

/-- Membership in `powerFormulaInverseSubst f Ψ` (`f_*(Ψ)`) holds iff `φ.substMap f ∈ Ψ`. -/
@[grind =] theorem mem_powerFormulaInverseSubst_iff {S : AlgSignature.{u}} {X Y : Type u}
    (f : X → Y) (Ψ : Set (Formula S Y)) (φ : Formula S X) :
    φ ∈ powerFormulaInverseSubst f Ψ ↔ φ.substMap f ∈ Ψ := by
  have heq : powerFormulaInverseSubst f Ψ = Formula.substMap f ⁻¹' Ψ :=
    powerFormula_homRightAdj_apply S (TypeCat.ofHom f) Ψ
  rw [heq, Set.mem_preimage]

/-- The power-equation functor `𝒫Eq : Type u ⥤ SupLat.{u}` sending `X` to subsets of
`Formula S X × Formula S X`. -/
def powerEqFunctor (S : AlgSignature.{u}) : Type u ⥤ SupLat.{u} :=
  eqFunctor S ⋙ freeSupLat.{u}

/-- Carrier of `(powerEqFunctor S).obj X` is `Set (Formula S X × Formula S X)`. -/
@[simp, grind =] theorem powerEqFunctor_obj_carrier (S : AlgSignature.{u}) (X : Type u) :
    ((powerEqFunctor S).obj X).carrier = Set (Formula S X × Formula S X) := rfl

/-- The `n`-tuple power-formula functor `𝒫(𝐅^n) : Type u ⥤ SupLat.{u}`. -/
def powerTupleFunctor (S : AlgSignature.{u}) (n : ℕ) : Type u ⥤ SupLat.{u} :=
  formulaTupleFunctor S n ⋙ freeSupLat.{u}

/-- The `(n, m)`-sequent power functor `𝒫Seq_{n,m} : Type u ⥤ SupLat.{u}`. -/
def powerSequentFunctor (S : AlgSignature.{u}) (n m : ℕ) : Type u ⥤ SupLat.{u} :=
  sequentFunctor S n m ⋙ freeSupLat.{u}

/-- Carrier of `(powerSequentFunctor S n m).obj X`. -/
@[simp, grind =] theorem powerSequentFunctor_obj_carrier (S : AlgSignature.{u})
    (n m : ℕ) (X : Type u) :
    ((powerSequentFunctor S n m).obj X).carrier =
      Set ((Fin n → Formula S X) × (Fin m → Formula S X)) := rfl

/-- Trivial (connective-free) algebraic signature with empty connective type `PEmpty`. -/
def emptyAlgSignature : AlgSignature.{u} where
  Op := PEmpty.{u + 1}
  arity := PEmpty.elim

/-- Over `emptyAlgSignature`, every well-formed formula is a bare variable (`Formula ≃ X`). -/
@[simps]
def Formula.equivVarOfEmpty (X : Type u) : Formula emptyAlgSignature.{u} X ≃ X where
  toFun | .var x => x | .app op _ => op.elim
  invFun := Formula.var
  left_inv φ := by cases φ with | var _ => rfl | app op _ => exact op.elim
  right_inv _ := rfl

/-- Over `emptyAlgSignature`, the syntactic endofunctor is naturally isomorphic to `𝟭 (Type u)`. -/
@[simps!]
def syntacticFunctorEmptyIsoId : syntacticFunctor emptyAlgSignature.{u} ≅ 𝟭 (Type u) :=
  NatIso.ofComponents (fun X => (Formula.equivVarOfEmpty X).toIso)
    (fun _ => by
      apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext φ
      cases φ with | var _ => rfl | app o _ => exact o.elim)

/-- Over `emptyAlgSignature`, `powerFormulaFunctor emptyAlgSignature ≅ freeSupLat`. -/
def powerFormulaEmptyIsoFreeSupLat :
    powerFormulaFunctor emptyAlgSignature.{u} ≅ freeSupLat.{u} :=
  Functor.isoWhiskerRight syntacticFunctorEmptyIsoId freeSupLat.{u} ≪≫ Functor.leftUnitor _

/-! ### Part 3: Functorial Surjections, Injections, Quotients, and Structural Consequence -/

/-- A morphism `q : 𝒜 ⟶ ℬ` in `Type u ⥤ SupLat.{u}` is a functorial surjection when every component
`q.app X` is surjective. -/
def IsFuncSurjection {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ) : Prop :=
  ∀ X : Type u, Function.Surjective (q.app X)

/-- Unfolding lemma for `IsFuncSurjection`. -/
theorem isFuncSurjection_def {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ) :
    IsFuncSurjection q ↔ ∀ X : Type u, Function.Surjective (q.app X) := Iff.rfl

/-- A morphism `i : 𝒜 ⟶ ℬ` in `Type u ⥤ SupLat.{u}` is a functorial injection when every component
`i.app X` is injective. -/
def IsFuncInjection {𝒜 ℬ : Type u ⥤ SupLat.{u}} (i : 𝒜 ⟶ ℬ) : Prop :=
  ∀ X : Type u, Function.Injective (i.app X)

/-- Unfolding lemma for `IsFuncInjection`. -/
theorem isFuncInjection_def {𝒜 ℬ : Type u ⥤ SupLat.{u}} (i : 𝒜 ⟶ ℬ) :
    IsFuncInjection i ↔ ∀ X : Type u, Function.Injective (i.app X) := Iff.rfl

private def ranTestFunctor (X₀ : Type u) (P : SupLat.{u}) : Type u ⥤ SupLat.{u} where
  obj Y := SupLat.of ((Y ⟶ X₀) → P.carrier)
  map f := SupLat.ofHom
    { toFun := fun h v => h (f ≫ v)
      map_sSup' := fun S => by
        funext v
        rw [sSup_apply, sSup_apply]
        apply le_antisymm
        · exact iSup_le fun ⟨h, hS⟩ => le_iSup_of_le ⟨fun v' => h (f ≫ v'), ⟨h, hS, rfl⟩⟩ le_rfl
        · exact iSup_le fun ⟨_, ⟨h, hS, rfl⟩⟩ => le_iSup_of_le ⟨h, hS⟩ le_rfl }
  map_id _ := by ext h v; change h (𝟙 _ ≫ v) = h v; rw [Category.id_comp]
  map_comp f g := by ext h v; change h ((f ≫ g) ≫ v) = h (f ≫ g ≫ v); rw [Category.assoc]

private def ranTestLift {ℬ : Type u ⥤ SupLat.{u}} {X₀ : Type u} {P : SupLat.{u}}
    (g : ℬ.obj X₀ ⟶ P) : ℬ ⟶ ranTestFunctor X₀ P where
  app Y := SupLat.ofHom
    { toFun := fun b u => g ((ℬ.map u) b)
      map_sSup' := fun S => by
        funext u
        rw [SupLat.hom_map_sSup (ℬ.map u) S, SupLat.hom_map_sSup g _, Set.image_image, sSup_apply]
        apply le_antisymm
        · refine sSup_le ?_
          rintro _ ⟨b, hbS, rfl⟩
          exact le_iSup_of_le ⟨fun u' => g ((ℬ.map u') b), ⟨b, hbS, rfl⟩⟩ le_rfl
        · exact iSup_le fun ⟨_, ⟨b, hbS, rfl⟩⟩ => le_sSup ⟨b, hbS, rfl⟩ }
  naturality {_ _} f := by
    ext b; funext v
    change g ((ℬ.map v) ((ℬ.map f) b)) = g ((ℬ.map (f ≫ v)) b)
    rw [ℬ.map_comp, SupLat.comp_apply]

private def lanTestLift {𝒜 : Type u ⥤ SupLat.{u}} {X₀ : Type u} (x : 𝒜.obj X₀) :
    (coyoneda.obj (Opposite.op X₀) ⋙ freeSupLat.{u}) ⟶ 𝒜 where
  app Y := extendToSupLat (fun u : X₀ ⟶ Y => (𝒜.map u) x)
  naturality {Y₁ Y₂} f := by
    ext S
    let S' : Set (X₀ ⟶ Y₁) := S
    change extendToSupLat (fun v : X₀ ⟶ Y₂ => (𝒜.map v) x) ((fun u : X₀ ⟶ Y₁ => u ≫ f) '' S') =
      (𝒜.map f) (extendToSupLat (fun u : X₀ ⟶ Y₁ => (𝒜.map u) x) S')
    rw [extendToSupLat_apply, extendToSupLat_apply, SupLat.hom_map_sSup,
      Set.image_image, Set.image_image]
    congr 1; ext y; simp [𝒜.map_comp]

/-- `IsFuncSurjection q` holds iff every component `q.app X` is an epimorphism in `SupLat.{u}`. -/
theorem isFuncSurjection_iff_forall_epi {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ) :
    IsFuncSurjection q ↔ ∀ X : Type u, Epi (q.app X) :=
  forall_congr' fun X => (SupLat.epi_iff_surjective (q.app X)).symm

/-- `IsFuncInjection i` holds iff every component `i.app X` is a monomorphism in `SupLat.{u}`. -/
theorem isFuncInjection_iff_forall_mono {𝒜 ℬ : Type u ⥤ SupLat.{u}} (i : 𝒜 ⟶ ℬ) :
    IsFuncInjection i ↔ ∀ X : Type u, Mono (i.app X) :=
  forall_congr' fun X => (SupLat.mono_iff_injective (i.app X)).symm

/-- Categorical epimorphisms in `Type u ⥤ SupLat.{u}` coincide with `IsFuncSurjection`. -/
theorem isFuncSurjection_iff_epi {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ) :
    IsFuncSurjection q ↔ Epi q := by
  rw [isFuncSurjection_iff_forall_epi]
  constructor
  · intro hEpi
    refine ⟨fun α₁ α₂ hq => ?_⟩
    ext X b
    obtain ⟨a, rfl⟩ := (SupLat.epi_iff_surjective (q.app X)).mp (hEpi X) b
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hq X) a
  · intro hEpi X₀
    refine ⟨fun {P} g₁ g₂ hg => ?_⟩
    have hnat : q ≫ ranTestLift g₁ = q ≫ ranTestLift g₂ := by
      ext Y a; funext u
      have hu := natTrans_map_app_apply q u a
      change g₁ ((ℬ.map u) (q.app Y a)) = g₂ ((ℬ.map u) (q.app Y a))
      rw [hu]
      exact ConcreteCategory.congr_hom hg ((𝒜.map u) a)
    have hlift : ranTestLift g₁ = ranTestLift g₂ := (cancel_epi q).mp hnat
    ext b
    have hb := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app hlift X₀) b) (𝟙 X₀)
    change g₁ ((ℬ.map (𝟙 X₀)) b) = g₂ ((ℬ.map (𝟙 X₀)) b) at hb
    rwa [ℬ.map_id, SupLat.id_apply] at hb

/-- Categorical monomorphisms in `Type u ⥤ SupLat.{u}` coincide with `IsFuncInjection`. -/
theorem isFuncInjection_iff_mono {𝒜 ℬ : Type u ⥤ SupLat.{u}} (i : 𝒜 ⟶ ℬ) :
    IsFuncInjection i ↔ Mono i := by
  constructor
  · intro hinj
    refine ⟨fun α₁ α₂ hi => ?_⟩
    ext X z
    exact hinj X (ConcreteCategory.congr_hom (NatTrans.congr_app hi X) z)
  · intro hMono X₀ x₁ x₂ hx
    have hnat : lanTestLift x₁ ≫ i = lanTestLift x₂ ≫ i := by
      ext Y S
      let S' : Set (X₀ ⟶ Y) := S
      change i.app Y (extendToSupLat (fun u : X₀ ⟶ Y => (𝒜.map u) x₁) S') =
        i.app Y (extendToSupLat (fun u : X₀ ⟶ Y => (𝒜.map u) x₂) S')
      rw [extendToSupLat_apply, extendToSupLat_apply, SupLat.hom_map_sSup, SupLat.hom_map_sSup,
        Set.image_image, Set.image_image]
      congr 1; ext z; simp only [Set.mem_image]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      rw [← natTrans_map_app_apply i u x₁, ← natTrans_map_app_apply i u x₂, hx]
    have hlift : lanTestLift x₁ = lanTestLift x₂ := (cancel_mono i).mp hnat
    let s₀ : (coyoneda.obj (Opposite.op X₀) ⋙ freeSupLat.{u}).obj X₀ := ({𝟙 X₀} : Set (X₀ ⟶ X₀))
    have hval := ConcreteCategory.congr_hom (NatTrans.congr_app hlift X₀) s₀
    change extendToSupLat (fun u : X₀ ⟶ X₀ => (𝒜.map u) x₁) ({𝟙 X₀} : Set (X₀ ⟶ X₀)) =
      extendToSupLat (fun u : X₀ ⟶ X₀ => (𝒜.map u) x₂) ({𝟙 X₀} : Set (X₀ ⟶ X₀)) at hval
    rw [extendToSupLat_apply, extendToSupLat_apply, Set.image_singleton, Set.image_singleton,
      sSup_singleton, sSup_singleton, 𝒜.map_id, SupLat.id_apply, SupLat.id_apply] at hval
    exact hval

/-- Raw representative of a functorial surjection `q : 𝒜 ↠ ℬ` in `Type u ⥤ SupLat.{u}`. -/
structure FuncSurjOut (𝒜 : Type u ⥤ SupLat.{u}) : Type (u + 2) where
  /-- Target functor `ℬ : Type u ⥤ SupLat.{u}`. -/
  cod : Type u ⥤ SupLat.{u}
  /-- Underlying natural transformation `q : 𝒜 ⟶ cod`. -/
  hom : 𝒜 ⟶ cod
  /-- Componentwise surjectivity of `hom`. -/
  surj : IsFuncSurjection hom

/-- Equivalence of functorial surjections out of `𝒜` via natural isomorphism under `𝒜`. -/
def FuncSurjOut.EquivRel {𝒜 : Type u ⥤ SupLat.{u}} (s₁ s₂ : FuncSurjOut 𝒜) : Prop :=
  ∃ iso : s₁.cod ≅ s₂.cod, s₁.hom ≫ iso.hom = s₂.hom

/-- Setoid on `FuncSurjOut 𝒜` identifying naturally isomorphic functorial surjections under `𝒜`. -/
instance funcSurjOutSetoid (𝒜 : Type u ⥤ SupLat.{u}) : Setoid (FuncSurjOut 𝒜) where
  r := FuncSurjOut.EquivRel
  iseqv :=
    { refl := fun s => ⟨Iso.refl s.cod, Category.comp_id s.hom⟩
      symm := fun ⟨iso, h⟩ => ⟨iso.symm, by
        rw [← h, Category.assoc, Iso.symm_hom, iso.hom_inv_id, Category.comp_id]⟩
      trans := fun ⟨iso₁, h₁⟩ ⟨iso₂, h₂⟩ => ⟨iso₁.trans iso₂, by
        rw [Iso.trans_hom, ← Category.assoc, h₁, h₂]⟩ }

/-- A quotient of `𝒜 : Type u ⥤ SupLat.{u}`: an isomorphism class of functorial surjections out of
`𝒜` in `Type u ⥤ SupLat.{u}`. -/
def FuncQuotient (𝒜 : Type u ⥤ SupLat.{u}) : Type (u + 2) := Quotient (funcSurjOutSetoid 𝒜)

/-- Construct a `FuncQuotient 𝒜` from `q : 𝒜 ⟶ ℬ` and `hq : IsFuncSurjection q`. -/
def FuncQuotient.mk {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ) (hq : IsFuncSurjection q) :
    FuncQuotient 𝒜 := Quotient.mk (funcSurjOutSetoid 𝒜) ⟨ℬ, q, hq⟩

/-- Two functorial surjections determine the same `FuncQuotient 𝒜` iff naturally isomorphic under
`𝒜`. -/
@[simp] theorem FuncQuotient.mk_eq_mk_iff {𝒜 ℬ₁ ℬ₂ : Type u ⥤ SupLat.{u}}
    (q₁ : 𝒜 ⟶ ℬ₁) (hq₁ : IsFuncSurjection q₁) (q₂ : 𝒜 ⟶ ℬ₂) (hq₂ : IsFuncSurjection q₂) :
    FuncQuotient.mk q₁ hq₁ = FuncQuotient.mk q₂ hq₂ ↔ ∃ iso : ℬ₁ ≅ ℬ₂, q₁ ≫ iso.hom = q₂ :=
  Quotient.eq

/-- Componentwise `SupQuotient (𝒜.obj X)` extracted from `Q : FuncQuotient 𝒜`. -/
def FuncQuotient.comp {𝒜 : Type u ⥤ SupLat.{u}} (Q : FuncQuotient 𝒜) (X : Type u) :
    SupQuotient (𝒜.obj X) :=
  Quotient.liftOn Q (fun s => SupQuotient.mk (s.hom.app X) (s.surj X)) fun _ _ ⟨iso, h⟩ =>
    (SupQuotient.mk_eq_mk_iff _ _ _ _).mpr ⟨iso.app X, NatTrans.congr_app h X⟩

/-- Evaluating `(FuncQuotient.mk q hq).comp X` yields `SupQuotient.mk (q.app X) (hq X)`. -/
@[simp, grind =] theorem FuncQuotient.comp_mk {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ)
    (hq : IsFuncSurjection q) (X : Type u) :
    (FuncQuotient.mk q hq).comp X = SupQuotient.mk (q.app X) (hq X) := rfl

/-- A structural consequence relation on `𝒜 : Type u ⥤ SupLat.{u}`: a family of suplattice
consequence relations `comp X` on `𝒜.obj X` invariant under `𝒜.map f` for every `f : X ⟶ Y`. -/
@[ext]
structure StructuralConsequenceRel (𝒜 : Type u ⥤ SupLat.{u}) : Type (u + 1) where
  /-- Pointwise abstract consequence relation `⊢_X` on `𝒜.obj X`. -/
  comp : ∀ X : Type u, SupConsequenceRel (𝒜.obj X)
  /-- Structurality (substitution invariance): `x ⊢_X y` implies `(𝒜.map f) x ⊢_Y (𝒜.map f) y`. -/
  structural : ∀ {X Y : Type u} (f : X ⟶ Y) {x y : 𝒜.obj X},
    (comp X).Entails x y → (comp Y).Entails ((𝒜.map f) x) ((𝒜.map f) y)

namespace StructuralConsequenceRel

/-- Readability alias for `(C.comp X).Entails x y` (`x ⊢_X y`). -/
abbrev Entails {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    (X : Type u) (x y : 𝒜.obj X) : Prop :=
  (C.comp X).Entails x y

/-- Unfolding lemma for `StructuralConsequenceRel.Entails`. -/
@[grind =] theorem entails_def {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    (X : Type u) (x y : 𝒜.obj X) : C.Entails X x y ↔ (C.comp X).rel x y := Iff.rfl

/-- Pointwise extensionality for `StructuralConsequenceRel 𝒜`. -/
theorem ext_iff_entails {𝒜 : Type u ⥤ SupLat.{u}} {C₁ C₂ : StructuralConsequenceRel 𝒜} :
    C₁ = C₂ ↔ ∀ (X : Type u) (x y : 𝒜.obj X), C₁.Entails X x y ↔ C₂.Entails X x y :=
  ⟨fun h => by subst h; exact fun _ _ _ => Iff.rfl, fun h => by ext X x y; exact h X x y⟩

/-- Partial order on `StructuralConsequenceRel 𝒜` by componentwise entailment inclusion. -/
instance instPartialOrder (𝒜 : Type u ⥤ SupLat.{u}) :
    PartialOrder (StructuralConsequenceRel 𝒜) where
  le C₁ C₂ := ∀ (X : Type u) (x y : 𝒜.obj X), C₁.Entails X x y → C₂.Entails X x y
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h₁ h₂ X x y h := h₂ X x y (h₁ X x y h)
  le_antisymm _ _ h₁ h₂ := ext_iff_entails.mpr fun X x y => ⟨h₁ X x y, h₂ X x y⟩

/-- Complete lattice structure on `StructuralConsequenceRel 𝒜` via componentwise intersection. -/
instance instCompleteLattice (𝒜 : Type u ⥤ SupLat.{u}) :
    CompleteLattice (StructuralConsequenceRel 𝒜) :=
  let _ : InfSet (StructuralConsequenceRel 𝒜) :=
    ⟨fun S =>
      { comp := fun X =>
          { rel := fun x y => ∀ C ∈ S, C.Entails X x y
            refl := fun x C _ => (C.comp X).refl x
            trans := fun h₁ h₂ C hCS => (C.comp X).trans (h₁ C hCS) (h₂ C hCS)
            ge_sub := fun hyx C _ => (C.comp X).ge_sub hyx
            sSup_closed := fun x C hCS => (C.comp X).rel_sSup x fun _ hy => hy C hCS }
        structural := fun {_ _} f {_ _} h C hCS => C.structural f (h C hCS) }⟩
  completeLatticeOfInf (StructuralConsequenceRel 𝒜) fun _ =>
    ⟨fun C hCS _ _ _ h => h C hCS, fun _ hB _ _ _ h _ hCS => hB hCS _ _ _ h⟩

/-- Minimal structural consequence relation `botRel 𝒜` (`⊥`), where `x ⊢_X y ↔ y ≤ x`. -/
def botRel (𝒜 : Type u ⥤ SupLat.{u}) : StructuralConsequenceRel 𝒜 where
  comp _ :=
    { rel := fun x y => y ≤ x
      refl := le_refl
      trans := fun h₁ h₂ => le_trans h₂ h₁
      ge_sub := fun h => h
      sSup_closed := fun _ => sSup_le fun _ h => h }
  structural {_ _} f {_ _} hyx := SupLat.hom_monotone (𝒜.map f) hyx

/-- Entailment in `StructuralConsequenceRel.botRel 𝒜` coincides with `y ≤ x`. -/
@[simp, grind =] theorem botRel_entails_iff (𝒜 : Type u ⥤ SupLat.{u}) (X : Type u)
    (x y : 𝒜.obj X) : (botRel 𝒜).Entails X x y ↔ y ≤ x := Iff.rfl

/-- `botRel 𝒜` equals the bottom element `⊥` of `StructuralConsequenceRel 𝒜`. -/
theorem botRel_eq_bot (𝒜 : Type u ⥤ SupLat.{u}) :
    botRel 𝒜 = (⊥ : StructuralConsequenceRel 𝒜) :=
  le_antisymm (fun X _ _ hyx => ((⊥ : StructuralConsequenceRel 𝒜).comp X).ge_sub hyx) bot_le

/-- Canonical embedding of `C : StructuralConsequenceRel 𝒜` as an internal binary relation
`⊢ ↪ A × A` on `underlyingSetFunctor 𝒜`. -/
@[simps]
def toInternalBinRel {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜) :
    InternalBinRel (underlyingSetFunctor 𝒜) where
  rel X x y := C.Entails X x y
  map_rel {_ _} f {_ _} h := C.structural f h

/-- `StructuralConsequenceRel.toInternalBinRel` is injective. -/
theorem toInternalBinRel_injective (𝒜 : Type u ⥤ SupLat.{u}) :
    Function.Injective (toInternalBinRel (𝒜 := 𝒜)) := fun _ _ h =>
  ext_iff_entails.mpr fun X x y => Eq.to_iff (congrArg (fun R => R.rel X x y) h)

/-- Every `StructuralConsequenceRel 𝒜` forms an internal preorder on `underlyingSetFunctor 𝒜`. -/
theorem isInternalPreorder_toInternalBinRel {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) : C.toInternalBinRel.IsInternalPreorder := by
  rw [InternalBinRel.isInternalPreorder_iff]
  exact fun X => ⟨{ le := (C.comp X).rel, le_refl := (C.comp X).refl,
                    le_trans := fun _ _ _ => (C.comp X).trans }, fun _ _ => Iff.rfl⟩

/-- Every `StructuralConsequenceRel 𝒜` contains the dual internal partial order `internalGE 𝒜`. -/
theorem internalGE_le_toInternalBinRel {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) : internalGE 𝒜 ≤ C.toInternalBinRel :=
  fun X (x y : 𝒜.obj X) (hyx : y ≤ x) => (C.comp X).ge_sub hyx

/-- Commutative diagram of monomorphic subfunctors `(internalGE 𝒜) ↪ C.toInternalBinRel ↪ A × A`. -/
theorem internalGE_homOfLE_comp_inclusion {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) :
    InternalBinRel.homOfLE C.internalGE_le_toInternalBinRel ≫ C.toInternalBinRel.inclusion =
      (internalGE 𝒜).inclusion :=
  InternalBinRel.homOfLE_comp_inclusion C.internalGE_le_toInternalBinRel

/-- Construct a `StructuralConsequenceRel 𝒜` from an `InternalBinRel (underlyingSetFunctor 𝒜)`
whose components satisfy the suplattice consequence axioms. -/
def ofInternalBinRel {𝒜 : Type u ⥤ SupLat.{u}} (R : InternalBinRel (underlyingSetFunctor 𝒜))
    (hrefl : ∀ (X : Type u) (x : 𝒜.obj X), R.rel X x x)
    (htrans : ∀ (X : Type u) {x y z : 𝒜.obj X}, R.rel X x y → R.rel X y z → R.rel X x z)
    (hge : ∀ (X : Type u) {x y : 𝒜.obj X}, y ≤ x → R.rel X x y)
    (hsSup : ∀ (X : Type u) (x : 𝒜.obj X),
      R.rel X x (@sSup (𝒜.obj X) _ {y : 𝒜.obj X | R.rel X x y})) :
    StructuralConsequenceRel 𝒜 where
  comp X :=
    { rel := R.rel X
      refl := hrefl X
      trans := htrans X
      ge_sub := hge X
      sSup_closed := hsSup X }
  structural {_ _} f {_ _} h := R.map_rel f h

/-- Concrete structurality law on `powerFormulaFunctor S`: `Φ ⊢_X Ψ` implies
`substSet f Φ ⊢_Y substSet f Ψ` for every variable substitution `f : X → Y`. -/
theorem substSet_entails {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S)) {X Y : Type u} (f : X → Y)
    {Φ Ψ : Set (Formula S X)} (h : C.Entails X Φ Ψ) :
    C.Entails Y (substSet f Φ) (substSet f Ψ) :=
  C.structural (TypeCat.ofHom f) h

/-! ### Part 4: Inverse Substitution on Closed Theories and the Quotient Bijection -/

/-- Closed theories are preserved by right-adjoint inverse substitution: if `y : 𝒜.obj Y` is closed
under `(C.comp Y).toClosureOperator`, then `f_*(y) = SupLat.homRightAdj (𝒜.map f) y` is closed
under `(C.comp X).toClosureOperator`. -/
theorem isClosed_homRightAdj {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {X Y : Type u} (f : X ⟶ Y) {y : 𝒜.obj Y}
    (hy : (C.comp Y).toClosureOperator.IsClosed y) :
    (C.comp X).toClosureOperator.IsClosed (SupLat.homRightAdj (𝒜.map f) y) := by
  rw [SupConsequenceRel.isClosed_iff_forall_entails_le] at hy ⊢
  intro z hz
  have h1 := C.structural f hz
  have hcounit := (SupLat.galoisConnection_homRightAdj (𝒜.map f)).l_u_le y
  have h2 := (C.comp Y).trans ((C.comp Y).ge_sub hcounit) h1
  exact (SupLat.galoisConnection_homRightAdj (𝒜.map f) z y).mp (hy ((𝒜.map f) z) h2)

/-- Join-fixpoint form of inverse-substitution closure preservation: if
`y = sSup {w | y ⊢_Y w}`, then `f_*(y) = sSup {z | f_*(y) ⊢_X z}`. -/
theorem homRightAdj_eq_sSup_of_eq_sSup {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) {X Y : Type u} (f : X ⟶ Y) {y : 𝒜.obj Y}
    (hy : y = sSup {w : 𝒜.obj Y | C.Entails Y y w}) :
    SupLat.homRightAdj (𝒜.map f) y =
      sSup {z : 𝒜.obj X | C.Entails X (SupLat.homRightAdj (𝒜.map f) y) z} := by
  have hyClosed : (C.comp Y).toClosureOperator.IsClosed y :=
    ((C.comp Y).isClosed_iff_forall_entails_le y).mpr fun w hw => hy ▸ le_sSup hw
  exact ((C.isClosed_homRightAdj f hyClosed).closure_eq).symm

/-- Restricted meet-preserving inverse substitution `f_{γ,*} : A_γ Y → A_γ X` on closed
theories. -/
def closedRightAdjSInfHom {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {X Y : Type u} (f : X ⟶ Y) :
    sInfHom (closedTheoriesSupLat ((C.comp Y).toClosureOperator))
      (closedTheoriesSupLat ((C.comp X).toClosureOperator)) where
  toFun y := ⟨SupLat.homRightAdj (𝒜.map f) y.1, C.isClosed_homRightAdj f y.2⟩
  map_sInf' T := by
    apply Subtype.ext
    change SupLat.homRightAdj (𝒜.map f)
        ((sInf T : (C.comp Y).toClosureOperator.Closeds) : 𝒜.obj Y) =
      ((sInf ((fun y : (C.comp Y).toClosureOperator.Closeds =>
        (⟨SupLat.homRightAdj (𝒜.map f) y.1, C.isClosed_homRightAdj f y.2⟩ :
          (C.comp X).toClosureOperator.Closeds)) '' T) :
          (C.comp X).toClosureOperator.Closeds) : 𝒜.obj X)
    rw [closureCloseds_coe_sInf, closureCloseds_coe_sInf,
      map_sInf (SupLat.homRightAdj (𝒜.map f)), Set.image_image, Set.image_image]

/-- Direct-image substitution `f_γ^* : A_γ X → A_γ Y` on closed theories (`x ↦ γ_Y(f^*(x))`). -/
def closedSubstMap {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {X Y : Type u} (f : X ⟶ Y)
    (x : (C.comp X).toClosureOperator.Closeds) : (C.comp Y).toClosureOperator.Closeds :=
  closureQuotientHom ((C.comp Y).toClosureOperator) ((𝒜.map f) x.1)

/-- Coercion of `C.closedSubstMap f x` to `𝒜.obj Y` evaluates `γ_Y ((𝒜.map f) x.1)`. -/
@[simp, grind =] theorem closedSubstMap_coe {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) {X Y : Type u} (f : X ⟶ Y)
    (x : (C.comp X).toClosureOperator.Closeds) :
    (C.closedSubstMap f x : 𝒜.obj Y) = (C.comp Y).toClosureOperator ((𝒜.map f) x.1) := rfl

/-- Galois connection `f_γ^* ⊣ f_{γ,*}` between closed-theory suplattices `A_γ X` and `A_γ Y`. -/
theorem galoisConnection_closedSubstMap {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {X Y : Type u} (f : X ⟶ Y) :
    GaloisConnection (C.closedSubstMap f) (C.closedRightAdjSInfHom f) := by
  intro x y
  change (C.comp Y).toClosureOperator ((𝒜.map f) x.1) ≤ y.1 ↔
    x.1 ≤ SupLat.homRightAdj (𝒜.map f) y.1
  have hcl : (C.comp Y).toClosureOperator ((𝒜.map f) x.1) ≤ y.1 ↔ (𝒜.map f) x.1 ≤ y.1 :=
    ⟨fun h => (((C.comp Y).toClosureOperator).le_closure _).trans h,
     fun h => (((C.comp Y).toClosureOperator).monotone h).trans_eq y.2.closure_eq⟩
  exact hcl.trans (SupLat.galoisConnection_homRightAdj (𝒜.map f) x.1 y.1)

/-- Key closure-naturality identity `γ_Y(f^*(γ_X(x))) = γ_Y(f^*(x))`. -/
theorem closure_map_closure_eq {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {X Y : Type u} (f : X ⟶ Y) (x : 𝒜.obj X) :
    (C.comp Y).toClosureOperator ((𝒜.map f) ((C.comp X).toClosureOperator x)) =
      (C.comp Y).toClosureOperator ((𝒜.map f) x) := by
  apply le_antisymm
  · have hent := C.structural f ((C.comp X).entails_closure x)
    have hle := ((C.comp Y).rel_iff_le_toClosureOperator _ _).mp hent
    exact (((C.comp Y).toClosureOperator).monotone hle).trans_eq
      (((C.comp Y).toClosureOperator).idempotent _)
  · exact ((C.comp Y).toClosureOperator).monotone
      (SupLat.hom_monotone (𝒜.map f) (((C.comp X).toClosureOperator).le_closure x))

end StructuralConsequenceRel

/-- Closed-theories quotient functor `𝒜_γ : Type u ⥤ SupLat.{u}` associated to
`C : StructuralConsequenceRel 𝒜`, sending `X` to `A_γ X` and `f : X ⟶ Y` to `x ↦ γ_Y(f^*(x))`. -/
@[simps obj]
def closedTheoriesFunctor {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜) :
    Type u ⥤ SupLat.{u} where
  obj X := closedTheoriesSupLat ((C.comp X).toClosureOperator)
  map f := SupLat.ofHom (sSupHomOfGaloisConnection (C.galoisConnection_closedSubstMap f))
  map_id X := by
    apply SupLat.hom_ext; intro x; apply Subtype.ext
    change (C.comp X).toClosureOperator ((𝒜.map (𝟙 X)) x.1) = x.1
    rw [𝒜.map_id, SupLat.id_apply, x.2.closure_eq]
  map_comp {_ Y Z} f g := by
    apply SupLat.hom_ext; intro x; apply Subtype.ext
    change (C.comp Z).toClosureOperator ((𝒜.map (f ≫ g)) x.1) =
      (C.comp Z).toClosureOperator ((𝒜.map g) ((C.comp Y).toClosureOperator ((𝒜.map f) x.1)))
    rw [C.closure_map_closure_eq g ((𝒜.map f) x.1), 𝒜.map_comp, SupLat.comp_apply]

/-- Carrier value of `(closedTheoriesFunctor C).map f x` evaluates `γ_Y ((𝒜.map f) x.1)`. -/
@[simp, grind =] theorem closedTheoriesFunctor_map_coe {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) {X Y : Type u} (f : X ⟶ Y)
    (x : (C.comp X).toClosureOperator.Closeds) :
    (dsimp% Subtype.val ((closedTheoriesFunctor C).map f x)) =
      (C.comp Y).toClosureOperator ((𝒜.map f) x.1) := rfl

/-- Right adjoint `f_{γ,*}` of `(closedTheoriesFunctor C).map f` restricts `f_*` to closed
theories. -/
@[simp, grind =] theorem homRightAdj_closedTheoriesFunctor_map_coe {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) {X Y : Type u} (f : X ⟶ Y)
    (y : (C.comp Y).toClosureOperator.Closeds) :
    Subtype.val (SupLat.homRightAdj ((closedTheoriesFunctor C).map f) y) =
      SupLat.homRightAdj (𝒜.map f) y.1 :=
  congrArg Subtype.val ((SupLat.galoisConnection_homRightAdj
    ((closedTheoriesFunctor C).map f)).u_unique (b := y)
      (C.galoisConnection_closedSubstMap f) (fun _ => rfl))

/-- Canonical surjective natural transformation `γ : 𝒜 ⟶ closedTheoriesFunctor C` sending each
`x : 𝒜.obj X` to its closure `γ_X(x)` in `A_γ X`. -/
def closedTheoriesNatTrans {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜) :
    𝒜 ⟶ closedTheoriesFunctor C where
  app X := closureQuotientHom ((C.comp X).toClosureOperator)
  naturality {_ _} f := by
    apply SupLat.hom_ext; intro x; apply Subtype.ext
    exact (C.closure_map_closure_eq f x).symm

/-- Coercion of `(closedTheoriesNatTrans C).app X x` evaluates `(C.comp X).toClosureOperator x`. -/
@[simp, grind =] theorem closedTheoriesNatTrans_app_coe {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) (X : Type u) (x : 𝒜.obj X) :
    (dsimp% Subtype.val ((closedTheoriesNatTrans C).app X x)) =
      (C.comp X).toClosureOperator x := rfl

/-- `closedTheoriesNatTrans C : 𝒜 ⟶ closedTheoriesFunctor C` is a functorial surjection. -/
theorem isFuncSurjection_closedTheoriesNatTrans {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) : IsFuncSurjection (closedTheoriesNatTrans C) :=
  fun X => closureQuotientHom_surjective ((C.comp X).toClosureOperator)

/-- Categorical epimorphism instance on `closedTheoriesNatTrans C`. -/
instance instEpiClosedTheoriesNatTrans {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) : Epi (closedTheoriesNatTrans C) :=
  (isFuncSurjection_iff_epi (closedTheoriesNatTrans C)).mp
    (isFuncSurjection_closedTheoriesNatTrans C)

/-- Structural consequence relation on `𝒜` induced by any morphism `e : 𝒜 ⟶ ℬ` in
`Type u ⥤ SupLat.{u}`, defined componentwise by `x ⊢_X y ↔ e.app X y ≤ e.app X x`. -/
def StructuralConsequenceRel.ofNatTrans {𝒜 ℬ : Type u ⥤ SupLat.{u}} (e : 𝒜 ⟶ ℬ) :
    StructuralConsequenceRel 𝒜 where
  comp X := SupConsequenceRel.ofClosureOperator (kerClosure (e.app X))
  structural {X Y} f {x y} hxy := by
    change y ≤ kerClosure (e.app X) x at hxy
    change (𝒜.map f) y ≤ kerClosure (e.app Y) ((𝒜.map f) x)
    rw [kerClosure_apply, ← (SupLat.galoisConnection_homRightAdj (e.app X)).le_iff_le] at hxy
    rw [kerClosure_apply, ← (SupLat.galoisConnection_homRightAdj (e.app Y)).le_iff_le,
      ← natTrans_map_app_apply e f y, ← natTrans_map_app_apply e f x]
    exact SupLat.hom_monotone (ℬ.map f) hxy

/-- Entailment in `StructuralConsequenceRel.ofNatTrans e` holds iff `e.app X y ≤ e.app X x`. -/
@[simp, grind =] theorem StructuralConsequenceRel.ofNatTrans_entails_iff
    {𝒜 ℬ : Type u ⥤ SupLat.{u}} (e : 𝒜 ⟶ ℬ) (X : Type u) (x y : 𝒜.obj X) :
    (StructuralConsequenceRel.ofNatTrans e).Entails X x y ↔ e.app X y ≤ e.app X x :=
  ((SupLat.galoisConnection_homRightAdj (e.app X)) y (e.app X x)).symm

/-- Associated closure operator of `(StructuralConsequenceRel.ofNatTrans e).comp X` equals
`kerClosure (e.app X)`. -/
@[simp] theorem StructuralConsequenceRel.ofNatTrans_toClosureOperator {𝒜 ℬ : Type u ⥤ SupLat.{u}}
    (e : 𝒜 ⟶ ℬ) (X : Type u) :
    ((StructuralConsequenceRel.ofNatTrans e).comp X).toClosureOperator = kerClosure (e.app X) :=
  (consequenceRelEquivClosureOperator (𝒜.obj X)).right_inv (kerClosure (e.app X))

/-- Structural consequence relation on `𝒜` extracted from a functorial quotient `Q`. -/
def FuncQuotient.toStructuralConsequenceRel {𝒜 : Type u ⥤ SupLat.{u}} (Q : FuncQuotient 𝒜) :
    StructuralConsequenceRel 𝒜 :=
  Quotient.liftOn Q (fun s => StructuralConsequenceRel.ofNatTrans s.hom)
    fun s₁ s₂ ⟨iso, hcomp⟩ => by
      rw [StructuralConsequenceRel.ext_iff_entails]
      intro X x y
      rw [StructuralConsequenceRel.ofNatTrans_entails_iff,
        StructuralConsequenceRel.ofNatTrans_entails_iff]
      have hX : s₁.hom.app X ≫ (iso.app X).hom = s₂.hom.app X := NatTrans.congr_app hcomp X
      have hx : s₂.hom.app X x = (iso.app X).hom (s₁.hom.app X x) :=
        (ConcreteCategory.congr_hom hX x).symm.trans (SupLat.comp_apply _ _ x)
      have hy : s₂.hom.app X y = (iso.app X).hom (s₁.hom.app X y) :=
        (ConcreteCategory.congr_hom hX y).symm.trans (SupLat.comp_apply _ _ y)
      rw [hx, hy]
      exact (SupLat.isoToOrderIso (iso.app X)).map_rel_iff.symm

/-- Evaluating `FuncQuotient.toStructuralConsequenceRel` on `FuncQuotient.mk q hq` yields
`StructuralConsequenceRel.ofNatTrans q`. -/
@[simp, grind =] theorem FuncQuotient.toStructuralConsequenceRel_mk {𝒜 ℬ : Type u ⥤ SupLat.{u}}
    (q : 𝒜 ⟶ ℬ) (hq : IsFuncSurjection q) :
    (FuncQuotient.mk q hq).toStructuralConsequenceRel = StructuralConsequenceRel.ofNatTrans q :=
  rfl

/-- Functorial quotient `FuncQuotient 𝒜` induced by `C : StructuralConsequenceRel 𝒜`. -/
def StructuralConsequenceRel.toFuncQuotient {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) : FuncQuotient 𝒜 :=
  FuncQuotient.mk (closedTheoriesNatTrans C) (isFuncSurjection_closedTheoriesNatTrans C)

/-- Componentwise order isomorphism `q_{X,*} : ℬ.obj X ≃o A_γ X` induced by the right adjoint of a
functorial surjection `q : 𝒜 ↠ ℬ`. -/
def surjectionComponentOrderIso {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ)
    (hq : IsFuncSurjection q) (X : Type u) :
    ℬ.obj X ≃o ((closedTheoriesFunctor (StructuralConsequenceRel.ofNatTrans q)).obj X) where
  toFun b :=
    ⟨SupLat.homRightAdj (q.app X) b, by
      rw [StructuralConsequenceRel.ofNatTrans_toClosureOperator,
        (kerClosure (q.app X)).isClosed_iff]
      exact (SupLat.galoisConnection_homRightAdj (q.app X)).u_l_u_eq_u b⟩
  invFun w := q.app X w.1
  left_inv b := apply_rightAdj_of_surjective (hq X) b
  right_inv w := by
    apply Subtype.ext
    let a : 𝒜.obj X := w.1
    have hcl : ((StructuralConsequenceRel.ofNatTrans q).comp X).toClosureOperator a = a :=
      w.2.closure_eq
    rw [StructuralConsequenceRel.ofNatTrans_toClosureOperator, kerClosure_apply] at hcl
    exact hcl
  map_rel_iff' {b₁ b₂} := by
    have hinj := (SupLat.surjective_iff_injective_rightAdj (q.app X)).mp (hq X)
    exact (injective_iff_orderEmbedding_of_galoisConnection_right
      (SupLat.galoisConnection_homRightAdj (q.app X))).mp hinj b₁ b₂

/-- Naturality identity `f_γ^*(q_{X,*}(b)) = q_{Y,*}((ℬ.map f)(b))` assembling the componentwise
right-adjoint isomorphisms into a natural isomorphism `ℬ ≅ 𝒜_γ`. -/
theorem closedSubstMap_homRightAdj_eq {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ)
    (hq : IsFuncSurjection q) {X Y : Type u} (f : X ⟶ Y) (b : ℬ.obj X) :
    (closedTheoriesFunctor (StructuralConsequenceRel.ofNatTrans q)).map f
        (surjectionComponentOrderIso q hq X b) =
      surjectionComponentOrderIso q hq Y ((ℬ.map f) b) := by
  apply Subtype.ext
  change ((StructuralConsequenceRel.ofNatTrans q).comp Y).toClosureOperator
      ((𝒜.map f) (SupLat.homRightAdj (q.app X) b)) =
    SupLat.homRightAdj (q.app Y) ((ℬ.map f) b)
  have hqb : q.app X (SupLat.homRightAdj (q.app X) b) = b :=
    apply_rightAdj_of_surjective (hq X) b
  rw [StructuralConsequenceRel.ofNatTrans_toClosureOperator, kerClosure_apply,
    ← natTrans_map_app_apply q f (SupLat.homRightAdj (q.app X) b), hqb]

/-- Canonical natural isomorphism `ℬ ≅ closedTheoriesFunctor (StructuralConsequenceRel.ofNatTrans
q)` for any functorial surjection `q : 𝒜 ↠ ℬ`, given componentwise by `q_{X,*}`. -/
def surjectionNatIsoClosedTheories {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ)
    (hq : IsFuncSurjection q) :
    ℬ ≅ closedTheoriesFunctor (StructuralConsequenceRel.ofNatTrans q) :=
  NatIso.ofComponents
    (fun X => SupLat.Iso.mk (surjectionComponentOrderIso q hq X))
    (fun f => by apply SupLat.hom_ext; intro b; exact (closedSubstMap_homRightAdj_eq q hq f b).symm)

/-- `surjectionNatIsoClosedTheories q hq` intertwines `q` with `closedTheoriesNatTrans`. -/
@[simp, reassoc]
theorem comp_surjectionNatIsoClosedTheories_hom {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ)
    (hq : IsFuncSurjection q) :
    q ≫ (surjectionNatIsoClosedTheories q hq).hom =
      closedTheoriesNatTrans (StructuralConsequenceRel.ofNatTrans q) := by
  ext X a; apply Subtype.ext
  change SupLat.homRightAdj (q.app X) (q.app X a) =
    ((StructuralConsequenceRel.ofNatTrans q).comp X).toClosureOperator a
  rw [StructuralConsequenceRel.ofNatTrans_toClosureOperator, kerClosure_apply]

/-- Bijective correspondence between structural consequence relations on `𝒜 : Type u ⥤ SupLat.{u}`
and functorial quotients `FuncQuotient 𝒜` in `Type u ⥤ SupLat.{u}`. -/
def structuralConsequenceRelEquivFuncQuotient (𝒜 : Type u ⥤ SupLat.{u}) :
    StructuralConsequenceRel 𝒜 ≃ FuncQuotient 𝒜 where
  toFun := StructuralConsequenceRel.toFuncQuotient
  invFun := FuncQuotient.toStructuralConsequenceRel
  left_inv C := by
    rw [StructuralConsequenceRel.ext_iff_entails]
    intro X x y
    change (StructuralConsequenceRel.ofNatTrans (closedTheoriesNatTrans C)).Entails X x y ↔
      C.Entails X x y
    rw [StructuralConsequenceRel.ofNatTrans_entails_iff]
    let j := (C.comp X).toClosureOperator
    have hle : (closedTheoriesNatTrans C).app X y ≤ (closedTheoriesNatTrans C).app X x ↔
        j y ≤ j x := Iff.rfl
    have hj : j y ≤ j x ↔ y ≤ j x :=
      ⟨fun h => (j.le_closure y).trans h, fun h => (j.monotone h).trans_eq (j.idempotent x)⟩
    exact hle.trans (hj.trans ((C.comp X).rel_iff_le_toClosureOperator x y).symm)
  right_inv Q := by
    refine Quotient.inductionOn Q fun s => ?_
    change FuncQuotient.mk
      (closedTheoriesNatTrans (StructuralConsequenceRel.ofNatTrans s.hom))
      (isFuncSurjection_closedTheoriesNatTrans (StructuralConsequenceRel.ofNatTrans s.hom)) =
      FuncQuotient.mk s.hom s.surj
    rw [FuncQuotient.mk_eq_mk_iff]
    refine ⟨(surjectionNatIsoClosedTheories s.hom s.surj).symm, ?_⟩
    rw [← cancel_mono (surjectionNatIsoClosedTheories s.hom s.surj).hom, Category.assoc,
      Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, comp_surjectionNatIsoClosedTheories_hom]

/-! ### Part 5: Adjoining Generalized Elements, Axiom Schemes, and Propositional Benchmark -/

/-- Evaluation of a generalized element `a : p ⟶ underlyingSetFunctor 𝒜` at `X` and `i`, typed
directly in `(𝒜.obj X).carrier`. -/
abbrev genElemEval {𝒜 : Type u ⥤ SupLat.{u}} {p : Type u ⥤ Type u}
    (a : p ⟶ underlyingSetFunctor 𝒜) (X : Type u) (i : p.obj X) : 𝒜.obj X :=
  a.app X i

namespace StructuralConsequenceRel

/-- Adjoin a generalized element `a : p ⟶ underlyingSetFunctor 𝒜` (`p : Type u ⥤ Type u`) as axioms
to `C`, defining `x ⊢_X^a y ↔ x ⊔ (⨆ i : p.obj X, a.app X i) ⊢_X y`. -/
def adjoinGenElem {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {p : Type u ⥤ Type u} (a : p ⟶ underlyingSetFunctor 𝒜) :
    StructuralConsequenceRel 𝒜 where
  comp X :=
    { rel := fun x y => C.Entails X (x ⊔ ⨆ i : p.obj X, genElemEval a X i) y
      refl := fun _ => (C.comp X).ge_sub le_sup_left
      trans := fun hxy hyz =>
        (C.comp X).trans ((C.comp X).rel_sup hxy ((C.comp X).ge_sub le_sup_right)) hyz
      ge_sub := fun hyx => (C.comp X).ge_sub (hyx.trans le_sup_left)
      sSup_closed := fun x => (C.comp X).sSup_closed (x ⊔ ⨆ i : p.obj X, genElemEval a X i) }
  structural {X Y} f {x _} hxy := by
    have h1 := C.structural f hxy
    have hle : (𝒜.map f) (x ⊔ ⨆ i : p.obj X, genElemEval a X i) ≤
        (𝒜.map f) x ⊔ ⨆ j : p.obj Y, genElemEval a Y j := by
      rw [SupLat.hom_map_sup, SupLat.hom_map_iSup]
      refine sup_le_sup_left (iSup_le fun i => ?_) ((𝒜.map f) x)
      have hnat : (𝒜.map f) (genElemEval a X i) = genElemEval a Y (p.map f i) :=
        (CategoryTheory.types_congr_hom (a.naturality f) i).symm
      rw [hnat]
      exact le_iSup (genElemEval a Y) (p.map f i)
    exact (C.comp Y).trans ((C.comp Y).ge_sub hle) h1

/-- Entailment formula for `C.adjoinGenElem a`. -/
@[simp, grind =] theorem adjoinGenElem_entails_iff {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) {p : Type u ⥤ Type u} (a : p ⟶ underlyingSetFunctor 𝒜)
    (X : Type u) (x y : 𝒜.obj X) :
    (C.adjoinGenElem a).Entails X x y ↔
      C.Entails X (x ⊔ ⨆ i : p.obj X, genElemEval a X i) y := Iff.rfl

/-- Adjoining a generalized element `a` produces a consequence relation at least as strong as
`C`. -/
theorem le_adjoinGenElem {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {p : Type u ⥤ Type u} (a : p ⟶ underlyingSetFunctor 𝒜) :
    C ≤ C.adjoinGenElem a :=
  fun X _ _ h => (C.comp X).trans ((C.comp X).ge_sub le_sup_left) h

/-- Every generalized-element instance `a.app X i` is entailed by `⊥` in `C.adjoinGenElem a`. -/
theorem bot_entails_adjoinGenElem_app {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {p : Type u ⥤ Type u} (a : p ⟶ underlyingSetFunctor 𝒜) (X : Type u) (i : p.obj X) :
    (C.adjoinGenElem a).Entails X ⊥ (genElemEval a X i) :=
  (C.comp X).ge_sub ((le_iSup (genElemEval a X) i).trans le_sup_right)

/-- Closed theories of `C.adjoinGenElem a` at `X` are precisely the `C`-closed theories containing
every axiom `a.app X i` (`i : p.obj X`). -/
theorem isClosed_adjoinGenElem_iff {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜)
    {p : Type u ⥤ Type u} (a : p ⟶ underlyingSetFunctor 𝒜) (X : Type u) (w : 𝒜.obj X) :
    ((C.adjoinGenElem a).comp X).toClosureOperator.IsClosed w ↔
      (C.comp X).toClosureOperator.IsClosed w ∧ ∀ i : p.obj X, genElemEval a X i ≤ w := by
  rw [SupConsequenceRel.isClosed_iff_forall_entails_le,
    SupConsequenceRel.isClosed_iff_forall_entails_le]
  constructor
  · intro h
    refine ⟨fun y hy => h y ((C.comp X).trans ((C.comp X).ge_sub le_sup_left) hy),
      fun i => h (genElemEval a X i) (C.bot_entails_adjoinGenElem_app a X i |> fun hb =>
        (C.comp X).trans ((C.comp X).ge_sub (sup_le_sup_right bot_le _)) hb)⟩
  · rintro ⟨hC, ha⟩ y hy
    change C.Entails X (w ⊔ ⨆ i : p.obj X, genElemEval a X i) y at hy
    rw [sup_eq_left.mpr (iSup_le ha)] at hy
    exact hC y hy

end StructuralConsequenceRel

/-- Yoneda generalized element `coyoneda.obj (op X₀) ⟶ underlyingSetFunctor 𝒜` corresponding to
`a₀ : 𝒜.obj X₀`, sending `σ : X₀ ⟶ Y` to `(𝒜.map σ) a₀`. -/
@[simps]
def yonedaGenElem (𝒜 : Type u ⥤ SupLat.{u}) {X₀ : Type u} (a₀ : 𝒜.obj X₀) :
    coyoneda.obj (Opposite.op X₀) ⟶ underlyingSetFunctor 𝒜 where
  app _ := TypeCat.ofHom (fun σ => (𝒜.map σ) a₀)
  naturality _ _ f := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext σ
    change (𝒜.map (σ ≫ f)) a₀ = (𝒜.map f) ((𝒜.map σ) a₀)
    rw [𝒜.map_comp, SupLat.comp_apply]

/-- Yoneda bijection identifying generalized elements `coyoneda.obj (op X₀) ⟶ underlyingSetFunctor
𝒜` with elements of `(𝒜.obj X₀).carrier`. -/
@[simps]
def yonedaGenElemEquiv (𝒜 : Type u ⥤ SupLat.{u}) (X₀ : Type u) :
    (coyoneda.obj (Opposite.op X₀) ⟶ underlyingSetFunctor 𝒜) ≃ (𝒜.obj X₀).carrier where
  toFun α := α.app X₀ (𝟙 X₀)
  invFun a₀ := yonedaGenElem 𝒜 a₀
  left_inv α := by
    apply NatTrans.ext; funext Y; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext σ
    have hnat := CategoryTheory.types_congr_hom (α.naturality σ) (𝟙 X₀)
    change α.app Y (𝟙 X₀ ≫ σ) = (𝒜.map σ) (α.app X₀ (𝟙 X₀)) at hnat
    rw [Category.id_comp] at hnat
    exact hnat.symm
  right_inv a₀ := by
    change (𝒜.map (𝟙 X₀)) a₀ = a₀
    rw [𝒜.map_id, SupLat.id_apply]

/-- Adjoin the substitution-closed axiom scheme generated by `a₀ : 𝒜.obj X₀` via
`yonedaGenElem 𝒜 a₀`. -/
def StructuralConsequenceRel.adjoinAxiomScheme {𝒜 : Type u ⥤ SupLat.{u}}
    (C : StructuralConsequenceRel 𝒜) {X₀ : Type u} (a₀ : 𝒜.obj X₀) :
    StructuralConsequenceRel 𝒜 :=
  C.adjoinGenElem (yonedaGenElem 𝒜 a₀)

/-- Explicit entailment formula when adjoining an axiom scheme `a₀ : 𝒜.obj X₀`:
`x ⊢_Y^{a₀} y ↔ x ⊔ (⨆ σ : X₀ ⟶ Y, (𝒜.map σ) a₀) ⊢_Y y`. -/
@[simp, grind =] theorem StructuralConsequenceRel.adjoinAxiomScheme_entails_iff
    {𝒜 : Type u ⥤ SupLat.{u}} (C : StructuralConsequenceRel 𝒜) {X₀ : Type u} (a₀ : 𝒜.obj X₀)
    (Y : Type u) (x y : 𝒜.obj Y) :
    (C.adjoinAxiomScheme a₀).Entails Y x y ↔
      C.Entails Y (x ⊔ ⨆ σ : X₀ ⟶ Y, (𝒜.map σ) a₀) y := Iff.rfl

/-- Concrete formula-level characterization of adjoining a single formula axiom scheme `{φ₀}` on
`powerFormulaFunctor S`: entailment in context `Y` adjoins `{φ₀.substMap σ | σ : X₀ → Y}`. -/
theorem StructuralConsequenceRel.adjoinSingletonFormula_entails_iff {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S)) {X₀ : Type u} (φ₀ : Formula S X₀)
    (Y : Type u) (Φ Ψ : Set (Formula S Y)) :
    (C.adjoinAxiomScheme (formulaSet ({φ₀} : Set (Formula S X₀)))).Entails
      Y (formulaSet Φ) (formulaSet Ψ) ↔
      C.Entails Y (formulaSet (Φ ∪ Set.range (fun σ : X₀ → Y => φ₀.substMap σ)))
        (formulaSet Ψ) := by
  rw [StructuralConsequenceRel.adjoinAxiomScheme_entails_iff]
  have hsup : (dsimp% (⨆ σ : X₀ ⟶ Y,
        (powerFormulaFunctor S).map σ (formulaSet ({φ₀} : Set (Formula S X₀))))) =
      Set.range (fun σ : X₀ → Y => φ₀.substMap σ) := by
    ext ψ
    simp only [Set.mem_range]
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, hψ⟩
      change ψ ∈ substSet σ ({φ₀} : Set (Formula S X₀)) at hψ
      rw [substSet_singleton, Set.mem_singleton_iff] at hψ
      exact ⟨σ, hψ.symm⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨_, ⟨TypeCat.ofHom σ, rfl⟩, ?_⟩
      change φ₀.substMap σ ∈ substSet σ ({φ₀} : Set (Formula S X₀))
      rw [substSet_singleton]; exact Set.mem_singleton _
  have hjoin : (formulaSet Φ ⊔
      ⨆ σ : X₀ ⟶ Y, (powerFormulaFunctor S).map σ (formulaSet ({φ₀} : Set (Formula S X₀)))) =
      formulaSet (Φ ∪ Set.range (fun σ : X₀ → Y => φ₀.substMap σ)) :=
    congrArg (Φ ∪ ·) hsup
  rw [hjoin]

private theorem evalWith_substMap {S : AlgSignature.{u}} (A : SigmaAlg S) {X Y : Type u}
    (f : X → Y) (v : Y → A.Carrier) (φ : Formula S X) :
    A.evalWith (v ∘ f) φ = A.evalWith v (φ.substMap f) := by
  induction φ with
  | var _ => rfl
  | app op φs ih =>
      rw [SigmaAlg.evalWith_app, Formula.substMap_app, SigmaAlg.evalWith_app]
      congr 1; funext i; exact ih i

/-- Classical Boolean semantic consequence relation on `powerFormulaFunctor propSignature`, where
`Φ ⊢_X Ψ` iff every truth valuation `v : X → Bool` satisfying `Φ` also satisfies `Ψ`. -/
def boolPropConsequenceRel : StructuralConsequenceRel (powerFormulaFunctor propSignature) where
  comp X :=
    { rel := fun (Φ Ψ : Set (Formula propSignature X)) =>
        ∀ v : X → Bool, (∀ φ ∈ Φ, boolPropAlg.evalWith v φ = true) →
          ∀ ψ ∈ Ψ, boolPropAlg.evalWith v ψ = true
      refl := fun _ _ h => h
      trans := fun h₁ h₂ v hv => h₂ v (h₁ v hv)
      ge_sub := fun hle _ hv ψ hψ => hv ψ (hle hψ)
      sSup_closed := fun _ v hv ψ hψ => by
        rcases Set.mem_sUnion.mp hψ with ⟨Ψ, hΨ, hψΨ⟩; exact hΨ v hv ψ hψΨ }
  structural {X _} f {Φ Ψ} h v hv ψ hψ := by
    let Φ' : Set (Formula propSignature X) := Φ
    let Ψ' : Set (Formula propSignature X) := Ψ
    rcases (mem_substSet_iff f Ψ' ψ).mp hψ with ⟨ψ₀, hψ₀, rfl⟩
    have hv₀ : ∀ φ₀ ∈ Φ', boolPropAlg.evalWith (v ∘ f) φ₀ = true := fun φ₀ hφ₀ =>
      (evalWith_substMap boolPropAlg f v φ₀).trans
        (hv _ ((mem_substSet_iff f Φ' _).mpr ⟨φ₀, hφ₀, rfl⟩))
    exact (evalWith_substMap boolPropAlg f v ψ₀) ▸ h (v ∘ f) hv₀ ψ₀ hψ₀

/-- Propositional identity-implication axiom `p → p` in one variable `PUnit`. -/
def propIdImpAxiom : Formula propSignature PUnit :=
  propImp (Formula.var PUnit.unit) (Formula.var PUnit.unit)

private theorem propIdImpAxiom_substMap {Y : Type} (σ : PUnit → Y) :
    propIdImpAxiom.substMap σ =
      propImp (Formula.var (σ PUnit.unit)) (Formula.var (σ PUnit.unit)) := by
  change @Formula.app propSignature Y PropOp.imp _ = @Formula.app propSignature Y PropOp.imp _
  congr 1; funext i; dsimp; split_ifs <;> rfl

/-- Non-vacuity benchmark on `powerFormulaFunctor propSignature`: adjoining the `p → p` axiom
scheme (`propIdImpAxiom`) to `botRel` yields a strictly intermediate structural consequence
relation between `⊥`, `boolPropConsequenceRel`, and `⊤`, inducing four distinct quotients. -/
theorem propAxiomScheme_strict_chain :
    (⊥ : StructuralConsequenceRel (powerFormulaFunctor propSignature)) <
      (StructuralConsequenceRel.botRel (powerFormulaFunctor propSignature)).adjoinAxiomScheme
        (formulaSet ({propIdImpAxiom} : Set (Formula propSignature PUnit))) ∧
    (StructuralConsequenceRel.botRel (powerFormulaFunctor propSignature)).adjoinAxiomScheme
        (formulaSet ({propIdImpAxiom} : Set (Formula propSignature PUnit))) <
      boolPropConsequenceRel ∧
    boolPropConsequenceRel <
      (⊤ : StructuralConsequenceRel (powerFormulaFunctor propSignature)) := by
  refine ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne le_top ?_⟩
  · intro hEq
    rw [← StructuralConsequenceRel.botRel_eq_bot] at hEq
    have hEnt : ((StructuralConsequenceRel.botRel
        (powerFormulaFunctor propSignature)).adjoinAxiomScheme
        (formulaSet ({propIdImpAxiom} : Set (Formula propSignature PUnit)))).Entails Bool
        (formulaSet ∅) (formulaSet {propImp (Formula.var false) (Formula.var false)}) := by
      rw [StructuralConsequenceRel.adjoinSingletonFormula_entails_iff,
        StructuralConsequenceRel.botRel_entails_iff]
      change ({propImp (Formula.var false) (Formula.var false)} :
        Set (Formula propSignature Bool)) ⊆
        ∅ ∪ Set.range (fun σ : PUnit → Bool => propIdImpAxiom.substMap σ)
      rw [Set.empty_union, Set.singleton_subset_iff]
      exact ⟨fun _ => false, propIdImpAxiom_substMap (fun _ => false)⟩
    rw [← hEq, StructuralConsequenceRel.botRel_entails_iff] at hEnt
    exact Set.notMem_empty _ (Set.singleton_subset_iff.mp hEnt)
  · intro X Φ Ψ hEnt
    have hEnt' := (StructuralConsequenceRel.adjoinSingletonFormula_entails_iff
      (StructuralConsequenceRel.botRel (powerFormulaFunctor propSignature))
      propIdImpAxiom X Φ Ψ).mp hEnt
    rw [StructuralConsequenceRel.botRel_entails_iff] at hEnt'
    intro v hv ψ hψ
    rcases hEnt' hψ with hψΦ | ⟨σ, rfl⟩
    · exact hv ψ hψΦ
    · refine (evalWith_substMap boolPropAlg σ v propIdImpAxiom).symm.trans ?_
      change (!(v (σ PUnit.unit)) || v (σ PUnit.unit)) = true
      cases v (σ PUnit.unit) <;> rfl
  · intro hEq
    have hTop : boolPropConsequenceRel.Entails Bool
        (formulaSet ∅) (formulaSet {propTop Bool}) := by
      intro v _ ψ hψ
      rw [Set.mem_singleton_iff.mp hψ]
      exact boolPropAlg_evalWith_top v
    rw [← hEq, StructuralConsequenceRel.adjoinSingletonFormula_entails_iff,
      StructuralConsequenceRel.botRel_entails_iff] at hTop
    change ({propTop Bool} : Set (Formula propSignature Bool)) ⊆
      ∅ ∪ Set.range (fun σ : PUnit → Bool => propIdImpAxiom.substMap σ) at hTop
    rw [Set.empty_union, Set.singleton_subset_iff] at hTop
    rcases hTop with ⟨σ, hσ⟩
    dsimp at hσ
    rw [propIdImpAxiom_substMap] at hσ; cases hσ
  · intro hEq
    have hTopB : (⊤ : StructuralConsequenceRel (powerFormulaFunctor propSignature)).Entails Bool
        (formulaSet ∅) (formulaSet {propBot Bool}) := fun _ h => h.elim
    rw [← hEq] at hTopB
    have hb : boolPropAlg.evalWith (fun _ => false) (propBot Bool) = true :=
      hTopB (fun _ => false) (fun _ h => h.elim) (propBot Bool) (Set.mem_singleton _)
    rw [boolPropAlg_evalWith_bot] at hb; cases hb

end Papers.arxiv_2109_04291

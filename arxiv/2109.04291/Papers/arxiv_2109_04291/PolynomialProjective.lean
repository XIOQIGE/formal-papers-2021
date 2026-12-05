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

public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Papers.arxiv_2109_04291.FunctorialConsequence

/-!
# Polynomial Endofunctors and Projective Syntactic Functors

This module formalizes the first part of Section 6 ("Projective Objects and Algebraisation",
lines 846–930 of `algebraisation.tex`) of Lingyuan Ye, *Syntax and Consequence Relations — A
Categorical Perspective* (`arXiv:2109.04291`), under standard Lean axioms.

1. **Projectivity, functor-category epimorphisms, and `freeSupLatPostcomp`**: Lifting and
   Hom-functor characterizations of `CategoryTheory.Projective`, componentwise characterizations
   `epi_iff_surjective_app` and `mono_iff_injective_app` in `Type u ⥤ Type u`, the post-composition
   adjunction `freeSupLatPostcompAdj : freeSupLatPostcomp ⊣ forgetSupLatPostcomp`, preservation of
   epimorphisms by `forgetSupLat` and `forgetSupLatPostcomp`, the explicit power-set lift
   `liftFreeSupLatNatTrans`, and preservation of projectivity into `Type u ⥤ SupLat.{u}`
   (`projective_comp_freeSupLat`, `projective_freeSupLatPostcomp_obj`).
2. **Representables, coproducts, and polynomial endofunctors**: Representable endofunctors
   `repEndofunctor X = coyoneda.obj (op X)` with `repEndofunctorPUnitIsoId` (`y ≅ y^1`) and Yoneda
   bijection `repEndofunctorHomEquiv`, projectivity of representables (`projective_repEndofunctor`)
   and of arbitrary coproducts in any category (`projective_of_isColimit_cofan`,
   `projective_coproduct`), concrete coproducts `sigmaEndofunctor` and container functors
   `polyContainerFunctor I Ar`, `IsPolynomialFunctor`, and `IsPolynomialFunctor.projective`.
3. **Closure properties of `IsPolynomialFunctor`**: Identity and constant functors, signature
   functors `arityPowerFunctor` and `sigPolyFunctor`, indexed and binary coproducts
   (`IsPolynomialFunctor.sigma`, `IsPolynomialFunctor.coproduct`, `IsPolynomialFunctor.coprod`),
   binary and finite `n`-fold products (`IsPolynomialFunctor.prodEndo`, `IsPolynomialFunctor.prod`,
   `IsPolynomialFunctor.pi`), functor composition (`IsPolynomialFunctor.comp`), and iterates.
4. **Syntactic and power-formula projectivity**: Shape-and-positions decomposition (`FormulaShape`,
   `FormulaPos`, `syntacticFunctorIsoContainer`) proving `isPolynomialFunctor_syntacticFunctor`,
   polynomiality and projectivity in `Type u ⥤ Type u` of `formulaTupleFunctor`, `eqFunctor`, and
   `sequentFunctor`, and projectivity in `Type u ⥤ SupLat.{u}` of `powerFormulaFunctor`,
   `powerTupleFunctor`, `powerEqFunctor`, and `powerSequentFunctor`.
5. **Non-projective sharpness witnesses**: `not_projective_unorderedPairFunctor` in
   `Type u ⥤ Type u` and `not_projective_closedTheories_indiscrete` in `Type u ⥤ SupLat.{u}`.

## Main declarations

- `Papers.arxiv_2109_04291.epi_iff_surjective_app`,
  `Papers.arxiv_2109_04291.freeSupLatPostcomp`,
  `Papers.arxiv_2109_04291.forgetSupLatPostcomp`,
  `Papers.arxiv_2109_04291.freeSupLatPostcompAdj`,
  `Papers.arxiv_2109_04291.liftFreeSupLatNatTrans`,
  `Papers.arxiv_2109_04291.projective_comp_freeSupLat`
- `Papers.arxiv_2109_04291.repEndofunctor`,
  `Papers.arxiv_2109_04291.repEndofunctorPUnitIsoId`,
  `Papers.arxiv_2109_04291.projective_repEndofunctor`,
  `Papers.arxiv_2109_04291.projective_coproduct`,
  `Papers.arxiv_2109_04291.sigmaEndofunctor`, `Papers.arxiv_2109_04291.polyContainerFunctor`,
  `Papers.arxiv_2109_04291.IsPolynomialFunctor`,
  `Papers.arxiv_2109_04291.IsPolynomialFunctor.projective`
- `Papers.arxiv_2109_04291.isPolynomialFunctor_id`,
  `Papers.arxiv_2109_04291.isPolynomialFunctor_sigPolyFunctor`,
  `Papers.arxiv_2109_04291.IsPolynomialFunctor.sigma`,
  `Papers.arxiv_2109_04291.IsPolynomialFunctor.prod`,
  `Papers.arxiv_2109_04291.IsPolynomialFunctor.pi`,
  `Papers.arxiv_2109_04291.IsPolynomialFunctor.comp`
- `Papers.arxiv_2109_04291.FormulaShape`, `Papers.arxiv_2109_04291.FormulaPos`,
  `Papers.arxiv_2109_04291.syntacticFunctorIsoContainer`,
  `Papers.arxiv_2109_04291.isPolynomialFunctor_syntacticFunctor`,
  `Papers.arxiv_2109_04291.isPolynomialFunctor_formulaTupleFunctor`,
  `Papers.arxiv_2109_04291.isPolynomialFunctor_eqFunctor`,
  `Papers.arxiv_2109_04291.isPolynomialFunctor_sequentFunctor`
- `Papers.arxiv_2109_04291.instProjectivePowerFormulaFunctor`,
  `Papers.arxiv_2109_04291.instProjectivePowerTupleFunctor`,
  `Papers.arxiv_2109_04291.instProjectivePowerEqFunctor`,
  `Papers.arxiv_2109_04291.instProjectivePowerSequentFunctor`
- `Papers.arxiv_2109_04291.unorderedPairFunctor`,
  `Papers.arxiv_2109_04291.not_projective_unorderedPairFunctor`,
  `Papers.arxiv_2109_04291.not_projective_closedTheories_indiscrete`

## Source correspondence

- Projective objects (`algebraisation.tex` lines 849–856): `projective_iff_forall_epi_lift`,
  `projective_iff_coyoneda_preservesEpimorphisms`.
- Lemma 6.1 (`lem:projsuplp`, lines 857–883): `freeSupLatPostcomp`, `forgetSupLatPostcomp`,
  `freeSupLatPostcompAdj`, `epi_iff_surjective_app`, `liftFreeSupLatNatTrans`,
  `liftFreeSupLatNatTrans_comp_eq`, `projective_comp_freeSupLat`,
  `projective_freeSupLatPostcomp_obj`.
- Lemma 6.2 (`lem:repreproj`, lines 885–898; Notation line 44): `repEndofunctor`,
  `repEndofunctorPUnitIsoId`, `repEndofunctorHomEquiv`, `projective_repEndofunctor`.
- Lemma 6.3 (`lem:coprodproj`, lines 901–913): `projective_of_isColimit_cofan`,
  `projective_coproduct`, `sigmaEndofunctor`, `sigmaEndofunctorCofanIsColimit`.
- Corollary 6.4 (`cor:polyproj`, lines 155 & 915–921): `polyContainerFunctor`,
  `IsPolynomialFunctor`, `isPolynomialFunctor_iff_container`, `IsPolynomialFunctor.projective`.
- Syntactic and power-functor projectivity (lines 923–930): `isPolynomialFunctor_sigPolyFunctor`,
  `IsPolynomialFunctor.sigma`, `IsPolynomialFunctor.prod`, `IsPolynomialFunctor.pi`,
  `IsPolynomialFunctor.comp`, `syntacticFunctorIsoContainer`, `isPolynomialFunctor_stepSigIterate`,
  `isPolynomialFunctor_syntacticFunctor`, `isPolynomialFunctor_formulaTupleFunctor`,
  `isPolynomialFunctor_eqFunctor`, `isPolynomialFunctor_sequentFunctor`,
  `instProjectivePowerFormulaFunctor`, `instProjectivePowerTupleFunctor`,
  `instProjectivePowerEqFunctor`, `instProjectivePowerSequentFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04291

open CategoryTheory Order Function Set

universe u v₁ u₁ w

/-! ### Part 1: Projective Objects, Epimorphisms in `Type u ⥤ Type u`, and `freeSupLatPostcomp` -/

/-- Lifting characterization of projective objects in any category `𝒞`: `P` is projective iff
every morphism `s : P ⟶ B` lifts along every epimorphism `q : A ⟶ B`. -/
theorem projective_iff_forall_epi_lift {𝒞 : Type u₁} [Category.{v₁} 𝒞] (P : 𝒞) :
    Projective P ↔ ∀ {A B : 𝒞} (q : A ⟶ B) [Epi q] (s : P ⟶ B), ∃ l : P ⟶ A, l ≫ q = s :=
  ⟨fun hP _ _ q _ s => @Projective.factors _ _ P hP _ _ s q _, fun h => ⟨fun s q _ => h q s⟩⟩

/-- Hom-functor characterization of projective objects: `P` is projective in `𝒞` iff the covariant
Hom-functor `coyoneda.obj (Opposite.op P)` preserves epimorphisms. -/
theorem projective_iff_coyoneda_preservesEpimorphisms {𝒞 : Type u₁} [Category.{v₁} 𝒞] (P : 𝒞) :
    Projective P ↔ (coyoneda.obj (Opposite.op P)).PreservesEpimorphisms :=
  Projective.projective_iff_preservesEpimorphisms_coyoneda_obj P

private def epiTestFunctor (X₀ : Type u) : Type u ⥤ Type u where
  obj Y := (Y ⟶ X₀) → ULift.{u} Prop
  map f := TypeCat.ofHom (fun h v => h (f ≫ v))
  map_id _ := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext h v
    change h (𝟙 _ ≫ v) = h v; rw [Category.id_comp]
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext h v
    change h ((f ≫ g) ≫ v) = h (f ≫ g ≫ v); rw [Category.assoc]

private def epiTestImageNatTrans {A B : Type u ⥤ Type u} (q : A ⟶ B) (X₀ : Type u) :
    B ⟶ epiTestFunctor X₀ where
  app _ := TypeCat.ofHom (fun b v => ULift.up (∃ a : A.obj X₀, q.app X₀ a = B.map v b))
  naturality {_ _} f := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext b v; apply ULift.ext; apply propext
    change (∃ a : A.obj X₀, q.app X₀ a = B.map v (B.map f b)) ↔
      ∃ a : A.obj X₀, q.app X₀ a = B.map (f ≫ v) b
    rw [B.map_comp]; rfl

private def epiTestTrueNatTrans (B : Type u ⥤ Type u) (X₀ : Type u) :
    B ⟶ epiTestFunctor X₀ where
  app _ := TypeCat.ofHom (fun _ _ => ULift.up True)
  naturality _ _ _ := rfl

/-- Categorical epimorphisms in `Type u ⥤ Type u` coincide with componentwise surjective natural
transformations. -/
theorem epi_iff_surjective_app {A B : Type u ⥤ Type u} (q : A ⟶ B) :
    Epi q ↔ ∀ X : Type u, Function.Surjective (q.app X) := by
  constructor
  · intro _ X₀ b₀
    have hcomp : q ≫ epiTestImageNatTrans q X₀ = q ≫ epiTestTrueNatTrans B X₀ := by
      apply NatTrans.ext; funext Y; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext a v
      apply ULift.ext; apply propext
      change (∃ a₀ : A.obj X₀, q.app X₀ a₀ = B.map v (q.app Y a)) ↔ True
      exact iff_true_intro ⟨A.map v a, CategoryTheory.types_congr_hom (q.naturality v) a⟩
    have heq := (cancel_epi q).mp hcomp
    have hval := congrFun (CategoryTheory.types_congr_hom (NatTrans.congr_app heq X₀) b₀) (𝟙 X₀)
    rcases of_eq_true (congrArg ULift.down hval) with ⟨a, ha⟩
    exact ⟨a, ha.trans (CategoryTheory.types_congr_hom (B.map_id X₀) b₀)⟩
  · intro hsurj
    refine ⟨fun _ _ hg => ?_⟩
    apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext b
    obtain ⟨a, rfl⟩ := hsurj X b
    exact CategoryTheory.types_congr_hom (NatTrans.congr_app hg X) a

private def monoTestNatTrans {A : Type u ⥤ Type u} {X₀ : Type u} (a : A.obj X₀) :
    coyoneda.obj (Opposite.op X₀) ⟶ A where
  app _ := TypeCat.ofHom (fun u => A.map u a)
  naturality {_ _} f := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext u
    change A.map (u ≫ f) a = A.map f (A.map u a); rw [A.map_comp]; rfl

/-- Categorical monomorphisms in `Type u ⥤ Type u` coincide with componentwise injective natural
transformations. -/
theorem mono_iff_injective_app {A B : Type u ⥤ Type u} (i : A ⟶ B) :
    Mono i ↔ ∀ X : Type u, Function.Injective (i.app X) := by
  constructor
  · intro _ X₀ a₁ a₂ ha
    have hcomp : monoTestNatTrans a₁ ≫ i = monoTestNatTrans a₂ ≫ i := by
      apply NatTrans.ext; funext Y; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext u
      change i.app Y (A.map u a₁) = i.app Y (A.map u a₂)
      have h₁ := CategoryTheory.types_congr_hom (i.naturality u) a₁
      have h₂ := CategoryTheory.types_congr_hom (i.naturality u) a₂
      exact h₁.trans ((congrArg (B.map u) ha).trans h₂.symm)
    have hval := CategoryTheory.types_congr_hom (NatTrans.congr_app ((cancel_mono i).mp hcomp) X₀)
      (𝟙 X₀)
    change A.map (𝟙 X₀) a₁ = A.map (𝟙 X₀) a₂ at hval
    exact (CategoryTheory.types_congr_hom (A.map_id X₀) a₁).symm.trans
      (hval.trans (CategoryTheory.types_congr_hom (A.map_id X₀) a₂))
  · intro hinj
    refine ⟨fun _ _ hg => ?_⟩
    apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z
    exact hinj X (CategoryTheory.types_congr_hom (NatTrans.congr_app hg X) z)

/-- The forgetful functor `forgetSupLat : SupLat.{u} ⥤ Type u` preserves epimorphisms. -/
instance instPreservesEpimorphismsForgetSupLat : forgetSupLat.{u}.PreservesEpimorphisms where
  preserves q hq :=
    (epi_iff_surjective (forgetSupLat.map q)).mpr ((SupLat.epi_iff_surjective q).mp hq)

/-- Post-composition functor `𝒫 ∘ (-) : (Type u ⥤ Type u) ⥤ (Type u ⥤ SupLat.{u})` sending `T` to
`T ⋙ freeSupLat.{u}`. -/
def freeSupLatPostcomp : (Type u ⥤ Type u) ⥤ (Type u ⥤ SupLat.{u}) :=
  (Functor.whiskeringRight (Type u) (Type u) SupLat.{u}).obj freeSupLat.{u}

/-- Object action of `freeSupLatPostcomp` sends `T` to `T ⋙ freeSupLat.{u}`. -/
@[simp, grind =] theorem freeSupLatPostcomp_obj (T : Type u ⥤ Type u) :
    freeSupLatPostcomp.obj T = T ⋙ freeSupLat.{u} := rfl

/-- Morphism action of `freeSupLatPostcomp` whiskers on the right by `freeSupLat.{u}`. -/
@[simp, grind =] theorem freeSupLatPostcomp_map {S T : Type u ⥤ Type u} (α : S ⟶ T) :
    freeSupLatPostcomp.map α = Functor.whiskerRight α freeSupLat.{u} := rfl

/-- Post-composition functor `U_P ∘ (-) : (Type u ⥤ SupLat.{u}) ⥤ (Type u ⥤ Type u)` sending `𝒜`
to `underlyingSetFunctor 𝒜 = 𝒜 ⋙ forgetSupLat.{u}`. -/
def forgetSupLatPostcomp : (Type u ⥤ SupLat.{u}) ⥤ (Type u ⥤ Type u) :=
  (Functor.whiskeringRight (Type u) SupLat.{u} (Type u)).obj forgetSupLat.{u}

/-- Object action of `forgetSupLatPostcomp` coincides with `underlyingSetFunctor`. -/
@[simp, grind =] theorem forgetSupLatPostcomp_obj (𝒜 : Type u ⥤ SupLat.{u}) :
    forgetSupLatPostcomp.obj 𝒜 = underlyingSetFunctor 𝒜 := rfl

/-- Morphism action of `forgetSupLatPostcomp` coincides with `underlyingNatTrans`. -/
@[simp, grind =] theorem forgetSupLatPostcomp_map {𝒜 ℬ : Type u ⥤ SupLat.{u}} (q : 𝒜 ⟶ ℬ) :
    forgetSupLatPostcomp.map q = underlyingNatTrans q := rfl

/-- Functor-category adjunction `freeSupLatPostcomp ⊣ forgetSupLatPostcomp` induced by
`freeSupLatAdj`. -/
def freeSupLatPostcompAdj : freeSupLatPostcomp.{u} ⊣ forgetSupLatPostcomp.{u} :=
  freeSupLatAdj.{u}.whiskerRight (Type u)

/-- `forgetSupLatPostcomp` preserves epimorphisms from `Type u ⥤ SupLat.{u}` to `Type u ⥤ Type u`.
-/
instance instPreservesEpimorphismsForgetSupLatPostcomp :
    forgetSupLatPostcomp.{u}.PreservesEpimorphisms where
  preserves q hq :=
    (epi_iff_surjective_app (forgetSupLatPostcomp.map q)).mpr ((isFuncSurjection_iff_epi q).mpr hq)

/-- Singleton restriction natural transformation `T ⟶ underlyingSetFunctor 𝒜` induced by
`a : T ⋙ freeSupLat.{u} ⟶ 𝒜`, sending `t : T.obj X` to `a.app X {t}`. -/
def singletonRestrictNatTrans {T : Type u ⥤ Type u} {𝒜 : Type u ⥤ SupLat.{u}}
    (a : T ⋙ freeSupLat.{u} ⟶ 𝒜) : T ⟶ underlyingSetFunctor 𝒜 :=
  (Functor.rightUnitor T).inv ≫
    Functor.whiskerLeft T freeSupLatAdj.{u}.unit ≫ underlyingNatTrans a

/-- Explicit power-set natural transformation lift `l̃ : T ⋙ freeSupLat.{u} ⟶ 𝒜` induced by
`l : T ⟶ underlyingSetFunctor 𝒜`, defined componentwise by `S ↦ sSup (l_X '' S)`. -/
def liftFreeSupLatNatTrans {T : Type u ⥤ Type u} {𝒜 : Type u ⥤ SupLat.{u}}
    (l : T ⟶ underlyingSetFunctor 𝒜) : T ⋙ freeSupLat.{u} ⟶ 𝒜 where
  app X := extendToSupLat (genElemEval l X)
  naturality {X Y} f := by
    apply SupLat.hom_ext; intro S
    let S' : Set (T.obj X) := S
    change extendToSupLat (genElemEval l Y) (T.map f '' S') =
      (𝒜.map f) (extendToSupLat (genElemEval l X) S')
    rw [extendToSupLat_apply, extendToSupLat_apply, SupLat.hom_map_sSup,
      Set.image_image, Set.image_image]
    congr 1; ext y; simp only [Set.mem_image]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    have hnat : genElemEval l Y (T.map f t) = (𝒜.map f) (genElemEval l X t) :=
      CategoryTheory.types_congr_hom (l.naturality f) t
    rw [hnat]

/-- Componentwise evaluation of `liftFreeSupLatNatTrans l` computes `sSup (l_X '' S)`. -/
@[simp, grind =] theorem liftFreeSupLatNatTrans_app_apply {T : Type u ⥤ Type u}
    {𝒜 : Type u ⥤ SupLat.{u}} (l : T ⟶ underlyingSetFunctor 𝒜) (X : Type u)
    (S : Set (T.obj X)) :
    (dsimp% (liftFreeSupLatNatTrans l).app X S) =
      @sSup (𝒜.obj X).carrier (𝒜.obj X).str.toSupSet (genElemEval l X '' S) := rfl

/-- Indexed-supremum formula `(liftFreeSupLatNatTrans l).app X S = ⨆ t ∈ S, l_X(t)`. -/
theorem liftFreeSupLatNatTrans_app_eq_biSup {T : Type u ⥤ Type u}
    {𝒜 : Type u ⥤ SupLat.{u}} (l : T ⟶ underlyingSetFunctor 𝒜) (X : Type u)
    (S : Set (T.obj X)) :
    (dsimp% (liftFreeSupLatNatTrans l).app X S) = ⨆ t ∈ S, genElemEval l X t :=
  sSup_image

/-- Universal bijection `(T ⋙ freeSupLat.{u} ⟶ 𝒜) ≃ (T ⟶ underlyingSetFunctor 𝒜)` pairing
`singletonRestrictNatTrans` with `liftFreeSupLatNatTrans`. -/
def freeSupLatCompHomEquiv (T : Type u ⥤ Type u) (𝒜 : Type u ⥤ SupLat.{u}) :
    (T ⋙ freeSupLat.{u} ⟶ 𝒜) ≃ (T ⟶ underlyingSetFunctor 𝒜) where
  toFun := singletonRestrictNatTrans
  invFun := liftFreeSupLatNatTrans
  left_inv a := by
    ext X S
    let S' : Set (T.obj X) := S
    let aX : sSupHom (Set (T.obj X)) (𝒜.obj X) := SupLat.toSSupHom (a.app X)
    change @sSup (𝒜.obj X).carrier (𝒜.obj X).str.toSupSet
      ((fun t : T.obj X => aX ({t} : Set (T.obj X))) '' S') = aX S'
    have hS : S' = sSup ((fun t : T.obj X => ({t} : Set (T.obj X))) '' S') := by
      rw [Set.sSup_eq_sUnion]; ext t; simp
    conv_rhs => rw [hS]
    rw [map_sSup aX, Set.image_image]
  right_inv l := by
    apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext t
    change @sSup (𝒜.obj X).carrier (𝒜.obj X).str.toSupSet
      (genElemEval l X '' ({t} : Set (T.obj X))) = genElemEval l X t
    rw [Set.image_singleton]; exact sSup_singleton

/-- Explicit lifting equation: if `l : T ⟶ underlyingSetFunctor 𝒜` lifts
`singletonRestrictNatTrans a` along `underlyingNatTrans q`, then `liftFreeSupLatNatTrans l` lifts
`a` along `q` in `Type u ⥤ SupLat.{u}`. -/
theorem liftFreeSupLatNatTrans_comp_eq {T : Type u ⥤ Type u} {𝒜 ℬ : Type u ⥤ SupLat.{u}}
    (q : 𝒜 ⟶ ℬ) (a : T ⋙ freeSupLat.{u} ⟶ ℬ) (l : T ⟶ underlyingSetFunctor 𝒜)
    (hl : l ≫ underlyingNatTrans q = singletonRestrictNatTrans a) :
    liftFreeSupLatNatTrans l ≫ q = a := by
  ext X S
  let S' : Set (T.obj X) := S
  let aX : sSupHom (Set (T.obj X)) (ℬ.obj X) := SupLat.toSSupHom (a.app X)
  change q.app X (extendToSupLat (genElemEval l X) S') = aX S'
  rw [extendToSupLat_apply, SupLat.hom_map_sSup (q.app X), Set.image_image]
  have hpoint : ∀ t : T.obj X, q.app X (genElemEval l X t) = aX ({t} : Set (T.obj X)) :=
    fun t => CategoryTheory.types_congr_hom (NatTrans.congr_app hl X) t
  have himg : (fun t : T.obj X => q.app X (genElemEval l X t)) '' S' =
      (fun t : T.obj X => aX ({t} : Set (T.obj X))) '' S' := by ext b; simp [hpoint]
  rw [himg]
  have hS : S' = sSup ((fun t : T.obj X => ({t} : Set (T.obj X))) '' S') := by
    rw [Set.sSup_eq_sUnion]; ext t; simp
  conv_rhs => rw [hS]
  rw [map_sSup aX, Set.image_image]

/-- Post-composing a projective endofunctor `T : Type u ⥤ Type u` with `freeSupLat.{u}` yields a
projective functor `T ⋙ freeSupLat.{u}` in `Type u ⥤ SupLat.{u}` (proved via the explicit
power-set lift `liftFreeSupLatNatTrans`). -/
theorem projective_comp_freeSupLat (T : Type u ⥤ Type u) [Projective T] :
    Projective (T ⋙ freeSupLat.{u}) where
  factors {_ _} a q _ := by
    have _ : Epi (underlyingNatTrans q) := inferInstanceAs (Epi (forgetSupLatPostcomp.map q))
    obtain ⟨l, hl⟩ := Projective.factors (singletonRestrictNatTrans a) (underlyingNatTrans q)
    exact ⟨liftFreeSupLatNatTrans l, liftFreeSupLatNatTrans_comp_eq q a l hl⟩

/-- `freeSupLatPostcomp` preserves projective objects from `Type u ⥤ Type u` to
`Type u ⥤ SupLat.{u}` (proved conceptually via `freeSupLatPostcompAdj.map_projective`). -/
theorem projective_freeSupLatPostcomp_obj (T : Type u ⥤ Type u) [hT : Projective T] :
    Projective (freeSupLatPostcomp.obj T) :=
  freeSupLatPostcompAdj.map_projective T hT

/-! ### Part 2: Representables, Coproducts, and Polynomial Functors -/

/-- The representable endofunctor `y^X = Hom_{Type u}(X, -) : Type u ⥤ Type u`. -/
def repEndofunctor (X : Type u) : Type u ⥤ Type u := coyoneda.obj (Opposite.op X)

/-- Definitional unfolding of `repEndofunctor`. -/
theorem repEndofunctor_def (X : Type u) : repEndofunctor X = coyoneda.obj (Opposite.op X) := rfl

/-- Object action of `repEndofunctor X` sends `Y` to `X ⟶ Y`. -/
@[simp, grind =] theorem repEndofunctor_obj (X Y : Type u) :
    (repEndofunctor X).obj Y = (X ⟶ Y) := rfl

/-- Morphism action of `repEndofunctor X` post-composes `g : X ⟶ Y` with `f : Y ⟶ Z`. -/
@[simp, grind =] theorem repEndofunctor_map_apply (X : Type u) {Y Z : Type u}
    (f : Y ⟶ Z) (g : X ⟶ Y) : (dsimp% (repEndofunctor X).map f g) = g ≫ f := rfl

/-- Yoneda bijection `(repEndofunctor X ⟶ A) ≃ A.obj X` evaluating a natural transformation at
`𝟙 X : X ⟶ X`. -/
def repEndofunctorHomEquiv (X : Type u) (A : Type u ⥤ Type u) :
    (repEndofunctor X ⟶ A) ≃ A.obj X where
  toFun α := α.app X (𝟙 X)
  invFun a :=
    { app := fun Y => TypeCat.ofHom (fun g : X ⟶ Y => A.map g a)
      naturality := fun {_ _} f => by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext (g : X ⟶ _)
        change A.map (g ≫ f) a = A.map f (A.map g a); rw [A.map_comp]; rfl }
  left_inv α := by
    apply NatTrans.ext; funext Y; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext (g : X ⟶ Y)
    have hnat := CategoryTheory.types_congr_hom (α.naturality g) (𝟙 X)
    change α.app Y (𝟙 X ≫ g) = A.map g (α.app X (𝟙 X)) at hnat
    rw [Category.id_comp] at hnat; exact hnat.symm
  right_inv a := CategoryTheory.types_congr_hom (A.map_id X) a

/-- Forward evaluation of `repEndofunctorHomEquiv` applies `α.app X` to `𝟙 X`. -/
@[simp, grind =] theorem repEndofunctorHomEquiv_apply (X : Type u) (A : Type u ⥤ Type u)
    (α : repEndofunctor X ⟶ A) : repEndofunctorHomEquiv X A α = α.app X (𝟙 X) := rfl

/-- Inverse evaluation of `repEndofunctorHomEquiv` maps `g : X ⟶ Y` to `A.map g a`. -/
@[simp, grind =] theorem repEndofunctorHomEquiv_symm_app_apply (X : Type u) (A : Type u ⥤ Type u)
    (a : A.obj X) {Y : Type u} (g : X ⟶ Y) :
    (dsimp% ((repEndofunctorHomEquiv X A).symm a).app Y g) = A.map g a := rfl

/-- Naturality of `repEndofunctorHomEquiv` along `q : A ⟶ B` in `Type u ⥤ Type u`. -/
@[grind =] theorem repEndofunctorHomEquiv_comp {X : Type u} {A B : Type u ⥤ Type u}
    (α : repEndofunctor X ⟶ A) (q : A ⟶ B) :
    repEndofunctorHomEquiv X B (α ≫ q) = q.app X (repEndofunctorHomEquiv X A α) := rfl

/-- Natural isomorphism `y^{1} ≅ y` (`repEndofunctor PUnit.{u + 1} ≅ 𝟭 (Type u)`) identifying the
singleton-represented Hom-functor with the identity endofunctor on `Type u`. -/
def repEndofunctorPUnitIsoId : repEndofunctor PUnit.{u + 1} ≅ 𝟭 (Type u) :=
  NatIso.ofComponents
    (fun Y => ({ toFun := fun g : PUnit.{u + 1} ⟶ Y => g PUnit.unit
                 invFun := fun y : Y => TypeCat.ofHom (fun _ => y)
                 left_inv := fun g => by
                   apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨⟩; rfl
                 right_inv := fun _ => rfl } : (PUnit.{u + 1} ⟶ Y) ≃ Y).toIso)
    (fun _ => rfl)

/-- Contravariant natural isomorphism `repEndofunctor X ≅ repEndofunctor Y` induced by `e : X ≃ Y`.
-/
def repEndofunctorIsoOfEquiv {X Y : Type u} (e : X ≃ Y) :
    repEndofunctor X ≅ repEndofunctor Y :=
  NatIso.ofComponents
    (fun Z => ({ toFun := fun g : X ⟶ Z => TypeCat.ofHom (fun y => g (e.symm y))
                 invFun := fun h : Y ⟶ Z => TypeCat.ofHom (fun x => h (e x))
                 left_inv := fun g => by
                   apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
                   exact congrArg g (e.symm_apply_apply x)
                 right_inv := fun h => by
                   apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext y
                   exact congrArg h (e.apply_symm_apply y) } : (X ⟶ Z) ≃ (Y ⟶ Z)).toIso)
    (fun _ => rfl)

/-- Every representable endofunctor `repEndofunctor X` (`y^X`) is projective in `Type u ⥤ Type u`
(proved via Yoneda evaluation at `𝟙 X` and componentwise surjectivity of epimorphisms). -/
theorem projective_repEndofunctor (X : Type u) : Projective (repEndofunctor X) where
  factors {A B} s q hq := by
    obtain ⟨t, ht⟩ := (epi_iff_surjective_app q).mp hq X (repEndofunctorHomEquiv X B s)
    refine ⟨(repEndofunctorHomEquiv X A).symm t, (repEndofunctorHomEquiv X B).injective ?_⟩
    rw [repEndofunctorHomEquiv_comp, Equiv.apply_symm_apply, ht]

/-- `Projective` instance on `repEndofunctor X` in `Type u ⥤ Type u`. -/
instance instProjectiveRepEndofunctor (X : Type u) : Projective (repEndofunctor X) :=
  projective_repEndofunctor X

/-- Direct `coyoneda` phrasing of representable projectivity in `Type u ⥤ Type u`. -/
theorem projective_coyoneda_obj (X : Type u) : Projective (coyoneda.obj (Opposite.op X)) :=
  projective_repEndofunctor X

/-- If `c` is a colimit cofan of projective objects `P : I → 𝒞` in any category `𝒞`, then the
coproduct vertex `c.pt` is projective. -/
theorem projective_of_isColimit_cofan {𝒞 : Type u₁} [Category.{v₁} 𝒞] {I : Type w}
    {P : I → 𝒞} {c : Limits.Cofan P} (hc : Limits.IsColimit c)
    (hP : ∀ i : I, Projective (P i)) : Projective c.pt where
  factors {A _} s q _ := by
    let l : ∀ i : I, P i ⟶ A := fun i =>
      @Projective.factorThru _ _ _ _ _ (hP i) (c.inj i ≫ s) q _
    refine ⟨hc.desc (Limits.Cofan.mk A l), hc.hom_ext fun ⟨i⟩ => ?_⟩
    have hfac : c.inj i ≫ hc.desc (Limits.Cofan.mk A l) = l i := hc.fac (Limits.Cofan.mk A l) ⟨i⟩
    rw [← Category.assoc]
    change (c.inj i ≫ hc.desc (Limits.Cofan.mk A l)) ≫ q = c.inj i ≫ s
    rw [hfac]; exact @Projective.factorThru_comp _ _ _ _ _ (hP i) (c.inj i ≫ s) q _

/-- Arbitrary existing coproducts of projective objects in any category `𝒞` are projective. -/
theorem projective_coproduct {𝒞 : Type u₁} [Category.{v₁} 𝒞] {I : Type w}
    (P : I → 𝒞) [Limits.HasCoproduct P] (hP : ∀ i : I, Projective (P i)) : Projective (∐ P) :=
  projective_of_isColimit_cofan (Limits.colimit.isColimit (Discrete.functor P)) hP

/-- Concrete `I`-indexed coproduct endofunctor `∑_{i ∈ I} P_i : Type u ⥤ Type u` sending `X` to
`Σ i : I, (P i).obj X`. -/
def sigmaEndofunctor {I : Type u} (P : I → (Type u ⥤ Type u)) : Type u ⥤ Type u where
  obj X := Σ i : I, (P i).obj X
  map f := TypeCat.ofHom (fun p => ⟨p.1, (P p.1).map f p.2⟩)
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨i, z⟩
    exact congrArg (Sigma.mk i) (CategoryTheory.types_congr_hom ((P i).map_id X) z)
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨i, z⟩
    exact congrArg (Sigma.mk i) (CategoryTheory.types_congr_hom ((P i).map_comp f g) z)

/-- Object action of `sigmaEndofunctor P` evaluates `Σ i : I, (P i).obj X`. -/
@[simp, grind =] theorem sigmaEndofunctor_obj {I : Type u} (P : I → (Type u ⥤ Type u))
    (X : Type u) : (sigmaEndofunctor P).obj X = (Σ i : I, (P i).obj X) := rfl

/-- Morphism action of `sigmaEndofunctor P` maps `⟨i, z⟩` to `⟨i, (P i).map f z⟩`. -/
@[simp, grind =] theorem sigmaEndofunctor_map_apply {I : Type u} (P : I → (Type u ⥤ Type u))
    {X Y : Type u} (f : X ⟶ Y) (p : Σ i : I, (P i).obj X) :
    (dsimp% (sigmaEndofunctor P).map f p) = ⟨p.1, (P p.1).map f p.2⟩ := rfl

/-- `i`-th coproduct injection `P i ⟶ sigmaEndofunctor P` in `Type u ⥤ Type u`. -/
def sigmaEndofunctorInj {I : Type u} (P : I → (Type u ⥤ Type u)) (i : I) :
    P i ⟶ sigmaEndofunctor P where
  app X := TypeCat.ofHom (fun z : (P i).obj X => (⟨i, z⟩ : Σ j : I, (P j).obj X))
  naturality _ _ _ := rfl

/-- Coproduct cofan exhibiting `sigmaEndofunctor P` with injections `sigmaEndofunctorInj P`. -/
def sigmaEndofunctorCofan {I : Type u} (P : I → (Type u ⥤ Type u)) : Limits.Cofan P :=
  Limits.Cofan.mk (sigmaEndofunctor P) (sigmaEndofunctorInj P)

/-- `sigmaEndofunctorCofan P` is a colimit cofan in `Type u ⥤ Type u`. -/
def sigmaEndofunctorCofanIsColimit {I : Type u} (P : I → (Type u ⥤ Type u)) :
    Limits.IsColimit (sigmaEndofunctorCofan P) :=
  Limits.Cofan.IsColimit.mk (sigmaEndofunctorCofan P)
    (fun s =>
      { app := fun X => TypeCat.ofHom (fun p => (s.inj p.1).app X p.2)
        naturality := fun {_ _} f => by
          apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨i, z⟩
          exact CategoryTheory.types_congr_hom ((s.inj i).naturality f) z })
    (fun _ _ => by apply NatTrans.ext; funext _; rfl)
    (fun s m hm => by
      apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨i, z⟩
      change m.app X ⟨i, z⟩ = (s.inj i).app X z
      exact CategoryTheory.types_congr_hom (NatTrans.congr_app (hm i) X) z)

/-- Canonical natural isomorphism `sigmaEndofunctor P ≅ ∐ P` in `Type u ⥤ Type u`. -/
noncomputable def sigmaEndofunctorIsoCoproduct {I : Type u} (P : I → (Type u ⥤ Type u)) :
    sigmaEndofunctor P ≅ ∐ P :=
  Limits.IsColimit.coconePointUniqueUpToIso
    (sigmaEndofunctorCofanIsColimit P) (Limits.colimit.isColimit _)

/-- Any `sigmaEndofunctor P` of projective endofunctors is projective in `Type u ⥤ Type u`. -/
theorem projective_sigmaEndofunctor {I : Type u} (P : I → (Type u ⥤ Type u))
    (hP : ∀ i : I, Projective (P i)) : Projective (sigmaEndofunctor P) :=
  projective_of_isColimit_cofan (sigmaEndofunctorCofanIsColimit P) hP

/-- `Projective` instance on `sigmaEndofunctor P` when each summand `P i` is projective. -/
instance instProjectiveSigmaEndofunctor {I : Type u} (P : I → (Type u ⥤ Type u))
    [hP : ∀ i : I, Projective (P i)] : Projective (sigmaEndofunctor P) :=
  projective_sigmaEndofunctor P hP

/-- Concrete container (polynomial) endofunctor `∑_{i : I} y^{Ar(i)} : Type u ⥤ Type u` sending
`X` to `Σ i : I, (Ar i → X)` and `f : X ⟶ Y` to post-composition `(i, g) ↦ (i, f ∘ g)`. -/
def polyContainerFunctor (I : Type u) (Ar : I → Type u) : Type u ⥤ Type u where
  obj X := Σ i : I, (Ar i → X)
  map f := TypeCat.ofHom (fun p => ⟨p.1, fun a => f (p.2 a)⟩)

/-- Object action of `polyContainerFunctor I Ar` evaluates `Σ i : I, (Ar i → X)`. -/
@[simp, grind =] theorem polyContainerFunctor_obj (I : Type u) (Ar : I → Type u) (X : Type u) :
    (polyContainerFunctor I Ar).obj X = (Σ i : I, (Ar i → X)) := rfl

/-- Morphism action of `polyContainerFunctor I Ar` post-composes `p.2` with `f`. -/
@[simp, grind =] theorem polyContainerFunctor_map_apply (I : Type u) (Ar : I → Type u)
    {X Y : Type u} (f : X ⟶ Y) (p : Σ i : I, (Ar i → X)) :
    (dsimp% (polyContainerFunctor I Ar).map f p) = ⟨p.1, fun a => f (p.2 a)⟩ := rfl

/-- Natural isomorphism `polyContainerFunctor I Ar ≅ sigmaEndofunctor (fun i => repEndofunctor (Ar
i))` identifying function-space fibers with Hom-sets in `Type u`. -/
def polyContainerFunctorIsoSigmaRep (I : Type u) (Ar : I → Type u) :
    polyContainerFunctor I Ar ≅ sigmaEndofunctor (fun i : I => repEndofunctor (Ar i)) :=
  NatIso.ofComponents
    (fun X => ({ toFun := fun p : (Σ i : I, Ar i → X) => ⟨p.1, TypeCat.ofHom p.2⟩
                 invFun := fun q : (Σ i : I, Ar i ⟶ X) => ⟨q.1, fun a => q.2 a⟩
                 left_inv := fun ⟨_, _⟩ => rfl
                 right_inv := fun ⟨_, _⟩ => rfl } :
      (Σ i : I, Ar i → X) ≃ (Σ i : I, Ar i ⟶ X)).toIso)
    (fun _ => rfl)

/-- Natural isomorphism `polyContainerFunctor I Ar ≅ ∐ fun i : I => repEndofunctor (Ar i)`. -/
noncomputable def polyContainerFunctorIsoCoproduct (I : Type u) (Ar : I → Type u) :
    polyContainerFunctor I Ar ≅ ∐ fun i : I => repEndofunctor (Ar i) :=
  polyContainerFunctorIsoSigmaRep I Ar ≪≫
    sigmaEndofunctorIsoCoproduct (fun i : I => repEndofunctor (Ar i))

/-- An endofunctor `F : Type u ⥤ Type u` is a polynomial functor when it is naturally isomorphic
to an indexed coproduct of representable endofunctors. -/
def IsPolynomialFunctor (F : Type u ⥤ Type u) : Prop :=
  ∃ (I : Type u) (P : I → Type u),
    Nonempty (F ≅ sigmaEndofunctor (fun i => repEndofunctor (P i)))

/-- Unfolding lemma for `IsPolynomialFunctor`. -/
theorem isPolynomialFunctor_def (F : Type u ⥤ Type u) :
    IsPolynomialFunctor F ↔
      ∃ (I : Type u) (P : I → Type u),
        Nonempty (F ≅ sigmaEndofunctor (fun i => repEndofunctor (P i))) := Iff.rfl

/-- `IsPolynomialFunctor` is closed under natural isomorphism. -/
theorem IsPolynomialFunctor.of_iso {F G : Type u ⥤ Type u}
    (hF : IsPolynomialFunctor F) (e : F ≅ G) : IsPolynomialFunctor G := by
  rcases hF with ⟨I, P, ⟨iF⟩⟩; exact ⟨I, P, ⟨e.symm ≪≫ iF⟩⟩

/-- Invariance of `IsPolynomialFunctor` across natural isomorphisms `F ≅ G`. -/
theorem isPolynomialFunctor_iff_of_iso {F G : Type u ⥤ Type u} (e : F ≅ G) :
    IsPolynomialFunctor F ↔ IsPolynomialFunctor G :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- Equivalence between `IsPolynomialFunctor F` and categorical coproducts `∐` of representable
endofunctors in `Type u ⥤ Type u`. -/
theorem isPolynomialFunctor_iff_coproduct (F : Type u ⥤ Type u) :
    IsPolynomialFunctor F ↔
      ∃ (I : Type u) (P : I → Type u), Nonempty (F ≅ ∐ fun i : I => repEndofunctor (P i)) := by
  refine exists_congr fun I => exists_congr fun P => ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · exact ⟨e ≪≫ sigmaEndofunctorIsoCoproduct (fun i => repEndofunctor (P i))⟩
  · exact ⟨e ≪≫ (sigmaEndofunctorIsoCoproduct (fun i => repEndofunctor (P i))).symm⟩

/-- Equivalence between `IsPolynomialFunctor F` and natural isomorphism to a container functor
`polyContainerFunctor I Ar`. -/
theorem isPolynomialFunctor_iff_container (F : Type u ⥤ Type u) :
    IsPolynomialFunctor F ↔
      ∃ (I : Type u) (Ar : I → Type u), Nonempty (F ≅ polyContainerFunctor I Ar) := by
  refine exists_congr fun I => exists_congr fun Ar => ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · exact ⟨e ≪≫ (polyContainerFunctorIsoSigmaRep I Ar).symm⟩
  · exact ⟨e ≪≫ polyContainerFunctorIsoSigmaRep I Ar⟩

/-- Every container functor `polyContainerFunctor I Ar` is a polynomial functor. -/
theorem isPolynomialFunctor_polyContainerFunctor (I : Type u) (Ar : I → Type u) :
    IsPolynomialFunctor (polyContainerFunctor I Ar) :=
  ⟨I, Ar, ⟨polyContainerFunctorIsoSigmaRep I Ar⟩⟩

/-- Every representable endofunctor `repEndofunctor X` is a polynomial functor. -/
theorem isPolynomialFunctor_repEndofunctor (X : Type u) :
    IsPolynomialFunctor (repEndofunctor X) := by
  refine ⟨PUnit.{u + 1}, fun _ => X, ⟨NatIso.ofComponents (fun Y => ?_) (fun _ => ?_)⟩⟩
  · exact ({ toFun := fun g : X ⟶ Y => ⟨PUnit.unit, g⟩
             invFun := fun p : (Σ _ : PUnit.{u + 1}, X ⟶ Y) => p.2
             left_inv := fun _ => rfl
             right_inv := fun ⟨⟨⟩, _⟩ => rfl } :
      (X ⟶ Y) ≃ (Σ _ : PUnit.{u + 1}, X ⟶ Y)).toIso
  · apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext _; rfl

/-- Every polynomial endofunctor `F : Type u ⥤ Type u` is projective in `Type u ⥤ Type u`. -/
theorem IsPolynomialFunctor.projective {F : Type u ⥤ Type u} (hF : IsPolynomialFunctor F) :
    Projective F := by
  rcases hF with ⟨I, P, ⟨e⟩⟩
  exact Projective.of_iso e.symm
    (projective_sigmaEndofunctor (fun i => repEndofunctor (P i))
      (fun i => projective_repEndofunctor (P i)))

/-- `Projective` instance on `polyContainerFunctor I Ar` in `Type u ⥤ Type u`. -/
instance instProjectivePolyContainerFunctor (I : Type u) (Ar : I → Type u) :
    Projective (polyContainerFunctor I Ar) :=
  (isPolynomialFunctor_polyContainerFunctor I Ar).projective

/-! ### Part 3: Closure Properties of `IsPolynomialFunctor` -/

/-- The identity endofunctor `𝟭 (Type u)` is a polynomial functor (`y ≅ y^1`). -/
theorem isPolynomialFunctor_id : IsPolynomialFunctor (𝟭 (Type u)) :=
  (isPolynomialFunctor_repEndofunctor PUnit.{u + 1}).of_iso repEndofunctorPUnitIsoId

/-- Every constant endofunctor `(Functor.const (Type u)).obj C` is a polynomial functor. -/
theorem isPolynomialFunctor_const (C : Type u) :
    IsPolynomialFunctor ((Functor.const (Type u)).obj C) := by
  rw [isPolynomialFunctor_iff_container]
  refine ⟨C, fun _ => PEmpty.{u + 1}, ⟨NatIso.ofComponents (fun X => ?_) (fun _ => ?_)⟩⟩
  · exact ({ toFun := fun c : C => ⟨c, PEmpty.elim⟩
             invFun := fun p : (Σ _ : C, PEmpty.{u + 1} → X) => p.1
             left_inv := fun _ => rfl
             right_inv := fun ⟨_, _⟩ => congrArg (Sigma.mk _) (funext fun e => e.elim) } :
      C ≃ (Σ _ : C, PEmpty.{u + 1} → X)).toIso
  · apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext _
    exact congrArg (Sigma.mk _) (funext fun e => e.elim)

/-- Natural isomorphism `arityPowerFunctor S op ≅ repEndofunctor (ULift.{u} (Fin (S.arity op)))`. -/
def arityPowerFunctorIsoRep (S : AlgSignature.{u}) (op : S.Op) :
    arityPowerFunctor S op ≅ repEndofunctor (ULift.{u} (Fin (S.arity op))) :=
  NatIso.ofComponents
    (fun X => ({ toFun := fun xs : Fin (S.arity op) → X => TypeCat.ofHom (fun i => xs i.down)
                 invFun := fun g : ULift.{u} (Fin (S.arity op)) ⟶ X => fun i => g (ULift.up i)
                 left_inv := fun _ => rfl
                 right_inv := fun _ => rfl } :
      (Fin (S.arity op) → X) ≃ (ULift.{u} (Fin (S.arity op)) ⟶ X)).toIso)
    (fun _ => rfl)

/-- Each arity-power endofunctor `arityPowerFunctor S op` (`y^{arity(op)}`) is polynomial. -/
theorem isPolynomialFunctor_arityPowerFunctor (S : AlgSignature.{u}) (op : S.Op) :
    IsPolynomialFunctor (arityPowerFunctor S op) :=
  (isPolynomialFunctor_repEndofunctor (ULift.{u} (Fin (S.arity op)))).of_iso
    (arityPowerFunctorIsoRep S op).symm

/-- `Projective` instance on `arityPowerFunctor S op`. -/
instance instProjectiveArityPowerFunctor (S : AlgSignature.{u}) (op : S.Op) :
    Projective (arityPowerFunctor S op) :=
  (isPolynomialFunctor_arityPowerFunctor S op).projective

/-- Natural isomorphism `sigPolyFunctor S ≅ polyContainerFunctor S.Op (fun op => ULift.{u} (Fin
(S.arity op)))`. -/
def sigPolyFunctorIsoContainer (S : AlgSignature.{u}) :
    sigPolyFunctor S ≅ polyContainerFunctor S.Op (fun op => ULift.{u} (Fin (S.arity op))) :=
  NatIso.ofComponents
    (fun X => ({ toFun := fun p : (Σ op : S.Op, Fin (S.arity op) → X) => ⟨p.1, fun i => p.2 i.down⟩
                 invFun := fun q : (Σ op : S.Op, ULift.{u} (Fin (S.arity op)) → X) =>
                   ⟨q.1, fun i => q.2 (ULift.up i)⟩
                 left_inv := fun ⟨_, _⟩ => rfl
                 right_inv := fun ⟨_, _⟩ => rfl } :
      (Σ op : S.Op, Fin (S.arity op) → X) ≃
        (Σ op : S.Op, ULift.{u} (Fin (S.arity op)) → X)).toIso)
    (fun _ => rfl)

/-- The signature endofunctor `sigPolyFunctor S` (`H = ∑_{op ∈ S} y^{arity(op)}`) is polynomial. -/
theorem isPolynomialFunctor_sigPolyFunctor (S : AlgSignature.{u}) :
    IsPolynomialFunctor (sigPolyFunctor S) :=
  (isPolynomialFunctor_polyContainerFunctor S.Op
    (fun op => ULift.{u} (Fin (S.arity op)))).of_iso (sigPolyFunctorIsoContainer S).symm

/-- `Projective` instance on `sigPolyFunctor S` in `Type u ⥤ Type u`. -/
instance instProjectiveSigPolyFunctor (S : AlgSignature.{u}) : Projective (sigPolyFunctor S) :=
  (isPolynomialFunctor_sigPolyFunctor S).projective

/-- Container isomorphism for `J`-indexed coproducts of container functors. -/
def polyContainerSigmaIso {J : Type u} (I : J → Type u) (Ar : ∀ j : J, I j → Type u) :
    sigmaEndofunctor (fun j : J => polyContainerFunctor (I j) (Ar j)) ≅
      polyContainerFunctor (Σ j : J, I j) (fun p => Ar p.1 p.2) :=
  NatIso.ofComponents
    (fun X => ({ toFun := fun p : (Σ j : J, Σ i : I j, Ar j i → X) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
                 invFun := fun q : (Σ p : (Σ j : J, I j), Ar p.1 p.2 → X) => ⟨q.1.1, ⟨q.1.2, q.2⟩⟩
                 left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
                 right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl } :
      (Σ j : J, Σ i : I j, Ar j i → X) ≃ (Σ p : (Σ j : J, I j), Ar p.1 p.2 → X)).toIso)
    (fun _ => rfl)

/-- `IsPolynomialFunctor` is closed under `J`-indexed concrete coproducts `sigmaEndofunctor`. -/
theorem IsPolynomialFunctor.sigma {J : Type u} {F : J → (Type u ⥤ Type u)}
    (hF : ∀ j : J, IsPolynomialFunctor (F j)) : IsPolynomialFunctor (sigmaEndofunctor F) := by
  have hC : ∀ j : J, ∃ (I : Type u) (Ar : I → Type u), Nonempty (F j ≅ polyContainerFunctor I Ar) :=
    fun j => (isPolynomialFunctor_iff_container (F j)).mp (hF j)
  let I : J → Type u := fun j => (hC j).choose
  let Ar : ∀ j : J, I j → Type u := fun j => (hC j).choose_spec.choose
  let e : ∀ j : J, F j ≅ polyContainerFunctor (I j) (Ar j) :=
    fun j => (hC j).choose_spec.choose_spec.some
  have isoSigma : sigmaEndofunctor F ≅
      sigmaEndofunctor (fun j => polyContainerFunctor (I j) (Ar j)) :=
    NatIso.ofComponents
      (fun X => ({ toFun := fun p => ⟨p.1, (e p.1).hom.app X p.2⟩
                   invFun := fun q => ⟨q.1, (e q.1).inv.app X q.2⟩
                   left_inv := fun ⟨j, z⟩ => congrArg (Sigma.mk j)
                     (CategoryTheory.types_congr_hom ((e j).app X).hom_inv_id z)
                   right_inv := fun ⟨j, w⟩ => congrArg (Sigma.mk j)
                     (CategoryTheory.types_congr_hom ((e j).app X).inv_hom_id w) } :
        (Σ j : J, (F j).obj X) ≃ (Σ j : J, (polyContainerFunctor (I j) (Ar j)).obj X)).toIso)
      (fun f => by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨j, z⟩
        exact congrArg (Sigma.mk j) (CategoryTheory.types_congr_hom ((e j).hom.naturality f) z))
  exact (isPolynomialFunctor_polyContainerFunctor (Σ j : J, I j) (fun p => Ar p.1 p.2)).of_iso
    (isoSigma ≪≫ polyContainerSigmaIso I Ar).symm

/-- `IsPolynomialFunctor` is closed under `J`-indexed categorical coproducts `∐ F`. -/
theorem IsPolynomialFunctor.coproduct {J : Type u} {F : J → (Type u ⥤ Type u)}
    (hF : ∀ j : J, IsPolynomialFunctor (F j)) : IsPolynomialFunctor (∐ F) :=
  (IsPolynomialFunctor.sigma hF).of_iso (sigmaEndofunctorIsoCoproduct F)

/-- Concrete binary coproduct endofunctor `F₁ + F₂ : Type u ⥤ Type u`. -/
def sumEndofunctor (F₁ F₂ : Type u ⥤ Type u) : Type u ⥤ Type u where
  obj X := F₁.obj X ⊕ F₂.obj X
  map f := TypeCat.ofHom (Sum.map (F₁.map f) (F₂.map f))
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
    cases x with
    | inl x₁ => exact congrArg Sum.inl (CategoryTheory.types_congr_hom (F₁.map_id X) x₁)
    | inr x₂ => exact congrArg Sum.inr (CategoryTheory.types_congr_hom (F₂.map_id X) x₂)
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
    cases x with
    | inl x₁ => exact congrArg Sum.inl (CategoryTheory.types_congr_hom (F₁.map_comp f g) x₁)
    | inr x₂ => exact congrArg Sum.inr (CategoryTheory.types_congr_hom (F₂.map_comp f g) x₂)

/-- `IsPolynomialFunctor` is closed under `sumEndofunctor`. -/
theorem IsPolynomialFunctor.sum {F₁ F₂ : Type u ⥤ Type u}
    (h₁ : IsPolynomialFunctor F₁) (h₂ : IsPolynomialFunctor F₂) :
    IsPolynomialFunctor (sumEndofunctor F₁ F₂) := by
  let P : ULift.{u} Bool → (Type u ⥤ Type u) := fun b => if b.down then F₁ else F₂
  have hP : ∀ b : ULift.{u} Bool, IsPolynomialFunctor (P b) := fun ⟨b⟩ => by
    cases b <;> [exact h₂; exact h₁]
  refine (IsPolynomialFunctor.sigma hP).of_iso (NatIso.ofComponents (fun X => ?_) (fun _ => ?_))
  · exact ({ toFun := fun | ⟨⟨true⟩, x₁⟩ => Sum.inl x₁ | ⟨⟨false⟩, x₂⟩ => Sum.inr x₂
             invFun := fun | Sum.inl x₁ => ⟨⟨true⟩, x₁⟩ | Sum.inr x₂ => ⟨⟨false⟩, x₂⟩
             left_inv := fun ⟨⟨b⟩, _⟩ => by cases b <;> rfl
             right_inv := fun s => by cases s <;> rfl } :
      (Σ b : ULift.{u} Bool, (P b).obj X) ≃ (F₁.obj X ⊕ F₂.obj X)).toIso
  · apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨⟨b⟩, _⟩; cases b <;> rfl

/-- `IsPolynomialFunctor` is closed under categorical binary coproducts `F₁ ⨿ F₂`. -/
theorem IsPolynomialFunctor.coprod {F₁ F₂ : Type u ⥤ Type u} [Limits.HasBinaryCoproduct F₁ F₂]
    (h₁ : IsPolynomialFunctor F₁) (h₂ : IsPolynomialFunctor F₂) :
    IsPolynomialFunctor (F₁ ⨿ F₂) := by
  let c : Limits.BinaryCofan F₁ F₂ := Limits.BinaryCofan.mk (P := sumEndofunctor F₁ F₂)
    { app := fun X => TypeCat.ofHom (@Sum.inl (F₁.obj X) (F₂.obj X))
      naturality := fun _ _ _ => rfl }
    { app := fun X => TypeCat.ofHom (@Sum.inr (F₁.obj X) (F₂.obj X))
      naturality := fun _ _ _ => rfl }
  let hc : Limits.IsColimit c := Limits.BinaryCofan.IsColimit.mk c
    (fun f₁ f₂ => { app := fun X => TypeCat.ofHom (Sum.elim (f₁.app X) (f₂.app X))
                    naturality := fun {_ _} g => by
                      apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext s; cases s with
                      | inl x₁ => exact CategoryTheory.types_congr_hom (f₁.naturality g) x₁
                      | inr x₂ => exact CategoryTheory.types_congr_hom (f₂.naturality g) x₂ })
    (fun _ _ => by apply NatTrans.ext; funext _; rfl)
    (fun _ _ => by apply NatTrans.ext; funext _; rfl)
    (fun _ _ _ hm₁ hm₂ => by
      apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext s
      cases s with
      | inl x₁ => exact CategoryTheory.types_congr_hom (NatTrans.congr_app hm₁ X) x₁
      | inr x₂ => exact CategoryTheory.types_congr_hom (NatTrans.congr_app hm₂ X) x₂)
  exact (h₁.sum h₂).of_iso
    (Limits.IsColimit.coconePointUniqueUpToIso hc (Limits.colimit.isColimit _))

/-- Concrete binary product endofunctor `F₁ × F₂ : Type u ⥤ Type u`. -/
def prodEndofunctor (F₁ F₂ : Type u ⥤ Type u) : Type u ⥤ Type u where
  obj X := F₁.obj X × F₂.obj X
  map f := TypeCat.ofHom (fun p => (F₁.map f p.1, F₂.map f p.2))
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨x₁, x₂⟩
    exact Prod.ext (CategoryTheory.types_congr_hom (F₁.map_id X) x₁)
      (CategoryTheory.types_congr_hom (F₂.map_id X) x₂)
  map_comp f g := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨x₁, x₂⟩
    exact Prod.ext (CategoryTheory.types_congr_hom (F₁.map_comp f g) x₁)
      (CategoryTheory.types_congr_hom (F₂.map_comp f g) x₂)

/-- Container isomorphism for binary products of container functors. -/
def polyContainerProdIso (I₁ : Type u) (Ar₁ : I₁ → Type u) (I₂ : Type u) (Ar₂ : I₂ → Type u) :
    prodEndofunctor (polyContainerFunctor I₁ Ar₁) (polyContainerFunctor I₂ Ar₂) ≅
      polyContainerFunctor (I₁ × I₂) (fun p => Ar₁ p.1 ⊕ Ar₂ p.2) :=
  NatIso.ofComponents
    (fun X =>
      ({ toFun := fun pq : (Σ i₁, Ar₁ i₁ → X) × (Σ i₂, Ar₂ i₂ → X) =>
           ⟨(pq.1.1, pq.2.1), Sum.elim pq.1.2 pq.2.2⟩
         invFun := fun r : (Σ p : I₁ × I₂, Ar₁ p.1 ⊕ Ar₂ p.2 → X) =>
           (⟨r.1.1, fun a₁ => r.2 (Sum.inl a₁)⟩, ⟨r.1.2, fun a₂ => r.2 (Sum.inr a₂)⟩)
         left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
         right_inv := fun ⟨⟨_, _⟩, _⟩ =>
           congrArg (Sigma.mk _) (funext fun s => by cases s <;> rfl) } :
        ((Σ i₁, Ar₁ i₁ → X) × (Σ i₂, Ar₂ i₂ → X)) ≃
          (Σ p : I₁ × I₂, Ar₁ p.1 ⊕ Ar₂ p.2 → X)).toIso)
    (fun _ => by
      apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨⟨_, _⟩, ⟨_, _⟩⟩
      exact congrArg (Sigma.mk _) (funext fun s => by cases s <;> rfl))

/-- `IsPolynomialFunctor` is closed under `prodEndofunctor`. -/
theorem IsPolynomialFunctor.prodEndo {F₁ F₂ : Type u ⥤ Type u}
    (h₁ : IsPolynomialFunctor F₁) (h₂ : IsPolynomialFunctor F₂) :
    IsPolynomialFunctor (prodEndofunctor F₁ F₂) := by
  rcases (isPolynomialFunctor_iff_container F₁).mp h₁ with ⟨I₁, Ar₁, ⟨e₁⟩⟩
  rcases (isPolynomialFunctor_iff_container F₂).mp h₂ with ⟨I₂, Ar₂, ⟨e₂⟩⟩
  have isoP : prodEndofunctor F₁ F₂ ≅
      prodEndofunctor (polyContainerFunctor I₁ Ar₁) (polyContainerFunctor I₂ Ar₂) :=
    NatIso.ofComponents
      (fun X =>
        ({ toFun := fun p => (e₁.hom.app X p.1, e₂.hom.app X p.2)
           invFun := fun q => (e₁.inv.app X q.1, e₂.inv.app X q.2)
           left_inv := fun ⟨x₁, x₂⟩ => Prod.ext
             (CategoryTheory.types_congr_hom (e₁.app X).hom_inv_id x₁)
             (CategoryTheory.types_congr_hom (e₂.app X).hom_inv_id x₂)
           right_inv := fun ⟨y₁, y₂⟩ => Prod.ext
             (CategoryTheory.types_congr_hom (e₁.app X).inv_hom_id y₁)
             (CategoryTheory.types_congr_hom (e₂.app X).inv_hom_id y₂) } :
          (F₁.obj X × F₂.obj X) ≃
            ((polyContainerFunctor I₁ Ar₁).obj X ×
              (polyContainerFunctor I₂ Ar₂).obj X)).toIso)
      (fun f => by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨x₁, x₂⟩
        exact Prod.ext (CategoryTheory.types_congr_hom (e₁.hom.naturality f) x₁)
          (CategoryTheory.types_congr_hom (e₂.hom.naturality f) x₂))
  exact (isPolynomialFunctor_polyContainerFunctor (I₁ × I₂)
    (fun p => Ar₁ p.1 ⊕ Ar₂ p.2)).of_iso (isoP ≪≫ polyContainerProdIso I₁ Ar₁ I₂ Ar₂).symm

/-- `IsPolynomialFunctor` is closed under categorical binary products `F₁ ⨯ F₂`. -/
theorem IsPolynomialFunctor.prod {F₁ F₂ : Type u ⥤ Type u} [Limits.HasBinaryProduct F₁ F₂]
    (h₁ : IsPolynomialFunctor F₁) (h₂ : IsPolynomialFunctor F₂) :
    IsPolynomialFunctor (F₁ ⨯ F₂) := by
  let c : Limits.BinaryFan F₁ F₂ := Limits.BinaryFan.mk (P := prodEndofunctor F₁ F₂)
    { app := fun X => TypeCat.ofHom (@Prod.fst (F₁.obj X) (F₂.obj X))
      naturality := fun _ _ _ => rfl }
    { app := fun X => TypeCat.ofHom (@Prod.snd (F₁.obj X) (F₂.obj X))
      naturality := fun _ _ _ => rfl }
  let hc : Limits.IsLimit c := Limits.BinaryFan.IsLimit.mk c
    (fun fst snd =>
      { app := fun X => TypeCat.ofHom (fun z => (fst.app X z, snd.app X z))
        naturality := fun {_ _} f => by
          apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z
          exact Prod.ext (CategoryTheory.types_congr_hom (fst.naturality f) z)
            (CategoryTheory.types_congr_hom (snd.naturality f) z) })
    (fun _ _ => by apply NatTrans.ext; funext _; rfl)
    (fun _ _ => by apply NatTrans.ext; funext _; rfl)
    (fun _ _ _ hfst hsnd => by
      apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z
      exact Prod.ext (CategoryTheory.types_congr_hom (NatTrans.congr_app hfst X) z)
        (CategoryTheory.types_congr_hom (NatTrans.congr_app hsnd X) z))
  exact (h₁.prodEndo h₂).of_iso (Limits.IsLimit.conePointUniqueUpToIso hc (Limits.limit.isLimit _))

/-- Concrete `Fin n`-indexed product endofunctor `∏_{k < n} F_k : Type u ⥤ Type u`. -/
def finPiEndofunctor {n : ℕ} (F : Fin n → (Type u ⥤ Type u)) : Type u ⥤ Type u where
  obj X := ∀ k : Fin n, (F k).obj X
  map f := TypeCat.ofHom (fun g k => (F k).map f (g k))
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext g k
    exact CategoryTheory.types_congr_hom ((F k).map_id X) (g k)
  map_comp f₁ f₂ := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext g k
    exact CategoryTheory.types_congr_hom ((F k).map_comp f₁ f₂) (g k)

/-- `IsPolynomialFunctor` is closed under `Fin n`-indexed concrete products `finPiEndofunctor`. -/
theorem IsPolynomialFunctor.finPi {n : ℕ} {F : Fin n → (Type u ⥤ Type u)}
    (hF : ∀ k : Fin n, IsPolynomialFunctor (F k)) :
    IsPolynomialFunctor (finPiEndofunctor F) := by
  induction n with
  | zero =>
      refine (isPolynomialFunctor_const PUnit.{u + 1}).of_iso
        (NatIso.ofComponents (fun X => ?_) (fun _ => ?_))
      · exact ({ toFun := fun _ k => k.elim0
                 invFun := fun _ => PUnit.unit
                 left_inv := fun ⟨⟩ => rfl
                 right_inv := fun _ => funext fun k => k.elim0 } :
          PUnit.{u + 1} ≃ (∀ k : Fin 0, (F k).obj X)).toIso
      · apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨⟩; exact funext fun k => k.elim0
  | succ n ih =>
      have hInit : IsPolynomialFunctor (finPiEndofunctor (fun k : Fin n => F k.castSucc)) :=
        ih (fun k => hF k.castSucc)
      refine (hInit.prodEndo (hF (Fin.last n))).of_iso
        (NatIso.ofComponents (fun X => ?_) (fun f => ?_))
      · exact ({ toFun := fun p => Fin.lastCases p.2 p.1
                 invFun := fun g => (fun k => g k.castSucc, g (Fin.last n))
                 left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (by simp)
                 right_inv := fun _ => funext fun k => Fin.lastCases (by simp)
                   (fun _ => by simp) k } :
          ((∀ k : Fin n, (F k.castSucc).obj X) × (F (Fin.last n)).obj X) ≃
            (∀ k : Fin (n + 1), (F k).obj X)).toIso
      · apply TypeCat.Hom.ext; apply TypeCat.Fun.ext
        funext (p : (∀ k : Fin n, (F k.castSucc).obj _) × (F (Fin.last n)).obj _); funext k
        change Fin.lastCases ((F (Fin.last n)).map f p.2)
          (fun j => (F j.castSucc).map f (p.1 j)) k = (F k).map f (Fin.lastCases p.2 p.1 k)
        exact Fin.lastCases (by simp) (fun _ => by simp) k

/-- `IsPolynomialFunctor` is closed under finite `Fin n`-indexed categorical products `∏ᶜ F`. -/
theorem IsPolynomialFunctor.pi {n : ℕ} {F : Fin n → (Type u ⥤ Type u)} [Limits.HasProduct F]
    (hF : ∀ k : Fin n, IsPolynomialFunctor (F k)) : IsPolynomialFunctor (∏ᶜ F) := by
  let c : Limits.Fan F := Limits.Fan.mk (finPiEndofunctor F)
    (fun k => { app := fun X => TypeCat.ofHom (fun g : ∀ j : Fin n, (F j).obj X => g k)
                naturality := fun _ _ _ => rfl })
  let hc : Limits.IsLimit c := Limits.Fan.IsLimit.mk c
    (fun s => { app := fun X => TypeCat.ofHom (fun z => (fun k => (s.proj k).app X z))
                naturality := fun {_ _} f => by
                  apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z k
                  exact CategoryTheory.types_congr_hom ((s.proj k).naturality f) z })
    (fun _ _ => by apply NatTrans.ext; funext _; rfl)
    (fun s m hm => by
      apply NatTrans.ext; funext X; apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext z k
      exact CategoryTheory.types_congr_hom (NatTrans.congr_app (hm k) X) z)
  exact (IsPolynomialFunctor.finPi hF).of_iso
    (Limits.IsLimit.conePointUniqueUpToIso hc (Limits.limit.isLimit _))

/-- Container isomorphism for functor composition `polyContainerFunctor I₁ Ar₁ ⋙
polyContainerFunctor I₂ Ar₂`, distributing dependent products over dependent sums. -/
def polyContainerCompIso (I₁ : Type u) (Ar₁ : I₁ → Type u) (I₂ : Type u) (Ar₂ : I₂ → Type u) :
    (polyContainerFunctor I₁ Ar₁ ⋙ polyContainerFunctor I₂ Ar₂) ≅
      polyContainerFunctor (Σ i₂ : I₂, Ar₂ i₂ → I₁) (fun s => Σ a₂ : Ar₂ s.1, Ar₁ (s.2 a₂)) :=
  NatIso.ofComponents
    (fun X =>
      ({ toFun := fun p : (Σ i₂ : I₂, Ar₂ i₂ → Σ i₁ : I₁, Ar₁ i₁ → X) =>
           ⟨⟨p.1, fun a₂ => (p.2 a₂).1⟩, fun q => (p.2 q.1).2 q.2⟩
         invFun := fun r : (Σ s : (Σ i₂ : I₂, Ar₂ i₂ → I₁),
             (Σ a₂ : Ar₂ s.1, Ar₁ (s.2 a₂)) → X) =>
           ⟨r.1.1, fun a₂ => ⟨r.1.2 a₂, fun a₁ => r.2 ⟨a₂, a₁⟩⟩⟩
         left_inv := fun ⟨_, _⟩ => rfl
         right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl } :
        (Σ i₂ : I₂, Ar₂ i₂ → Σ i₁ : I₁, Ar₁ i₁ → X) ≃
          (Σ s : (Σ i₂ : I₂, Ar₂ i₂ → I₁), (Σ a₂ : Ar₂ s.1, Ar₁ (s.2 a₂)) → X)).toIso)
    (fun _ => rfl)

/-- `IsPolynomialFunctor` is closed under functor composition `F ⋙ G`. -/
theorem IsPolynomialFunctor.comp {F G : Type u ⥤ Type u}
    (hF : IsPolynomialFunctor F) (hG : IsPolynomialFunctor G) : IsPolynomialFunctor (F ⋙ G) := by
  rcases (isPolynomialFunctor_iff_container F).mp hF with ⟨I₁, Ar₁, ⟨eF⟩⟩
  rcases (isPolynomialFunctor_iff_container G).mp hG with ⟨I₂, Ar₂, ⟨eG⟩⟩
  have isoFG : F ⋙ G ≅ polyContainerFunctor I₁ Ar₁ ⋙ polyContainerFunctor I₂ Ar₂ :=
    Functor.isoWhiskerRight eF G ≪≫ Functor.isoWhiskerLeft (polyContainerFunctor I₁ Ar₁) eG
  exact (isPolynomialFunctor_polyContainerFunctor
    (Σ i₂ : I₂, Ar₂ i₂ → I₁) (fun s => Σ a₂ : Ar₂ s.1, Ar₁ (s.2 a₂))).of_iso
    (isoFG ≪≫ polyContainerCompIso I₁ Ar₁ I₂ Ar₂).symm

/-! ### Part 4: Polynomiality and Projectivity of Syntactic and Power-Formula Functors -/

/-- Closed syntactic shape (skeleton) of a well-formed formula over `S : AlgSignature.{u}`. -/
inductive FormulaShape (S : AlgSignature.{u}) : Type u
  | leaf : FormulaShape S
  | node (op : S.Op) : (Fin (S.arity op) → FormulaShape S) → FormulaShape S

/-- Type of variable leaf positions inside a formula shape `sh : FormulaShape S`. -/
def FormulaPos {S : AlgSignature.{u}} : FormulaShape S → Type u
  | .leaf => PUnit.{u + 1}
  | .node op shs => Σ i : Fin (S.arity op), FormulaPos (shs i)

/-- Extract the underlying `FormulaShape S` of a formula `φ : Formula S X`. -/
def Formula.shape {S : AlgSignature.{u}} {X : Type u} : Formula S X → FormulaShape S
  | .var _ => .leaf
  | .app op φs => .node op (fun i => (φs i).shape)

/-- Extract the tuple of variables `FormulaPos φ.shape → X` labelling the leaves of `φ`. -/
def Formula.vars {S : AlgSignature.{u}} {X : Type u} :
    ∀ φ : Formula S X, FormulaPos φ.shape → X
  | .var x, _ => x
  | .app _ φs, ⟨i, p⟩ => (φs i).vars p

/-- Reconstruct a formula `Formula S X` from `sh : FormulaShape S` and `v : FormulaPos sh → X`. -/
def Formula.fill {S : AlgSignature.{u}} {X : Type u} :
    ∀ (sh : FormulaShape S), (FormulaPos sh → X) → Formula S X
  | .leaf, v => .var (v PUnit.unit)
  | .node op shs, v => .app op (fun i => Formula.fill (shs i) (fun p => v ⟨i, p⟩))

/-- Filling the shape and leaf variables of any formula `φ` recovers `φ`. -/
@[simp, grind =] theorem Formula.fill_shape_vars {S : AlgSignature.{u}} {X : Type u}
    (φ : Formula S X) : Formula.fill φ.shape φ.vars = φ := by
  induction φ with
  | var _ => rfl
  | app op _ ih => exact congrArg (Formula.app op) (funext ih)

/-- Uniform substitution along `f : X → Y` commutes with `Formula.fill` via post-composition. -/
theorem Formula.substMap_fill {S : AlgSignature.{u}} {X Y : Type u} (f : X → Y)
    (sh : FormulaShape S) (v : FormulaPos sh → X) :
    (Formula.fill sh v).substMap f = Formula.fill sh (fun p => f (v p)) := by
  induction sh with
  | leaf => rfl
  | node op _ ih => exact congrArg (Formula.app op) (funext fun i => ih i (fun p => v ⟨i, p⟩))

private theorem formulaFill_sigma_injective {S : AlgSignature.{u}} {X : Type u} :
    Function.Injective (fun p : (Σ sh : FormulaShape S, FormulaPos sh → X) =>
      Formula.fill p.1 p.2) := by
  rintro ⟨sh₁, v₁⟩ ⟨sh₂, v₂⟩ h; dsimp only at h
  induction sh₁ generalizing sh₂ with
  | leaf =>
      cases sh₂ with
      | leaf =>
          have hv := Formula.var_injective h
          exact congrArg (Sigma.mk FormulaShape.leaf) (funext fun ⟨⟩ => hv)
      | node _ _ => cases h
  | node op₁ shs₁ ih =>
      cases sh₂ with
      | leaf => cases h
      | node op₂ shs₂ =>
          injection h with hop hargs; subst hop
          have hfun : (fun i => Formula.fill (shs₁ i) (fun p => v₁ ⟨i, p⟩)) =
              (fun i => Formula.fill (shs₂ i) (fun p => v₂ ⟨i, p⟩)) := eq_of_heq hargs
          have hsub : ∀ i : Fin (S.arity op₁),
              (⟨shs₁ i, fun p => v₁ ⟨i, p⟩⟩ : Σ sh : FormulaShape S, FormulaPos sh → X) =
                ⟨shs₂ i, fun p => v₂ ⟨i, p⟩⟩ :=
            fun i => ih i (fun p => v₁ ⟨i, p⟩) (shs₂ i) (fun p => v₂ ⟨i, p⟩) (congrFun hfun i)
          have hshs : shs₁ = shs₂ := funext fun i => congrArg Sigma.fst (hsub i)
          subst hshs
          refine congrArg (Sigma.mk (FormulaShape.node op₁ shs₁)) (funext fun ⟨i, p⟩ => ?_)
          exact congrFun (eq_of_heq (Sigma.mk.inj (hsub i)).2) p

/-- Equivalence `Formula S X ≃ (Σ sh : FormulaShape S, FormulaPos sh → X)` decomposing every
well-formed formula into its syntactic shape and leaf-variable tuple. -/
def Formula.equivContainer (S : AlgSignature.{u}) (X : Type u) :
    Formula S X ≃ (Σ sh : FormulaShape S, FormulaPos sh → X) where
  toFun φ := ⟨φ.shape, φ.vars⟩
  invFun p := Formula.fill p.1 p.2
  left_inv φ := by exact Formula.fill_shape_vars φ
  right_inv p := by
    exact formulaFill_sigma_injective (Formula.fill_shape_vars (Formula.fill p.1 p.2))

/-- Forward evaluation of `Formula.equivContainer` returns `⟨φ.shape, φ.vars⟩`. -/
@[simp, grind =] theorem Formula.equivContainer_apply (S : AlgSignature.{u}) (X : Type u)
    (φ : Formula S X) : Formula.equivContainer S X φ = ⟨φ.shape, φ.vars⟩ := rfl

/-- Inverse evaluation of `Formula.equivContainer` applies `Formula.fill`. -/
@[simp, grind =] theorem Formula.equivContainer_symm_apply (S : AlgSignature.{u}) (X : Type u)
    (p : Σ sh : FormulaShape S, FormulaPos sh → X) :
    (Formula.equivContainer S X).symm p = Formula.fill p.1 p.2 := rfl

/-- Natural isomorphism `syntacticFunctor S ≅ polyContainerFunctor (FormulaShape S) FormulaPos`
exhibiting `syntacticFunctor S` explicitly as a polynomial container functor. -/
def syntacticFunctorIsoContainer (S : AlgSignature.{u}) :
    syntacticFunctor S ≅ polyContainerFunctor (FormulaShape S) FormulaPos :=
  (NatIso.ofComponents
    (fun X => (Formula.equivContainer S X).symm.toIso)
    (fun {_ _} f => by
      apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨sh, v⟩
      exact (Formula.substMap_fill f sh v).symm)).symm

/-- One-step syntactic endofunctor `y + H : Type u ⥤ Type u` sending `X` to
`X ⊕ (sigPolyFunctor S).obj X`. -/
def stepSigFunctor (S : AlgSignature.{u}) : Type u ⥤ Type u :=
  sumEndofunctor (𝟭 (Type u)) (sigPolyFunctor S)

/-- `stepSigFunctor S` (`y + H`) is a polynomial functor. -/
theorem isPolynomialFunctor_stepSigFunctor (S : AlgSignature.{u}) :
    IsPolynomialFunctor (stepSigFunctor S) :=
  isPolynomialFunctor_id.sum (isPolynomialFunctor_sigPolyFunctor S)

/-- Finite `n`-fold functorial iterates `(y + H)^[n]` of `stepSigFunctor S`. -/
def stepSigIterate (S : AlgSignature.{u}) : ℕ → (Type u ⥤ Type u)
  | 0 => 𝟭 (Type u)
  | n + 1 => stepSigIterate S n ⋙ stepSigFunctor S

/-- Every finite iterate `stepSigIterate S n` of `y + H` is a polynomial functor. -/
theorem isPolynomialFunctor_stepSigIterate (S : AlgSignature.{u}) (n : ℕ) :
    IsPolynomialFunctor (stepSigIterate S n) := by
  induction n with
  | zero => exact isPolynomialFunctor_id
  | succ _ ih => exact ih.comp (isPolynomialFunctor_stepSigFunctor S)

/-- Every finite pure iterate `H^[n]` of `sigPolyFunctor S` is a polynomial functor. -/
theorem isPolynomialFunctor_sigPolyIterate (S : AlgSignature.{u}) (n : ℕ) :
    IsPolynomialFunctor ((fun G : Type u ⥤ Type u => G ⋙ sigPolyFunctor S)^[n] (𝟭 (Type u))) := by
  induction n with
  | zero => exact isPolynomialFunctor_id
  | succ _ ih =>
      rw [Function.iterate_succ_apply']; exact ih.comp (isPolynomialFunctor_sigPolyFunctor S)

/-- The syntactic endofunctor `syntacticFunctor S` (`𝐅`) is a polynomial functor. -/
theorem isPolynomialFunctor_syntacticFunctor (S : AlgSignature.{u}) :
    IsPolynomialFunctor (syntacticFunctor S) :=
  (isPolynomialFunctor_polyContainerFunctor (FormulaShape S) FormulaPos).of_iso
    (syntacticFunctorIsoContainer S).symm

/-- Natural isomorphism `formulaTupleFunctor S n ≅ syntacticFunctor S ⋙ repEndofunctor (ULift.{u}
(Fin n))` expressing `𝐅^n` as a composite of polynomial functors. -/
def formulaTupleFunctorIsoCompRep (S : AlgSignature.{u}) (n : ℕ) :
    formulaTupleFunctor S n ≅ syntacticFunctor S ⋙ repEndofunctor (ULift.{u} (Fin n)) :=
  NatIso.ofComponents
    (fun X => ({ toFun := fun φs : Fin n → Formula S X => TypeCat.ofHom (fun i => φs i.down)
                 invFun := fun g : ULift.{u} (Fin n) ⟶ Formula S X => fun i => g (ULift.up i)
                 left_inv := fun _ => rfl
                 right_inv := fun _ => rfl } :
      (Fin n → Formula S X) ≃ (ULift.{u} (Fin n) ⟶ Formula S X)).toIso)
    (fun _ => rfl)

/-- Every `n`-tuple formula endofunctor `formulaTupleFunctor S n` (`𝐅^n`) is polynomial. -/
theorem isPolynomialFunctor_formulaTupleFunctor (S : AlgSignature.{u}) (n : ℕ) :
    IsPolynomialFunctor (formulaTupleFunctor S n) :=
  ((isPolynomialFunctor_syntacticFunctor S).comp
    (isPolynomialFunctor_repEndofunctor (ULift.{u} (Fin n)))).of_iso
    (formulaTupleFunctorIsoCompRep S n).symm

/-- The equation-pair endofunctor `eqFunctor S` (`Eq = 𝐅 × 𝐅`) is a polynomial functor. -/
theorem isPolynomialFunctor_eqFunctor (S : AlgSignature.{u}) :
    IsPolynomialFunctor (eqFunctor S) :=
  ((isPolynomialFunctor_syntacticFunctor S).prodEndo
    (isPolynomialFunctor_syntacticFunctor S)).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))

/-- Every `(n, m)`-sequent endofunctor `sequentFunctor S n m` (`Seq_{n,m}`) is polynomial. -/
theorem isPolynomialFunctor_sequentFunctor (S : AlgSignature.{u}) (n m : ℕ) :
    IsPolynomialFunctor (sequentFunctor S n m) :=
  (isPolynomialFunctor_formulaTupleFunctor S (n + m)).of_iso (sequentFunctorIsoTuple S n m).symm

/-- `syntacticFunctor S` (`𝐅`) is projective in `Type u ⥤ Type u`. -/
theorem projective_syntacticFunctor (S : AlgSignature.{u}) : Projective (syntacticFunctor S) :=
  (isPolynomialFunctor_syntacticFunctor S).projective

/-- `Projective` instance on `syntacticFunctor S` in `Type u ⥤ Type u`. -/
instance instProjectiveSyntacticFunctor (S : AlgSignature.{u}) :
    Projective (syntacticFunctor S) := projective_syntacticFunctor S

/-- `formulaTupleFunctor S n` (`𝐅^n`) is projective in `Type u ⥤ Type u`. -/
theorem projective_formulaTupleFunctor (S : AlgSignature.{u}) (n : ℕ) :
    Projective (formulaTupleFunctor S n) := (isPolynomialFunctor_formulaTupleFunctor S n).projective

/-- `Projective` instance on `formulaTupleFunctor S n` in `Type u ⥤ Type u`. -/
instance instProjectiveFormulaTupleFunctor (S : AlgSignature.{u}) (n : ℕ) :
    Projective (formulaTupleFunctor S n) := projective_formulaTupleFunctor S n

/-- `eqFunctor S` (`Eq`) is projective in `Type u ⥤ Type u`. -/
theorem projective_eqFunctor (S : AlgSignature.{u}) : Projective (eqFunctor S) :=
  (isPolynomialFunctor_eqFunctor S).projective

/-- `Projective` instance on `eqFunctor S` in `Type u ⥤ Type u`. -/
instance instProjectiveEqFunctor (S : AlgSignature.{u}) :
    Projective (eqFunctor S) := projective_eqFunctor S

/-- `sequentFunctor S n m` (`Seq_{n,m}`) is projective in `Type u ⥤ Type u`. -/
theorem projective_sequentFunctor (S : AlgSignature.{u}) (n m : ℕ) :
    Projective (sequentFunctor S n m) := (isPolynomialFunctor_sequentFunctor S n m).projective

/-- `Projective` instance on `sequentFunctor S n m` in `Type u ⥤ Type u`. -/
instance instProjectiveSequentFunctor (S : AlgSignature.{u}) (n m : ℕ) :
    Projective (sequentFunctor S n m) := projective_sequentFunctor S n m

/-- `powerFormulaFunctor S` (`𝒫𝐅`) is projective in `Type u ⥤ SupLat.{u}`. -/
theorem projective_powerFormulaFunctor (S : AlgSignature.{u}) :
    Projective (powerFormulaFunctor S) := by
  rw [powerFormulaFunctor_def]; exact projective_comp_freeSupLat (syntacticFunctor S)

/-- `Projective` instance on `powerFormulaFunctor S` (`𝒫𝐅`) in `Type u ⥤ SupLat.{u}`. -/
instance instProjectivePowerFormulaFunctor (S : AlgSignature.{u}) :
    Projective (powerFormulaFunctor S) := projective_powerFormulaFunctor S

/-- `powerTupleFunctor S n` (`𝒫(𝐅^n)`) is projective in `Type u ⥤ SupLat.{u}`. -/
theorem projective_powerTupleFunctor (S : AlgSignature.{u}) (n : ℕ) :
    Projective (powerTupleFunctor S n) := projective_comp_freeSupLat (formulaTupleFunctor S n)

/-- `Projective` instance on `powerTupleFunctor S n` (`𝒫(𝐅^n)`) in `Type u ⥤ SupLat.{u}`. -/
instance instProjectivePowerTupleFunctor (S : AlgSignature.{u}) (n : ℕ) :
    Projective (powerTupleFunctor S n) := projective_powerTupleFunctor S n

/-- `powerEqFunctor S` (`𝒫Eq`) is projective in `Type u ⥤ SupLat.{u}`. -/
theorem projective_powerEqFunctor (S : AlgSignature.{u}) :
    Projective (powerEqFunctor S) := projective_comp_freeSupLat (eqFunctor S)

/-- `Projective` instance on `powerEqFunctor S` (`𝒫Eq`) in `Type u ⥤ SupLat.{u}`. -/
instance instProjectivePowerEqFunctor (S : AlgSignature.{u}) :
    Projective (powerEqFunctor S) := projective_powerEqFunctor S

/-- `powerSequentFunctor S n m` (`𝒫Seq_{n,m}`) is projective in `Type u ⥤ SupLat.{u}`. -/
theorem projective_powerSequentFunctor (S : AlgSignature.{u}) (n m : ℕ) :
    Projective (powerSequentFunctor S n m) := projective_comp_freeSupLat (sequentFunctor S n m)

/-- `Projective` instance on `powerSequentFunctor S n m` (`𝒫Seq_{n,m}`) in `Type u ⥤ SupLat.{u}`. -/
instance instProjectivePowerSequentFunctor (S : AlgSignature.{u}) (n m : ℕ) :
    Projective (powerSequentFunctor S n m) := projective_powerSequentFunctor S n m

/-! ### Part 5: Non-Projective Counterexamples in `Type u ⥤ Type u` and `Type u ⥤ SupLat.{u}` -/

/-- Equivalence relation on `X × X` identifying each ordered pair `(x₁, x₂)` with `(x₂, x₁)`. -/
def swapSetoid (X : Type u) : Setoid (X × X) where
  r p q := p = q ∨ p = q.swap
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by rintro p q (rfl | rfl); exacts [Or.inl rfl, Or.inr (Prod.swap_swap q).symm]
      trans := by
        rintro p q r (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (Prod.swap_swap r)] }

/-- Unordered-pair endofunctor `(X × X) / Swap : Type u ⥤ Type u` identifying `(x₁, x₂)` with
`(x₂, x₁)`. -/
def unorderedPairFunctor : Type u ⥤ Type u where
  obj X := Quotient (swapSetoid X)
  map f := TypeCat.ofHom (Quotient.map (fun p => (f p.1, f p.2)) (by
    rintro ⟨_, _⟩ ⟨_, _⟩ (h | h) <;> cases h <;> [exact Or.inl rfl; exact Or.inr rfl]))
  map_id X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext q
    exact Quotient.inductionOn q fun ⟨_, _⟩ => rfl
  map_comp _ _ := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext q
    exact Quotient.inductionOn q fun ⟨_, _⟩ => rfl

/-- Canonical componentwise-surjective quotient natural transformation `(X × X) ↠
unorderedPairFunctor.obj X`. -/
def unorderedPairQuotNatTrans : diagProdFunctor (𝟭 (Type u)) ⟶ unorderedPairFunctor.{u} where
  app X := TypeCat.ofHom (Quotient.mk (swapSetoid X))
  naturality _ _ _ := rfl

/-- `unorderedPairQuotNatTrans` is an epimorphism in `Type u ⥤ Type u`. -/
instance instEpiUnorderedPairQuotNatTrans : Epi unorderedPairQuotNatTrans.{u} :=
  (epi_iff_surjective_app unorderedPairQuotNatTrans).mpr fun X => by
    change Function.Surjective (Quotient.mk (swapSetoid X)); exact Quotient.mk_surjective

/-- Sharpness witness in `Type u ⥤ Type u`: the unordered-pair functor `unorderedPairFunctor` is
not projective, since `𝟙 unorderedPairFunctor` admits no natural lift along
`unorderedPairQuotNatTrans` (tested against Boolean negation on `ULift.{u} Bool`). -/
theorem not_projective_unorderedPairFunctor : ¬ Projective unorderedPairFunctor.{u} := by
  intro hProj
  obtain ⟨s, _⟩ := @Projective.factors _ _ unorderedPairFunctor.{u} hProj _ _
    (𝟙 unorderedPairFunctor.{u}) unorderedPairQuotNatTrans.{u} _
  let B := ULift.{u} Bool
  let neg : B ⟶ B := TypeCat.ofHom (fun b => ULift.up (!b.down))
  let u₀ : unorderedPairFunctor.obj B := Quotient.mk (swapSetoid B) (ULift.up true, ULift.up false)
  have hu₀ : unorderedPairFunctor.map neg u₀ = u₀ := by
    change Quotient.mk (swapSetoid B) (ULift.up false, ULift.up true) =
      Quotient.mk (swapSetoid B) (ULift.up true, ULift.up false)
    exact Quotient.sound (Or.inr rfl)
  have hnat := CategoryTheory.types_congr_hom (s.naturality neg) u₀
  change s.app B (unorderedPairFunctor.map neg u₀) =
    (neg (s.app B u₀).1, neg (s.app B u₀).2) at hnat
  rw [hu₀] at hnat
  have hfst : ULift.down (s.app B u₀).1 = !ULift.down (s.app B u₀).1 :=
    congrArg (fun p : B × B => p.1.down) hnat
  cases h : ULift.down (s.app B u₀).1 <;> rw [h] at hfst <;> cases hfst

/-- `unorderedPairFunctor` is not a polynomial endofunctor in `Type u ⥤ Type u`. -/
theorem not_isPolynomialFunctor_unorderedPairFunctor :
    ¬ IsPolynomialFunctor unorderedPairFunctor.{u} :=
  fun hPoly => not_projective_unorderedPairFunctor hPoly.projective

/-- Indiscrete structural consequence relation on `freeSupLat.{u}`, where `S ⊢_X T` iff every
element of `T` is witnessed by nonemptiness of `S` (`∀ y ∈ T, S.Nonempty`). -/
def indiscreteFreeConsequenceRel : StructuralConsequenceRel freeSupLat.{u} where
  comp X :=
    { rel := fun (S T : Set X) => ∀ y ∈ T, S.Nonempty
      refl := fun _ y hy => ⟨y, hy⟩
      trans := fun h₁ h₂ y hy => let ⟨z, hz⟩ := h₂ y hy; h₁ z hz
      ge_sub := fun {S T} hTS y hy => by
        let S' : Set X := S; let T' : Set X := T
        have hsub : T' ⊆ S' := hTS; exact ⟨y, hsub hy⟩
      sSup_closed := fun _ y hy => let ⟨T, hT, hyT⟩ := Set.mem_sUnion.mp hy; hT y hyT }
  structural {X _} f {S T} h z hz := by
    let S' : Set X := S; let T' : Set X := T
    rcases (Set.mem_image f T' z).mp hz with ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := h y hy; exact ⟨f x, Set.mem_image_of_mem f hx⟩

/-- Sharpness witness in `Type u ⥤ SupLat.{u}`: the quotient functor
`closedTheoriesFunctor indiscreteFreeConsequenceRel` is not projective in `Type u ⥤ SupLat.{u}`. -/
theorem not_projective_closedTheories_indiscrete :
    ¬ Projective (closedTheoriesFunctor indiscreteFreeConsequenceRel.{u}) := by
  intro hProj
  let 𝒬 := closedTheoriesFunctor indiscreteFreeConsequenceRel.{u}
  let q := closedTheoriesNatTrans indiscreteFreeConsequenceRel.{u}
  obtain ⟨s, hs⟩ := @Projective.factors _ _ 𝒬 hProj _ _ (𝟙 𝒬) q _
  let B := ULift.{u} Bool
  let tB : B := ULift.up true; let fB : B := ULift.up false
  let univB : freeSupLat.obj B := (Set.univ : Set B)
  have hUnivClosed :
      (indiscreteFreeConsequenceRel.{u}.comp B).toClosureOperator.IsClosed univB := by
    rw [SupConsequenceRel.isClosed_iff_forall_entails_le]; exact fun _ _ => Set.subset_univ _
  let U : 𝒬.obj B := ⟨univB, hUnivClosed⟩
  let neg : B ⟶ B := TypeCat.ofHom (fun b => ULift.up (!b.down))
  let constTrue : B ⟶ B := TypeCat.ofHom (fun _ => tB)
  have hMapEq : ∀ g : B ⟶ B, 𝒬.map g U = U := fun g => by
    apply Subtype.ext
    change (indiscreteFreeConsequenceRel.{u}.comp B).toClosureOperator
      ((freeSupLat.map g) univB) = Set.univ
    apply Set.eq_univ_of_forall; intro b
    let singB : freeSupLat.obj B := ({b} : Set B)
    have hent : (indiscreteFreeConsequenceRel.{u}.comp B).rel ((freeSupLat.map g) univB) singB :=
      fun _ _ => ⟨g tB, Set.mem_image_of_mem g (Set.mem_univ tB)⟩
    exact (((indiscreteFreeConsequenceRel.{u}.comp B).rel_iff_le_toClosureOperator _ _).mp hent)
      (Set.mem_singleton b)
  let A : freeSupLat.obj B := s.app B U; let Aset : Set B := A
  have hqA : q.app B A = U := ConcreteCategory.congr_hom (NatTrans.congr_app hs B) U
  have hAnonempty : Aset.Nonempty := by
    by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    let emptyB : freeSupLat.obj B := (∅ : Set B)
    have hqVal : ((q.app B A : 𝒬.obj B).1 : Set B) = Set.univ := congrArg Subtype.val hqA
    have hqCoe : ((q.app B A : 𝒬.obj B).1 : Set B) =
        ((indiscreteFreeConsequenceRel.{u}.comp B).toClosureOperator A : Set B) := rfl
    have hAEmpty : A = emptyB := hEmpty
    have hClDef : ((indiscreteFreeConsequenceRel.{u}.comp B).toClosureOperator emptyB : Set B) =
        ⋃₀ {T : Set B | ∀ y ∈ T, (∅ : Set B).Nonempty} := rfl
    rw [hqCoe, hAEmpty, hClDef] at hqVal
    have htMem : tB ∈ ⋃₀ {T : Set B | ∀ y ∈ T, (∅ : Set B).Nonempty} := by
      rw [hqVal]; exact Set.mem_univ tB
    rcases Set.mem_sUnion.mp htMem with ⟨T, hT, htT⟩
    obtain ⟨_, hx⟩ := hT tB htT; exact hx
  have hNatNeg : (fun b : B => ULift.up (!b.down)) '' Aset = Aset :=
    (natTrans_map_app_apply s neg U).trans (congrArg (s.app B) (hMapEq neg))
  have hNatConst : (fun _ : B => tB) '' Aset = Aset :=
    (natTrans_map_app_apply s constTrue U).trans (congrArg (s.app B) (hMapEq constTrue))
  have hfMem : fB ∈ Aset := by
    obtain ⟨⟨b⟩, hb⟩ := hAnonempty
    cases b with
    | false => exact hb
    | true => rw [← hNatNeg]; exact ⟨tB, hb, rfl⟩
  rw [← hNatConst] at hfMem
  rcases hfMem with ⟨_, _, htf⟩; cases congrArg ULift.down htf

end Papers.arxiv_2109_04291

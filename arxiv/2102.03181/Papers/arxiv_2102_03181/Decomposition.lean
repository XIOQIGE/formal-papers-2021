module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Zhitomirski, "On automorphisms of
   categories", arXiv:2102.03181 (v1), https://arxiv.org/abs/2102.03181. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Skeletal
public import Papers.arxiv_2102_03181.FreeAlgebras

/-!
# Structural Decomposition of Automorphisms of Categories of Free Algebras

This module formalizes Section 5 of Grigori Zhitomirski's *On automorphisms of categories*
(`arXiv:2102.03181v1`): inner isomorphisms and extension functors between full subcategories of
`Θ⁰(V)`, the induced algebras `A*` and `A#`, the restriction-extension bijection, the
central-function criteria for quasi-inner automorphisms, derived operations and their agreement
with `ω_A*`, the decomposition `Φ = Γ ∘ Ψ`, and the endomorphism semigroup isomorphism.

## Main declarations

- `Papers.«arxiv-2102.03181».IsInnerSubIso`, `Papers.«arxiv-2102.03181».IsExtensionFunctor`:
  inner isomorphisms and extension functors between full subcategories of `Variety.ModelCat V`.
- `Papers.«arxiv-2102.03181».starAlg`, `Papers.«arxiv-2102.03181».starAlgIso`,
  `Papers.«arxiv-2102.03181».starAlg_isFinGenFree`,
  `Papers.«arxiv-2102.03181».sharpAlg`, `Papers.«arxiv-2102.03181».sharpAlgIso`: induced algebras
  `A* ⊆ Φ(A)` and `A# ⊆ Φ⁻¹(A)` and their canonical isomorphisms from `A`.
- `Papers.«arxiv-2102.03181».restrictToStar`, `Papers.«arxiv-2102.03181».extendFromStar`,
  `Papers.«arxiv-2102.03181».restrictionEquiv`, `Papers.«arxiv-2102.03181».restriction_theorem`:
  restriction of `Φ(A) ⟶ Φ(B)` to `A* ⟶ B*` and unique extension back.
- `Papers.«arxiv-2102.03181».isQuasiInner_iff_central_sharp_bimor`,
  `Papers.«arxiv-2102.03181».isQuasiInner_symm_iff_central_star_bimor`: criteria for
  quasi-innerness of `Φ` and `Φ⁻¹` via central functions factoring as bimorphisms into `Φ(A)#`
  and `Φ⁻¹(A)*`.
- `Papers.«arxiv-2102.03181».derivedOp`, `Papers.«arxiv-2102.03181».derivedOp_eq_starOp`,
  `Papers.«arxiv-2102.03181».freeMainFunc_funMap_eq_derivedOp`,
  `Papers.«arxiv-2102.03181».derivedOp_independent`: derived operations `\widetilde{ω}_{Φ(A)}`
  and their agreement with `ω_A*`.
- `Papers.«arxiv-2102.03181».starProp`, `Papers.«arxiv-2102.03181».psiFunctor`,
  `Papers.«arxiv-2102.03181».gammaFunctor`, `Papers.«arxiv-2102.03181».psiEquiv`,
  `Papers.«arxiv-2102.03181».psiFunctorCompGammaIso`,
  `Papers.«arxiv-2102.03181».gammaFunctor_isExtensionFunctor`,
  `Papers.«arxiv-2102.03181».psiIsoCat`, `Papers.«arxiv-2102.03181».gammaIsoCat`,
  `Papers.«arxiv-2102.03181».decomposition_theorem`: unconditional inner equivalence `Ψ : C ≌ D`
  and unconditional extension functor `Γ : D ⥤ C` with `Ψ ⋙ Γ ≅ Φ.functor`, plus strict `IsoCat`
  decomposition `Φ = Γ ∘ Ψ` when `A ↦ A*` is injective on objects (including every skeletal
  subcategory `C`, `starAlg_injective_of_skeletal`).
- `Papers.«arxiv-2102.03181».endStarMulEquiv`,
  `Papers.«arxiv-2102.03181».corollary_reduction`: the monoid isomorphism
  `End(A*) ≃* End(Φ(A))` and reduction summary.

## Source correspondence

- `main.tex` (`arXiv:2102.03181v1`, Section 5 `\label{description}`):
  - `\label{functors}`: `IsInnerSubIso`, `IsInnerSubEquiv`, `IsExtensionFunctor`.
  - `\label{restriction}`: `restrictToStar`, `extendFromStar`, `restrictionEquiv`,
    `restriction_theorem`.
  - `\label{condQuasi}` and the following Remark (`main.tex:473–475`):
    `isQuasiInner_iff_central_sharp_bimor`, `isQuasiInner_symm_iff_central_star_bimor`.
  - `\eqref{derivedoper}` and the unlabelled Theorem (`main.tex:502`): `derivedOp`,
    `derivedOp_eq_starOp`, `freeMainFunc_funMap_eq_derivedOp`, `derivedOp_independent`.
  - `\label{product}`: `psiEquiv`, `gammaFunctor`, `gammaFunctor_isExtensionFunctor`,
    `psiFunctorCompGammaIso`, `psiIsoCat`, `gammaIsoCat`, `decomposition_theorem`.
  - `\label{Corollary}`: `endStarMulEquiv`, `corollary_reduction`.

## Formalization notes

- None in Section 5. Both `IsInnerSubEquiv (psiFunctor hP hA₀ Φ)` and
  `IsExtensionFunctor (gammaFunctor hP hA₀ Φ) (starSubsetIncl hP hA₀ Φ)` with
  `psiFunctor ⋙ gammaFunctor ≅ Φ.functor` hold unconditionally; strict `IsoCat C D` promotion holds
  whenever `A ↦ A*` is injective on objects of `C` (automatic when `C` is skeletal).
-/

@[expose] public section

universe u v w

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_2102_03181

/-! ### Inner Isomorphisms and Extension Functors -/

section FunctorDefs

variable {L : Language.{u, v}} {V : L.Variety}

/-- An isomorphism `Ψ : IsoCat C D` between full subcategories `C = P.FullSubcategory` and
`D = Q.FullSubcategory` of `Variety.ModelCat V` is *inner* if `P.ι` is naturally isomorphic to
`Ψ.functor ⋙ Q.ι`. -/
def IsInnerSubIso {P Q : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    (Ψ : IsoCat P.FullSubcategory Q.FullSubcategory) : Prop :=
  Nonempty (P.ι ≅ Ψ.functor ⋙ Q.ι)

/-- Definitional equality for `IsInnerSubIso`. -/
theorem isInnerSubIso_def {P Q : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    (Ψ : IsoCat P.FullSubcategory Q.FullSubcategory) :
    IsInnerSubIso Ψ = Nonempty (P.ι ≅ Ψ.functor ⋙ Q.ι) := rfl

/-- Equivalent pointwise form of `IsInnerSubIso`: there exists a family of isomorphisms
`σ_A : A.obj ≅ (Ψ.functor.obj A).obj` such that `Ψ(μ) = σ_A⁻¹ ≫ μ ≫ σ_B` (i.e.
`σ_B ∘ μ ∘ σ_A⁻¹`). -/
theorem isInnerSubIso_iff_exists_iso {P Q : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    (Ψ : IsoCat P.FullSubcategory Q.FullSubcategory) :
    IsInnerSubIso Ψ ↔
      ∃ σ : ∀ A : P.FullSubcategory, A.obj ≅ (Ψ.functor.obj A).obj,
        ∀ ⦃A B : P.FullSubcategory⦄ (μ : A ⟶ B),
          (Ψ.functor.map μ).hom = (σ A).inv ≫ μ.hom ≫ (σ B).hom := by
  constructor
  · rintro ⟨η⟩
    refine ⟨fun A ↦ η.app A, fun A B μ ↦ ?_⟩
    have hnat := η.hom.naturality μ
    dsimp at hnat
    calc (Ψ.functor.map μ).hom = ((η.inv.app A ≫ η.hom.app A) ≫ (Ψ.functor.map μ).hom) := by simp
      _ = η.inv.app A ≫ (η.hom.app A ≫ (Ψ.functor.map μ).hom) := Category.assoc _ _ _
      _ = (η.app A).inv ≫ μ.hom ≫ (η.app B).hom := by rw [← hnat]; rfl
  · rintro ⟨σ, hσ⟩
    refine ⟨NatIso.ofComponents σ fun {A B} μ ↦ ?_⟩
    dsimp
    rw [hσ μ, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Equivalence variant of innerness for a functor `Ψ : P.FullSubcategory ⥤ Q.FullSubcategory`. -/
def IsInnerSubEquiv {P Q : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    (Ψ : P.FullSubcategory ⥤ Q.FullSubcategory) : Prop :=
  Ψ.IsEquivalence ∧ Nonempty (P.ι ≅ Ψ ⋙ Q.ι)

/-- A functor `Γ : P.FullSubcategory ⥤ Q.FullSubcategory` is an *extension functor* along carrier
inclusions `ι A : A.obj.carrier → (Γ.obj A).obj.carrier` if `Γ` is injective on objects and
faithful, each `ι A` is injective (`|A| ⊆ |Γ(A)|`), `Γ(μ)` extends `μ` along `ι` (`μ ⊆ Γ(μ)`),
and every morphism `ν : Γ(A) ⟶ Γ(B)` extending `μ` equals `Γ.map μ`. -/
def IsExtensionFunctor {P Q : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    (Γ : P.FullSubcategory ⥤ Q.FullSubcategory)
    (ι : ∀ A : P.FullSubcategory, A.obj.carrier → (Γ.obj A).obj.carrier) : Prop :=
  (∀ A B : P.FullSubcategory, Γ.obj A = Γ.obj B → A = B) ∧
    Γ.Faithful ∧
    (∀ A : P.FullSubcategory, Function.Injective (ι A)) ∧
    (∀ ⦃A B : P.FullSubcategory⦄ (μ : A ⟶ B) (a : A.obj),
      (Γ.map μ).hom.hom (ι A a) = ι B (μ.hom.hom a)) ∧
    (∀ ⦃A B : P.FullSubcategory⦄ (μ : A ⟶ B) (ν : Γ.obj A ⟶ Γ.obj B),
      (∀ a : A.obj, ν.hom.hom (ι A a) = ι B (μ.hom.hom a)) → ν = Γ.map μ)

/-- Definitional equality for `IsExtensionFunctor`. -/
theorem isExtensionFunctor_def {P Q : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    (Γ : P.FullSubcategory ⥤ Q.FullSubcategory)
    (ι : ∀ A : P.FullSubcategory, A.obj.carrier → (Γ.obj A).obj.carrier) :
    IsExtensionFunctor Γ ι =
      ((∀ A B : P.FullSubcategory, Γ.obj A = Γ.obj B → A = B) ∧
        Γ.Faithful ∧
        (∀ A : P.FullSubcategory, Function.Injective (ι A)) ∧
        (∀ ⦃A B : P.FullSubcategory⦄ (μ : A ⟶ B) (a : A.obj),
          (Γ.map μ).hom.hom (ι A a) = ι B (μ.hom.hom a)) ∧
        (∀ ⦃A B : P.FullSubcategory⦄ (μ : A ⟶ B) (ν : Γ.obj A ⟶ Γ.obj B),
          (∀ a : A.obj, ν.hom.hom (ι A a) = ι B (μ.hom.hom a)) → ν = Γ.map μ)) := rfl

end FunctorDefs

/-! ### Construction of `A*` and `A#` -/

section StarAndSharp

variable {L : Language.{u, v}} {V : L.Variety}
variable {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
variable (hP : ∀ A : Variety.ModelCat.{u, v, w} V, P A → IsFinGenFree V A)
variable {A₀ : P.FullSubcategory}

/-- Canonical bijection `A.obj.carrier ≃ Set.range (freeMainFunc hP hA₀ Φ A)`. -/
noncomputable def starSetEquiv {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    A.obj.carrier ≃ Set.range (freeMainFunc hP hA₀ Φ A) :=
  Equiv.ofInjective (freeMainFunc hP hA₀ Φ A) (isCBijection_freeMainFunc hP hA₀ Φ A).1

/-- Transported `L`-structure on `Set.range (freeMainFunc hP hA₀ Φ A)` defining `A*`. -/
@[instance_reducible] noncomputable def starStructure {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    L.Structure (Set.range (freeMainFunc hP hA₀ Φ A)) where
  funMap f x :=
    starSetEquiv hP hA₀ Φ A
      (Structure.funMap f fun i ↦ (starSetEquiv hP hA₀ Φ A).symm (x i))
  RelMap r x :=
    Structure.RelMap r fun i ↦ (starSetEquiv hP hA₀ Φ A).symm (x i)

/-- Formula for the induced operations `ω_A*` on `Set.range (freeMainFunc hP hA₀ Φ A)`:
`ω_A*(s_A(a₁), ..., s_A(a_n)) = s_A(ω_A(a₁, ..., a_n))`. -/
theorem starStructure_funMap {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory)
    {n : ℕ} (ω : L.Functions n) (a : Fin n → A.obj) :
    @Structure.funMap L (Set.range (freeMainFunc hP hA₀ Φ A)) (starStructure hP hA₀ Φ A)
        n ω (fun i ↦ ⟨freeMainFunc hP hA₀ Φ A (a i), a i, rfl⟩) =
      ⟨freeMainFunc hP hA₀ Φ A (Structure.funMap ω a), Structure.funMap ω a, rfl⟩ := by
  let e := starSetEquiv hP hA₀ Φ A
  have harg : (fun i ↦ e.symm ⟨freeMainFunc hP hA₀ Φ A (a i), a i, rfl⟩) = a := by
    funext i
    exact e.symm_apply_apply (a i)
  change e (Structure.funMap ω (fun i ↦ e.symm ⟨freeMainFunc hP hA₀ Φ A (a i), a i, rfl⟩)) =
    e (Structure.funMap ω a)
  rw [harg]

/-- `L`-isomorphism `(s_A^Φ)* : A.obj ≃[L] Set.range (freeMainFunc hP hA₀ Φ A)` equipping
`Set.range (freeMainFunc hP hA₀ Φ A)` with `starStructure hP hA₀ Φ A`. -/
noncomputable def starLangEquiv {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    let _ := starStructure hP hA₀ Φ A
    A.obj.carrier ≃[L] Set.range (freeMainFunc hP hA₀ Φ A) :=
  let _ := starStructure hP hA₀ Φ A
  { toEquiv := starSetEquiv hP hA₀ Φ A
    map_fun' f x := by
      let e := starSetEquiv hP hA₀ Φ A
      have harg : (fun i ↦ e.symm (e (x i))) = x := funext fun i ↦ e.symm_apply_apply (x i)
      change e (Structure.funMap f x) = e (Structure.funMap f fun i ↦ e.symm (e (x i)))
      rw [harg]
    map_rel' r x := by
      let e := starSetEquiv hP hA₀ Φ A
      have harg : (fun i ↦ e.symm (e (x i))) = x := funext fun i ↦ e.symm_apply_apply (x i)
      change Structure.RelMap r (fun i ↦ e.symm (e (x i))) ↔ Structure.RelMap r x
      rw [harg] }

/-- The induced `V`-algebra `A*` on the image `Set.range (freeMainFunc hP hA₀ Φ A) ⊆ |Φ(A)|`. -/
noncomputable def starAlg {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    Variety.ModelCat.{u, v, w} V :=
  let _ := starStructure hP hA₀ Φ A
  Variety.ModelCat.of V (Set.range (freeMainFunc hP hA₀ Φ A))
    (A.obj.models_variety.of_equiv (starLangEquiv hP hA₀ Φ A))

/-- Underlying `L`-isomorphism `(s_A^Φ)* : A.obj ≅ starAlg hP hA₀ Φ A`. -/
noncomputable def starAlgIso {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    A.obj ≅ starAlg hP hA₀ Φ A :=
  let _ := starStructure hP hA₀ Φ A
  Quasivariety.ModelCat.isoOfEquiv (starLangEquiv hP hA₀ Φ A)

/-- Forward evaluation of `(starAlgIso hP hA₀ Φ A).hom`: sends `a ↦ ⟨s_A(a), a, rfl⟩`. -/
@[simp] theorem starAlgIso_hom_apply {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) (a : A.obj) :
    ((starAlgIso hP hA₀ Φ A).hom.hom a).1 = freeMainFunc hP hA₀ Φ A a := rfl

/-- Backward evaluation of `(starAlgIso hP hA₀ Φ A).inv` on `⟨s_A(a), ...⟩` returns `a`. -/
@[simp] theorem starAlgIso_inv_apply {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) (a : A.obj) :
    (starAlgIso hP hA₀ Φ A).inv.hom ((starAlgIso hP hA₀ Φ A).hom.hom a) = a :=
  Quasivariety.ModelCat.congr_hom (starAlgIso hP hA₀ Φ A).hom_inv_id a

/-- Every `A*` is a positive-rank finitely generated free `V`-algebra (`A* ∈ Θ⁰(V)`). -/
theorem starAlg_isFinGenFree {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    IsFinGenFree V (starAlg hP hA₀ Φ A) :=
  (hP A.obj A.property).of_iso (starAlgIso hP hA₀ Φ A)

/-- The induced `V`-algebra `A#` (which is `A*` constructed for `Φ⁻¹`). -/
noncomputable abbrev sharpAlg {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    Variety.ModelCat.{u, v, w} V :=
  starAlg hP hA₀ Φ.symm A

/-- Canonical isomorphism `s_A^# : A.obj ≅ sharpAlg hP hA₀ Φ A`. -/
noncomputable abbrev sharpAlgIso {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    A.obj ≅ sharpAlg hP hA₀ Φ A :=
  starAlgIso hP hA₀ Φ.symm A

end StarAndSharp

/-! ### Restriction and Extension Theorem (`\label{restriction}`) -/

section Restriction

variable {L : Language.{u, v}} {V : L.Variety}
variable {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
variable (hP : ∀ A : Variety.ModelCat.{u, v, w} V, P A → IsFinGenFree V A)
variable {A₀ : P.FullSubcategory}

/-- Every homomorphism `μ : Φ(A) ⟶ Φ(B)` maps `Set.range (s_A^Φ)` into `Set.range (s_B^Φ)`
and restricts to a homomorphism `restrictToStar hP hA₀ Φ μ : A* ⟶ B*`. -/
noncomputable def restrictToStar {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    (μ : Φ.functor.obj A ⟶ Φ.functor.obj B) :
    starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B :=
  let γ : A ⟶ B :=
    eqToHom (Functor.congr_obj Φ.unit_eq A) ≫
      Φ.inverse.map μ ≫ eqToHom (Functor.congr_obj Φ.unit_eq B).symm
  (starAlgIso hP hA₀ Φ A).inv ≫ γ.hom ≫ (starAlgIso hP hA₀ Φ B).hom

/-- `restrictToStar hP hA₀ Φ μ` agrees pointwise with `μ` on the subset `Set.range (s_A^Φ)`. -/
@[simp] theorem restrictToStar_apply {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    (μ : Φ.functor.obj A ⟶ Φ.functor.obj B) (x : starAlg hP hA₀ Φ A) :
    ((restrictToStar hP hA₀ Φ μ).hom x).1 = μ.hom.hom x.1 := by
  let γ : A ⟶ B :=
    eqToHom (Functor.congr_obj Φ.unit_eq A) ≫
      Φ.inverse.map μ ≫ eqToHom (Functor.congr_obj Φ.unit_eq B).symm
  have hmap : Φ.functor.map γ = μ := by
    have hc : Φ.functor.map (Φ.inverse.map μ) =
        eqToHom (Functor.congr_obj Φ.counit_eq (Φ.functor.obj A)) ≫ μ ≫
          eqToHom (Functor.congr_obj Φ.counit_eq (Φ.functor.obj B)).symm :=
      Functor.congr_hom Φ.counit_eq μ
    rw [Φ.functor.map_comp, Φ.functor.map_comp, hc, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp]
  rcases x with ⟨y, a, rfl⟩
  have h1 : (starAlgIso hP hA₀ Φ A).inv.hom ⟨freeMainFunc hP hA₀ Φ A a, a, rfl⟩ = a :=
    starAlgIso_inv_apply hP hA₀ Φ A a
  calc ((restrictToStar hP hA₀ Φ μ).hom ⟨freeMainFunc hP hA₀ Φ A a, a, rfl⟩).1
      = ((starAlgIso hP hA₀ Φ B).hom.hom (γ.hom.hom ((starAlgIso hP hA₀ Φ A).inv.hom
          ⟨freeMainFunc hP hA₀ Φ A a, a, rfl⟩))).1 := rfl
    _ = freeMainFunc hP hA₀ Φ B (γ.hom.hom a) := by rw [h1, starAlgIso_hom_apply]
    _ = (Φ.functor.map γ).hom.hom (freeMainFunc hP hA₀ Φ A a) :=
          (freeMainFunc_map hP hA₀ Φ γ a).symm
    _ = μ.hom.hom (freeMainFunc hP hA₀ Φ A a) := by rw [hmap]

/-- Given `ν : A* ⟶ B*`, `extendFromStar hP hA₀ Φ ν` is the morphism
`Φ((starAlgIso A).hom ≫ ν ≫ (starAlgIso B).inv) : Φ(A) ⟶ Φ(B)`. -/
noncomputable def extendFromStar {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    (ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B) :
    Φ.functor.obj A ⟶ Φ.functor.obj B :=
  Φ.functor.map (ObjectProperty.homMk
    ((starAlgIso hP hA₀ Φ A).hom ≫ ν ≫ (starAlgIso hP hA₀ Φ B).inv))

/-- `extendFromStar hP hA₀ Φ ν` restricts back to `ν` on `A*`. -/
@[simp] theorem restrictToStar_extendFromStar {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    (ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B) :
    restrictToStar hP hA₀ Φ (extendFromStar hP hA₀ Φ ν) = ν := by
  apply Quasivariety.ModelCat.hom_ext
  intro x
  apply Subtype.ext
  rw [restrictToStar_apply]
  rcases x with ⟨_, a, rfl⟩
  let γ : A ⟶ B := ObjectProperty.homMk
    ((starAlgIso hP hA₀ Φ A).hom ≫ ν ≫ (starAlgIso hP hA₀ Φ B).inv)
  change (Φ.functor.map γ).hom.hom (freeMainFunc hP hA₀ Φ A a) =
    (ν.hom ⟨freeMainFunc hP hA₀ Φ A a, a, rfl⟩).1
  rw [freeMainFunc_map hP hA₀ Φ γ a]
  have hinv := Quasivariety.ModelCat.congr_hom (starAlgIso hP hA₀ Φ B).inv_hom_id
    (ν.hom ((starAlgIso hP hA₀ Φ A).hom.hom a))
  exact congrArg Subtype.val hinv

/-- Any morphism `μ : Φ(A) ⟶ Φ(B)` extending `ν : A* ⟶ B*` equals `extendFromStar hP hA₀ Φ ν`. -/
theorem eq_extendFromStar_of_restrict {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    (ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B)
    (μ : Φ.functor.obj A ⟶ Φ.functor.obj B)
    (hsub : ∀ x : starAlg hP hA₀ Φ A, μ.hom.hom x.1 = (ν.hom x).1) :
    μ = extendFromStar hP hA₀ Φ ν := by
  obtain ⟨X, _, _, hX⟩ := hP A.obj A.property
  refine hom_eq_of_eq_on_freeMainFunc_basis hP hA₀ Φ hX fun a _ ↦ ?_
  have h1 := hsub ⟨freeMainFunc hP hA₀ Φ A a, a, rfl⟩
  have h2 : (extendFromStar hP hA₀ Φ ν).hom.hom (freeMainFunc hP hA₀ Φ A a) =
      ((restrictToStar hP hA₀ Φ (extendFromStar hP hA₀ Φ ν)).hom
        ⟨freeMainFunc hP hA₀ Φ A a, a, rfl⟩).1 :=
    (restrictToStar_apply hP hA₀ Φ (extendFromStar hP hA₀ Φ ν)
      ⟨freeMainFunc hP hA₀ Φ A a, a, rfl⟩).symm
  rw [restrictToStar_extendFromStar] at h2
  exact h1.trans h2.symm

/-- In particular, `extendFromStar hP hA₀ Φ (restrictToStar hP hA₀ Φ μ) = μ`. -/
@[simp] theorem extendFromStar_restrictToStar {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    (μ : Φ.functor.obj A ⟶ Φ.functor.obj B) :
    extendFromStar hP hA₀ Φ (restrictToStar hP hA₀ Φ μ) = μ :=
  (eq_extendFromStar_of_restrict hP hA₀ Φ (restrictToStar hP hA₀ Φ μ) μ
    fun x ↦ (restrictToStar_apply hP hA₀ Φ μ x).symm).symm

/-- Canonical bijection `(Φ(A) ⟶ Φ(B)) ≃ (A* ⟶ B*)` given by restriction and extension. -/
noncomputable def restrictionEquiv {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A B : P.FullSubcategory) :
    (Φ.functor.obj A ⟶ Φ.functor.obj B) ≃ (starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B) where
  toFun := restrictToStar hP hA₀ Φ
  invFun := extendFromStar hP hA₀ Φ
  left_inv := extendFromStar_restrictToStar hP hA₀ Φ
  right_inv := restrictToStar_extendFromStar hP hA₀ Φ

@[simp] theorem restrictionEquiv_apply {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    (μ : Φ.functor.obj A ⟶ Φ.functor.obj B) :
    restrictionEquiv hP hA₀ Φ A B μ = restrictToStar hP hA₀ Φ μ := rfl

@[simp] theorem restrictionEquiv_symm_apply {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    (ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B) :
    (restrictionEquiv hP hA₀ Φ A B).symm ν = extendFromStar hP hA₀ Φ ν := rfl

/-- For every morphism `μ : Φ(A) ⟶ Φ(B)`, restricting `μ` to `A*` yields a homomorphism
`A* ⟶ B*`; conversely, every homomorphism `ν : A* ⟶ B*` is the restriction of a unique morphism
`μ : Φ(A) ⟶ Φ(B)`. -/
theorem restriction_theorem {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory} :
    (∀ μ : Φ.functor.obj A ⟶ Φ.functor.obj B,
        ∃ ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B,
          ∀ x : starAlg hP hA₀ Φ A, (ν.hom x).1 = μ.hom.hom x.1) ∧
      (∀ ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B,
        ∃! μ : Φ.functor.obj A ⟶ Φ.functor.obj B,
          ∀ x : starAlg hP hA₀ Φ A, μ.hom.hom x.1 = (ν.hom x).1) :=
  ⟨fun μ ↦ ⟨restrictToStar hP hA₀ Φ μ, fun x ↦ restrictToStar_apply hP hA₀ Φ μ x⟩,
   fun ν ↦ ⟨extendFromStar hP hA₀ Φ ν,
     fun x ↦ (restrictToStar_apply hP hA₀ Φ (extendFromStar hP hA₀ Φ ν) x).symm.trans
       (congrArg (fun f : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B ↦ (f.hom x).1)
         (restrictToStar_extendFromStar hP hA₀ Φ ν)),
     fun _ hμ ↦ eq_extendFromStar_of_restrict hP hA₀ Φ ν _ hμ⟩⟩

end Restriction

/-! ### Central Function Criterion for Quasi-Inner Automorphisms -/

section CondQuasi

variable {L : Language.{u, v}} {V : L.Variety}
variable {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
variable (hP : ∀ A : Variety.ModelCat.{u, v, w} V, P A → IsFinGenFree V A)
variable {A₀ : P.FullSubcategory}

/-- An automorphism `Φ : IsoCat P.FullSubcategory P.FullSubcategory` is quasi-inner if and only if
there exists a central function `c` such that for each object `A`, `c A` factors through a
homomorphism `h : A.obj ⟶ sharpAlg hP hA₀ Φ (Φ.functor.obj A)` that is a monomorphism in
`Variety.ModelCat V` and an epimorphism with respect to objects in `P` (hence a bimorphism in the
full subcategory `P ⊔ {sharpAlg (Φ(A))}` of `Θ⁰(V)`). -/
theorem isQuasiInner_iff_central_sharp_bimor {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    IsQuasiInner Φ ↔
      ∃ c : ∀ A : P.FullSubcategory, A.obj.carrier → A.obj.carrier,
        IsCentralFunction (forgetObjFunctor P) c ∧
        ∀ A : P.FullSubcategory,
          ∃ h : A.obj ⟶ sharpAlg hP hA₀ Φ (Φ.functor.obj A),
            (∀ a : A.obj,
              (h.hom a).1 =
                (eqToHom (Functor.congr_obj Φ.unit_eq A)).hom.hom (c A a)) ∧
            Mono h ∧
            ∀ ⦃D : P.FullSubcategory⦄
              (α₁ α₂ : sharpAlg hP hA₀ Φ (Φ.functor.obj A) ⟶ D.obj),
              h ≫ α₁ = h ≫ α₂ → α₁ = α₂ := by
  let h1Q := hasRepFunctor_of_monogenic (P := P) hA₀
  constructor
  · rintro ⟨σ, hσ⟩
    let c (A : P.FullSubcategory) (a : A.obj) : A.obj :=
      cast (congrArg (forgetObjFunctor P).obj (Functor.congr_obj Φ.unit_eq A).symm)
        (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) ((σ.app A).hom.hom a))
    have hcast {U V_1 : P.FullSubcategory} (heq : U = V_1) (z : U.obj) :
        cast (congrArg (forgetObjFunctor P).obj heq) z = (eqToHom heq).hom.hom z := by
      subst heq; rfl
    have hσ_bij : ∀ A : P.FullSubcategory,
        IsCBijection (forgetObjFunctor P) ((forgetObjFunctor P).map (σ.app A)) := by
      intro A
      have hmono : Mono (σ.app A) := (hσ A).1
      have hepi : Epi (σ.app A) := (hσ A).2
      refine ⟨(mono_iff_injective h1Q (σ.app A)).mp hmono, fun D α₁ α₂ hα ↦ ?_⟩
      apply (cancel_epi (σ.app A)).mp
      apply (forgetObjFunctor P).map_injective
      exact ConcreteCategory.hom_ext _ _ fun a ↦ congr_fun hα a
    have hc : IsCentralFunction (forgetObjFunctor P) c := by
      refine ⟨fun A ↦ isCBijection_comp_inv_nat hσ_bij
          (fun B ↦ (isCBijection_freeMainFunc hP hA₀ Φ.symm B).1)
          (fun B₁ B₂ ν ↦ freeMainFunc_naturality hP hA₀ Φ.symm ν) A, fun A B μ ↦ ?_⟩
      funext a
      have hcA : c A a = (eqToHom (Functor.congr_obj Φ.unit_eq A).symm).hom.hom
          (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) ((σ.app A).hom.hom a)) := hcast _ _
      have hcB : c B (μ.hom.hom a) = (eqToHom (Functor.congr_obj Φ.unit_eq B).symm).hom.hom
          (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj B) ((σ.app B).hom.hom (μ.hom.hom a))) :=
        hcast _ _
      change c B (μ.hom.hom a) = μ.hom.hom (c A a)
      rw [hcA, hcB]
      have hmor : eqToHom (Functor.congr_obj Φ.unit_eq A).symm ≫ μ =
          Φ.inverse.map (Φ.functor.map μ) ≫ eqToHom (Functor.congr_obj Φ.unit_eq B).symm := by
        have h := Functor.congr_hom Φ.unit_eq.symm μ
        dsimp only [Functor.comp_map, Functor.id_map] at h
        rw [h]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hnat₁ := Quasivariety.ModelCat.congr_hom (P.ι.congr_map hmor)
        (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) ((σ.app A).hom.hom a))
      have hnat₂ := freeMainFunc_map hP hA₀ Φ.symm (Φ.functor.map μ) ((σ.app A).hom.hom a)
      have hnatσ := Quasivariety.ModelCat.congr_hom (P.ι.congr_map (σ.naturality μ)) a
      dsimp at hnatσ
      have h1 : freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj B) ((σ.app B).hom.hom (μ.hom.hom a)) =
          (Φ.symm.functor.map (Φ.functor.map μ)).hom.hom
            (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) ((σ.app A).hom.hom a)) :=
        (congrArg (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj B)) hnatσ).trans hnat₂.symm
      have h2 := congrArg (eqToHom (Functor.congr_obj Φ.unit_eq B).symm).hom.hom h1
      exact h2.trans hnat₁.symm
    refine ⟨c, hc, fun A ↦ ?_⟩
    let h : A.obj ⟶ sharpAlg hP hA₀ Φ (Φ.functor.obj A) :=
      (σ.app A).hom ≫ (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).hom
    have hspec : ∀ a : A.obj,
        (h.hom a).1 = (eqToHom (Functor.congr_obj Φ.unit_eq A)).hom.hom (c A a) := by
      intro a
      have hc' : c A a = (eqToHom (Functor.congr_obj Φ.unit_eq A).symm).hom.hom
          (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) ((σ.app A).hom.hom a)) := hcast _ _
      rw [hc']
      have hcomp : eqToHom (Functor.congr_obj Φ.unit_eq A).symm ≫
          eqToHom (Functor.congr_obj Φ.unit_eq A) = 𝟙 _ := by simp
      have hinv := Quasivariety.ModelCat.congr_hom (P.ι.congr_map hcomp)
        (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) ((σ.app A).hom.hom a))
      exact hinv.symm
    have hinjh : Function.Injective h.hom := by
      have hinjσ : Function.Injective (σ.app A).hom.hom :=
        (mono_iff_injective h1Q (σ.app A)).mp (hσ A).1
      exact (Quasivariety.ModelCat.equivOfIso
        (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A))).injective.comp hinjσ
    have hmonoh : Mono h := ⟨fun {Z} g₁ g₂ hg ↦ Quasivariety.ModelCat.hom_ext fun z ↦
      hinjh (Quasivariety.ModelCat.congr_hom hg z)⟩
    refine ⟨h, hspec, hmonoh, fun D α₁ α₂ hα ↦ ?_⟩
    let _ : Epi (σ.app A) := (hσ A).2
    have hcomp : σ.app A ≫
        ObjectProperty.homMk ((sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).hom ≫ α₁) =
        σ.app A ≫
        ObjectProperty.homMk ((sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).hom ≫ α₂) := by
      apply ObjectProperty.hom_ext P
      simpa [h, Category.assoc] using hα
    have heq := (cancel_epi (σ.app A)).mp hcomp
    have heq' := P.ι.congr_map heq
    dsimp [ObjectProperty.homMk] at heq'
    exact (cancel_epi (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).hom).mp heq'
  · rintro ⟨c, hc, hfac⟩
    choose h hspec hmono hepi using hfac
    let σ_app (A : P.FullSubcategory) : A ⟶ Φ.functor.obj A :=
      ObjectProperty.homMk (h A ≫ (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv)
    have hnat : ∀ ⦃A B : P.FullSubcategory⦄ (μ : A ⟶ B),
        σ_app A ≫ Φ.functor.map μ = μ ≫ σ_app B := by
      intro A B μ
      apply ObjectProperty.hom_ext P
      apply Quasivariety.ModelCat.hom_ext
      intro a
      apply (isCBijection_freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj B)).1
      have hLHS : freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj B)
          ((Φ.functor.map μ).hom.hom ((σ_app A).hom.hom a)) =
          ((eqToHom (Functor.congr_obj Φ.unit_eq B)).hom.hom (μ.hom.hom (c A a))) := by
        rw [← freeMainFunc_map hP hA₀ Φ.symm (Φ.functor.map μ) ((σ_app A).hom.hom a)]
        have h1 : freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) ((σ_app A).hom.hom a) =
            ((eqToHom (Functor.congr_obj Φ.unit_eq A)).hom.hom (c A a)) := by
          have hs := Quasivariety.ModelCat.congr_hom
            (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv_hom_id ((h A).hom a)
          have hs' : ((sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).hom.hom
              ((σ_app A).hom.hom a)).1 = ((h A).hom a).1 := congrArg Subtype.val hs
          rw [starAlgIso_hom_apply] at hs'
          exact hs'.trans (hspec A a)
        rw [h1]
        have hmor : eqToHom (Functor.congr_obj Φ.unit_eq A) ≫
            Φ.inverse.map (Φ.functor.map μ) =
            μ ≫ eqToHom (Functor.congr_obj Φ.unit_eq B) := by
          have h := Functor.congr_hom Φ.unit_eq.symm μ
          dsimp only [Functor.comp_map, Functor.id_map] at h
          rw [h, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        exact Quasivariety.ModelCat.congr_hom (P.ι.congr_map hmor) (c A a)
      have hRHS : freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj B)
          ((σ_app B).hom.hom (μ.hom.hom a)) =
          ((eqToHom (Functor.congr_obj Φ.unit_eq B)).hom.hom (μ.hom.hom (c A a))) := by
        have hs := Quasivariety.ModelCat.congr_hom
          (sharpAlgIso hP hA₀ Φ (Φ.functor.obj B)).inv_hom_id ((h B).hom (μ.hom.hom a))
        have hs' : ((sharpAlgIso hP hA₀ Φ (Φ.functor.obj B)).hom.hom
            ((σ_app B).hom.hom (μ.hom.hom a))).1 = ((h B).hom (μ.hom.hom a)).1 :=
          congrArg Subtype.val hs
        rw [starAlgIso_hom_apply] at hs'
        rw [hs', hspec B (μ.hom.hom a)]
        exact congrArg (eqToHom (Functor.congr_obj Φ.unit_eq B)).hom.hom
          (congr_fun (hc.2 μ) a)
      exact hLHS.trans hRHS.symm
    refine ⟨⟨σ_app, fun {A B} μ ↦ (hnat μ).symm⟩, fun A ↦ ⟨?_, ?_⟩⟩
    · refine (mono_iff_injective h1Q (σ_app A)).mpr ?_
      intro x y hxy
      have hinj : Function.Injective (h A).hom := fun u v huv ↦ by
        let _ : Mono (h A) := hmono A
        have hcomp : alphaMorExt hA₀ u ≫ h A = alphaMorExt hA₀ v ≫ h A := by
          refine hA₀.hom_ext fun z hz ↦ ?_
          cases Set.mem_singleton_iff.mp hz
          change (h A).hom ((alphaMorExt hA₀ u).hom x₀) = (h A).hom ((alphaMorExt hA₀ v).hom x₀)
          rw [alphaMorExt_apply, alphaMorExt_apply, huv]
        have hα : alphaMorExt hA₀ u = alphaMorExt hA₀ v := (cancel_mono (h A)).mp hcomp
        exact (alphaMorExt_apply hA₀ u).symm.trans
          ((Quasivariety.ModelCat.congr_hom hα x₀).trans (alphaMorExt_apply hA₀ v))
      have h' := congrArg (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).hom.hom hxy
      have hx := Quasivariety.ModelCat.congr_hom
        (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv_hom_id ((h A).hom x)
      have hy := Quasivariety.ModelCat.congr_hom
        (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv_hom_id ((h A).hom y)
      exact hinj (hx.symm.trans (h'.trans hy))
    · refine ⟨fun {D} g₁ g₂ hg ↦ ?_⟩
      have heq1 : h A ≫ (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv ≫ g₁.hom =
          h A ≫ (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv ≫ g₂.hom := by
        simpa [σ_app, Category.assoc] using P.ι.congr_map hg
      have heq2 := hepi A ((sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv ≫ g₁.hom)
        ((sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv ≫ g₂.hom) heq1
      exact ObjectProperty.hom_ext P
        ((cancel_epi (sharpAlgIso hP hA₀ Φ (Φ.functor.obj A)).inv).mp heq2)

/-- Dual criterion for the inverse automorphism `Φ.symm`: `Φ.symm` is quasi-inner if and only if
there exists a central function `c` such that for each object `A`, `c A` factors through a
homomorphism `h : A.obj ⟶ starAlg hP hA₀ Φ (Φ.inverse.obj A)` that is a monomorphism in
`Variety.ModelCat V` and an epimorphism with respect to objects in `P`. -/
theorem isQuasiInner_symm_iff_central_star_bimor {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    IsQuasiInner Φ.symm ↔
      ∃ c : ∀ A : P.FullSubcategory, A.obj.carrier → A.obj.carrier,
        IsCentralFunction (forgetObjFunctor P) c ∧
        ∀ A : P.FullSubcategory,
          ∃ h : A.obj ⟶ starAlg hP hA₀ Φ (Φ.inverse.obj A),
            (∀ a : A.obj,
              (h.hom a).1 =
                (eqToHom (Functor.congr_obj Φ.counit_eq A).symm).hom.hom (c A a)) ∧
            Mono h ∧
            ∀ ⦃D : P.FullSubcategory⦄
              (α₁ α₂ : starAlg hP hA₀ Φ (Φ.inverse.obj A) ⟶ D.obj),
              h ≫ α₁ = h ≫ α₂ → α₁ = α₂ :=
  isQuasiInner_iff_central_sharp_bimor hP hA₀ Φ.symm

end CondQuasi

/-! ### Derived Operations -/

section DerivedOperations

variable {L : Language.{u, v}} {V : L.Variety}
variable {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
variable (hP : ∀ A : Variety.ModelCat.{u, v, w} V, P A → IsFinGenFree V A)
variable {A₀ : P.FullSubcategory}

/-- Derived operation `\widetilde{ω}_{Φ(A)}` on `starAlg hP hA₀ Φ A` defined by
`Φ(θ)(s_F(ω_F(x₁, ..., x_k)))` for a homomorphism `θ : F ⟶ A` mapping distinct basis elements
`xᵢ` of `F` to the preimages `aᵢ` of `uᵢ` under `s_A`. -/
noncomputable def derivedOp {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    {F : P.FullSubcategory} {X : Set F.obj} (hX : IsFreeBasis V F.obj X)
    {k : ℕ} (ω : L.Functions k) (x : Fin k → X)
    (A : P.FullSubcategory) (u : Fin k → starAlg hP hA₀ Φ A) :
    (Φ.functor.obj A).obj := by
  classical
  let a : Fin k → A.obj := fun i ↦ (starSetEquiv hP hA₀ Φ A).symm (u i)
  let d₀ : A.obj := (hP A.obj A.property).choose_spec.2.1.some
  let valX : X → A.obj := fun z ↦ if h : ∃ i : Fin k, x i = z then a h.choose else d₀
  let θ : F ⟶ A := ObjectProperty.homMk (hX.extend valX)
  let w : F.obj := Structure.funMap ω fun i ↦ (x i).1
  let wTilde : (Φ.functor.obj F).obj := freeMainFunc hP hA₀ Φ F w
  exact (Φ.functor.map θ).hom.hom wTilde

/-- For every `C`-algebra `A` and tuple `u : Fin k → starAlg hP hA₀ Φ A`, the derived operation
`derivedOp` coincides with the induced operation `ω_A*` on `starAlg hP hA₀ Φ A`. -/
theorem derivedOp_eq_starOp {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    {F : P.FullSubcategory} {X : Set F.obj} (hX : IsFreeBasis V F.obj X)
    {k : ℕ} (ω : L.Functions k) (x : Fin k → X) (hx : Function.Injective x)
    (A : P.FullSubcategory) (u : Fin k → starAlg hP hA₀ Φ A) :
    derivedOp hP hA₀ Φ hX ω x A u =
      (@Structure.funMap L (starAlg hP hA₀ Φ A) (starAlg hP hA₀ Φ A).str k ω u).1 := by
  classical
  let a : Fin k → A.obj := fun i ↦ (starSetEquiv hP hA₀ Φ A).symm (u i)
  let d₀ : A.obj := (hP A.obj A.property).choose_spec.2.1.some
  let valX : X → A.obj := fun z ↦ if h : ∃ i : Fin k, x i = z then a h.choose else d₀
  let θ : F ⟶ A := ObjectProperty.homMk (hX.extend valX)
  have hθ : ∀ i : Fin k, θ.hom.hom (x i).1 = a i := by
    intro i
    change (hX.extend valX).hom (x i).1 = a i
    rw [hX.extend_apply valX (x i)]
    dsimp only [valX]
    split_ifs with hex
    · exact congrArg a (hx hex.choose_spec)
    · exact absurd ⟨i, rfl⟩ hex
  have hu : (fun i ↦ (⟨freeMainFunc hP hA₀ Φ A (a i), a i, rfl⟩ : starAlg hP hA₀ Φ A)) = u := by
    funext i
    exact (starSetEquiv hP hA₀ Φ A).apply_symm_apply (u i)
  have hmap : freeMainFunc hP hA₀ Φ A (θ.hom.hom (Structure.funMap ω fun i ↦ (x i).1)) =
      freeMainFunc hP hA₀ Φ A (Structure.funMap ω a) := by
    rw [θ.hom.hom.map_fun]
    have harg : (⇑θ.hom.hom ∘ fun i ↦ (x i).1) = a := funext hθ
    rw [harg]
  have hstar : ((@Structure.funMap L (starAlg hP hA₀ Φ A) (starAlg hP hA₀ Φ A).str k ω
      (fun i ↦ ⟨freeMainFunc hP hA₀ Φ A (a i), a i, rfl⟩)).1) =
      freeMainFunc hP hA₀ Φ A (Structure.funMap ω a) :=
    congrArg Subtype.val (starStructure_funMap hP hA₀ Φ A ω a)
  rw [hu] at hstar
  exact (freeMainFunc_map hP hA₀ Φ θ (Structure.funMap ω fun i ↦ (x i).1)).trans
    (hmap.trans hstar.symm)

/-- Pointwise evaluation form of `derivedOp_eq_starOp`:
`s_A(ω_A(a₁, ..., a_k)) = \widetilde{ω}_{Φ(A)}(s_A(a₁), ..., s_A(a_k))`. -/
theorem freeMainFunc_funMap_eq_derivedOp {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    {F : P.FullSubcategory} {X : Set F.obj} (hX : IsFreeBasis V F.obj X)
    {k : ℕ} (ω : L.Functions k) (x : Fin k → X) (hx : Function.Injective x)
    (A : P.FullSubcategory) (a : Fin k → A.obj) :
    freeMainFunc hP hA₀ Φ A (Structure.funMap ω a) =
      derivedOp hP hA₀ Φ hX ω x A
        (fun i ↦ ⟨freeMainFunc hP hA₀ Φ A (a i), a i, rfl⟩) := by
  have heq := derivedOp_eq_starOp hP hA₀ Φ hX ω x hx A
    (fun i ↦ ⟨freeMainFunc hP hA₀ Φ A (a i), a i, rfl⟩)
  have hstar := congrArg Subtype.val (starStructure_funMap hP hA₀ Φ A ω a)
  exact hstar.symm.trans heq.symm

/-- Independence of `derivedOp` from the choice of auxiliary free algebra `F`, basis `X`,
injection `x : Fin k → X`, and extension `θ : F ⟶ A` agreeing on `x`. -/
theorem derivedOp_independent {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    {F₁ F₂ : P.FullSubcategory} {X₁ : Set F₁.obj} {X₂ : Set F₂.obj}
    (hX₁ : IsFreeBasis V F₁.obj X₁) (hX₂ : IsFreeBasis V F₂.obj X₂)
    {k : ℕ} (ω : L.Functions k) (x₁ : Fin k → X₁) (hx₁ : Function.Injective x₁)
    (x₂ : Fin k → X₂) (hx₂ : Function.Injective x₂)
    (A : P.FullSubcategory) (u : Fin k → starAlg hP hA₀ Φ A) :
    derivedOp hP hA₀ Φ hX₁ ω x₁ A u = derivedOp hP hA₀ Φ hX₂ ω x₂ A u :=
  (derivedOp_eq_starOp hP hA₀ Φ hX₁ ω x₁ hx₁ A u).trans
    (derivedOp_eq_starOp hP hA₀ Φ hX₂ ω x₂ hx₂ A u).symm

end DerivedOperations

/-! ### Main Decomposition and Endomorphism Reduction -/

section Decomposition

variable {L : Language.{u, v}} {V : L.Variety}
variable {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
variable (hP : ∀ A : Variety.ModelCat.{u, v, w} V, P A → IsFinGenFree V A)
variable {A₀ : P.FullSubcategory}

/-- Object predicate defining the target full subcategory `D` of `Θ⁰(V)` consisting of all
algebras `A*` for `A ∈ Ob C`. -/
def starProp {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    ObjectProperty (Variety.ModelCat.{u, v, w} V) :=
  fun B ↦ ∃ A : P.FullSubcategory, B = starAlg hP hA₀ Φ A

/-- Every object in `starProp hP hA₀ Φ` belongs to `Θ⁰(V)`. -/
theorem starProp_subset_isFinGenFree {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    ∀ B : Variety.ModelCat.{u, v, w} V, starProp hP hA₀ Φ B → IsFinGenFree V B := by
  rintro B ⟨A, rfl⟩
  exact starAlg_isFinGenFree hP hA₀ Φ A

/-- Forward inner functor `Ψ : P.FullSubcategory ⥤ (starProp hP hA₀ Φ).FullSubcategory` sending
`A ↦ A*` and `μ ↦ (s_A*)⁻¹ ≫ μ ≫ (s_B*)`. -/
noncomputable def psiFunctor {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    P.FullSubcategory ⥤ (starProp hP hA₀ Φ).FullSubcategory where
  obj A := ⟨starAlg hP hA₀ Φ A, ⟨A, rfl⟩⟩
  map {A B} μ :=
    ObjectProperty.homMk ((starAlgIso hP hA₀ Φ A).inv ≫ μ.hom ≫ (starAlgIso hP hA₀ Φ B).hom)
  map_id A := ObjectProperty.hom_ext _ (by simp)
  map_comp {A B C} f g := ObjectProperty.hom_ext _ (by simp [Category.assoc])

/-- Chosen preimage object in `P.FullSubcategory` for an object `B` of `starProp hP hA₀ Φ`. -/
noncomputable def starPreimage {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (B : (starProp hP hA₀ Φ).FullSubcategory) : P.FullSubcategory :=
  B.property.choose

/-- Specifying equality `starAlg hP hA₀ Φ (starPreimage hP hA₀ Φ B) = B.obj`. -/
theorem starAlg_starPreimage {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (B : (starProp hP hA₀ Φ).FullSubcategory) :
    starAlg hP hA₀ Φ (starPreimage hP hA₀ Φ B) = B.obj :=
  B.property.choose_spec.symm

/-- Specializing `starAlg_starPreimage` to `(psiFunctor hP hA₀ Φ).obj A` gives an equality
between `starAlg` values directly without unfolding `psiFunctor`. -/
theorem starAlg_starPreimage_psi {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    starAlg hP hA₀ Φ (starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj A)) =
      starAlg hP hA₀ Φ A :=
  starAlg_starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj A)

private theorem starAlgIso_conj_eqToHom {L : Language.{u, v}} {V : L.Variety}
    {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    (hP : ∀ A : Variety.ModelCat.{u, v, w} V, P A → IsFinGenFree V A)
    {A₀ : P.FullSubcategory} {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    {A B : P.FullSubcategory} (hAB : starAlg hP hA₀ Φ A = starAlg hP hA₀ Φ B) :
    (starAlgIso hP hA₀ Φ A).hom ≫ eqToHom hAB ≫ (starAlgIso hP hA₀ Φ B).inv ≫
      (starAlgIso hP hA₀ Φ B).hom ≫ eqToHom hAB.symm ≫ (starAlgIso hP hA₀ Φ A).inv = 𝟙 _ := by
  rw [← Category.assoc ((starAlgIso hP hA₀ Φ B).inv), Iso.inv_hom_id, Category.id_comp]
  rw [← Category.assoc (eqToHom hAB), eqToHom_trans, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id]

/-- Quasi-inverse functor `(starProp hP hA₀ Φ).FullSubcategory ⥤ P.FullSubcategory` sending
`B` to its chosen preimage `starPreimage hP hA₀ Φ B`. -/
noncomputable def psiInverseFunctor {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    (starProp hP hA₀ Φ).FullSubcategory ⥤ P.FullSubcategory where
  obj B := starPreimage hP hA₀ Φ B
  map {B₁ B₂} ν := ObjectProperty.homMk
    ((starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₁)).hom ≫
      eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ ν.hom ≫
      eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm ≫
      (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).inv)
  map_id B := ObjectProperty.hom_ext P (by simp)
  map_comp {B₁ B₂ B₃} f g := ObjectProperty.hom_ext P (by
    have hmid : eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm ≫
        (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).inv ≫
        (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).hom ≫
        eqToHom (starAlg_starPreimage hP hA₀ Φ B₂) = 𝟙 B₂.obj := by
      rw [← Category.assoc ((starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).inv),
        Iso.inv_hom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk]
    calc (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₁)).hom ≫
          eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ (f.hom ≫ g.hom) ≫
          eqToHom (starAlg_starPreimage hP hA₀ Φ B₃).symm ≫
          (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₃)).inv
        = (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₁)).hom ≫
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ f.hom ≫
            (eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm ≫
              (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).inv ≫
              (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).hom ≫
              eqToHom (starAlg_starPreimage hP hA₀ Φ B₂)) ≫ g.hom ≫
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₃).symm ≫
            (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₃)).inv := by
          rw [hmid, Category.id_comp, Category.assoc]
      _ = ((starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₁)).hom ≫
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ f.hom ≫
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm ≫
            (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).inv) ≫
            ((starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).hom ≫
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₂) ≫ g.hom ≫
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₃).symm ≫
            (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₃)).inv) := by
          simp only [Category.assoc])

/-- `psiFunctor hP hA₀ Φ` is naturally isomorphic to `P.ι` after composing with `(starProp).ι`. -/
noncomputable def psiNatIso {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    P.ι ≅ psiFunctor hP hA₀ Φ ⋙ (starProp hP hA₀ Φ).ι :=
  NatIso.ofComponents (fun A ↦ starAlgIso hP hA₀ Φ A) fun {A B} μ ↦ by
    dsimp [psiFunctor]
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Unconditional categorical equivalence `Ψ : C ≌ D` (without any object-injectivity assumption)
whose forward functor is inner (`IsInnerSubEquiv`). -/
noncomputable def psiEquiv {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    P.FullSubcategory ≌ (starProp hP hA₀ Φ).FullSubcategory :=
  CategoryTheory.Equivalence.mk (psiFunctor hP hA₀ Φ) (psiInverseFunctor hP hA₀ Φ)
    (NatIso.ofComponents
      (fun A ↦ P.isoMk ((starAlgIso hP hA₀ Φ A) ≪≫
        eqToIso (starAlg_starPreimage_psi hP hA₀ Φ A).symm ≪≫
        (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj A))).symm))
      fun {A B} μ ↦ by
        apply ObjectProperty.hom_ext P
        let A' := starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj A)
        let B' := starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj B)
        let eqA := starAlg_starPreimage_psi hP hA₀ Φ A
        let eqB := starAlg_starPreimage_psi hP hA₀ Φ B
        change μ.hom ≫ ((starAlgIso hP hA₀ Φ B).hom ≫ eqToHom eqB.symm ≫
            (starAlgIso hP hA₀ Φ B').inv) =
          ((starAlgIso hP hA₀ Φ A).hom ≫ eqToHom eqA.symm ≫ (starAlgIso hP hA₀ Φ A').inv) ≫
            ((starAlgIso hP hA₀ Φ A').hom ≫ eqToHom eqA ≫
              ((starAlgIso hP hA₀ Φ A).inv ≫ μ.hom ≫ (starAlgIso hP hA₀ Φ B).hom) ≫
              eqToHom eqB.symm ≫ (starAlgIso hP hA₀ Φ B').inv)
        have hcompA : (starAlgIso hP hA₀ Φ A).hom ≫ eqToHom eqA.symm ≫
            (starAlgIso hP hA₀ Φ A').inv ≫ (starAlgIso hP hA₀ Φ A').hom ≫
            eqToHom eqA ≫ (starAlgIso hP hA₀ Φ A).inv = 𝟙 A.obj :=
          starAlgIso_conj_eqToHom hP hA₀ Φ eqA.symm
        calc μ.hom ≫ ((starAlgIso hP hA₀ Φ B).hom ≫ eqToHom eqB.symm ≫
              (starAlgIso hP hA₀ Φ B').inv)
            = 𝟙 A.obj ≫ μ.hom ≫ ((starAlgIso hP hA₀ Φ B).hom ≫ eqToHom eqB.symm ≫
              (starAlgIso hP hA₀ Φ B').inv) := (Category.id_comp _).symm
          _ = ((starAlgIso hP hA₀ Φ A).hom ≫ eqToHom eqA.symm ≫
              (starAlgIso hP hA₀ Φ A').inv ≫ (starAlgIso hP hA₀ Φ A').hom ≫
              eqToHom eqA ≫ (starAlgIso hP hA₀ Φ A).inv) ≫ μ.hom ≫
              ((starAlgIso hP hA₀ Φ B).hom ≫ eqToHom eqB.symm ≫
              (starAlgIso hP hA₀ Φ B').inv) := by
              rw [hcompA]
          _ = ((starAlgIso hP hA₀ Φ A).hom ≫ eqToHom eqA.symm ≫ (starAlgIso hP hA₀ Φ A').inv) ≫
              ((starAlgIso hP hA₀ Φ A').hom ≫ eqToHom eqA ≫
                ((starAlgIso hP hA₀ Φ A).inv ≫ μ.hom ≫ (starAlgIso hP hA₀ Φ B).hom) ≫
                eqToHom eqB.symm ≫ (starAlgIso hP hA₀ Φ B').inv) := by
              simp only [Category.assoc])
    (NatIso.ofComponents
      (fun B ↦ eqToIso (ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B)))
      fun {B₁ B₂} ν ↦ by
        have h1 : (eqToIso (ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B₁) :
            (psiInverseFunctor hP hA₀ Φ ⋙ psiFunctor hP hA₀ Φ).obj B₁ = B₁)).hom.hom =
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) :=
          eqToHom_map (starProp hP hA₀ Φ).ι _
        have h2 : (eqToIso (ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B₂) :
            (psiInverseFunctor hP hA₀ Φ ⋙ psiFunctor hP hA₀ Φ).obj B₂ = B₂)).hom.hom =
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₂) :=
          eqToHom_map (starProp hP hA₀ Φ).ι _
        have hgoal : ((starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₁)).inv ≫
              ((starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₁)).hom ≫
                eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ ν.hom ≫
                eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm ≫
                (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).inv) ≫
              (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).hom) ≫
            (eqToIso (ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B₂) :
              (psiInverseFunctor hP hA₀ Φ ⋙ psiFunctor hP hA₀ Φ).obj B₂ = B₂)).hom.hom =
            (eqToIso (ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B₁) :
              (psiInverseFunctor hP hA₀ Φ ⋙ psiFunctor hP hA₀ Φ).obj B₁ = B₁)).hom.hom ≫
              ν.hom := by
          rw [h1, h2]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl,
            Category.comp_id]
          rfl
        exact ObjectProperty.hom_ext _ hgoal)

/-- `psiFunctor` is an inner equivalence. -/
theorem psiFunctor_isInnerSubEquiv {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    IsInnerSubEquiv (psiFunctor hP hA₀ Φ) :=
  ⟨(psiEquiv hP hA₀ Φ).isEquivalence_functor, ⟨psiNatIso hP hA₀ Φ⟩⟩

/-- Unconditional natural isomorphism `Ψ ⋙ (Ψ⁻¹ ⋙ Φ.functor) ≅ Φ.functor` (holding without any
object-injectivity assumption on `starAlg`). -/
noncomputable def psiFunctorCompGammaIso {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    psiFunctor hP hA₀ Φ ⋙ (psiInverseFunctor hP hA₀ Φ ⋙ Φ.functor) ≅ Φ.functor :=
  NatIso.ofComponents
    (fun A ↦ Φ.functor.mapIso ((psiEquiv hP hA₀ Φ).unitIso.app A).symm)
    fun {A B} μ ↦ by
      have h := congrArg Φ.functor.map ((psiEquiv hP hA₀ Φ).unitIso.inv.naturality μ)
      rw [Φ.functor.map_comp, Φ.functor.map_comp] at h
      exact h

/-- Whenever `P.FullSubcategory` is skeletal, `starAlg hP hA₀ Φ` is injective on objects. -/
theorem starAlg_injective_of_skeletal {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hSkel : Skeletal P.FullSubcategory) :
    Function.Injective (starAlg hP hA₀ Φ) := by
  intro A B hAB
  have eObj : A.obj ≅ B.obj :=
    (starAlgIso hP hA₀ Φ A) ≪≫ eqToIso hAB ≪≫ (starAlgIso hP hA₀ Φ B).symm
  exact hSkel ⟨P.isoMk eObj⟩

/-- Under `hInj : Function.Injective (starAlg hP hA₀ Φ)`, `psiFunctor` promotes strictly to an
isomorphism of categories `psiIsoCat : IsoCat P.FullSubcategory (starProp hP hA₀ Φ).FullSubcategory`
with explicit inverse `psiInverseFunctor`. -/
noncomputable def psiIsoCat {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hInj : Function.Injective (starAlg hP hA₀ Φ)) :
    IsoCat P.FullSubcategory (starProp hP hA₀ Φ).FullSubcategory where
  functor := psiFunctor hP hA₀ Φ
  inverse := psiInverseFunctor hP hA₀ Φ
  unit_eq := CategoryTheory.Functor.ext
    (fun A ↦ (hInj (starAlg_starPreimage_psi hP hA₀ Φ A)).symm)
    (fun A B f ↦ by
      have hA : starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj A) = A :=
        hInj (starAlg_starPreimage_psi hP hA₀ Φ A)
      have hB : starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj B) = B :=
        hInj (starAlg_starPreimage_psi hP hA₀ Φ B)
      have hstarIso : ∀ {U V : P.FullSubcategory} (hUV : U = V)
          (hStar : starAlg hP hA₀ Φ U = starAlg hP hA₀ Φ V),
          (starAlgIso hP hA₀ Φ U).hom ≫ eqToHom hStar ≫ (starAlgIso hP hA₀ Φ V).inv =
            eqToHom (congrArg P.ι.obj hUV) := by
        rintro U _ rfl _
        simp
      apply ObjectProperty.hom_ext P
      let A' := starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj A)
      let B' := starPreimage hP hA₀ Φ ((psiFunctor hP hA₀ Φ).obj B)
      have hL : (starAlgIso hP hA₀ Φ A').hom ≫
          eqToHom (starAlg_starPreimage_psi hP hA₀ Φ A) ≫ (starAlgIso hP hA₀ Φ A).inv =
          eqToHom (congrArg P.ι.obj hA) :=
        hstarIso hA (starAlg_starPreimage_psi hP hA₀ Φ A)
      have hR : (starAlgIso hP hA₀ Φ B).hom ≫
          eqToHom (starAlg_starPreimage_psi hP hA₀ Φ B).symm ≫ (starAlgIso hP hA₀ Φ B').inv =
          eqToHom (congrArg P.ι.obj hB.symm) :=
        hstarIso hB.symm (starAlg_starPreimage_psi hP hA₀ Φ B).symm
      have hEqA : P.ι.map (eqToHom hA.symm) = eqToHom (congrArg P.ι.obj hA.symm) :=
        eqToHom_map P.ι hA.symm
      have hEqB : P.ι.map (eqToHom hB) = eqToHom (congrArg P.ι.obj hB) :=
        eqToHom_map P.ι hB
      have hgoal : f.hom = P.ι.map (eqToHom hA.symm) ≫
          ((starAlgIso hP hA₀ Φ A').hom ≫
            eqToHom (starAlg_starPreimage_psi hP hA₀ Φ A) ≫
            ((starAlgIso hP hA₀ Φ A).inv ≫ f.hom ≫ (starAlgIso hP hA₀ Φ B).hom) ≫
            eqToHom (starAlg_starPreimage_psi hP hA₀ Φ B).symm ≫
            (starAlgIso hP hA₀ Φ B').inv) ≫
          P.ι.map (eqToHom hB) := by
        rw [hEqA, hEqB]
        calc f.hom
            = eqToHom (congrArg P.ι.obj hA.symm) ≫ eqToHom (congrArg P.ι.obj hA) ≫ f.hom ≫
                eqToHom (congrArg P.ι.obj hB.symm) ≫ eqToHom (congrArg P.ι.obj hB) := by
              simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
                Category.id_comp, Category.comp_id]
          _ = eqToHom (congrArg P.ι.obj hA.symm) ≫
              ((starAlgIso hP hA₀ Φ A').hom ≫ eqToHom (starAlg_starPreimage_psi hP hA₀ Φ A) ≫
                (starAlgIso hP hA₀ Φ A).inv) ≫ f.hom ≫
              ((starAlgIso hP hA₀ Φ B).hom ≫ eqToHom (starAlg_starPreimage_psi hP hA₀ Φ B).symm ≫
                (starAlgIso hP hA₀ Φ B').inv) ≫
              eqToHom (congrArg P.ι.obj hB) := by
              rw [hL, hR]
          _ = _ := by simp only [Category.assoc]
      exact hgoal)
  counit_eq := CategoryTheory.Functor.ext
    (fun B ↦ ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B))
    (fun B₁ B₂ ν ↦ by
      apply ObjectProperty.hom_ext _
      have hlhs : ((starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₁)).inv ≫
            ((starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₁)).hom ≫
              eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ ν.hom ≫
              eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm ≫
              (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).inv) ≫
            (starAlgIso hP hA₀ Φ (starPreimage hP hA₀ Φ B₂)).hom) =
          eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ ν.hom ≫
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      have h1 : (starProp hP hA₀ Φ).ι.map
            (eqToHom (ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B₁) :
              (psiInverseFunctor hP hA₀ Φ ⋙ psiFunctor hP hA₀ Φ).obj B₁ = B₁)) =
          eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) :=
        eqToHom_map (starProp hP hA₀ Φ).ι _
      have h2 : (starProp hP hA₀ Φ).ι.map
            (eqToHom ((ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B₂) :
              (psiInverseFunctor hP hA₀ Φ ⋙ psiFunctor hP hA₀ Φ).obj B₂ = B₂).symm)) =
          eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm :=
        eqToHom_map (starProp hP hA₀ Φ).ι _
      have hrhs : (starProp hP hA₀ Φ).ι.map
            (eqToHom (ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B₁) :
              (psiInverseFunctor hP hA₀ Φ ⋙ psiFunctor hP hA₀ Φ).obj B₁ = B₁)) ≫
          ν.hom ≫
          (starProp hP hA₀ Φ).ι.map
            (eqToHom ((ObjectProperty.FullSubcategory.ext (starAlg_starPreimage hP hA₀ Φ B₂) :
              (psiInverseFunctor hP hA₀ Φ ⋙ psiFunctor hP hA₀ Φ).obj B₂ = B₂).symm)) =
          eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ ν.hom ≫
            eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm := by
        rw [h1, h2]
        rfl
      exact hlhs.trans hrhs.symm)

/-- `psiIsoCat` is an inner isomorphism of categories. -/
theorem psiIsoCat_isInner {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hInj : Function.Injective (starAlg hP hA₀ Φ)) :
    IsInnerSubIso (psiIsoCat hP hA₀ Φ hInj) :=
  ⟨psiNatIso hP hA₀ Φ⟩

/-- Second factor `Γ := Ψ⁻¹ ≫ Φ : IsoCat D C` of the category-isomorphism decomposition. -/
noncomputable def gammaIsoCat {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hInj : Function.Injective (starAlg hP hA₀ Φ)) :
    IsoCat (starProp hP hA₀ Φ).FullSubcategory P.FullSubcategory :=
  (psiIsoCat hP hA₀ Φ hInj).symm.trans Φ

/-- Composition identity `Ψ ≫ Γ = Φ` on the nose (`IsoCat`). -/
theorem psiIsoCat_trans_gammaIsoCat {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hInj : Function.Injective (starAlg hP hA₀ Φ)) :
    (psiIsoCat hP hA₀ Φ hInj).trans (gammaIsoCat hP hA₀ Φ hInj) = Φ := by
  let Ψ := psiIsoCat hP hA₀ Φ hInj
  have hfun : (Ψ.trans (Ψ.symm.trans Φ)).functor = Φ.functor := by
    change (Ψ.functor ⋙ Ψ.inverse ⋙ Φ.functor) = Φ.functor
    rw [← Functor.assoc, ← Ψ.unit_eq, Functor.id_comp]
  have hinv : (Ψ.trans (Ψ.symm.trans Φ)).inverse = Φ.inverse := by
    change (Φ.inverse ⋙ Ψ.functor ⋙ Ψ.inverse) = Φ.inverse
    rw [← Ψ.unit_eq, Functor.comp_id]
  cases Ψ
  dsimp [gammaIsoCat, IsoCat.trans, IsoCat.symm] at hfun hinv ⊢
  congr 1

/-- Unconditional extension functor `Γ := Ψ⁻¹ ⋙ Φ : D ⥤ C` sending each `B = A*` to `Φ(A)` and
extending morphisms from `B` to `Φ(A)`. -/
noncomputable def gammaFunctor {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    (starProp hP hA₀ Φ).FullSubcategory ⥤ P.FullSubcategory :=
  psiInverseFunctor hP hA₀ Φ ⋙ Φ.functor

/-- Canonical carrier inclusion `|B| ↪ |Γ(B)|` on `(starProp hP hA₀ Φ).FullSubcategory`,
reducing to `Subtype.val` on every `B = starAlg hP hA₀ Φ A` (without any object-injectivity
hypothesis on `starAlg`). -/
noncomputable def starSubsetIncl {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (B : (starProp hP hA₀ Φ).FullSubcategory) :
    B.obj.carrier → ((gammaFunctor hP hA₀ Φ).obj B).obj.carrier :=
  fun b ↦ ((eqToHom (starAlg_starPreimage hP hA₀ Φ B).symm).hom b).1

/-- Unconditionally (without assuming `starAlg` is injective on objects), `gammaFunctor` is an
extension functor along the canonical carrier inclusions `starSubsetIncl`. -/
theorem gammaFunctor_isExtensionFunctor {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    IsExtensionFunctor (gammaFunctor hP hA₀ Φ) (starSubsetIncl hP hA₀ Φ) := by
  have hinj : ∀ B, Function.Injective (starSubsetIncl hP hA₀ Φ B) := by
    intro B b₁ b₂ hb
    have hb' : ((eqToHom (starAlg_starPreimage hP hA₀ Φ B).symm).hom b₁).1 =
        ((eqToHom (starAlg_starPreimage hP hA₀ Φ B).symm).hom b₂).1 := hb
    have hval : (eqToHom (starAlg_starPreimage hP hA₀ Φ B).symm).hom b₁ =
        (eqToHom (starAlg_starPreimage hP hA₀ Φ B).symm).hom b₂ := Subtype.ext hb'
    have hcomp : eqToHom (starAlg_starPreimage hP hA₀ Φ B).symm ≫
        eqToHom (starAlg_starPreimage hP hA₀ Φ B) = 𝟙 _ := by
      simp
    have h1 := congrArg (eqToHom (starAlg_starPreimage hP hA₀ Φ B)).hom hval
    have hL := Quasivariety.ModelCat.congr_hom hcomp b₁
    have hR := Quasivariety.ModelCat.congr_hom hcomp b₂
    exact hL.symm.trans (h1.trans hR)
  have hres_incl : ∀ (B₁ B₂ : (starProp hP hA₀ Φ).FullSubcategory) (ν : B₁ ⟶ B₂) (b : B₁.obj),
      ((gammaFunctor hP hA₀ Φ).map ν).hom.hom (starSubsetIncl hP hA₀ Φ B₁ b) =
        starSubsetIncl hP hA₀ Φ B₂ (ν.hom.hom b) := by
    intro B₁ B₂ ν b
    let ν' : starAlg hP hA₀ Φ (starPreimage hP hA₀ Φ B₁) ⟶
        starAlg hP hA₀ Φ (starPreimage hP hA₀ Φ B₂) :=
      eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ ν.hom ≫
        eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm
    have h1 : (gammaFunctor hP hA₀ Φ).map ν = extendFromStar hP hA₀ Φ ν' := rfl
    rw [h1]
    have hres := restrictToStar_apply hP hA₀ Φ (extendFromStar hP hA₀ Φ ν')
      ((eqToHom (starAlg_starPreimage hP hA₀ Φ B₁).symm).hom b)
    rw [restrictToStar_extendFromStar] at hres
    refine hres.symm.trans ?_
    change (((eqToHom (starAlg_starPreimage hP hA₀ Φ B₁).symm ≫
      eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ ν.hom ≫
      eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm).hom b).1) =
      ((eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm).hom (ν.hom.hom b)).1
    simp
  refine ⟨fun B₁ B₂ h ↦ ?_, ⟨fun {B₁ B₂} ν₁ ν₂ hmap ↦ ?_⟩,
    hinj, hres_incl, fun B₁ B₂ ν μ hsub ↦ ?_⟩
  · have hpre : starPreimage hP hA₀ Φ B₁ = starPreimage hP hA₀ Φ B₂ := by
      have h' := congrArg Φ.inverse.obj h
      have h1 := Functor.congr_obj Φ.unit_eq (starPreimage hP hA₀ Φ B₁)
      have h2 := Functor.congr_obj Φ.unit_eq (starPreimage hP hA₀ Φ B₂)
      change starPreimage hP hA₀ Φ B₁ = Φ.inverse.obj ((gammaFunctor hP hA₀ Φ).obj B₁) at h1
      change starPreimage hP hA₀ Φ B₂ = Φ.inverse.obj ((gammaFunctor hP hA₀ Φ).obj B₂) at h2
      exact h1.trans (h'.trans h2.symm)
    refine ObjectProperty.FullSubcategory.ext ?_
    rw [← starAlg_starPreimage hP hA₀ Φ B₁, ← starAlg_starPreimage hP hA₀ Φ B₂, hpre]
  · apply ObjectProperty.hom_ext _
    ext b
    apply hinj B₂
    rw [← hres_incl B₁ B₂ ν₁ b, ← hres_incl B₁ B₂ ν₂ b, hmap]
  · let ν' : starAlg hP hA₀ Φ (starPreimage hP hA₀ Φ B₁) ⟶
        starAlg hP hA₀ Φ (starPreimage hP hA₀ Φ B₂) :=
      eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫ ν.hom ≫
        eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm
    have h1 : (gammaFunctor hP hA₀ Φ).map ν = extendFromStar hP hA₀ Φ ν' := rfl
    rw [h1]
    refine eq_extendFromStar_of_restrict hP hA₀ Φ ν' μ fun x ↦ ?_
    let b : B₁.obj := (eqToHom (starAlg_starPreimage hP hA₀ Φ B₁)).hom x
    have hb : (eqToHom (starAlg_starPreimage hP hA₀ Φ B₁).symm).hom b = x := by
      change (eqToHom (starAlg_starPreimage hP hA₀ Φ B₁) ≫
        eqToHom (starAlg_starPreimage hP hA₀ Φ B₁).symm).hom x = x
      simp
    have hs := hsub b
    dsimp [starSubsetIncl] at hs
    rw [hb] at hs
    refine hs.trans ?_
    change ((eqToHom (starAlg_starPreimage hP hA₀ Φ B₂).symm).hom
      (ν.hom.hom ((eqToHom (starAlg_starPreimage hP hA₀ Φ B₁)).hom x))).1 = (ν'.hom x).1
    rfl

/-- `gammaIsoCat.functor` is an extension functor along `starSubsetIncl`. -/
theorem gammaIsoCat_isExtensionFunctor {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hInj : Function.Injective (starAlg hP hA₀ Φ)) :
    IsExtensionFunctor (gammaIsoCat hP hA₀ Φ hInj).functor
      (starSubsetIncl hP hA₀ Φ) :=
  gammaFunctor_isExtensionFunctor hP hA₀ Φ

/-- Structural decomposition of an automorphism `Φ : IsoCat C C` on any full subcategory
`C = P.FullSubcategory` of `Θ⁰(V)` containing a monogenic free algebra `(A₀, x₀)`:
(i) unconditionally, `C` admits an inner equivalence `Ψ₀ : C ≌ D` to the full subcategory
`D = (starProp hP hA₀ Φ).FullSubcategory` of `Θ⁰(V)` and an extension functor `Γ₀ : D ⥤ C` along
`starSubsetIncl` such that `Ψ₀ ⋙ Γ₀ ≅ Φ.functor`; and whenever `A ↦ A*` is injective on objects
(e.g. when `C` is skeletal), `Φ = Γ ∘ Ψ` factors strictly in `IsoCat` as an inner isomorphism
`Ψ : IsoCat C D` followed by an extension functor `Γ : IsoCat D C`;
(ii) there exists a single-variable term `t : A₀.obj` such that for every `A : C`, the
underlying set of `Ψ(A)` inside `|Φ(A)|` equals `{ t(u) | u ∈ |Φ(A)| }`. -/
theorem decomposition_theorem {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    ((∀ B, starProp hP hA₀ Φ B → IsFinGenFree V B) ∧
      IsInnerSubEquiv (psiFunctor hP hA₀ Φ) ∧
      IsExtensionFunctor (gammaFunctor hP hA₀ Φ) (starSubsetIncl hP hA₀ Φ) ∧
      Nonempty (psiFunctor hP hA₀ Φ ⋙ gammaFunctor hP hA₀ Φ ≅ Φ.functor)) ∧
    (Function.Injective (starAlg hP hA₀ Φ) →
      ∃ (Ψ : IsoCat P.FullSubcategory (starProp hP hA₀ Φ).FullSubcategory)
        (Γ : IsoCat (starProp hP hA₀ Φ).FullSubcategory P.FullSubcategory)
        (ι : ∀ B, B.obj.carrier → (Γ.functor.obj B).obj.carrier),
        IsInnerSubIso Ψ ∧ IsExtensionFunctor Γ.functor ι ∧ Ψ.trans Γ = Φ ∧
          ∀ A : P.FullSubcategory, Ψ.functor.obj A = ⟨starAlg hP hA₀ Φ A, ⟨A, rfl⟩⟩) ∧
    (∃ t : A₀.obj, ∀ A : P.FullSubcategory,
      Set.range (Subtype.val : ((psiFunctor hP hA₀ Φ).obj A).obj.carrier →
          (Φ.functor.obj A).obj.carrier) =
        { y : (Φ.functor.obj A).obj |
          ∃ u : (Φ.functor.obj A).obj,
            (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) u).hom.hom t = y }) := by
  refine ⟨⟨starProp_subset_isFinGenFree hP hA₀ Φ, psiFunctor_isInnerSubEquiv hP hA₀ Φ,
      gammaFunctor_isExtensionFunctor hP hA₀ Φ, ⟨psiFunctorCompGammaIso hP hA₀ Φ⟩⟩,
    fun hInj ↦ ⟨psiIsoCat hP hA₀ Φ hInj, gammaIsoCat hP hA₀ Φ hInj,
      starSubsetIncl hP hA₀ Φ, psiIsoCat_isInner hP hA₀ Φ hInj,
      gammaIsoCat_isExtensionFunctor hP hA₀ Φ hInj,
      psiIsoCat_trans_gammaIsoCat hP hA₀ Φ hInj, fun _ ↦ rfl⟩, ?_⟩
  obtain ⟨t, ht⟩ := exists_term_range_freeMainFunc hP hA₀ Φ
  refine ⟨t, fun A ↦ ?_⟩
  rw [Subtype.range_val]
  exact ht A

/-- Multiplicative monoid isomorphism `End(A*) ≃* End(Φ(A))` given by unique morphism extension
and restriction. -/
noncomputable def endStarMulEquiv {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    CategoryTheory.End (starAlg hP hA₀ Φ A) ≃*
      CategoryTheory.End (Φ.functor.obj A).obj where
  toFun ν := CategoryTheory.End.of (extendFromStar hP hA₀ Φ ν.asHom).hom
  invFun μ := CategoryTheory.End.of (restrictToStar hP hA₀ Φ (ObjectProperty.homMk μ.asHom))
  left_inv ν := CategoryTheory.End.ext (restrictToStar_extendFromStar hP hA₀ Φ ν.asHom)
  right_inv μ := CategoryTheory.End.ext
    (P.ι.congr_map (extendFromStar_restrictToStar hP hA₀ Φ (ObjectProperty.homMk μ.asHom)))
  map_mul' ν₁ ν₂ := by
    apply CategoryTheory.End.ext
    change ((extendFromStar hP hA₀ Φ (ν₂.asHom ≫ ν₁.asHom)).hom) =
      ((extendFromStar hP hA₀ Φ ν₂.asHom).hom ≫ (extendFromStar hP hA₀ Φ ν₁.asHom).hom)
    have hcomp : extendFromStar hP hA₀ Φ (ν₂.asHom ≫ ν₁.asHom) =
        extendFromStar hP hA₀ Φ ν₂.asHom ≫ extendFromStar hP hA₀ Φ ν₁.asHom := by
      dsimp [extendFromStar]
      rw [← Φ.functor.map_comp]
      congr 1
      apply ObjectProperty.hom_ext P
      simp [Category.assoc]
    exact P.ι.congr_map hcomp

/-- Summary of the three reduction steps for describing an automorphism `Φ`:
(1) `Set.range (s_A^Φ)` is carved out by a single term `t : A₀.obj`, and equals `Set.univ`
(making `s_A^Φ` bijective) when `t = x₀`;
(2) every endomorphism of `Φ(A)` restricts to `A*` and every endomorphism of `A*` extends
uniquely to `Φ(A)`;
(3) restriction/extension is a monoid isomorphism `End(A*) ≃* End(Φ(A))`. -/
theorem corollary_reduction {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    (∃ t : A₀.obj,
      (∀ A : P.FullSubcategory,
        Set.range (freeMainFunc hP hA₀ Φ A) =
          { y : (Φ.functor.obj A).obj |
            ∃ u : (Φ.functor.obj A).obj,
              (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) u).hom.hom t = y }) ∧
      (t = x₀ → ∀ A : P.FullSubcategory,
        Set.range (freeMainFunc hP hA₀ Φ A) = Set.univ ∧
          Function.Bijective (freeMainFunc hP hA₀ Φ A))) ∧
    (∀ A : P.FullSubcategory,
      (∀ μ : Φ.functor.obj A ⟶ Φ.functor.obj A,
        ∃ ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ A,
          ∀ x : starAlg hP hA₀ Φ A, (ν.hom x).1 = μ.hom.hom x.1) ∧
      (∀ ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ A,
        ∃! μ : Φ.functor.obj A ⟶ Φ.functor.obj A,
          ∀ x : starAlg hP hA₀ Φ A, μ.hom.hom x.1 = (ν.hom x).1) ∧
      Nonempty (CategoryTheory.End (starAlg hP hA₀ Φ A) ≃*
        CategoryTheory.End (Φ.functor.obj A).obj)) := by
  refine ⟨⟨freeMainImageTerm hP hA₀ Φ, range_freeMainFunc_eq_image_term hP hA₀ Φ,
      fun ht A ↦ ?_⟩, fun A ↦ ⟨(restriction_theorem hP hA₀ Φ).1,
      (restriction_theorem hP hA₀ Φ).2, ⟨endStarMulEquiv hP hA₀ Φ A⟩⟩⟩
  have hrange : Set.range (freeMainFunc hP hA₀ Φ A) = Set.univ := by
    rw [range_freeMainFunc_eq_image_term hP hA₀ Φ A, ht]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨y, alphaMor_apply (Q := forgetObjFunctor P) (hasRepFunctor_of_monogenic (P := P) hA₀) y⟩
  refine ⟨hrange, (isCBijection_freeMainFunc hP hA₀ Φ A).1,
    Set.range_eq_univ.mp hrange⟩

end Decomposition

end Papers.arxiv_2102_03181

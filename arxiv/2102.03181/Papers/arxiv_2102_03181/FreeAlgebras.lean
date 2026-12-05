module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Zhitomirski, "On automorphisms of
   categories", arXiv:2102.03181 (v1), https://arxiv.org/abs/2102.03181. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2102_03181.QuasiInner

/-!
# Categories of Free Universal Algebras (`Θ⁰(V)`)

This module formalizes Section 4 of Grigori Zhitomirski's *On automorphisms of categories*
(`arXiv:2102.03181v1`) over an arbitrary algebraic first-order language `L` and equational variety
`V : L.Variety`, using `FirstOrder.Language.Variety.ModelCat` and
`FirstOrder.Language.Quasivariety.freeObj` from `PaperLib.ModelTheory.UniversalAlgebra`.

## Main declarations

- `Papers.«arxiv-2102.03181».IsFreeBasis`, `Papers.«arxiv-2102.03181».IsFinGenFree`,
  `Papers.«arxiv-2102.03181».Theta0`, `Papers.«arxiv-2102.03181».freeObj_isFreeBasis`,
  `Papers.«arxiv-2102.03181».freeObj_isFinGenFree`: free bases of `V`-algebras, positive-rank
  finitely generated free algebras `Θ⁰(V)`, and canonical realization via `Quasivariety.freeObj`.
- `Papers.«arxiv-2102.03181».forgetObjFunctor`,
  `Papers.«arxiv-2102.03181».hasRepFunctor_of_monogenic`,
  `Papers.«arxiv-2102.03181».hasSurjToBase_of_isFinGenFree`: faithful forgetful functor
  `Q : C ⥤ Type w` on any positive-rank full subcategory `C ⊆ Θ⁰(V)` containing a monogenic free
  algebra `A₀`, satisfying conditions `(1Q)` and `(2Q)`.
- `Papers.«arxiv-2102.03181».freeMainEpi₀`, `Papers.«arxiv-2102.03181».freeMainEpi`,
  `Papers.«arxiv-2102.03181».freeMainFunc`, `Papers.«arxiv-2102.03181».freeMainCentralFunc`,
  `Papers.«arxiv-2102.03181».freeMainWord`: basis-induced main epimorphisms, main functions
  `s_A^Φ`, main central functions `c_A^Φ`, and the single-variable term `w^Φ(x₀)`.
- `Papers.«arxiv-2102.03181».freeMainCentralFunc_eq_eval`,
  `Papers.«arxiv-2102.03181».isPotentiallyInner_of_freeMainWord_eq`,
  `Papers.«arxiv-2102.03181».central_not_mem_basis_or_surjective`,
  `Papers.«arxiv-2102.03181».freeMainFunc_not_mem_basis_or_surjective`,
  `Papers.«arxiv-2102.03181».hom_eq_of_eq_on_freeMainFunc_basis`,
  `Papers.«arxiv-2102.03181».freeMainImageTerm`,
  `Papers.«arxiv-2102.03181».freeMainImageTerm_of_iso`,
  `Papers.«arxiv-2102.03181».exists_term_range_freeMainFunc`: evaluation of `c_A^Φ` via `w^Φ`,
  basis-image dichotomies for central and main functions, basis separation along `s_A^Φ`, and the
  single-variable term characterization of `Set.range (s_A^Φ)`.

## Source correspondence

- `main.tex` (`arXiv:2102.03181v1`, Section 4 `\label{Free}`):
  - Conditions `1Q` and `2Q` for full subcategories `C ⊆ Θ⁰(V)` of positive-rank finitely
    generated free `V`-algebras containing `A₀`.
  - Basis definition of `η₀^Φ` and `η^Φ`, `\label{c-work}`, unlabelled Proposition on central
    functions hitting basis elements, `\label{notsurjective}`, `\label{uniq}`, and
    `\label{image}`.

## Formalization notes

None.
-/

@[expose] public section

universe u v w w'

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_2102_03181

/-! ### Free Bases and Positive-Rank Finitely Generated Free Algebras -/

section FreeBases

variable {L : Language.{u, v}} {V : L.Variety}

/-- A subset `X : Set A` is a *free basis* of a `V`-algebra `A : Variety.ModelCat V` if every map
`X → B` into a `V`-algebra `B` extends uniquely to a homomorphism `A ⟶ B`. -/
def IsFreeBasis (V : L.Variety) (A : Variety.ModelCat.{u, v, w} V) (X : Set A) : Prop :=
  ∀ (B : Variety.ModelCat.{u, v, w} V) (f : X → B),
    ∃! φ : A ⟶ B, ∀ x : X, φ.hom x.1 = f x

/-- Definitional equality for `IsFreeBasis`. -/
theorem isFreeBasis_def (V : L.Variety) (A : Variety.ModelCat.{u, v, w} V) (X : Set A) :
    IsFreeBasis V A X =
      ∀ (B : Variety.ModelCat.{u, v, w} V) (f : X → B),
        ∃! φ : A ⟶ B, ∀ x : X, φ.hom x.1 = f x := rfl

/-- Unfolding characterization of `IsFreeBasis`. -/
@[simp, grind =] theorem isFreeBasis_iff (V : L.Variety) (A : Variety.ModelCat.{u, v, w} V)
    (X : Set A) :
    IsFreeBasis V A X ↔
      ∀ (B : Variety.ModelCat.{u, v, w} V) (f : X → B),
        ∃! φ : A ⟶ B, ∀ x : X, φ.hom x.1 = f x := Iff.rfl

/-- Two homomorphisms out of an algebra with a free basis `X` are equal if they agree on `X`. -/
theorem IsFreeBasis.hom_ext {A B : Variety.ModelCat.{u, v, w} V} {X : Set A}
    (hX : IsFreeBasis V A X) {φ ψ : A ⟶ B} (h : ∀ x ∈ X, φ.hom x = ψ.hom x) : φ = ψ := by
  obtain ⟨_, _, huniq⟩ := hX B (fun x ↦ φ.hom x.1)
  exact (huniq φ fun _ ↦ rfl).trans (huniq ψ fun x ↦ (h x.1 x.2).symm).symm

/-- Universal extension of a valuation `f : X → B` along a free basis `X` of `A`. -/
noncomputable def IsFreeBasis.extend {A B : Variety.ModelCat.{u, v, w} V} {X : Set A}
    (hX : IsFreeBasis V A X) (f : X → B) : A ⟶ B :=
  (hX B f).choose

/-- Evaluating `IsFreeBasis.extend` on a basis element `x : X` yields `f x`. -/
@[simp, grind =] theorem IsFreeBasis.extend_apply {A B : Variety.ModelCat.{u, v, w} V} {X : Set A}
    (hX : IsFreeBasis V A X) (f : X → B) (x : X) : (hX.extend f).hom x.1 = f x :=
  (hX B f).choose_spec.1 x

/-- Evaluating `IsFreeBasis.extend` at `x ∈ X` yields `f ⟨x, hx⟩`. -/
theorem IsFreeBasis.extend_mem {A B : Variety.ModelCat.{u, v, w} V} {X : Set A}
    (hX : IsFreeBasis V A X) (f : X → B) {x : A} (hx : x ∈ X) :
    (hX.extend f).hom x = f ⟨x, hx⟩ :=
  hX.extend_apply f ⟨x, hx⟩

/-- Uniqueness of `IsFreeBasis.extend`: any `φ : A ⟶ B` agreeing with `f` on `X` equals
`hX.extend f`. -/
theorem IsFreeBasis.extend_unique {A B : Variety.ModelCat.{u, v, w} V} {X : Set A}
    (hX : IsFreeBasis V A X) {f : X → B} {φ : A ⟶ B} (hφ : ∀ x : X, φ.hom x.1 = f x) :
    φ = hX.extend f :=
  (hX B f).choose_spec.2 φ hφ

/-- A free basis `X` of `A` generates `A` as an `L`-substructure. -/
theorem IsFreeBasis.closure_eq_top {A : Variety.ModelCat.{u, v, w} V} {X : Set A}
    (hX : IsFreeBasis V A X) : Substructure.closure L X = ⊤ := by
  let S := Substructure.closure L X
  let B : Variety.ModelCat.{u, v, w} V := Variety.ModelCat.of V S (A.models_variety.substructure S)
  let g : X → B := fun x ↦ ⟨x.1, Substructure.subset_closure x.2⟩
  let φ : A ⟶ B := hX.extend g
  let ι : B ⟶ A := Quasivariety.ModelCat.ofHom S.subtype.toHom
  have hcomp : φ ≫ ι = 𝟙 A := hX.hom_ext fun x hx ↦ by
    change ι.hom (φ.hom x) = x
    have h1 := hX.extend_mem g hx
    exact congrArg Subtype.val h1
  rw [eq_top_iff]
  intro a _
  have ha : a = (φ ≫ ι).hom a := (Quasivariety.ModelCat.congr_hom hcomp a).symm
  rw [ha]
  exact (φ.hom a).2

/-- A free basis pushes forward along an isomorphism in `Variety.ModelCat V`. -/
theorem IsFreeBasis.of_iso {A B : Variety.ModelCat.{u, v, w} V} {X : Set A}
    (hX : IsFreeBasis V A X) (e : A ≅ B) : IsFreeBasis V B (e.hom.hom '' X) := by
  intro D f
  let g : X → D := fun x ↦ f ⟨e.hom.hom x.1, ⟨x.1, x.2, rfl⟩⟩
  refine ⟨e.inv ≫ hX.extend g, fun y ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rcases y with ⟨y, x, hx, rfl⟩
    change (hX.extend g).hom ((e.hom ≫ e.inv).hom x) = _
    rw [Quasivariety.ModelCat.congr_hom e.hom_inv_id x]
    exact hX.extend_mem g hx
  · have hcomp : e.hom ≫ ψ = hX.extend g := hX.extend_unique fun x ↦ by
      simpa [g] using hψ ⟨e.hom.hom x.1, ⟨x.1, x.2, rfl⟩⟩
    calc ψ = (e.inv ≫ e.hom) ≫ ψ := by simp
      _ = e.inv ≫ e.hom ≫ ψ := Category.assoc _ _ _
      _ = e.inv ≫ hX.extend g := by rw [hcomp]

/-- If `φ : A ⟶ B` has a free basis `Y` of `B` contained in `Set.range φ.hom`, then `φ.hom` is
surjective. -/
theorem IsFreeBasis.surjective_of_subset_range {A B : Variety.ModelCat.{u, v, w} V}
    {Y : Set B} (hY : IsFreeBasis V B Y) (φ : A ⟶ B) (hsub : Y ⊆ Set.range φ.hom) :
    Function.Surjective φ.hom := by
  rw [← Hom.range_eq_top, eq_top_iff, ← hY.closure_eq_top]
  exact Substructure.closure_le.mpr hsub

/-- A `V`-algebra `A : Variety.ModelCat V` is a positive-rank finitely generated free `V`-algebra
(i.e. an object of `Θ⁰(V)`) if it admits a finite, nonempty free basis `X`. -/
def IsFinGenFree (V : L.Variety) (A : Variety.ModelCat.{u, v, w} V) : Prop :=
  ∃ X : Set A, X.Finite ∧ X.Nonempty ∧ IsFreeBasis V A X

/-- Definitional equality for `IsFinGenFree`. -/
theorem isFinGenFree_def (V : L.Variety) (A : Variety.ModelCat.{u, v, w} V) :
    IsFinGenFree V A = ∃ X : Set A, X.Finite ∧ X.Nonempty ∧ IsFreeBasis V A X := rfl

/-- `IsFinGenFree` is preserved under isomorphism in `Variety.ModelCat V`. -/
theorem IsFinGenFree.of_iso {A B : Variety.ModelCat.{u, v, w} V}
    (hA : IsFinGenFree V A) (e : A ≅ B) : IsFinGenFree V B :=
  let ⟨X, hfin, hne, hX⟩ := hA
  ⟨e.hom.hom '' X, hfin.image _, hne.image _, hX.of_iso e⟩

/-- The category `Θ⁰(V)` of positive-rank finitely generated free `V`-algebras. -/
abbrev Theta0 (V : L.Variety) : Type (max u v (w + 1)) :=
  ObjectProperty.FullSubcategory (IsFinGenFree.{u, v, w} V)

/-- The canonical free `V`-algebra `Quasivariety.freeObj V.toQuasivariety α` has
`Set.range (Quasivariety.freeVar V.toQuasivariety α)` as a free basis. -/
theorem freeObj_isFreeBasis (V : L.Variety) (α : Type w') :
    IsFreeBasis V (Quasivariety.freeObj.{u, v, w'} V.toQuasivariety α)
      (Set.range (Quasivariety.freeVar V.toQuasivariety α)) := by
  intro B f
  let v : α → B := fun a ↦ f ⟨Quasivariety.freeVar V.toQuasivariety α a, ⟨a, rfl⟩⟩
  refine ⟨Quasivariety.ModelCat.ofHom (Quasivariety.freeLift v), fun x ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rcases x with ⟨x, a, rfl⟩
    exact Quasivariety.freeLift_freeVar v a
  · exact Quasivariety.ModelCat.hom_ext fun q ↦ DFunLike.congr_fun
      (Quasivariety.freeObj_hom_ext fun a ↦
        (hψ ⟨Quasivariety.freeVar V.toQuasivariety α a, ⟨a, rfl⟩⟩).trans
          (Quasivariety.freeLift_freeVar v a).symm) q

/-- Every canonical free `V`-algebra on a finite nonempty type `α` belongs to `Θ⁰(V)`. -/
theorem freeObj_isFinGenFree (V : L.Variety) (α : Type w') [Finite α] [Nonempty α] :
    IsFinGenFree V (Quasivariety.freeObj.{u, v, w'} V.toQuasivariety α) :=
  ⟨Set.range (Quasivariety.freeVar V.toQuasivariety α), Set.finite_range _,
    Set.range_nonempty _, freeObj_isFreeBasis V α⟩

end FreeBases

/-! ### Full Subcategories `C ⊆ Θ⁰(V)` and Conditions `(1Q)` and `(2Q)` -/

section SubcategorySetup

variable {L : Language.{u, v}} {V : L.Variety}

/-- Canonical forgetful functor `Q : P.FullSubcategory ⥤ Type w` on a full subcategory of
`Variety.ModelCat V`. -/
def forgetObjFunctor (P : ObjectProperty (Variety.ModelCat.{u, v, w} V)) :
    P.FullSubcategory ⥤ Type w where
  obj A := A.obj.carrier
  map f := TypeCat.ofHom f.hom.hom

/-- Object action of `forgetObjFunctor`. -/
theorem forgetObjFunctor_obj
    (P : ObjectProperty (Variety.ModelCat.{u, v, w} V)) (A : P.FullSubcategory) :
    (forgetObjFunctor P).obj A = A.obj.carrier := rfl

/-- Morphism action of `forgetObjFunctor`. -/
@[simp, grind =] theorem forgetObjFunctor_map
    {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)} {A B : P.FullSubcategory}
    (f : A ⟶ B) (a : A.obj) :
    (forgetObjFunctor P).map f a = f.hom.hom a := rfl

/-- `forgetObjFunctor P` is faithful. -/
instance instFaithfulForgetObjFunctor (P : ObjectProperty (Variety.ModelCat.{u, v, w} V)) :
    (forgetObjFunctor P).Faithful where
  map_injective h := ObjectProperty.hom_ext P (Quasivariety.ModelCat.hom_ext fun a ↦
    ConcreteCategory.congr_hom h a)

/-- Condition `(1Q)`: if `A₀ : P.FullSubcategory` is monogenic free generated by `{x₀}`, then
`(A₀, x₀)` represents `forgetObjFunctor P`. -/
theorem hasRepFunctor_of_monogenic
    {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    {A₀ : P.FullSubcategory} {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀}) :
    HasRepFunctor (forgetObjFunctor P) A₀ x₀ := by
  intro A a
  obtain ⟨φ, hφ, huniq⟩ := hA₀ A.obj (fun _ ↦ a)
  refine ⟨ObjectProperty.homMk φ, hφ ⟨x₀, Set.mem_singleton x₀⟩, fun ψ hψ ↦ ?_⟩
  apply ObjectProperty.hom_ext P
  refine huniq ψ.hom ?_
  rintro ⟨y, rfl⟩
  exact hψ

/-- Condition `(2Q)`: if every object satisfying `P` belongs to `Θ⁰(V)` and `A₀` is monogenic
generated by `{x₀}`, then every `A : P.FullSubcategory` admits a surjective morphism `A ⟶ A₀`. -/
theorem hasSurjToBase_of_isFinGenFree
    {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    (hP : ∀ A : Variety.ModelCat.{u, v, w} V, P A → IsFinGenFree V A)
    {A₀ : P.FullSubcategory} {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀}) :
    HasSurjToBase (forgetObjFunctor P) A₀ := by
  intro A
  obtain ⟨X, _, ⟨x, hx⟩, hX⟩ := hP A.obj A.property
  refine ⟨ObjectProperty.homMk (hX.extend fun _ ↦ x₀), ?_⟩
  apply hA₀.surjective_of_subset_range
  rintro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact ⟨x, hX.extend_mem (fun _ ↦ x₀) hx⟩

/-- In `P.FullSubcategory`, every `L`-surjective morphism is an epimorphism. -/
theorem epi_of_surjective_hom {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    {A B : P.FullSubcategory} {μ : A ⟶ B} (hμ : Function.Surjective μ.hom.hom) : Epi μ :=
  epi_of_surjective (Q := forgetObjFunctor P) hμ

/-- Auxiliary lift of `alphaMor` to `Variety.ModelCat.{u, v, w} V`: for any `V`-algebra `B` (not
necessarily in `P`), `(alphaMorExt hA₀ b)` is the unique homomorphism `A₀ ⟶ B` sending
`x₀ ↦ b`. -/
noncomputable def alphaMorExt
    {A₀ B : Variety.ModelCat.{u, v, w} V} {x₀ : A₀}
    (hA₀ : IsFreeBasis V A₀ {x₀}) (b : B) : A₀ ⟶ B :=
  hA₀.extend (fun _ ↦ b)

/-- Evaluating `alphaMorExt hA₀ b` at `x₀` returns `b`. -/
@[simp, grind =] theorem alphaMorExt_apply
    {A₀ B : Variety.ModelCat.{u, v, w} V} {x₀ : A₀}
    (hA₀ : IsFreeBasis V A₀ {x₀}) (b : B) :
    (alphaMorExt hA₀ b).hom x₀ = b :=
  hA₀.extend_mem (fun _ ↦ b) (Set.mem_singleton x₀)

/-- On an object `A : P.FullSubcategory`, `alphaMorExt` agrees with `alphaMor`. -/
theorem alphaMor_hom_eq_alphaMorExt
    {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
    {A₀ : P.FullSubcategory} {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    {A : P.FullSubcategory} (a : A.obj) :
    (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) a).hom =
      alphaMorExt hA₀ a :=
  hA₀.hom_ext fun y hy ↦ by
    cases Set.mem_singleton_iff.mp hy
    have h1 : ((alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) a).hom.hom x₀) = a :=
      alphaMor_apply (Q := forgetObjFunctor P) (hasRepFunctor_of_monogenic (P := P) hA₀) a
    exact h1.trans (alphaMorExt_apply hA₀ a).symm

end SubcategorySetup

/-! ### Basis-Induced Main Epimorphisms and Main Functions -/

section Section4

variable {L : Language.{u, v}} {V : L.Variety}
variable {P : ObjectProperty (Variety.ModelCat.{u, v, w} V)}
variable (hP : ∀ A : Variety.ModelCat.{u, v, w} V, P A → IsFinGenFree V A)
variable {A₀ : P.FullSubcategory}

private theorem isoCat_inv_functor_obj {C : Type*} [Category C] (Φ : IsoCat C C) (A : C) :
    Φ.inverse.obj (Φ.functor.obj A) = A :=
  (Functor.congr_obj Φ.unit_eq A).symm

private theorem isoCat_functor_inv_obj {C : Type*} [Category C] (Φ : IsoCat C C) (A : C) :
    Φ.functor.obj (Φ.inverse.obj A) = A :=
  Functor.congr_obj Φ.counit_eq A

/-- Basis-induced main epimorphism `η₀^Φ : Φ⁻¹(A₀) ⟶ A₀`: equals `eqToHom` when `Φ(A₀) = A₀`, an
isomorphism when `Φ⁻¹(A₀) ≅ A₀`, and otherwise sends every element of a chosen finite nonempty
free basis `X` of `Φ⁻¹(A₀)` to `x₀`. -/
noncomputable def freeMainEpi₀ (x₀ : A₀.obj) (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Φ.inverse.obj A₀ ⟶ A₀ := by
  classical
  exact if h : Φ.functor.obj A₀ = A₀ then
    eqToHom ((congrArg Φ.inverse.obj h.symm).trans (Functor.congr_obj Φ.unit_eq A₀).symm)
  else if hiso : Nonempty (Φ.inverse.obj A₀ ≅ A₀) then
    hiso.some.hom
  else
    let X := (hP (Φ.inverse.obj A₀).obj (Φ.inverse.obj A₀).property).choose
    let hX := (hP (Φ.inverse.obj A₀).obj (Φ.inverse.obj A₀).property).choose_spec.2.2
    ObjectProperty.homMk (hX.extend (fun _ ↦ x₀))

/-- There always exists a finite, nonempty free basis `X` of `(Φ.inverse.obj A₀).obj` sent
identically to `x₀` by `freeMainEpi₀ hP x₀ Φ`. -/
theorem freeMainEpi₀_basis_spec {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    ∃ X : Set (Φ.inverse.obj A₀).obj,
      X.Finite ∧ X.Nonempty ∧ IsFreeBasis V (Φ.inverse.obj A₀).obj X ∧
        ∀ x ∈ X, (freeMainEpi₀ hP x₀ Φ).hom.hom x = x₀ := by
  classical
  dsimp only [freeMainEpi₀]
  split_ifs with h hiso
  · have hinv : Φ.inverse.obj A₀ = A₀ :=
      (congrArg Φ.inverse.obj h.symm).trans (Functor.congr_obj Φ.unit_eq A₀).symm
    let e : A₀ ≅ Φ.inverse.obj A₀ := eqToIso hinv.symm
    let eObj : A₀.obj ≅ (Φ.inverse.obj A₀).obj := P.ι.mapIso e
    refine ⟨eObj.hom.hom '' {x₀}, (Set.finite_singleton x₀).image _,
      (Set.singleton_nonempty x₀).image _, hA₀.of_iso eObj, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    cases Set.mem_singleton_iff.mp hy
    change ((eqToHom hinv).hom.hom ((eqToHom hinv.symm).hom.hom x₀)) = x₀
    have hcomp : eqToHom hinv.symm ≫ eqToHom hinv = (𝟙 A₀ : A₀ ⟶ A₀) := by simp
    exact P.ι.congr_map hcomp |> fun h' ↦ Quasivariety.ModelCat.congr_hom h' x₀
  · let e : Φ.inverse.obj A₀ ≅ A₀ := hiso.some
    let eObj : A₀.obj ≅ (Φ.inverse.obj A₀).obj := P.ι.mapIso e.symm
    refine ⟨eObj.hom.hom '' {x₀}, (Set.finite_singleton x₀).image _,
      (Set.singleton_nonempty x₀).image _, hA₀.of_iso eObj, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    cases Set.mem_singleton_iff.mp hy
    change (e.inv ≫ e.hom).hom.hom x₀ = x₀
    simp
  · let X := (hP (Φ.inverse.obj A₀).obj (Φ.inverse.obj A₀).property).choose
    let spec := (hP (Φ.inverse.obj A₀).obj (Φ.inverse.obj A₀).property).choose_spec
    exact ⟨X, spec.1, spec.2.1, spec.2.2, fun x hx ↦ spec.2.2.extend_mem (fun _ ↦ x₀) hx⟩

/-- `freeMainEpi₀ hP x₀ Φ` is surjective on underlying sets. -/
theorem freeMainEpi₀_surjective {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Function.Surjective ((forgetObjFunctor P).map (freeMainEpi₀ hP x₀ Φ)) := by
  obtain ⟨_, _, ⟨x, hx⟩, _, hmap⟩ := freeMainEpi₀_basis_spec hP hA₀ Φ
  apply hA₀.surjective_of_subset_range
  rintro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact ⟨x, hmap x hx⟩

/-- `freeMainEpi₀ hP x₀ Φ` is an epimorphism in `P.FullSubcategory`. -/
theorem epi_freeMainEpi₀ {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Epi (freeMainEpi₀ hP x₀ Φ) :=
  epi_of_surjective (Q := forgetObjFunctor P) (freeMainEpi₀_surjective hP hA₀ Φ)

/-- Basis-induced main epimorphism `η^Φ : A₀ ⟶ Φ(A₀)`. -/
noncomputable def freeMainEpi (x₀ : A₀.obj) (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    A₀ ⟶ Φ.functor.obj A₀ :=
  eqToHom (Functor.congr_obj Φ.counit_eq A₀).symm ≫ Φ.functor.map (freeMainEpi₀ hP x₀ Φ)

/-- `freeMainEpi hP x₀ Φ` is an epimorphism in `P.FullSubcategory`. -/
theorem epi_freeMainEpi {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Epi (freeMainEpi hP x₀ Φ) := by
  rw [freeMainEpi]
  let _ : Epi (freeMainEpi₀ hP x₀ Φ) := epi_freeMainEpi₀ hP hA₀ Φ
  have : Epi (Φ.functor.map (freeMainEpi₀ hP x₀ Φ)) := by
    refine ⟨fun {Z} g₁ g₂ hg ↦ Φ.symm.isIso_functor.faithful.map_injective ?_⟩
    have hg' := congr_arg Φ.inverse.map hg
    simp only [Φ.inverse.map_comp] at hg'
    have hinv {X Y : P.FullSubcategory} (f : X ⟶ Y) :
        Φ.inverse.map (Φ.functor.map f) =
          eqToHom (isoCat_inv_functor_obj Φ X) ≫ f ≫
            eqToHom (isoCat_inv_functor_obj Φ Y).symm := by
      simpa [isoCat_inv_functor_obj] using (Functor.congr_hom Φ.unit_eq.symm f)
    simp only [hinv, Category.assoc] at hg'
    have hg'' := (cancel_epi (eqToHom (isoCat_inv_functor_obj Φ (Φ.inverse.obj A₀)))).mp hg'
    have hg''' := (cancel_epi (freeMainEpi₀ hP x₀ Φ)).mp hg''
    exact (cancel_epi (eqToHom (isoCat_inv_functor_obj Φ A₀).symm)).mp hg'''
  infer_instance

/-- When `Φ.functor.obj A₀ = A₀`, `freeMainEpi` equals `eqToHom`. -/
theorem freeMainEpi_of_obj_eq (x₀ : A₀.obj) (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (h : Φ.functor.obj A₀ = A₀) : freeMainEpi hP x₀ Φ = eqToHom h.symm := by
  classical
  simp only [freeMainEpi, freeMainEpi₀, h, ↓reduceDIte, eqToHom_map, eqToHom_trans]

/-- For `IsoCat.refl`, `freeMainEpi` equals `𝟙 A₀`. -/
@[simp] theorem freeMainEpi_refl (x₀ : A₀.obj) :
    freeMainEpi hP x₀ (IsoCat.refl P.FullSubcategory) = 𝟙 A₀ := by
  rw [freeMainEpi_of_obj_eq hP x₀ _ rfl, eqToHom_refl]

/-- When `Φ.inverse.obj A₀ ≅ A₀`, `freeMainEpi₀` is an isomorphism. -/
theorem freeMainEpi₀_isIso_of_iso (x₀ : A₀.obj) (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hiso : Nonempty (Φ.inverse.obj A₀ ≅ A₀)) :
    IsIso (freeMainEpi₀ hP x₀ Φ) := by
  classical
  dsimp only [freeMainEpi₀]
  split_ifs with h
  · infer_instance
  · exact hiso.some.isIso_hom

/-- When `Φ.inverse.obj A₀ ≅ A₀`, `freeMainEpi` is an isomorphism. -/
theorem freeMainEpi_isIso_of_iso (x₀ : A₀.obj) (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hiso : Nonempty (Φ.inverse.obj A₀ ≅ A₀)) :
    IsIso (freeMainEpi hP x₀ Φ) := by
  let _ : IsIso (freeMainEpi₀ hP x₀ Φ) := freeMainEpi₀_isIso_of_iso hP x₀ Φ hiso
  rw [freeMainEpi]
  infer_instance

/-- Basis-induced main function `s_A^Φ : A.obj → (Φ.functor.obj A).obj`. -/
noncomputable def freeMainFunc {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (A : P.FullSubcategory) (a : A.obj) : (Φ.functor.obj A).obj :=
  mainFuncOf (hasRepFunctor_of_monogenic (P := P) hA₀) (freeMainEpi hP x₀ Φ) A a

/-- Definitional equality for `freeMainFunc`. -/
theorem freeMainFunc_def {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (A : P.FullSubcategory) (a : A.obj) :
    freeMainFunc hP hA₀ Φ A a =
      ((freeMainEpi hP x₀ Φ ≫
        Φ.functor.map (alphaMor (hasRepFunctor_of_monogenic hA₀) a)).hom.hom x₀) := rfl

/-- For `IsoCat.refl`, `freeMainFunc` is the identity. -/
@[simp] theorem freeMainFunc_refl {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (A : P.FullSubcategory) (a : A.obj) :
    freeMainFunc hP hA₀ (IsoCat.refl P.FullSubcategory) A a = a := by
  rw [freeMainFunc, freeMainEpi_refl]
  exact mainFuncOf_refl (Q := forgetObjFunctor P) (hasRepFunctor_of_monogenic (P := P) hA₀) A a

/-- Each component `freeMainFunc hP hA₀ Φ A` is a `C`-bijection. -/
theorem isCBijection_freeMainFunc {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (A : P.FullSubcategory) : IsCBijection (forgetObjFunctor P) (freeMainFunc hP hA₀ Φ A) :=
  let _ : Epi (freeMainEpi hP x₀ Φ) := epi_freeMainEpi hP hA₀ Φ
  isCBijection_mainFuncOf (hasRepFunctor_of_monogenic hA₀) (freeMainEpi hP x₀ Φ) A

/-- Naturality of `freeMainFunc`: `Φ(μ) ∘ s_A^Φ = s_B^Φ ∘ μ`. -/
theorem freeMainFunc_naturality {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    {A B : P.FullSubcategory} (μ : A ⟶ B) :
    (Φ.functor.map μ).hom.hom ∘ freeMainFunc hP hA₀ Φ A =
      freeMainFunc hP hA₀ Φ B ∘ μ.hom.hom :=
  mainFuncOf_naturality (hasRepFunctor_of_monogenic hA₀) (freeMainEpi hP x₀ Φ) μ

/-- Pointwise naturality of `freeMainFunc`. -/
@[simp] theorem freeMainFunc_map {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    {A B : P.FullSubcategory} (μ : A ⟶ B) (a : A.obj) :
    (Φ.functor.map μ).hom.hom (freeMainFunc hP hA₀ Φ A a) =
      freeMainFunc hP hA₀ Φ B (μ.hom.hom a) :=
  congr_fun (freeMainFunc_naturality hP hA₀ Φ μ) a

/-- When `Φ.inverse.obj A₀ ≅ A₀`, `freeMainFunc hP hA₀ Φ A` is bijective for every `A`. -/
theorem freeMainFunc_bijective_of_iso {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hiso : Nonempty (Φ.inverse.obj A₀ ≅ A₀)) (A : P.FullSubcategory) :
    Function.Bijective (freeMainFunc hP hA₀ Φ A) :=
  let _ : IsIso (freeMainEpi hP x₀ Φ) := freeMainEpi_isIso_of_iso hP x₀ Φ hiso
  mainFuncOf_bijective_of_isIso (hasRepFunctor_of_monogenic hA₀) (freeMainEpi hP x₀ Φ) A

/-- Basis-induced main central function `c_A^Φ = s_{Φ(A)}^{Φ⁻¹} ∘ s_A^Φ`. -/
noncomputable def freeMainCentralFunc {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (A : P.FullSubcategory) (a : A.obj) : A.obj :=
  mainCentralFuncOf (hasRepFunctor_of_monogenic (P := P) hA₀)
    (freeMainEpi hP x₀ Φ) (freeMainEpi hP x₀ Φ.symm) A a

/-- `freeMainCentralFunc hP hA₀ Φ` is a central function. -/
theorem isCentralFunction_freeMainCentralFunc {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    IsCentralFunction (forgetObjFunctor P) (freeMainCentralFunc hP hA₀ Φ) :=
  let _ : Epi (freeMainEpi hP x₀ Φ) := epi_freeMainEpi hP hA₀ Φ
  let _ : Epi (freeMainEpi hP x₀ Φ.symm) := epi_freeMainEpi hP hA₀ Φ.symm
  isCentralFunction_mainCentralFuncOf (hasRepFunctor_of_monogenic hA₀)
    (freeMainEpi hP x₀ Φ) (freeMainEpi hP x₀ Φ.symm)

/-- Single-variable term `w^Φ(x₀) = η₀^Φ(η^{Φ⁻¹}(x₀)) ∈ A₀` associated to `Φ`. -/
noncomputable def freeMainWord (x₀ : A₀.obj) (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    A₀.obj :=
  (freeMainEpi₀ hP x₀ Φ).hom.hom ((freeMainEpi hP x₀ Φ.symm).hom.hom x₀)

/-- Definitional equality for `freeMainWord`. -/
theorem freeMainWord_def (x₀ : A₀.obj) (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    freeMainWord hP x₀ Φ =
      (freeMainEpi₀ hP x₀ Φ).hom.hom ((freeMainEpi hP x₀ Φ.symm).hom.hom x₀) := rfl

/-- Evaluation of the main central function: `c_A^Φ(a) = α_a^A(w^Φ(x₀)) = w^Φ(a)` for every
`A : P.FullSubcategory` and `a : A.obj`. -/
theorem freeMainCentralFunc_eq_eval {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (A : P.FullSubcategory) (a : A.obj) :
    freeMainCentralFunc hP hA₀ Φ A a =
      (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) a).hom.hom
        (freeMainWord hP x₀ Φ) := by
  let h1Q := hasRepFunctor_of_monogenic (P := P) hA₀
  obtain ⟨X, _, _, hX, hXmap⟩ := freeMainEpi₀_basis_spec hP hA₀ Φ.symm
  have heqMor :
      freeMainEpi₀ hP x₀ Φ.symm ≫ alphaMor h1Q (freeMainFunc hP hA₀ Φ A a) =
        freeMainEpi₀ hP x₀ Φ.symm ≫
          eqToHom (isoCat_functor_inv_obj Φ A₀).symm ≫
            Φ.functor.map (freeMainEpi₀ hP x₀ Φ ≫ alphaMor h1Q a) := by
    apply ObjectProperty.hom_ext P
    refine hX.hom_ext fun x hx ↦ ?_
    have hL : ((freeMainEpi₀ hP x₀ Φ.symm ≫
        alphaMor h1Q (freeMainFunc hP hA₀ Φ A a)).hom.hom x) =
          freeMainFunc hP hA₀ Φ A a := by
      change (alphaMor h1Q (freeMainFunc hP hA₀ Φ A a)).hom.hom
        ((freeMainEpi₀ hP x₀ Φ.symm).hom.hom x) = _
      rw [hXmap x hx]
      exact alphaMor_apply (Q := forgetObjFunctor P) h1Q (freeMainFunc hP hA₀ Φ A a)
    have hR : ((freeMainEpi₀ hP x₀ Φ.symm ≫
        eqToHom (isoCat_functor_inv_obj Φ A₀).symm ≫
          Φ.functor.map (freeMainEpi₀ hP x₀ Φ ≫ alphaMor h1Q a)).hom.hom x) =
            freeMainFunc hP hA₀ Φ A a := by
      change (eqToHom (isoCat_functor_inv_obj Φ A₀).symm ≫
        Φ.functor.map (freeMainEpi₀ hP x₀ Φ ≫ alphaMor h1Q a)).hom.hom
          ((freeMainEpi₀ hP x₀ Φ.symm).hom.hom x) = _
      rw [hXmap x hx, Φ.functor.map_comp, ← Category.assoc]
      rfl
    exact hL.trans hR.symm
  refine (mainCentralFuncOf_eq (Q := forgetObjFunctor P) h1Q
    (freeMainEpi hP x₀ Φ) (freeMainEpi hP x₀ Φ.symm) A a).trans ?_
  change (eqToHom (isoCat_inv_functor_obj Φ A)).hom.hom
    ((freeMainEpi hP x₀ Φ.symm ≫
      Φ.inverse.map (alphaMor h1Q (freeMainFunc hP hA₀ Φ A a))).hom.hom x₀) = _
  rw [freeMainEpi, Category.assoc]
  change (eqToHom (isoCat_inv_functor_obj Φ A)).hom.hom
    ((eqToHom (Functor.congr_obj Φ.symm.counit_eq A₀).symm ≫
      Φ.inverse.map (freeMainEpi₀ hP x₀ Φ.symm) ≫
      Φ.inverse.map (alphaMor h1Q (freeMainFunc hP hA₀ Φ A a))).hom.hom x₀) = _
  rw [← Φ.inverse.map_comp, heqMor, Φ.inverse.map_comp, Φ.inverse.map_comp]
  have hinv {U V : P.FullSubcategory} (f : U ⟶ V) :
      Φ.inverse.map (Φ.functor.map f) =
        eqToHom (isoCat_inv_functor_obj Φ U) ≫ f ≫
          eqToHom (isoCat_inv_functor_obj Φ V).symm := by
    simpa [isoCat_inv_functor_obj] using (Functor.congr_hom Φ.unit_eq.symm f)
  rw [hinv, eqToHom_map]
  have hcomp :
      ((eqToHom (Functor.congr_obj Φ.symm.counit_eq A₀).symm ≫
        Φ.inverse.map (freeMainEpi₀ hP x₀ Φ.symm) ≫
        eqToHom (congrArg Φ.inverse.obj (isoCat_functor_inv_obj Φ A₀).symm) ≫
        eqToHom (isoCat_inv_functor_obj Φ (Φ.inverse.obj A₀)) ≫
        (freeMainEpi₀ hP x₀ Φ ≫ alphaMor h1Q a) ≫
        eqToHom (isoCat_inv_functor_obj Φ A).symm) ≫
        eqToHom (isoCat_inv_functor_obj Φ A)) =
      freeMainEpi hP x₀ Φ.symm ≫ freeMainEpi₀ hP x₀ Φ ≫ alphaMor h1Q a := by
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp, freeMainEpi]
    rfl
  have hres := Quasivariety.ModelCat.congr_hom (P.ι.congr_map hcomp) x₀
  simpa only [Category.assoc, P.ι_map, ObjectProperty.FullSubcategory.comp_hom,
    Quasivariety.ModelCat.comp_hom, Language.Hom.comp_apply, freeMainWord] using hres

/-- For every `A : P.FullSubcategory` and `a : A.obj`, `c_A^Φ(a)` belongs to the `L`-substructure
of `A` generated by `{a}`. -/
theorem freeMainCentralFunc_mem_closure {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (A : P.FullSubcategory) (a : A.obj) :
    freeMainCentralFunc hP hA₀ Φ A a ∈ Substructure.closure L ({a} : Set A.obj) := by
  rw [freeMainCentralFunc_eq_eval hP hA₀ Φ A a]
  have hle : Substructure.closure L ({x₀} : Set A₀.obj) ≤
      (Substructure.closure L ({a} : Set A.obj)).comap
        (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) a).hom.hom := by
    rw [Substructure.closure_le]
    rintro y hy
    rw [Set.mem_singleton_iff.mp hy]
    have ha : ((alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) a).hom.hom x₀) = a :=
      alphaMor_apply (Q := forgetObjFunctor P) (hasRepFunctor_of_monogenic (P := P) hA₀) a
    change (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) a).hom.hom x₀ ∈
      Substructure.closure L ({a} : Set A.obj)
    rw [ha]
    exact Substructure.subset_closure (Set.mem_singleton a)
  rw [hA₀.closure_eq_top] at hle
  exact hle trivial

/-- If `w^Φ(x₀) = x₀`, then every `c_A^Φ` is the identity, every `s_A^Φ` is bijective, and `Φ` is
potentially inner. -/
theorem isPotentiallyInner_of_freeMainWord_eq {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (hw : freeMainWord hP x₀ Φ = x₀) :
    (∀ (A : P.FullSubcategory) (a : A.obj), freeMainCentralFunc hP hA₀ Φ A a = a) ∧
      (∀ A : P.FullSubcategory, Function.Bijective (freeMainFunc hP hA₀ Φ A)) ∧
      IsPotentiallyInner (forgetObjFunctor P) Φ := by
  have hc : ∀ (A : P.FullSubcategory) (a : A.obj), freeMainCentralFunc hP hA₀ Φ A a = a := by
    intro A a
    rw [freeMainCentralFunc_eq_eval hP hA₀ Φ A a, hw]
    exact alphaMor_apply (Q := forgetObjFunctor P) (hasRepFunctor_of_monogenic (P := P) hA₀) a
  have hbij : ∀ A : P.FullSubcategory, Function.Bijective (freeMainFunc hP hA₀ Φ A) := by
    intro A
    refine ⟨(isCBijection_freeMainFunc hP hA₀ Φ A).1, fun b ↦ ?_⟩
    let y : (Φ.inverse.obj (Φ.functor.obj A)).obj :=
      freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) b
    let a : A.obj := (eqToHom (isoCat_inv_functor_obj Φ A)).hom.hom y
    refine ⟨a, ?_⟩
    have hca : ((forgetObjFunctor P).map (eqToHom (isoCat_inv_functor_obj Φ A)))
        (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) (freeMainFunc hP hA₀ Φ A a)) =
        (eqToHom (isoCat_inv_functor_obj Φ A)).hom.hom y :=
      (mainCentralFuncOf_eq (Q := forgetObjFunctor P)
        (hasRepFunctor_of_monogenic (P := P) hA₀)
        (freeMainEpi hP x₀ Φ) (freeMainEpi hP x₀ Φ.symm) A a).symm.trans (hc A a)
    have hca' : (eqToHom (isoCat_inv_functor_obj Φ A)).hom.hom
        (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) (freeMainFunc hP hA₀ Φ A a)) =
        (eqToHom (isoCat_inv_functor_obj Φ A)).hom.hom y := hca
    have hcomp : eqToHom (isoCat_inv_functor_obj Φ A) ≫
        eqToHom (isoCat_inv_functor_obj Φ A).symm = 𝟙 _ := by simp
    have hinv : freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) (freeMainFunc hP hA₀ Φ A a) = y := by
      have h1 := congrArg (eqToHom (isoCat_inv_functor_obj Φ A).symm).hom.hom hca'
      have h2 := Quasivariety.ModelCat.congr_hom (P.ι.congr_map hcomp)
        (freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A) (freeMainFunc hP hA₀ Φ A a))
      have h3 := Quasivariety.ModelCat.congr_hom (P.ι.congr_map hcomp) y
      exact h2.symm.trans (h1.trans h3)
    exact (isCBijection_freeMainFunc hP hA₀ Φ.symm (Φ.functor.obj A)).1 hinv
  exact ⟨hc, hbij, ⟨fun A ↦ Equiv.ofBijective _ (hbij A),
    fun _ _ μ a ↦ freeMainFunc_map hP hA₀ Φ μ a⟩⟩

/-- For any central function `c` on `P.FullSubcategory` and any free basis `X` of `A.obj`, either
no element of `X` belongs to `Set.range (c A)` or `c A` is surjective. -/
theorem central_not_mem_basis_or_surjective
    {c : ∀ A : P.FullSubcategory, A.obj.carrier → A.obj.carrier}
    (hc : IsCentralFunction (forgetObjFunctor P) c)
    (A : P.FullSubcategory) {X : Set A.obj} (hX : IsFreeBasis V A.obj X) :
    (∀ x ∈ X, x ∉ Set.range (c A)) ∨ Function.Surjective (c A) := by
  by_cases hex : ∃ x ∈ X, x ∈ Set.range (c A)
  · right
    rcases hex with ⟨x, hx, b, hxb⟩
    intro a
    let μ : A ⟶ A := ObjectProperty.homMk (hX.extend fun _ ↦ a)
    have hnat := congr_fun (hc.2 μ) b
    refine ⟨μ.hom.hom b, ?_⟩
    calc c A (μ.hom.hom b) = μ.hom.hom (c A b) := hnat
      _ = μ.hom.hom x := by rw [hxb]
      _ = a := hX.extend_mem (fun _ ↦ a) hx
  · left
    push Not at hex
    exact hex

/-- If `X` is a free basis of `(Φ.functor.obj A).obj`, then either no element of `X` lies in
`Set.range (freeMainFunc hP hA₀ Φ A)` or `freeMainFunc hP hA₀ Φ A` is surjective. -/
theorem freeMainFunc_not_mem_basis_or_surjective {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory)
    {X : Set (Φ.functor.obj A).obj} (hX : IsFreeBasis V (Φ.functor.obj A).obj X) :
    (∀ x ∈ X, x ∉ Set.range (freeMainFunc hP hA₀ Φ A)) ∨
      Function.Surjective (freeMainFunc hP hA₀ Φ A) := by
  by_cases hex : ∃ x ∈ X, x ∈ Set.range (freeMainFunc hP hA₀ Φ A)
  · right
    rcases hex with ⟨x, hx, a, hxa⟩
    intro u
    let μ : Φ.functor.obj A ⟶ Φ.functor.obj A := ObjectProperty.homMk (hX.extend fun _ ↦ u)
    let ν : A ⟶ A :=
      eqToHom (isoCat_inv_functor_obj Φ A).symm ≫
        Φ.inverse.map μ ≫ eqToHom (isoCat_inv_functor_obj Φ A)
    have hmap : Φ.functor.map ν = μ := by
      simp only [ν, Φ.functor.map_comp, eqToHom_map]
      have hc : Φ.functor.map (Φ.inverse.map μ) =
          eqToHom (isoCat_functor_inv_obj Φ (Φ.functor.obj A)) ≫ μ ≫
            eqToHom (isoCat_functor_inv_obj Φ (Φ.functor.obj A)).symm := by
        simpa [isoCat_functor_inv_obj] using (Functor.congr_hom Φ.counit_eq μ)
      rw [hc]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    refine ⟨ν.hom.hom a, ?_⟩
    calc freeMainFunc hP hA₀ Φ A (ν.hom.hom a)
        = (Φ.functor.map ν).hom.hom (freeMainFunc hP hA₀ Φ A a) :=
          (freeMainFunc_map hP hA₀ Φ ν a).symm
      _ = μ.hom.hom x := by rw [hmap, hxa]
      _ = u := hX.extend_mem (fun _ ↦ u) hx
  · left
    push Not at hex
    exact hex

/-- If `X` is a free basis of `A.obj` and two morphisms `β γ : Φ.functor.obj A ⟶ B` agree on
`freeMainFunc hP hA₀ Φ A x` for every `x ∈ X`, then `β = γ`. -/
theorem hom_eq_of_eq_on_freeMainFunc_basis {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) {A B : P.FullSubcategory}
    {X : Set A.obj} (hX : IsFreeBasis V A.obj X) {β γ : Φ.functor.obj A ⟶ B}
    (h : ∀ x ∈ X, β.hom.hom (freeMainFunc hP hA₀ Φ A x) =
      γ.hom.hom (freeMainFunc hP hA₀ Φ A x)) : β = γ := by
  let h1Q := hasRepFunctor_of_monogenic (P := P) hA₀
  let _ : Epi (freeMainEpi hP x₀ Φ) := epi_freeMainEpi hP hA₀ Φ
  have hcomp : eqToHom (isoCat_inv_functor_obj Φ A).symm ≫ Φ.inverse.map β =
      eqToHom (isoCat_inv_functor_obj Φ A).symm ≫ Φ.inverse.map γ := by
    apply ObjectProperty.hom_ext P
    refine hX.hom_ext fun x hx ↦ ?_
    have h1 : freeMainEpi hP x₀ Φ ≫ Φ.functor.map (alphaMor h1Q x) ≫ β =
        freeMainEpi hP x₀ Φ ≫ Φ.functor.map (alphaMor h1Q x) ≫ γ := by
      have hL : ((forgetObjFunctor P).map (freeMainEpi hP x₀ Φ ≫
          Φ.functor.map (alphaMor h1Q x) ≫ β)) x₀ =
          β.hom.hom (freeMainFunc hP hA₀ Φ A x) := rfl
      have hR : ((forgetObjFunctor P).map (freeMainEpi hP x₀ Φ ≫
          Φ.functor.map (alphaMor h1Q x) ≫ γ)) x₀ =
          γ.hom.hom (freeMainFunc hP hA₀ Φ A x) := rfl
      have heq := (hL.trans (h x hx)).trans hR.symm
      exact (alphaMor_unique (Q := forgetObjFunctor P) h1Q heq).trans
        (alphaMor_unique (Q := forgetObjFunctor P) h1Q rfl).symm
    have h2 : Φ.functor.map (alphaMor h1Q x) ≫ β = Φ.functor.map (alphaMor h1Q x) ≫ γ := by
      rw [← Category.assoc, ← Category.assoc] at h1
      exact (cancel_epi (freeMainEpi hP x₀ Φ)).mp h1
    have h3 : Φ.inverse.map (Φ.functor.map (alphaMor h1Q x) ≫ β) =
        Φ.inverse.map (Φ.functor.map (alphaMor h1Q x) ≫ γ) := congr_arg Φ.inverse.map h2
    rw [Φ.inverse.map_comp, Φ.inverse.map_comp] at h3
    have hinv : Φ.inverse.map (Φ.functor.map (alphaMor h1Q x)) =
        eqToHom (isoCat_inv_functor_obj Φ A₀) ≫ alphaMor h1Q x ≫
          eqToHom (isoCat_inv_functor_obj Φ A).symm := by
      simpa [isoCat_inv_functor_obj] using (Functor.congr_hom Φ.unit_eq.symm (alphaMor h1Q x))
    simp only [hinv, Category.assoc] at h3
    have h4 := (cancel_epi (eqToHom (isoCat_inv_functor_obj Φ A₀))).mp h3
    have h5 := Quasivariety.ModelCat.congr_hom (P.ι.congr_map h4) x₀
    change (eqToHom (isoCat_inv_functor_obj Φ A).symm ≫ Φ.inverse.map β).hom.hom
        ((alphaMor h1Q x).hom.hom x₀) =
      (eqToHom (isoCat_inv_functor_obj Φ A).symm ≫ Φ.inverse.map γ).hom.hom
        ((alphaMor h1Q x).hom.hom x₀) at h5
    have hx' : (alphaMor h1Q x).hom.hom x₀ = x := alphaMor_apply (Q := forgetObjFunctor P) h1Q x
    rwa [hx'] at h5
  have heq : Φ.inverse.map β = Φ.inverse.map γ :=
    (cancel_epi (eqToHom (isoCat_inv_functor_obj Φ A).symm)).mp hcomp
  exact Φ.symm.isIso_functor.faithful.map_injective heq

/-- Explicit single-variable term `t^Φ` in `A₀.obj` obtained by transporting
`freeMainFunc hP hA₀ Φ (Φ.inverse.obj A₀) x` into `A₀` for a basis element `x` of `Φ⁻¹(A₀)`. -/
noncomputable def freeMainImageTerm {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) : A₀.obj :=
  let x := (freeMainEpi₀_basis_spec hP hA₀ Φ).choose_spec.2.1.some
  (eqToHom (Functor.congr_obj Φ.counit_eq A₀)).hom.hom
    (freeMainFunc hP hA₀ Φ (Φ.inverse.obj A₀) x)

/-- Whenever `Φ.inverse.obj A₀ ≅ A₀`, `freeMainImageTerm hP hA₀ Φ` equals the generator `x₀`. -/
theorem freeMainImageTerm_of_iso {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (hiso : Nonempty (Φ.inverse.obj A₀ ≅ A₀)) :
    freeMainImageTerm hP hA₀ Φ = x₀ := by
  let h1Q := hasRepFunctor_of_monogenic (P := P) hA₀
  let B := Φ.inverse.obj A₀
  let spec := (freeMainEpi₀_basis_spec hP hA₀ Φ).choose_spec
  let x : B.obj := spec.2.1.some
  have hx : x ∈ (freeMainEpi₀_basis_spec hP hA₀ Φ).choose := spec.2.1.some_mem
  have hX := spec.2.2.1
  have hmap := spec.2.2.2
  let _ : IsIso (freeMainEpi₀ hP x₀ Φ) := freeMainEpi₀_isIso_of_iso hP x₀ Φ hiso
  have hinj : Function.Injective (freeMainEpi₀ hP x₀ Φ).hom.hom :=
    (mono_iff_injective h1Q (freeMainEpi₀ hP x₀ Φ)).mp inferInstance
  have hcomp_id : freeMainEpi₀ hP x₀ Φ ≫ alphaMor h1Q x = 𝟙 B := by
    apply ObjectProperty.hom_ext P
    refine hX.hom_ext fun y hy ↦ ?_
    have hyx : y = x := hinj ((hmap y hy).trans (hmap x hx).symm)
    subst hyx
    change (alphaMor h1Q x).hom.hom ((freeMainEpi₀ hP x₀ Φ).hom.hom x) = x
    rw [hmap x hx]
    exact alphaMor_apply (Q := forgetObjFunctor P) h1Q x
  dsimp only [freeMainImageTerm]
  have hmor : (eqToHom (Functor.congr_obj Φ.counit_eq A₀).symm ≫
      Φ.functor.map (freeMainEpi₀ hP x₀ Φ) ≫
      Φ.functor.map (alphaMor h1Q x)) ≫
      eqToHom (Functor.congr_obj Φ.counit_eq A₀) = 𝟙 A₀ := by
    rw [← Φ.functor.map_comp, hcomp_id]
    dsimp only [B]
    simp
  exact Quasivariety.ModelCat.congr_hom (P.ι.congr_map hmor) x₀

/-- For every `A : P.FullSubcategory`, `Set.range (freeMainFunc hP hA₀ Φ A)` equals
`{ (alphaMor h1Q u).hom.hom (freeMainImageTerm hP hA₀ Φ) | u : (Φ.functor.obj A).obj }`. -/
theorem range_freeMainFunc_eq_image_term {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (A : P.FullSubcategory) :
    Set.range (freeMainFunc hP hA₀ Φ A) =
      { y : (Φ.functor.obj A).obj |
        ∃ u : (Φ.functor.obj A).obj,
          (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) u).hom.hom
            (freeMainImageTerm hP hA₀ Φ) = y } := by
  let h1Q := hasRepFunctor_of_monogenic (P := P) hA₀
  let B := Φ.inverse.obj A₀
  let spec := (freeMainEpi₀_basis_spec hP hA₀ Φ).choose_spec
  let x : B.obj := spec.2.1.some
  have hx : x ∈ (freeMainEpi₀_basis_spec hP hA₀ Φ).choose := spec.2.1.some_mem
  have hX := spec.2.2.1
  refine Set.ext fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    let μ : B ⟶ A := ObjectProperty.homMk (hX.extend fun _ ↦ a)
    let ν : A₀ ⟶ Φ.functor.obj A :=
      eqToHom (isoCat_functor_inv_obj Φ A₀).symm ≫ Φ.functor.map μ
    let u : (Φ.functor.obj A).obj := ν.hom.hom x₀
    have hν : alphaMor h1Q u = ν :=
      (alphaMor_unique (Q := forgetObjFunctor P) h1Q (show ((forgetObjFunctor P).map ν) x₀ = u from
        rfl)).symm
    refine ⟨u, ?_⟩
    rw [hν]
    change (Φ.functor.map μ).hom.hom ((eqToHom (isoCat_functor_inv_obj Φ A₀).symm).hom.hom
      ((eqToHom (isoCat_functor_inv_obj Φ A₀)).hom.hom (freeMainFunc hP hA₀ Φ B x))) = _
    have hcomp : eqToHom (isoCat_functor_inv_obj Φ A₀) ≫
        eqToHom (isoCat_functor_inv_obj Φ A₀).symm = 𝟙 (Φ.functor.obj B) := by simp [B]
    have hcancel := Quasivariety.ModelCat.congr_hom (P.ι.congr_map hcomp)
      (freeMainFunc hP hA₀ Φ B x)
    change (eqToHom (isoCat_functor_inv_obj Φ A₀).symm).hom.hom
        ((eqToHom (isoCat_functor_inv_obj Φ A₀)).hom.hom (freeMainFunc hP hA₀ Φ B x)) =
      freeMainFunc hP hA₀ Φ B x at hcancel
    rw [hcancel, freeMainFunc_map]
    exact congrArg (freeMainFunc hP hA₀ Φ A) (hX.extend_mem (fun _ ↦ a) hx)
  · rintro ⟨u, rfl⟩
    let ν := alphaMor h1Q u
    let μ : B ⟶ A :=
      eqToHom (isoCat_inv_functor_obj Φ B).symm ≫
        Φ.inverse.map (eqToHom (isoCat_functor_inv_obj Φ A₀) ≫ ν) ≫
        eqToHom (isoCat_inv_functor_obj Φ A)
    have hmap : Φ.functor.map μ = eqToHom (isoCat_functor_inv_obj Φ A₀) ≫ ν := by
      have hc : Φ.functor.map (Φ.inverse.map (eqToHom (isoCat_functor_inv_obj Φ A₀) ≫ ν)) =
          eqToHom (isoCat_functor_inv_obj Φ (Φ.functor.obj B)) ≫
            (eqToHom (isoCat_functor_inv_obj Φ A₀) ≫ ν) ≫
            eqToHom (isoCat_functor_inv_obj Φ (Φ.functor.obj A)).symm :=
        Functor.congr_hom Φ.counit_eq (eqToHom (isoCat_functor_inv_obj Φ A₀) ≫ ν)
      rw [Φ.functor.map_comp, Φ.functor.map_comp, hc, eqToHom_map, eqToHom_map]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    refine ⟨μ.hom.hom x, ?_⟩
    rw [← freeMainFunc_map hP hA₀ Φ μ x, hmap]
    rfl

/-- There exists a single-variable term `t : A₀.obj` such that for every `A : P.FullSubcategory`,
`Set.range (freeMainFunc hP hA₀ Φ A)` equals
`{ (alphaMor h1Q u).hom.hom t | u : (Φ.functor.obj A).obj }`. -/
theorem exists_term_range_freeMainFunc {x₀ : A₀.obj} (hA₀ : IsFreeBasis V A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    ∃ t : A₀.obj, ∀ A : P.FullSubcategory,
      Set.range (freeMainFunc hP hA₀ Φ A) =
        { y : (Φ.functor.obj A).obj |
          ∃ u : (Φ.functor.obj A).obj,
            (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) u).hom.hom t = y } :=
  ⟨freeMainImageTerm hP hA₀ Φ, range_freeMainFunc_eq_image_term hP hA₀ Φ⟩

end Section4

end Papers.arxiv_2102_03181


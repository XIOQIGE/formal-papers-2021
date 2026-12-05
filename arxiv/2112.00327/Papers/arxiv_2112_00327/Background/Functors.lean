module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# $k$-Functors, Subfunctors, Coordinate Rings, and Closed Subfunctors

This module develops Sections 2.21--2.24 and the subfunctor disjointness/covering predicates
from Section 5 of Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points*
(`arXiv:2112.00327v1`). Zariski/fppf sheaves, sheafification, quotients, and ind-schemes live in
the sibling modules `Papers.arxiv_2112_00327.Background.Sheaves` and
`Papers.arxiv_2112_00327.Background.Quotients`.

## Main declarations

* `CategoryTheory.Subfunctor.IsPointwiseDisjoint`, `CategoryTheory.Subfunctor.IsSheafDisjoint`,
  `CategoryTheory.Subfunctor.CoversOnFields`
* `AlgebraicGeometry.KFunctor`, `AlgebraicGeometry.KGroupFunctor`
* `AlgebraicGeometry.coyonedaAlg`, `AlgebraicGeometry.IsAffineRepresentable`,
  `AlgebraicGeometry.schemePointsFunctor`, `AlgebraicGeometry.IsSchemeRepresentable`
* `AlgebraicGeometry.affinePoint`, `AlgebraicGeometry.affineLine`,
  `AlgebraicGeometry.affineProductSpace`, `AlgebraicGeometry.affineNSpace`,
  `AlgebraicGeometry.affineDirectSumSpace`
* `AlgebraicGeometry.coordinateRing`, `AlgebraicGeometry.coordinateRingAdjEquiv`,
  `AlgebraicGeometry.pushoutAlg`, `AlgebraicGeometry.isAffineRepresentable_pullback`
* `AlgebraicGeometry.basicOpenSubfunctor`, `AlgebraicGeometry.zeroLocusSubfunctor`,
  `AlgebraicGeometry.IsOpenSubfunctor`, `AlgebraicGeometry.IsClosedSubfunctor`,
  `AlgebraicGeometry.vanishingSubfunctor`, `AlgebraicGeometry.subfunctorClosure`,
  `AlgebraicGeometry.vanishingIdeal`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open scoped _root_.TensorProduct

namespace CategoryTheory.Subfunctor

universe u

/-- Two subfunctors are pointwise disjoint if their evaluations are disjoint on every object. -/
def IsPointwiseDisjoint {C : Type*} [Category* C] {X : C ⥤ Type*} (Y Z : Subfunctor X) : Prop :=
  ∀ R : C, Disjoint (Y.obj R) (Z.obj R)

theorem isPointwiseDisjoint_def {C : Type*} [Category* C] {X : C ⥤ Type*} (Y Z : Subfunctor X) :
    IsPointwiseDisjoint Y Z = ∀ R : C, Disjoint (Y.obj R) (Z.obj R) := rfl

@[simp, grind =] theorem isPointwiseDisjoint_iff {C : Type*} [Category* C] {X : C ⥤ Type*}
    {Y Z : Subfunctor X} : IsPointwiseDisjoint Y Z ↔ ∀ R : C, Disjoint (Y.obj R) (Z.obj R) :=
  Iff.rfl

theorem IsPointwiseDisjoint.symm {C : Type*} [Category* C] {X : C ⥤ Type*} {Y Z : Subfunctor X}
    (h : IsPointwiseDisjoint Y Z) : IsPointwiseDisjoint Z Y := fun R ↦ (h R).symm

/-- Two subfunctors of a $k$-functor are sheaf-disjoint if their evaluations are disjoint on every
nontrivial commutative $k$-algebra. -/
def IsSheafDisjoint {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u}
    (Y Z : Subfunctor X) : Prop :=
  ∀ (R : CommAlgCat.{u} k), Nontrivial R → Disjoint (Y.obj R) (Z.obj R)

theorem isSheafDisjoint_def {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u}
    (Y Z : Subfunctor X) :
    IsSheafDisjoint Y Z =
      ∀ (R : CommAlgCat.{u} k), Nontrivial R → Disjoint (Y.obj R) (Z.obj R) := rfl

@[simp, grind =] theorem isSheafDisjoint_iff {k : Type u} [CommRing k]
    {X : CommAlgCat.{u} k ⥤ Type u} {Y Z : Subfunctor X} :
    IsSheafDisjoint Y Z ↔
      ∀ (R : CommAlgCat.{u} k), Nontrivial R → Disjoint (Y.obj R) (Z.obj R) := Iff.rfl

theorem IsSheafDisjoint.symm {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u}
    {Y Z : Subfunctor X} (h : IsSheafDisjoint Y Z) : IsSheafDisjoint Z Y :=
  fun R hR ↦ (h R hR).symm

theorem IsPointwiseDisjoint.isSheafDisjoint {k : Type u} [CommRing k]
    {X : CommAlgCat.{u} k ⥤ Type u} {Y Z : Subfunctor X} (h : IsPointwiseDisjoint Y Z) :
    IsSheafDisjoint Y Z := fun R _ ↦ h R

/-- A family of subfunctors covers $X$ on fields if its union exhausts $X(K)$ on every field
$k$-algebra $K$. -/
def CoversOnFields {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u} {α : Type*}
    (Y : α → Subfunctor X) : Prop :=
  ∀ (K : CommAlgCat.{u} k), IsField (K : Type u) → (⋃ a, (Y a).obj K) = Set.univ

theorem coversOnFields_def {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u} {α : Type*}
    (Y : α → Subfunctor X) :
    CoversOnFields Y =
      ∀ (K : CommAlgCat.{u} k), IsField (K : Type u) → (⋃ a, (Y a).obj K) = Set.univ := rfl

@[simp, grind =] theorem coversOnFields_iff {k : Type u} [CommRing k]
    {X : CommAlgCat.{u} k ⥤ Type u} {α : Type*} {Y : α → Subfunctor X} :
    CoversOnFields Y ↔
      ∀ (K : CommAlgCat.{u} k), IsField (K : Type u) → (⋃ a, (Y a).obj K) = Set.univ := Iff.rfl

theorem CoversOnFields.mono {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u} {α : Type*}
    {Y Z : α → Subfunctor X} (hY : CoversOnFields Y) (hle : ∀ a, Y a ≤ Z a) :
    CoversOnFields Z :=
  fun K hK ↦ Set.eq_univ_of_subset (Set.iUnion_mono fun a ↦ hle a K) (hY K hK)

end CategoryTheory.Subfunctor

namespace CommAlgCat

universe u

variable {k : Type u} [CommRing k]

/-- Finite product $\prod_{i : \mathrm{Fin}\,n} R_i$ of commutative $k$-algebras. -/
def piAlg {n : ℕ} (R : Fin n → CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  CommAlgCat.of k (∀ i : Fin n, R i)

/-- Coordinate projection $\pi_i : \prod_j R_j \longrightarrow R_i$ in `CommAlgCat.{u} k`. -/
def piProj {n : ℕ} (R : Fin n → CommAlgCat.{u} k) (i : Fin n) : piAlg R ⟶ R i :=
  CommAlgCat.ofHom (Pi.evalAlgHom k (fun j ↦ R j) i)

/-- Universal lift $A \longrightarrow \prod_i R_i$ of a family $\varphi_i : A \to R_i$. -/
def piLift {n : ℕ} {A : CommAlgCat.{u} k} {R : Fin n → CommAlgCat.{u} k}
    (φ : ∀ i : Fin n, A ⟶ R i) : A ⟶ piAlg R :=
  CommAlgCat.ofHom (AlgHom.pi fun i ↦ (φ i).hom)

/-- Componentwise product morphism $\prod_i A_i \longrightarrow \prod_i B_i$. -/
def piMap {n : ℕ} {A B : Fin n → CommAlgCat.{u} k} (φ : ∀ i : Fin n, A i ⟶ B i) :
    piAlg A ⟶ piAlg B :=
  piLift fun i ↦ piProj A i ≫ φ i

@[simp, grind =] theorem piProj_apply {n : ℕ} (R : Fin n → CommAlgCat.{u} k) (i : Fin n)
    (x : ∀ j : Fin n, R j) : (piProj R i).hom x = x i := rfl

@[simp, grind =] theorem piLift_apply {n : ℕ} {A : CommAlgCat.{u} k} {R : Fin n → CommAlgCat.{u} k}
    (φ : ∀ i : Fin n, A ⟶ R i) (a : A) (i : Fin n) : (piLift φ).hom a i = (φ i).hom a := rfl

@[reassoc (attr := simp)] theorem piLift_piProj {n : ℕ} {A : CommAlgCat.{u} k}
    {R : Fin n → CommAlgCat.{u} k} (φ : ∀ i : Fin n, A ⟶ R i) (i : Fin n) :
    piLift φ ≫ piProj R i = φ i := by ext; rfl

@[reassoc (attr := simp)] theorem piMap_piProj {n : ℕ} {A B : Fin n → CommAlgCat.{u} k}
    (φ : ∀ i : Fin n, A i ⟶ B i) (i : Fin n) :
    piMap φ ≫ piProj B i = piProj A i ≫ φ i := by ext; rfl

theorem piAlg_hom_ext {n : ℕ} {A : CommAlgCat.{u} k} {R : Fin n → CommAlgCat.{u} k}
    {f g : A ⟶ piAlg R} (h : ∀ i : Fin n, f ≫ piProj R i = g ≫ piProj R i) : f = g := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun a ↦ funext fun i ↦ ?_)
  exact congrArg (fun ψ : A ⟶ R i ↦ ψ.hom a) (h i)

@[simp] theorem piLift_piProj_self {n : ℕ} (R : Fin n → CommAlgCat.{u} k) :
    piLift (piProj R) = 𝟙 (piAlg R) := piAlg_hom_ext fun i ↦ by simp

end CommAlgCat

namespace AlgebraicGeometry

universe u

section BasicFunctors

/-- A $k$-functor is a covariant functor from commutative $k$-algebras to sets. -/
abbrev KFunctor (k : Type u) [CommRing k] : Type (u + 1) := CommAlgCat.{u} k ⥤ Type u

/-- A $k$-group functor is a covariant functor from commutative $k$-algebras to groups. -/
abbrev KGroupFunctor (k : Type u) [CommRing k] : Type (u + 1) := CommAlgCat.{u} k ⥤ GrpCat.{u}

variable {k : Type u} [CommRing k]

/-- The underlying $k$-functor of a $k$-group functor. -/
abbrev KGroupFunctor.toKFunctor (G : KGroupFunctor k) : KFunctor k := G ⋙ forget GrpCat.{u}

/-- The Yoneda $k$-functor $h^R : A \mapsto \mathrm{Hom}_k(R, A)$. -/
def coyonedaAlg (R : CommAlgCat.{u} k) : KFunctor k := coyoneda.obj (op R)

theorem coyonedaAlg_def (R : CommAlgCat.{u} k) : coyonedaAlg R = coyoneda.obj (op R) := rfl

@[grind =] theorem coyonedaAlg_obj (R A : CommAlgCat.{u} k) :
    (coyonedaAlg R).obj A = (R ⟶ A) := rfl

@[simp, grind =] theorem coyonedaAlg_map {R A B : CommAlgCat.{u} k} (φ : A ⟶ B) (ψ : R ⟶ A) :
    (coyonedaAlg R).map φ ψ = ψ ≫ φ := rfl

/-- Contravariant functoriality $h^S \longrightarrow h^R$ of `coyonedaAlg` along $f : R \to S$. -/
def coyonedaAlgMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) : coyonedaAlg S ⟶ coyonedaAlg R :=
  coyoneda.map f.op

theorem coyonedaAlgMap_def {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    coyonedaAlgMap f = coyoneda.map f.op := rfl

@[simp, grind =] theorem coyonedaAlgMap_app_apply {R S A : CommAlgCat.{u} k} (f : R ⟶ S)
    (ψ : S ⟶ A) : (coyonedaAlgMap f).app A ψ = f ≫ ψ := rfl

@[simp] theorem coyonedaAlgMap_id (R : CommAlgCat.{u} k) :
    coyonedaAlgMap (𝟙 R) = 𝟙 (coyonedaAlg R) := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ ?_)
  exact Category.id_comp ψ

@[simp] theorem coyonedaAlgMap_comp {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    coyonedaAlgMap (f ≫ g) = coyonedaAlgMap g ≫ coyonedaAlgMap f := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ ?_)
  exact Category.assoc f g ψ

/-- An algebra isomorphism $R \cong S$ induces a natural isomorphism $h^S \cong h^R$. -/
def coyonedaAlgIsoOfIso {R S : CommAlgCat.{u} k} (e : R ≅ S) :
    coyonedaAlg S ≅ coyonedaAlg R where
  hom := coyonedaAlgMap e.hom
  inv := coyonedaAlgMap e.inv
  hom_inv_id := by simp [← coyonedaAlgMap_comp]
  inv_hom_id := by simp [← coyonedaAlgMap_comp]

/-- The Yoneda bijection $\mathrm{Hom}(h^R, X) \simeq X(R)$ for any $k$-functor $X$. -/
def coyonedaAlgEquiv (R : CommAlgCat.{u} k) (X : KFunctor k) : (coyonedaAlg R ⟶ X) ≃ X.obj R :=
  coyonedaEquiv

theorem coyonedaAlgEquiv_def (R : CommAlgCat.{u} k) (X : KFunctor k) :
    coyonedaAlgEquiv R X = coyonedaEquiv := rfl

@[simp, grind =] theorem coyonedaAlgEquiv_apply {R : CommAlgCat.{u} k} {X : KFunctor k}
    (η : coyonedaAlg R ⟶ X) : coyonedaAlgEquiv R X η = η.app R (𝟙 R) := rfl

@[simp, grind =] theorem coyonedaAlgEquiv_symm_app_apply {R : CommAlgCat.{u} k} {X : KFunctor k}
    (x : X.obj R) (A : CommAlgCat.{u} k) (φ : R ⟶ A) :
    ((coyonedaAlgEquiv R X).symm x).app A φ = X.map φ x := rfl

theorem coyonedaAlg_natTrans_app {R : CommAlgCat.{u} k} {X : KFunctor k}
    (η : coyonedaAlg R ⟶ X) (A : CommAlgCat.{u} k) (φ : R ⟶ A) :
    η.app A φ = X.map φ (η.app R (𝟙 R)) :=
  (congrArg (fun f : coyonedaAlg R ⟶ X ↦ f.app A φ)
    ((coyonedaAlgEquiv R X).symm_apply_apply η)).symm

/-- A $k$-functor is affinely representable if it is isomorphic to $h^R$ for some $R$. -/
def IsAffineRepresentable (X : KFunctor k) : Prop :=
  ∃ R : CommAlgCat.{u} k, Nonempty (coyonedaAlg R ≅ X)

theorem isAffineRepresentable_def (X : KFunctor k) :
    IsAffineRepresentable X = ∃ R : CommAlgCat.{u} k, Nonempty (coyonedaAlg R ≅ X) := rfl

@[simp, grind =] theorem isAffineRepresentable_iff {X : KFunctor k} :
    IsAffineRepresentable X ↔ ∃ R : CommAlgCat.{u} k, Nonempty (coyonedaAlg R ≅ X) := Iff.rfl

theorem isAffineRepresentable_coyonedaAlg (R : CommAlgCat.{u} k) :
    IsAffineRepresentable (coyonedaAlg R) := ⟨R, ⟨Iso.refl _⟩⟩

theorem IsAffineRepresentable.of_iso {X Y : KFunctor k} (hX : IsAffineRepresentable X)
    (e : X ≅ Y) : IsAffineRepresentable Y :=
  let ⟨R, ⟨eR⟩⟩ := hX; ⟨R, ⟨eR ≪≫ e⟩⟩

/-- A $k$-group functor is affinely representable if its underlying $k$-functor is. -/
def KGroupFunctor.IsAffineRepresentable (G : KGroupFunctor k) : Prop :=
  AlgebraicGeometry.IsAffineRepresentable G.toKFunctor

@[simp, grind =] theorem KGroupFunctor.isAffineRepresentable_iff {G : KGroupFunctor k} :
    G.IsAffineRepresentable ↔ AlgebraicGeometry.IsAffineRepresentable G.toKFunctor := Iff.rfl

/-- The functor of points $A \mapsto \mathrm{Hom}_{\mathrm{Sch}/k}(\mathrm{Spec}\,A, Y)$ of a
$k$-scheme $Y$. -/
noncomputable def schemePointsFunctor (Y : Over (Spec (CommRingCat.of k))) : KFunctor k where
  obj A := ((algSpec (CommRingCat.of k)).obj (op A) ⟶ Y)
  map φ := ↾fun g ↦ (algSpec (CommRingCat.of k)).map φ.op ≫ g
  map_id A := ConcreteCategory.hom_ext _ _ fun g ↦ by
    change (algSpec (CommRingCat.of k)).map (𝟙 (op A)) ≫ g = g
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun g ↦ by
    change (algSpec (CommRingCat.of k)).map (ψ.op ≫ φ.op) ≫ g =
      (algSpec (CommRingCat.of k)).map ψ.op ≫ (algSpec (CommRingCat.of k)).map φ.op ≫ g
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

@[grind =] theorem schemePointsFunctor_obj (Y : Over (Spec (CommRingCat.of k)))
    (A : CommAlgCat.{u} k) :
    (schemePointsFunctor Y).obj A = ((algSpec (CommRingCat.of k)).obj (op A) ⟶ Y) := rfl

@[simp, grind =] theorem schemePointsFunctor_map (Y : Over (Spec (CommRingCat.of k)))
    {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (g : (algSpec (CommRingCat.of k)).obj (op A) ⟶ Y) :
    (schemePointsFunctor Y).map φ g = (algSpec (CommRingCat.of k)).map φ.op ≫ g := rfl

/-- A $k$-functor is representable by schemes if it is naturally isomorphic to the functor of
points of some scheme over $\mathrm{Spec}\,k$. -/
def IsSchemeRepresentable (X : KFunctor k) : Prop :=
  ∃ Y : Over (Spec (CommRingCat.of k)), Nonempty (schemePointsFunctor Y ≅ X)

theorem isSchemeRepresentable_def (X : KFunctor k) :
    IsSchemeRepresentable X =
      ∃ Y : Over (Spec (CommRingCat.of k)), Nonempty (schemePointsFunctor Y ≅ X) := rfl

@[simp, grind =] theorem isSchemeRepresentable_iff {X : KFunctor k} :
    IsSchemeRepresentable X ↔
      ∃ Y : Over (Spec (CommRingCat.of k)), Nonempty (schemePointsFunctor Y ≅ X) := Iff.rfl

theorem isSchemeRepresentable_schemePointsFunctor (Y : Over (Spec (CommRingCat.of k))) :
    IsSchemeRepresentable (schemePointsFunctor Y) := ⟨Y, ⟨Iso.refl _⟩⟩

theorem IsSchemeRepresentable.of_iso {X Y : KFunctor k} (hX : IsSchemeRepresentable X)
    (e : X ≅ Y) : IsSchemeRepresentable Y :=
  let ⟨S, ⟨eS⟩⟩ := hX; ⟨S, ⟨eS ≪≫ e⟩⟩

/-- Full faithfulness of `algSpec` identifies $h^R$ with the functor of points of
$\mathrm{Spec}\,R$ over $\mathrm{Spec}\,k$. -/
noncomputable def coyonedaAlgIsoSchemePointsFunctor (R : CommAlgCat.{u} k) :
    coyonedaAlg R ≅ schemePointsFunctor ((algSpec (CommRingCat.of k)).obj (op R)) :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso <|
      ((Equiv.mk (fun (f : R ⟶ A) ↦ f.op) (fun (g : op A ⟶ op R) ↦ g.unop)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        ((algSpec.fullyFaithful (R := CommRingCat.of k)).homEquiv (X := op A) (Y := op R))))
    (fun {_ _} φ ↦ ConcreteCategory.hom_ext _ _ fun (ψ : R ⟶ _) ↦ by
      have hcomp : (ψ ≫ φ).op = φ.op ≫ ψ.op := rfl
      change (algSpec (CommRingCat.of k)).map (ψ ≫ φ).op =
        (algSpec (CommRingCat.of k)).map φ.op ≫ (algSpec (CommRingCat.of k)).map ψ.op
      rw [hcomp, CategoryTheory.Functor.map_comp])

/-- Every affinely representable $k$-functor is representable by schemes over $\mathrm{Spec}\,k$. -/
theorem IsAffineRepresentable.isSchemeRepresentable {X : KFunctor k}
    (hX : IsAffineRepresentable X) : IsSchemeRepresentable X :=
  let ⟨R, ⟨e⟩⟩ := hX
  ⟨(algSpec (CommRingCat.of k)).obj (op R), ⟨(coyonedaAlgIsoSchemePointsFunctor R).symm ≪≫ e⟩⟩

end BasicFunctors

section Examples

variable (k : Type u) [CommRing k]

/-- Affine $0$-space $\mathbb{A}^0_k : R \mapsto \mathrm{PUnit}$. -/
def affinePoint : KFunctor k where
  obj _ := PUnit.{u + 1}
  map _ := ↾fun _ ↦ PUnit.unit

@[grind =] theorem affinePoint_obj (R : CommAlgCat.{u} k) :
    (affinePoint k).obj R = PUnit.{u + 1} := rfl

/-- $\mathbb{A}^0_k$ is terminal in the category of $k$-functors. -/
def isTerminalAffinePoint : IsTerminal (affinePoint k) :=
  IsTerminal.ofUniqueHom (fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }) (fun _ _ ↦ by ext; rfl)

/-- Natural isomorphism $h^k \cong \mathbb{A}^0_k$. -/
def coyonedaAlgIsoAffinePoint : coyonedaAlg (CommAlgCat.of k k) ≅ affinePoint k :=
  NatIso.ofComponents
    (fun A ↦
      { hom := ↾fun _ ↦ PUnit.unit
        inv := ↾fun _ ↦ CommAlgCat.ofHom (Algebra.ofId k A)
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun (φ : CommAlgCat.of k k ⟶ A) ↦
          CommAlgCat.hom_ext (AlgHom.ext fun (c : k) ↦ by
            change (Algebra.ofId k (A : Type u)) c = φ.hom c
            rw [Algebra.ofId_apply]
            exact (φ.hom.commutes c).symm)
        inv_hom_id := rfl })
    (fun _ ↦ rfl)

theorem isAffineRepresentable_affinePoint : IsAffineRepresentable (affinePoint k) :=
  ⟨CommAlgCat.of k k, ⟨coyonedaAlgIsoAffinePoint k⟩⟩

/-- The affine line $\mathbb{A}^1_k : R \mapsto R$, i.e., the forgetful $k$-functor. -/
def affineLine : KFunctor k := forget (CommAlgCat.{u} k)

theorem affineLine_def : affineLine k = forget (CommAlgCat.{u} k) := rfl

@[grind =] theorem affineLine_obj (R : CommAlgCat.{u} k) : (affineLine k).obj R = R := rfl

@[simp, grind =] theorem affineLine_map {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (r : R) :
    (affineLine k).map φ r = φ.hom r := rfl

/-- Natural isomorphism $h^{k[X]} \cong \mathbb{A}^1_k$ sending $\psi \mapsto \psi(X)$. -/
noncomputable def coyonedaAlgIsoAffineLine :
    coyonedaAlg (CommAlgCat.of k (Polynomial k)) ≅ affineLine k :=
  NatIso.ofComponents
    (fun R ↦ Equiv.toIso
      { toFun := fun ψ ↦ ψ.hom Polynomial.X
        invFun := fun r ↦ CommAlgCat.ofHom (Polynomial.aeval (R := k) (A := (R : Type u)) r)
        left_inv := fun _ ↦ CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))
        right_inv := fun (r : (R : Type u)) ↦ Polynomial.aeval_X r })
    (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

theorem isAffineRepresentable_affineLine : IsAffineRepresentable (affineLine k) :=
  ⟨CommAlgCat.of k (Polynomial k), ⟨coyonedaAlgIsoAffineLine k⟩⟩

/-- Product affine space $R \mapsto (I \to R)$ indexed by $I : \mathrm{Type}\,u$. -/
def affineProductSpace (I : Type u) : KFunctor k where
  obj R := I → R
  map φ := ↾fun v i ↦ φ.hom (v i)

@[grind =] theorem affineProductSpace_obj (I : Type u) (R : CommAlgCat.{u} k) :
    (affineProductSpace k I).obj R = (I → R) := rfl

@[simp, grind =] theorem affineProductSpace_map_apply (I : Type u) {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (v : I → R) (i : I) : (affineProductSpace k I).map φ v i = φ.hom (v i) := rfl

/-- Natural isomorphism $h^{k[x_i \mid i \in I]} \cong (R \mapsto R^I)$. -/
noncomputable def coyonedaAlgIsoAffineProductSpace (I : Type u) :
    coyonedaAlg (CommAlgCat.of k (MvPolynomial I k)) ≅ affineProductSpace k I :=
  NatIso.ofComponents
    (fun R ↦ Equiv.toIso
      { toFun := fun ψ i ↦ ψ.hom (MvPolynomial.X i)
        invFun := fun v ↦ CommAlgCat.ofHom (MvPolynomial.aeval v)
        left_inv := fun _ ↦ CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun _ ↦ by simp)
        right_inv := fun v ↦ funext fun i ↦ MvPolynomial.aeval_X v i })
    (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl)

theorem isAffineRepresentable_affineProductSpace (I : Type u) :
    IsAffineRepresentable (affineProductSpace k I) :=
  ⟨CommAlgCat.of k (MvPolynomial I k), ⟨coyonedaAlgIsoAffineProductSpace k I⟩⟩

/-- Affine $n$-space $\mathbb{A}^n_k : R \mapsto (\mathrm{Fin}\,n \to R)$. -/
def affineNSpace (n : ℕ) : KFunctor k where
  obj R := Fin n → R
  map φ := ↾fun v i ↦ φ.hom (v i)

@[grind =] theorem affineNSpace_obj (n : ℕ) (R : CommAlgCat.{u} k) :
    (affineNSpace k n).obj R = (Fin n → R) := rfl

@[simp, grind =] theorem affineNSpace_map_apply (n : ℕ) {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (v : Fin n → R) (i : Fin n) : (affineNSpace k n).map φ v i = φ.hom (v i) := rfl

/-- Natural isomorphism $h^{k[x_1, \dots, x_n]} \cong \mathbb{A}^n_k$. -/
noncomputable def coyonedaAlgIsoAffineNSpace (n : ℕ) :
    coyonedaAlg (CommAlgCat.of k (MvPolynomial (Fin n) k)) ≅ affineNSpace k n :=
  NatIso.ofComponents
    (fun R ↦ Equiv.toIso
      { toFun := fun ψ i ↦ ψ.hom (MvPolynomial.X i)
        invFun := fun v ↦ CommAlgCat.ofHom (MvPolynomial.aeval v)
        left_inv := fun _ ↦ CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun _ ↦ by simp)
        right_inv := fun v ↦ funext fun i ↦ MvPolynomial.aeval_X v i })
    (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl)

theorem isAffineRepresentable_affineNSpace (n : ℕ) :
    IsAffineRepresentable (affineNSpace k n) :=
  ⟨CommAlgCat.of k (MvPolynomial (Fin n) k), ⟨coyonedaAlgIsoAffineNSpace k n⟩⟩

/-- Direct-sum affine $I$-space $\mathbb{A}^I_k : R \mapsto R^{\oplus I} = (I \to_0 R)$. -/
noncomputable def affineDirectSumSpace (I : Type u) : KFunctor k where
  obj R := I →₀ R
  map φ := ↾fun v ↦ Finsupp.mapRange φ.hom (map_zero φ.hom) v
  map_id _ := by ext v i; simp
  map_comp _ _ := by ext v i; simp

@[grind =] theorem affineDirectSumSpace_obj (I : Type u) (R : CommAlgCat.{u} k) :
    (affineDirectSumSpace k I).obj R = (I →₀ R) := rfl

@[simp, grind =] theorem affineDirectSumSpace_map_apply (I : Type u) {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (v : I →₀ R) :
    (affineDirectSumSpace k I).map φ v = Finsupp.mapRange φ.hom (map_zero φ.hom) v := rfl

/-- When $I$ is infinite and $k$ is nontrivial, $\mathbb{A}^I_k$ is not affinely representable. -/
theorem not_isAffineRepresentable_affineDirectSumSpace (I : Type u) [Infinite I] [Nontrivial k] :
    ¬ IsAffineRepresentable (affineDirectSumSpace k I) := by
  rintro ⟨R, ⟨e⟩⟩
  let v₀ : I →₀ R := e.hom.app R (𝟙 R)
  obtain ⟨i₀, hi₀⟩ := Infinite.exists_notMem_finset v₀.support
  have hv₀ : v₀ i₀ = 0 := Finsupp.notMem_support_iff.mp hi₀
  classical
  let w : I →₀ (CommAlgCat.of k k) := Finsupp.single i₀ 1
  let φ : R ⟶ CommAlgCat.of k k := e.inv.app (CommAlgCat.of k k) w
  have hw : e.hom.app (CommAlgCat.of k k) φ = w :=
    congrFun (congrArg (fun η ↦ η.app (CommAlgCat.of k k)) e.inv_hom_id) w
  have hnat : e.hom.app (CommAlgCat.of k k) φ =
      (affineDirectSumSpace k I).map φ v₀ :=
    coyonedaAlg_natTrans_app e.hom (CommAlgCat.of k k) φ
  have h0 : w = (affineDirectSumSpace k I).map φ v₀ := hw.symm.trans hnat
  have eval_eq : w i₀ = (Finsupp.mapRange φ.hom (map_zero φ.hom) v₀) i₀ :=
    congrArg (fun f : I →₀ k ↦ f i₀) h0
  rw [Finsupp.mapRange_apply, hv₀, map_zero] at eval_eq
  simp only [w, Finsupp.single_eq_same] at eval_eq
  exact one_ne_zero eval_eq

end Examples

section CoordinateRingAndPullbacks

variable {k : Type u} [CommRing k]

/-- The coordinate $k$-algebra $\mathscr{O}(X) = \mathrm{Hom}(X, \mathbb{A}^1_k)$ of a
$k$-functor $X$. -/
def coordinateRing (X : KFunctor k) : Type (u + 1) := X ⟶ affineLine k

theorem coordinateRing_def (X : KFunctor k) : coordinateRing X = (X ⟶ affineLine k) := rfl

/-- Evaluate $f \in \mathscr{O}(X)$ on $x \in X(R)$. -/
def coordinateRing.eval {X : KFunctor k} (f : coordinateRing X) (R : CommAlgCat.{u} k)
    (x : X.obj R) : R := NatTrans.app f R x

/-- View a natural transformation $X \longrightarrow \mathbb{A}^1_k$ in `coordinateRing X`. -/
def coordinateRing.ofNatTrans {X : KFunctor k} (η : X ⟶ affineLine k) : coordinateRing X := η

/-- Underlying natural transformation $X \longrightarrow \mathbb{A}^1_k$ of $f \in
\mathscr{O}(X)$. -/
def coordinateRing.toNatTrans {X : KFunctor k} (f : coordinateRing X) : X ⟶ affineLine k := f

@[simp, grind =] theorem coordinateRing.eval_ofNatTrans {X : KFunctor k} (η : X ⟶ affineLine k)
    (R : CommAlgCat.{u} k) (x : X.obj R) : (coordinateRing.ofNatTrans η).eval R x = η.app R x :=
  rfl

@[simp, grind =] theorem coordinateRing.toNatTrans_app {X : KFunctor k} (f : coordinateRing X)
    (R : CommAlgCat.{u} k) (x : X.obj R) : f.toNatTrans.app R x = f.eval R x := rfl

@[ext] theorem coordinateRing.ext {X : KFunctor k} {f g : coordinateRing X}
    (h : ∀ (R : CommAlgCat.{u} k) (x : X.obj R), f.eval R x = g.eval R x) : f = g := by
  change f.toNatTrans = g.toNatTrans; ext R x; exact h R x

theorem coordinateRing.naturality {X : KFunctor k} (f : coordinateRing X) {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (x : X.obj R) : f.eval S (X.map φ x) = φ.hom (f.eval R x) :=
  NatTrans.naturality_apply f.toNatTrans φ x

/-- The $k$-subalgebra of $\prod_R (X(R) \to R)$ consisting of families compatible with every
$k$-algebra homomorphism $\varphi : R \to S$. -/
def naturalFamilySubalgebra (X : KFunctor k) :
    Subalgebra k (∀ R : CommAlgCat.{u} k, X.obj R → R) where
  carrier := { f | ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (x : X.obj R),
    f S (X.map φ x) = φ.hom (f R x) }
  mul_mem' {a b} ha hb R S φ x := by
    change a S (X.map φ x) * b S (X.map φ x) = φ.hom (a R x * b R x)
    rw [ha φ x, hb φ x, map_mul]
  one_mem' {R S} φ _ := (map_one φ.hom).symm
  add_mem' {a b} ha hb R S φ x := by
    change a S (X.map φ x) + b S (X.map φ x) = φ.hom (a R x + b R x)
    rw [ha φ x, hb φ x, map_add]
  zero_mem' {R S} φ _ := (map_zero φ.hom).symm
  algebraMap_mem' c {R S} φ _ := (φ.hom.commutes c).symm

/-- Equivalence between `coordinateRing X` and `naturalFamilySubalgebra X` induced by evaluation. -/
def coordinateRingEquivSubalgebra (X : KFunctor k) :
    coordinateRing X ≃ naturalFamilySubalgebra X where
  toFun f := ⟨fun R x ↦ f.eval R x, fun φ x ↦ f.naturality φ x⟩
  invFun g := .ofNatTrans
    { app := fun R ↦ ↾fun x ↦ g.1 R x
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ g.2 φ x }
  left_inv _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  right_inv _ := Subtype.ext rfl

instance instCommRingCoordinateRing (X : KFunctor k) : CommRing (coordinateRing X) :=
  (coordinateRingEquivSubalgebra X).commRing

instance instAlgebraCoordinateRing (X : KFunctor k) : Algebra k (coordinateRing X) :=
  (coordinateRingEquivSubalgebra X).algebra k

@[simp, grind =] theorem coordinateRing.eval_zero {X : KFunctor k} (R : CommAlgCat.{u} k)
    (x : X.obj R) : (0 : coordinateRing X).eval R x = 0 := rfl
@[simp, grind =] theorem coordinateRing.eval_one {X : KFunctor k} (R : CommAlgCat.{u} k)
    (x : X.obj R) : (1 : coordinateRing X).eval R x = 1 := rfl
@[simp, grind =] theorem coordinateRing.eval_add {X : KFunctor k} (f g : coordinateRing X)
    (R : CommAlgCat.{u} k) (x : X.obj R) : (f + g).eval R x = f.eval R x + g.eval R x := rfl
@[simp, grind =] theorem coordinateRing.eval_mul {X : KFunctor k} (f g : coordinateRing X)
    (R : CommAlgCat.{u} k) (x : X.obj R) : (f * g).eval R x = f.eval R x * g.eval R x := rfl
@[simp, grind =] theorem coordinateRing.eval_neg {X : KFunctor k} (f : coordinateRing X)
    (R : CommAlgCat.{u} k) (x : X.obj R) : (-f).eval R x = -f.eval R x := rfl
@[simp, grind =] theorem coordinateRing.eval_sub {X : KFunctor k} (f g : coordinateRing X)
    (R : CommAlgCat.{u} k) (x : X.obj R) : (f - g).eval R x = f.eval R x - g.eval R x := rfl
@[simp, grind =] theorem coordinateRing.eval_algebraMap {X : KFunctor k} (a : k)
    (R : CommAlgCat.{u} k) (x : X.obj R) :
    (algebraMap k (coordinateRing X) a).eval R x = algebraMap k R a := rfl

/-- Contravariant functoriality $\mathscr{O}(Y) \to_k \mathscr{O}(X)$ along $\rho : X \to Y$. -/
def coordinateRingMap {X Y : KFunctor k} (ρ : X ⟶ Y) :
    coordinateRing Y →ₐ[k] coordinateRing X where
  toFun f := .ofNatTrans (ρ ≫ f.toNatTrans)
  map_one' := coordinateRing.ext fun _ _ ↦ rfl
  map_mul' _ _ := coordinateRing.ext fun _ _ ↦ rfl
  map_zero' := coordinateRing.ext fun _ _ ↦ rfl
  map_add' _ _ := coordinateRing.ext fun _ _ ↦ rfl
  commutes' _ := coordinateRing.ext fun _ _ ↦ rfl

@[simp, grind =] theorem coordinateRingMap_eval {X Y : KFunctor k} (ρ : X ⟶ Y)
    (f : coordinateRing Y) (R : CommAlgCat.{u} k) (x : X.obj R) :
    (coordinateRingMap ρ f).eval R x = f.eval R (ρ.app R x) := rfl

@[simp] theorem coordinateRingMap_id (X : KFunctor k) :
    coordinateRingMap (𝟙 X) = AlgHom.id k (coordinateRing X) :=
  AlgHom.ext fun _ ↦ coordinateRing.ext fun _ _ ↦ rfl

@[simp] theorem coordinateRingMap_comp {X Y Z : KFunctor k} (ρ : X ⟶ Y) (η : Y ⟶ Z) :
    coordinateRingMap (ρ ≫ η) = (coordinateRingMap ρ).comp (coordinateRingMap η) :=
  AlgHom.ext fun _ ↦ coordinateRing.ext fun _ _ ↦ rfl

/-- Adjunction bijection $\mathrm{Hom}(X, h^A) \simeq \mathrm{Hom}_{k\text{-}\mathrm{Alg}}(A,
\mathscr{O}(X))$ between the coordinate ring functor and the Yoneda embedding. -/
def coordinateRingAdjEquiv (X : KFunctor k) (A : CommAlgCat.{u} k) :
    (X ⟶ coyonedaAlg A) ≃ (A →ₐ[k] coordinateRing X) where
  toFun η :=
    { toFun := fun a ↦ .ofNatTrans
        { app := fun R ↦ ↾fun x ↦ (η.app R x).hom a
          naturality := fun _ S φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
            congrArg (fun ψ : A ⟶ S ↦ ψ.hom a) (NatTrans.naturality_apply η φ x) }
      map_one' := coordinateRing.ext fun R x ↦ map_one (η.app R x).hom
      map_mul' := fun a b ↦ coordinateRing.ext fun R x ↦ map_mul (η.app R x).hom a b
      map_zero' := coordinateRing.ext fun R x ↦ map_zero (η.app R x).hom
      map_add' := fun a b ↦ coordinateRing.ext fun R x ↦ map_add (η.app R x).hom a b
      commutes' := fun c ↦ coordinateRing.ext fun R x ↦ (η.app R x).hom.commutes c }
  invFun ψ :=
    { app := fun R ↦ ↾fun x ↦ CommAlgCat.ofHom
        { toFun := fun a ↦ (ψ a).eval R x
          map_one' := by simp
          map_mul' := fun _ _ ↦ by simp
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp
          commutes' := fun _ ↦ by simp }
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ CommAlgCat.hom_ext <|
        AlgHom.ext fun a ↦ (ψ a).naturality φ x }
  left_inv _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl))
  right_inv _ := AlgHom.ext fun _ ↦ coordinateRing.ext fun _ _ ↦ rfl

@[simp, grind =] theorem coordinateRingAdjEquiv_apply_eval {X : KFunctor k} {A : CommAlgCat.{u} k}
    (η : X ⟶ coyonedaAlg A) (a : A) (R : CommAlgCat.{u} k) (x : X.obj R) :
    (coordinateRingAdjEquiv X A η a).eval R x = (η.app R x).hom a := rfl

@[simp, grind =] theorem coordinateRingAdjEquiv_symm_app_hom_apply {X : KFunctor k}
    {A : CommAlgCat.{u} k} (ψ : A →ₐ[k] coordinateRing X) (R : CommAlgCat.{u} k) (x : X.obj R)
    (a : A) : (((coordinateRingAdjEquiv X A).symm ψ).app R x).hom a = (ψ a).eval R x := rfl

/-- Yoneda $k$-algebra isomorphism $\mathscr{O}(h^R) \simeq_k R$. -/
def coordinateRingCoyonedaAlgEquiv (R : CommAlgCat.{u} k) :
    coordinateRing (coyonedaAlg R) ≃ₐ[k] R where
  toFun f := f.eval R (𝟙 R)
  invFun r := .ofNatTrans { app := fun _ ↦ ↾fun φ ↦ φ.hom r, naturality := fun _ _ _ ↦ rfl }
  left_inv f := coordinateRing.ext fun A φ ↦ (coyonedaAlg_natTrans_app f.toNatTrans A φ).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' c := by
    have hev : ((algebraMap k (coordinateRing (coyonedaAlg R))) c).eval R (𝟙 R) =
        algebraMap k R c :=
      coordinateRing.eval_algebraMap (X := coyonedaAlg R) c R (𝟙 R)
    exact hev

/-- If $e : h^R \cong X$, then $\mathscr{O}(X) \simeq_k R$. -/
def coordinateRingEquivOfIso {R : CommAlgCat.{u} k} {X : KFunctor k}
    (e : coyonedaAlg R ≅ X) : coordinateRing X ≃ₐ[k] R :=
  (AlgEquiv.ofAlgHom (coordinateRingMap e.hom) (coordinateRingMap e.inv)
    (by simp [← coordinateRingMap_comp])
    (by simp [← coordinateRingMap_comp])).trans (coordinateRingCoyonedaAlgEquiv R)

@[simp, grind =] theorem coordinateRingEquivOfIso_apply {R : CommAlgCat.{u} k} {X : KFunctor k}
    (e : coyonedaAlg R ≅ X) (f : coordinateRing X) :
    coordinateRingEquivOfIso e f = f.eval R (e.hom.app R (𝟙 R)) := rfl

/-- Relative tensor product $S \otimes_R T$ in `CommAlgCat.{u} k` along $f : R \to S$ and
$g : R \to T$. -/
noncomputable def pushoutAlg {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : R ⟶ T) :
    CommAlgCat.{u} k :=
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  CommAlgCat.of k (S ⊗[R] T)

/-- Left inclusion $S \longrightarrow S \otimes_R T$ (`s ↦ s ⊗ₜ 1`). -/
noncomputable def pushoutInl {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : R ⟶ T) :
    S ⟶ pushoutAlg f g :=
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  CommAlgCat.ofHom
    { Algebra.TensorProduct.includeLeftRingHom with commutes' := fun _ ↦ rfl }

/-- Right inclusion $T \longrightarrow S \otimes_R T$ (`t ↦ 1 ⊗ₜ t`). -/
noncomputable def pushoutInr {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : R ⟶ T) :
    T ⟶ pushoutAlg f g :=
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  let _ : IsScalarTower k R T := IsScalarTower.of_algHom g.hom
  CommAlgCat.ofHom
    { Algebra.TensorProduct.includeRight.toRingHom with
      commutes' := fun a ↦ by
        change (1 : S) ⊗ₜ[R] algebraMap k T a = algebraMap k S a ⊗ₜ[R] (1 : T)
        have hsq : ∀ r : R, (1 : S) ⊗ₜ[R] g.hom r = f.hom r ⊗ₜ[R] (1 : T) := fun r ↦
          (RingHom.congr_fun
            (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
              (R := R) (A := S) (B := T)) r).symm
        rw [← g.hom.commutes a, hsq, f.hom.commutes a] }

@[reassoc] theorem pushout_condition {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : R ⟶ T) :
    f ≫ pushoutInl f g = g ≫ pushoutInr f g := by
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  refine CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ?_)
  exact (RingHom.congr_fun
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R) (A := S) (B := T)) r)

/-- Universal lift $S \otimes_R T \longrightarrow A$ from $\alpha : S \to A$ and $\beta : T \to A$
agreeing on $R$. -/
noncomputable def pushoutDesc {R S T A : CommAlgCat.{u} k} {f : R ⟶ S} {g : R ⟶ T}
    (α : S ⟶ A) (β : T ⟶ A) (h : f ≫ α = g ≫ β) : pushoutAlg f g ⟶ A :=
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : Algebra R A := (f ≫ α).hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  let _ : IsScalarTower k R A := IsScalarTower.of_algHom (f ≫ α).hom
  let αR : S →ₐ[R] A := { α.hom.toRingHom with commutes' := fun _ ↦ rfl }
  let βR : T →ₐ[R] A :=
    { β.hom.toRingHom with commutes' := fun r ↦ congrArg (fun φ : R ⟶ A ↦ φ.hom r) h.symm }
  CommAlgCat.ofHom
    ((Algebra.TensorProduct.lift αR βR fun _ _ ↦ Commute.all _ _).restrictScalars k)

@[reassoc (attr := simp)] theorem pushoutInl_desc {R S T A : CommAlgCat.{u} k} {f : R ⟶ S}
    {g : R ⟶ T} (α : S ⟶ A) (β : T ⟶ A) (h : f ≫ α = g ≫ β) :
    pushoutInl f g ≫ pushoutDesc α β h = α := by
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : Algebra R A := (f ≫ α).hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  let _ : IsScalarTower k R A := IsScalarTower.of_algHom (f ≫ α).hom
  refine CommAlgCat.hom_ext (AlgHom.ext fun s ↦ ?_)
  let αR : S →ₐ[R] A := { α.hom.toRingHom with commutes' := fun _ ↦ rfl }
  let βR : T →ₐ[R] A :=
    { β.hom.toRingHom with commutes' := fun r ↦ congrArg (fun φ : R ⟶ A ↦ φ.hom r) h.symm }
  change (Algebra.TensorProduct.lift αR βR fun _ _ ↦ Commute.all _ _) (s ⊗ₜ[R] 1) = α.hom s
  rw [Algebra.TensorProduct.lift_tmul, map_one]
  exact mul_one (α.hom s)

@[reassoc (attr := simp)] theorem pushoutInr_desc {R S T A : CommAlgCat.{u} k} {f : R ⟶ S}
    {g : R ⟶ T} (α : S ⟶ A) (β : T ⟶ A) (h : f ≫ α = g ≫ β) :
    pushoutInr f g ≫ pushoutDesc α β h = β := by
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : Algebra R A := (f ≫ α).hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  let _ : IsScalarTower k R A := IsScalarTower.of_algHom (f ≫ α).hom
  refine CommAlgCat.hom_ext (AlgHom.ext fun t ↦ ?_)
  let αR : S →ₐ[R] A := { α.hom.toRingHom with commutes' := fun _ ↦ rfl }
  let βR : T →ₐ[R] A :=
    { β.hom.toRingHom with commutes' := fun r ↦ congrArg (fun φ : R ⟶ A ↦ φ.hom r) h.symm }
  change (Algebra.TensorProduct.lift αR βR fun _ _ ↦ Commute.all _ _) (1 ⊗ₜ[R] t) = β.hom t
  rw [Algebra.TensorProduct.lift_tmul, map_one]
  exact one_mul (β.hom t)

theorem pushout_hom_ext {R S T A : CommAlgCat.{u} k} {f : R ⟶ S} {g : R ⟶ T}
    {u v : pushoutAlg f g ⟶ A} (hl : pushoutInl f g ≫ u = pushoutInl f g ≫ v)
    (hr : pushoutInr f g ≫ u = pushoutInr f g ≫ v) : u = v := by
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  let _ : Algebra R T := g.hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algHom f.hom
  refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul s t =>
    have hst : (s ⊗ₜ[R] t : S ⊗[R] T) = (s ⊗ₜ[R] 1) * (1 ⊗ₜ[R] t) := by simp
    have hs : u.hom (s ⊗ₜ[R] 1) = v.hom (s ⊗ₜ[R] 1) :=
      congrArg (fun φ : S ⟶ A ↦ φ.hom s) hl
    have ht : u.hom (1 ⊗ₜ[R] t) = v.hom (1 ⊗ₜ[R] t) :=
      congrArg (fun φ : T ⟶ A ↦ φ.hom t) hr
    change u.hom (s ⊗ₜ[R] t) = v.hom (s ⊗ₜ[R] t)
    rw [hst]
    exact (map_mul u.hom _ _).trans ((congrArg₂ (· * ·) hs ht).trans (map_mul v.hom _ _).symm)
  | add x y hx hy => exact (map_add u.hom x y).trans ((congrArg₂ (· + ·) hx hy).trans
      (map_add v.hom x y).symm)

/-- $S \otimes_R T$ forms a pushout square in `CommAlgCat.{u} k`. -/
theorem isPushout_pushoutAlg {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : R ⟶ T) :
    IsPushout f g (pushoutInl f g) (pushoutInr f g) :=
  IsPushout.of_isColimit <| PushoutCocone.IsColimit.mk (pushout_condition f g)
    (fun c ↦ pushoutDesc c.inl c.inr c.condition)
    (fun c ↦ pushoutInl_desc c.inl c.inr c.condition)
    (fun c ↦ pushoutInr_desc c.inl c.inr c.condition)
    (fun c _ hm₁ hm₂ ↦ pushout_hom_ext
      (hm₁.trans (pushoutInl_desc c.inl c.inr c.condition).symm)
      (hm₂.trans (pushoutInr_desc c.inl c.inr c.condition).symm))

/-- Applying `coyonedaAlg` to $S \leftarrow R \to T$ yields a pullback square with apex
$h^{S \otimes_R T}$. -/
theorem isPullback_coyonedaAlg_pushoutAlg {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : R ⟶ T) :
    IsPullback (coyonedaAlgMap (pushoutInl f g)) (coyonedaAlgMap (pushoutInr f g))
      (coyonedaAlgMap f) (coyonedaAlgMap g) := by
  let liftFn (c : PullbackCone (coyonedaAlgMap f) (coyonedaAlgMap g)) :
      c.pt ⟶ coyonedaAlg (pushoutAlg f g) :=
    { app := fun A ↦ ↾fun x ↦ pushoutDesc (c.fst.app A x) (c.snd.app A x)
        (congrArg (fun η ↦ η.app A x) c.condition)
      naturality := fun A B φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        let lhs : pushoutAlg f g ⟶ B :=
          pushoutDesc (c.fst.app B (c.pt.map φ x)) (c.snd.app B (c.pt.map φ x))
            (congrArg (fun η ↦ η.app B (c.pt.map φ x)) c.condition)
        let rhs : pushoutAlg f g ⟶ B :=
          pushoutDesc (c.fst.app A x) (c.snd.app A x)
            (congrArg (fun η ↦ η.app A x) c.condition) ≫ φ
        change lhs = rhs
        refine pushout_hom_ext ?_ ?_
        · have hl1 : pushoutInl f g ≫ lhs = c.fst.app B (c.pt.map φ x) := pushoutInl_desc _ _ _
          let α₀ : S ⟶ A := c.fst.app A x
          let β₀ : T ⟶ A := c.snd.app A x
          have h₀ : f ≫ α₀ = g ≫ β₀ := congrArg (fun η ↦ η.app A x) c.condition
          have hl2 : pushoutInl f g ≫ rhs = α₀ ≫ φ := by
            change pushoutInl f g ≫ (pushoutDesc α₀ β₀ h₀ ≫ φ) = α₀ ≫ φ
            rw [← Category.assoc, pushoutInl_desc]
          exact hl1.trans ((NatTrans.naturality_apply c.fst φ x).trans hl2.symm)
        · have hr1 : pushoutInr f g ≫ lhs = c.snd.app B (c.pt.map φ x) := pushoutInr_desc _ _ _
          let α₀ : S ⟶ A := c.fst.app A x
          let β₀ : T ⟶ A := c.snd.app A x
          have h₀ : f ≫ α₀ = g ≫ β₀ := congrArg (fun η ↦ η.app A x) c.condition
          have hr2 : pushoutInr f g ≫ rhs = β₀ ≫ φ := by
            change pushoutInr f g ≫ (pushoutDesc α₀ β₀ h₀ ≫ φ) = β₀ ≫ φ
            rw [← Category.assoc, pushoutInr_desc]
          exact hr1.trans ((NatTrans.naturality_apply c.snd φ x).trans hr2.symm) }
  refine IsPullback.of_isLimit <| PullbackCone.IsLimit.mk ?_ liftFn
    (fun c ↦ NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      pushoutInl_desc (c.fst.app A x) (c.snd.app A x)
        (congrArg (fun η ↦ η.app A x) c.condition)))
    (fun c ↦ NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      pushoutInr_desc (c.fst.app A x) (c.snd.app A x)
        (congrArg (fun η ↦ η.app A x) c.condition)))
    (fun c m hm₁ hm₂ ↦ NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      have h1 := congrArg (fun η : c.pt ⟶ coyonedaAlg S ↦ η.app A x) hm₁
      have h2 := congrArg (fun η : c.pt ⟶ coyonedaAlg T ↦ η.app A x) hm₂
      let α₀ : S ⟶ A := c.fst.app A x
      let β₀ : T ⟶ A := c.snd.app A x
      have h₀ : f ≫ α₀ = g ≫ β₀ := congrArg (fun η ↦ η.app A x) c.condition
      change m.app A x = pushoutDesc α₀ β₀ h₀
      exact pushout_hom_ext
        (h1.trans (pushoutInl_desc α₀ β₀ h₀).symm)
        (h2.trans (pushoutInr_desc α₀ β₀ h₀).symm)))
  refine NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _
    fun (x : pushoutAlg f g ⟶ A) ↦ ?_)
  change (f ≫ pushoutInl f g) ≫ x = (g ≫ pushoutInr f g) ≫ x
  rw [pushout_condition]

/-- The fiber product of affinely representable $k$-functors is affinely representable. -/
theorem isAffineRepresentable_pullback {X Y Z : KFunctor k} (u : X ⟶ Y) (v : Z ⟶ Y)
    (hX : IsAffineRepresentable X) (hY : IsAffineRepresentable Y)
    (hZ : IsAffineRepresentable Z) : IsAffineRepresentable (pullback u v) := by
  obtain ⟨S, ⟨eS⟩⟩ := hX; obtain ⟨R, ⟨eR⟩⟩ := hY; obtain ⟨T, ⟨eT⟩⟩ := hZ
  let f : R ⟶ S := (eS.hom ≫ u ≫ eR.inv).app S (𝟙 S)
  let g : R ⟶ T := (eT.hom ≫ v ≫ eR.inv).app T (𝟙 T)
  have hf : coyonedaAlgMap f = eS.hom ≫ u ≫ eR.inv := by
    ext A ψ; exact (coyonedaAlg_natTrans_app (eS.hom ≫ u ≫ eR.inv) A ψ).symm
  have hg : coyonedaAlgMap g = eT.hom ≫ v ≫ eR.inv := by
    ext A ψ; exact (coyonedaAlg_natTrans_app (eT.hom ≫ v ≫ eR.inv) A ψ).symm
  have h1 : coyonedaAlgMap f ≫ eR.hom = eS.hom ≫ u := by simp [hf]
  have h2 : coyonedaAlgMap g ≫ eR.hom = eT.hom ≫ v := by simp [hg]
  let isoMap : pullback (coyonedaAlgMap f) (coyonedaAlgMap g) ≅ pullback u v :=
    asIso (pullback.map (coyonedaAlgMap f) (coyonedaAlgMap g) u v eS.hom eT.hom eR.hom h1 h2)
  exact ⟨pushoutAlg f g, ⟨(isPullback_coyonedaAlg_pushoutAlg f g).isoPullback ≪≫ isoMap⟩⟩

end CoordinateRingAndPullbacks

section OpenClosedSubfunctors

variable {k : Type u} [CommRing k]

/-- Basic open subfunctor $\mathcal{D}(\mathfrak{r}) \subseteq h^R$ defined by
$A \varphi(\mathfrak{r}) = A$. -/
def basicOpenSubfunctor (R : CommAlgCat.{u} k) (𝔯 : Ideal R) : Subfunctor (coyonedaAlg R) where
  obj A := { φ : R ⟶ A | Ideal.map φ.hom.toRingHom 𝔯 = ⊤ }
  map {_ _} ψ φ hφ := by
    have h1 : Ideal.map (CommAlgCat.Hom.hom φ).toRingHom 𝔯 = ⊤ := hφ
    have h2 : Ideal.map (CommAlgCat.Hom.hom (φ ≫ ψ)).toRingHom 𝔯 =
        Ideal.map ψ.hom.toRingHom (Ideal.map (CommAlgCat.Hom.hom φ).toRingHom 𝔯) :=
      (Ideal.map_map (R := R) (S := _) (T := _) (f := (CommAlgCat.Hom.hom φ).toRingHom)
        (g := ψ.hom.toRingHom) (I := 𝔯)).symm
    change Ideal.map (CommAlgCat.Hom.hom (φ ≫ ψ)).toRingHom 𝔯 = ⊤
    rw [h2, h1, Ideal.map_top]

theorem basicOpenSubfunctor_def (R : CommAlgCat.{u} k) (𝔯 : Ideal R) (A : CommAlgCat.{u} k) :
    (basicOpenSubfunctor R 𝔯).obj A = { φ : R ⟶ A | Ideal.map φ.hom.toRingHom 𝔯 = ⊤ } := rfl

@[simp, grind =] theorem mem_basicOpenSubfunctor_iff {R A : CommAlgCat.{u} k} {𝔯 : Ideal R}
    {φ : R ⟶ A} : φ ∈ (basicOpenSubfunctor R 𝔯).obj A ↔ Ideal.map φ.hom.toRingHom 𝔯 = ⊤ :=
  Iff.rfl

/-- Zero-locus closed subfunctor $\mathcal{V}(\mathfrak{r}) \subseteq h^R$ defined by
$\varphi(\mathfrak{r}) = 0$. -/
def zeroLocusSubfunctor (R : CommAlgCat.{u} k) (𝔯 : Ideal R) : Subfunctor (coyonedaAlg R) where
  obj A := { φ : R ⟶ A | 𝔯 ≤ RingHom.ker φ.hom.toRingHom }
  map {_ _} ψ φ hφ r hr := by
    have h0 : φ.hom r = 0 := hφ hr
    change ψ.hom (φ.hom r) = 0
    rw [h0, map_zero]

theorem zeroLocusSubfunctor_def (R : CommAlgCat.{u} k) (𝔯 : Ideal R) (A : CommAlgCat.{u} k) :
    (zeroLocusSubfunctor R 𝔯).obj A = { φ : R ⟶ A | 𝔯 ≤ RingHom.ker φ.hom.toRingHom } := rfl

@[simp, grind =] theorem mem_zeroLocusSubfunctor_iff {R A : CommAlgCat.{u} k} {𝔯 : Ideal R}
    {φ : R ⟶ A} : φ ∈ (zeroLocusSubfunctor R 𝔯).obj A ↔ 𝔯 ≤ RingHom.ker φ.hom.toRingHom :=
  Iff.rfl

theorem mem_zeroLocusSubfunctor_iff_forall {R A : CommAlgCat.{u} k} {𝔯 : Ideal R} {φ : R ⟶ A} :
    φ ∈ (zeroLocusSubfunctor R 𝔯).obj A ↔ ∀ r ∈ 𝔯, φ.hom r = 0 := Iff.rfl

@[simp] theorem zeroLocusSubfunctor_bot (R : CommAlgCat.{u} k) : zeroLocusSubfunctor R ⊥ = ⊤ :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ iff_true_intro (bot_le : (⊥ : Ideal R) ≤ _))

@[simp] theorem basicOpenSubfunctor_top (R : CommAlgCat.{u} k) : basicOpenSubfunctor R ⊤ = ⊤ :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun (φ : R ⟶ _) ↦
    iff_true_intro (Ideal.map_top φ.hom.toRingHom))

@[simp] theorem preimage_basicOpenSubfunctor_coyonedaAlgMap {R S : CommAlgCat.{u} k} (ψ : R ⟶ S)
    (𝔯 : Ideal R) :
    (basicOpenSubfunctor R 𝔯).preimage (coyonedaAlgMap ψ) =
      basicOpenSubfunctor S (Ideal.map ψ.hom.toRingHom 𝔯) :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun (φ : S ⟶ _) ↦ by
    change Ideal.map (φ.hom.toRingHom.comp ψ.hom.toRingHom) 𝔯 = ⊤ ↔
      Ideal.map φ.hom.toRingHom (Ideal.map ψ.hom.toRingHom 𝔯) = ⊤
    rw [Ideal.map_map])

@[simp] theorem preimage_zeroLocusSubfunctor_coyonedaAlgMap {R S : CommAlgCat.{u} k} (ψ : R ⟶ S)
    (𝔯 : Ideal R) :
    (zeroLocusSubfunctor R 𝔯).preimage (coyonedaAlgMap ψ) =
      zeroLocusSubfunctor S (Ideal.map ψ.hom.toRingHom 𝔯) :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun (φ : S ⟶ _) ↦ by
    change 𝔯 ≤ RingHom.ker (φ.hom.toRingHom.comp ψ.hom.toRingHom) ↔
      Ideal.map ψ.hom.toRingHom 𝔯 ≤ RingHom.ker φ.hom.toRingHom
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker])

/-- Natural isomorphism $h^{R / \mathfrak{r}} \cong \mathcal{V}(\mathfrak{r})$. -/
def coyonedaAlgQuotientIsoZeroLocusSubfunctor (R : CommAlgCat.{u} k) (𝔯 : Ideal R) :
    coyonedaAlg (CommAlgCat.of k (R ⧸ 𝔯)) ≅ (zeroLocusSubfunctor R 𝔯).toFunctor :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso
      { toFun := fun ψ ↦
          ⟨CommAlgCat.ofHom (ψ.hom.comp (Ideal.Quotient.mkₐ k 𝔯)), fun r hr ↦ by
            change ψ.hom (Ideal.Quotient.mk 𝔯 r) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]⟩
        invFun := fun φ ↦ CommAlgCat.ofHom (Ideal.Quotient.liftₐ 𝔯 φ.1.hom fun _ hr ↦ φ.2 hr)
        left_inv := fun _ ↦ CommAlgCat.hom_ext <| AlgHom.ext fun q ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl
        right_inv := fun _ ↦ Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)) })
    (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)))

theorem isAffineRepresentable_zeroLocusSubfunctor (R : CommAlgCat.{u} k) (𝔯 : Ideal R) :
    IsAffineRepresentable (zeroLocusSubfunctor R 𝔯).toFunctor :=
  ⟨CommAlgCat.of k (R ⧸ 𝔯), ⟨coyonedaAlgQuotientIsoZeroLocusSubfunctor R 𝔯⟩⟩

@[simp] theorem zeroLocusSubfunctor_inj {R : CommAlgCat.{u} k} {𝔯₁ 𝔯₂ : Ideal R} :
    zeroLocusSubfunctor R 𝔯₁ = zeroLocusSubfunctor R 𝔯₂ ↔ 𝔯₁ = 𝔯₂ := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ h ▸ rfl⟩
  · have hmem : CommAlgCat.ofHom (Ideal.Quotient.mkₐ k 𝔯₂) ∈
        (zeroLocusSubfunctor R 𝔯₂).obj (CommAlgCat.of k (R ⧸ 𝔯₂)) :=
      fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [← h] at hmem; exact fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hmem hr)
  · have hmem : CommAlgCat.ofHom (Ideal.Quotient.mkₐ k 𝔯₁) ∈
        (zeroLocusSubfunctor R 𝔯₁).obj (CommAlgCat.of k (R ⧸ 𝔯₁)) :=
      fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr
    rw [h] at hmem; exact fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hmem hr)

theorem mem_basicOpenSubfunctor_span_singleton_iff {R A : CommAlgCat.{u} k} (f : R) (φ : R ⟶ A) :
    φ ∈ (basicOpenSubfunctor R (Ideal.span {f})).obj A ↔ IsUnit (φ.hom f) := by
  rw [mem_basicOpenSubfunctor_iff, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_eq_top]; rfl

/-- Natural isomorphism $h^{R_f} \cong \mathcal{D}(f)$ for $f \in R$. -/
noncomputable def coyonedaAlgLocAwayIsoBasicOpenSubfunctor (R : CommAlgCat.{u} k) (f : R) :
    coyonedaAlg (CommAlgCat.of k (Localization.Away f)) ≅
      (basicOpenSubfunctor R (Ideal.span {f})).toFunctor :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso
      { toFun := fun ψ ↦
          ⟨CommAlgCat.ofHom (ψ.hom.comp (IsScalarTower.toAlgHom k R (Localization.Away f))),
            (mem_basicOpenSubfunctor_span_singleton_iff f _).mpr <|
              (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).map ψ.hom⟩
        invFun := fun φ ↦
          let _ : Algebra R A := φ.1.hom.toRingHom.toAlgebra
          let _ : IsScalarTower k R A := IsScalarTower.of_algHom φ.1.hom
          CommAlgCat.ofHom ((IsLocalization.Away.liftAlgHom f (f := Algebra.ofId R A)
            ((mem_basicOpenSubfunctor_span_singleton_iff f φ.1).mp φ.2)).restrictScalars k)
        left_inv := fun ψ ↦ CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ by
          let φ0 : R →+* A := ψ.hom.comp (IsScalarTower.toAlgHom k R (Localization.Away f))
          let _ : Algebra R A := φ0.toAlgebra
          have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).map ψ.hom
          refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers f)
            (RingHom.ext fun r ↦ ?_)) x
          exact IsLocalization.Away.lift_eq f hu r
        right_inv := fun φ ↦ Subtype.ext <| CommAlgCat.hom_ext <| AlgHom.ext fun r ↦ by
          let _ : Algebra R A := φ.1.hom.toRingHom.toAlgebra
          let _ : IsScalarTower k R A := IsScalarTower.of_algHom φ.1.hom
          exact IsLocalization.Away.lift_eq f
            ((mem_basicOpenSubfunctor_span_singleton_iff f φ.1).mp φ.2) r })
    (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)))

theorem isAffineRepresentable_basicOpenSubfunctor_span_singleton (R : CommAlgCat.{u} k) (f : R) :
    IsAffineRepresentable (basicOpenSubfunctor R (Ideal.span {f})).toFunctor :=
  ⟨CommAlgCat.of k (Localization.Away f), ⟨coyonedaAlgLocAwayIsoBasicOpenSubfunctor R f⟩⟩

/-- A subfunctor $Y \subseteq X$ is open if every pullback along $h^R \to X$ has the form
$\mathcal{D}(\mathfrak{r})$. -/
def IsOpenSubfunctor {X : KFunctor k} (Y : Subfunctor X) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (f : coyonedaAlg R ⟶ X),
    ∃ 𝔯 : Ideal R, Y.preimage f = basicOpenSubfunctor R 𝔯

theorem isOpenSubfunctor_def {X : KFunctor k} (Y : Subfunctor X) :
    IsOpenSubfunctor Y =
      ∀ (R : CommAlgCat.{u} k) (f : coyonedaAlg R ⟶ X),
        ∃ 𝔯 : Ideal R, Y.preimage f = basicOpenSubfunctor R 𝔯 := rfl

@[simp, grind =] theorem isOpenSubfunctor_iff {X : KFunctor k} {Y : Subfunctor X} :
    IsOpenSubfunctor Y ↔
      ∀ (R : CommAlgCat.{u} k) (f : coyonedaAlg R ⟶ X),
        ∃ 𝔯 : Ideal R, Y.preimage f = basicOpenSubfunctor R 𝔯 := Iff.rfl

/-- A subfunctor $Y \subseteq X$ is closed if every pullback along $h^R \to X$ has the form
$\mathcal{V}(\mathfrak{r})$. -/
def IsClosedSubfunctor {X : KFunctor k} (Y : Subfunctor X) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (f : coyonedaAlg R ⟶ X),
    ∃ 𝔯 : Ideal R, Y.preimage f = zeroLocusSubfunctor R 𝔯

theorem isClosedSubfunctor_def {X : KFunctor k} (Y : Subfunctor X) :
    IsClosedSubfunctor Y =
      ∀ (R : CommAlgCat.{u} k) (f : coyonedaAlg R ⟶ X),
        ∃ 𝔯 : Ideal R, Y.preimage f = zeroLocusSubfunctor R 𝔯 := rfl

@[simp, grind =] theorem isClosedSubfunctor_iff {X : KFunctor k} {Y : Subfunctor X} :
    IsClosedSubfunctor Y ↔
      ∀ (R : CommAlgCat.{u} k) (f : coyonedaAlg R ⟶ X),
        ∃ 𝔯 : Ideal R, Y.preimage f = zeroLocusSubfunctor R 𝔯 := Iff.rfl

theorem isOpenSubfunctor_basicOpenSubfunctor (R : CommAlgCat.{u} k) (𝔯 : Ideal R) :
    IsOpenSubfunctor (basicOpenSubfunctor R 𝔯) := fun S f ↦ by
  let ψ : R ⟶ S := f.app S (𝟙 S)
  have hf : f = coyonedaAlgMap ψ := by
    ext A φ; exact coyonedaAlg_natTrans_app f A φ
  refine ⟨Ideal.map ψ.hom.toRingHom 𝔯, ?_⟩
  rw [hf]
  exact preimage_basicOpenSubfunctor_coyonedaAlgMap ψ 𝔯

theorem isClosedSubfunctor_zeroLocusSubfunctor (R : CommAlgCat.{u} k) (𝔯 : Ideal R) :
    IsClosedSubfunctor (zeroLocusSubfunctor R 𝔯) := fun S f ↦ by
  let ψ : R ⟶ S := f.app S (𝟙 S)
  have hf : f = coyonedaAlgMap ψ := by
    ext A φ; exact coyonedaAlg_natTrans_app f A φ
  refine ⟨Ideal.map ψ.hom.toRingHom 𝔯, ?_⟩
  rw [hf]
  exact preimage_zeroLocusSubfunctor_coyonedaAlgMap ψ 𝔯

/-- Open subfunctors of $h^R$ are precisely the basic open subfunctors
$\mathcal{D}(\mathfrak{r})$. -/
theorem isOpenSubfunctor_coyonedaAlg_iff {R : CommAlgCat.{u} k}
    {Y : Subfunctor (coyonedaAlg R)} :
    IsOpenSubfunctor Y ↔ ∃ 𝔯 : Ideal R, Y = basicOpenSubfunctor R 𝔯 :=
  ⟨fun hY ↦ let ⟨𝔯, h𝔯⟩ := hY R (𝟙 _); ⟨𝔯, by simpa using h𝔯⟩,
    fun ⟨𝔯, h⟩ ↦ h ▸ isOpenSubfunctor_basicOpenSubfunctor R 𝔯⟩

/-- Closed subfunctors of $h^R$ are precisely the zero-locus subfunctors
$\mathcal{V}(\mathfrak{r})$. -/
theorem isClosedSubfunctor_coyonedaAlg_iff {R : CommAlgCat.{u} k}
    {Y : Subfunctor (coyonedaAlg R)} :
    IsClosedSubfunctor Y ↔ ∃ 𝔯 : Ideal R, Y = zeroLocusSubfunctor R 𝔯 :=
  ⟨fun hY ↦ let ⟨𝔯, h𝔯⟩ := hY R (𝟙 _); ⟨𝔯, by simpa using h𝔯⟩,
    fun ⟨𝔯, h⟩ ↦ h ▸ isClosedSubfunctor_zeroLocusSubfunctor R 𝔯⟩

theorem IsOpenSubfunctor.preimage {X Y : KFunctor k} {Z : Subfunctor Y}
    (hZ : IsOpenSubfunctor Z) (η : X ⟶ Y) : IsOpenSubfunctor (Z.preimage η) :=
  fun R f ↦ Subfunctor.preimage_comp Z f η ▸ hZ R (f ≫ η)

/-- Preimage of a closed subfunctor along any morphism of $k$-functors is closed. -/
theorem IsClosedSubfunctor.preimage {X Y : KFunctor k} {Z : Subfunctor Y}
    (hZ : IsClosedSubfunctor Z) (η : X ⟶ Y) : IsClosedSubfunctor (Z.preimage η) :=
  fun R f ↦ Subfunctor.preimage_comp Z f η ▸ hZ R (f ≫ η)

theorem isOpenSubfunctor_of_iso_iff {R : CommAlgCat.{u} k} {X : KFunctor k}
    (e : coyonedaAlg R ≅ X) (Y : Subfunctor X) :
    IsOpenSubfunctor Y ↔ ∃ 𝔯 : Ideal R, Y.preimage e.hom = basicOpenSubfunctor R 𝔯 := by
  refine ⟨fun hY ↦ hY R e.hom, fun ⟨𝔯, h𝔯⟩ ↦ ?_⟩
  have heq : (Y.preimage e.hom).preimage e.inv = Y := by
    rw [← Subfunctor.preimage_comp, e.inv_hom_id, Subfunctor.preimage_id]
  exact heq ▸ (h𝔯 ▸ isOpenSubfunctor_basicOpenSubfunctor R 𝔯).preimage e.inv

theorem isClosedSubfunctor_of_iso_iff {R : CommAlgCat.{u} k} {X : KFunctor k}
    (e : coyonedaAlg R ≅ X) (Y : Subfunctor X) :
    IsClosedSubfunctor Y ↔ ∃ 𝔯 : Ideal R, Y.preimage e.hom = zeroLocusSubfunctor R 𝔯 := by
  refine ⟨fun hY ↦ hY R e.hom, fun ⟨𝔯, h𝔯⟩ ↦ ?_⟩
  have heq : (Y.preimage e.hom).preimage e.inv = Y := by
    rw [← Subfunctor.preimage_comp, e.inv_hom_id, Subfunctor.preimage_id]
  exact heq ▸ (h𝔯 ▸ isClosedSubfunctor_zeroLocusSubfunctor R 𝔯).preimage e.inv

/-- Closed subfunctors of affinely representable $k$-functors are affinely representable. -/
theorem IsClosedSubfunctor.isAffineRepresentable {X : KFunctor k} {Y : Subfunctor X}
    (hX : IsAffineRepresentable X) (hY : IsClosedSubfunctor Y) :
    IsAffineRepresentable Y.toFunctor := by
  obtain ⟨R, ⟨e⟩⟩ := hX
  obtain ⟨𝔯, h𝔯⟩ := (isClosedSubfunctor_of_iso_iff e Y).mp hY
  let isoPre : (Y.preimage e.hom).toFunctor ≅ Y.toFunctor :=
    NatIso.ofComponents
      (fun A ↦ Equiv.toIso
        { toFun := fun φ ↦ ⟨e.hom.app A φ.1, φ.2⟩
          invFun := fun y ↦ ⟨e.inv.app A y.1, by
            change e.hom.app A (e.inv.app A y.1) ∈ Y.obj A
            have hy : e.hom.app A (e.inv.app A y.1) = y.1 :=
              congrFun (congrArg (fun η ↦ η.app A) e.inv_hom_id) y.1
            rw [hy]; exact y.2⟩
          left_inv := fun φ ↦ Subtype.ext <|
            congrFun (congrArg (fun η ↦ η.app A) e.hom_inv_id) φ.1
          right_inv := fun y ↦ Subtype.ext <|
            congrFun (congrArg (fun η ↦ η.app A) e.inv_hom_id) y.1 })
      (fun {_ _} χ ↦ ConcreteCategory.hom_ext _ _ fun (φ : (Y.preimage e.hom).toFunctor.obj _) ↦
        Subtype.ext (NatTrans.naturality_apply e.hom χ φ.1))
  exact (h𝔯 ▸ isAffineRepresentable_zeroLocusSubfunctor R 𝔯).of_iso isoPre

end OpenClosedSubfunctors

section ZeroAndClosure

/-- The zero subfunctor $\{0\} \subseteq \mathbb{A}^1_k$. -/
def zeroSubfunctor (k : Type u) [CommRing k] : Subfunctor (affineLine k) where
  obj R := { (0 : (R : Type u)) }
  map {R S} φ r (hr : r = (0 : (R : Type u))) := by
    change φ.hom r = (0 : (S : Type u))
    rw [hr, map_zero]

variable {k : Type u} [CommRing k]

@[simp, grind =] theorem mem_zeroSubfunctor_iff {R : CommAlgCat.{u} k} {r : R} :
    r ∈ (zeroSubfunctor k).obj R ↔ r = 0 := Iff.rfl

/-- The zero subfunctor $\{0\} \subseteq \mathbb{A}^1_k$ is closed. -/
theorem isClosedSubfunctor_zeroSubfunctor : IsClosedSubfunctor (zeroSubfunctor k) := by
  intro R f
  let r₀ : (R : Type u) := f.app R (𝟙 R)
  refine ⟨Ideal.span ({r₀} : Set R),
    Subfunctor.ext (funext fun A ↦ Set.ext fun (φ : (coyonedaAlg R).obj A) ↦ ?_)⟩
  have h1 : f.app A φ = φ.hom r₀ := coyonedaAlg_natTrans_app f A φ
  change f.app A φ = (0 : (A : Type u)) ↔ Ideal.span ({r₀} : Set R) ≤ RingHom.ker φ.hom.toRingHom
  rw [h1, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
  rfl

theorem iInf_zeroLocusSubfunctor (R : CommAlgCat.{u} k) {ι : Sort*} (𝔯 : ι → Ideal R) :
    (⨅ i, zeroLocusSubfunctor R (𝔯 i)) = zeroLocusSubfunctor R (⨆ i, 𝔯 i) :=
  Subfunctor.ext (funext fun A ↦ Set.ext fun (φ : (coyonedaAlg R).obj A) ↦ by
    rw [Subfunctor.iInf_obj, Set.mem_iInter]
    change (∀ i, 𝔯 i ≤ RingHom.ker φ.hom.toRingHom) ↔ ⨆ i, 𝔯 i ≤ RingHom.ker φ.hom.toRingHom
    exact iSup_le_iff.symm)

/-- Arbitrary intersections (`iInf`) of closed subfunctors are closed. -/
theorem IsClosedSubfunctor.iInf {X : KFunctor k} {ι : Sort*} {Z : ι → Subfunctor X}
    (hZ : ∀ i, IsClosedSubfunctor (Z i)) : IsClosedSubfunctor (⨅ i, Z i) := by
  intro R f; choose 𝔯 h𝔯 using fun i ↦ hZ i R f
  refine ⟨⨆ i, 𝔯 i, ?_⟩; rw [← iInf_zeroLocusSubfunctor]
  exact Subfunctor.ext (funext fun A ↦ Set.ext fun φ ↦ by
    rw [Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.iInf_obj, Subfunctor.iInf_obj,
      Set.mem_iInter, Set.mem_iInter]
    exact forall_congr' fun i ↦ by
      have hi := congrArg (fun W : Subfunctor (coyonedaAlg R) ↦ φ ∈ W.obj A) (h𝔯 i)
      exact iff_of_eq hi)

/-- Arbitrary intersections (`sInf`) of sets of closed subfunctors are closed. -/
theorem IsClosedSubfunctor.sInf {X : KFunctor k} {S : Set (Subfunctor X)}
    (hS : ∀ Z ∈ S, IsClosedSubfunctor Z) : IsClosedSubfunctor (sInf S) :=
  sInf_eq_iInf' S ▸ IsClosedSubfunctor.iInf fun Z ↦ hS Z.1 Z.2

theorem IsClosedSubfunctor.inf {X : KFunctor k} {Y Z : Subfunctor X}
    (hY : IsClosedSubfunctor Y) (hZ : IsClosedSubfunctor Z) : IsClosedSubfunctor (Y ⊓ Z) :=
  inf_eq_iInf Y Z ▸ IsClosedSubfunctor.iInf fun b ↦ by cases b <;> assumption

theorem isClosedSubfunctor_top (X : KFunctor k) : IsClosedSubfunctor (⊤ : Subfunctor X) :=
  fun R _ ↦ ⟨⊥, by ext A φ; simp⟩

/-- Vanishing locus $V(\eta_i \mid i \in \iota) = \bigcap_i \eta_i^{-1}(\{0\}) \subseteq X$. -/
def vanishingSubfunctor {X : KFunctor k} {ι : Sort*} (η : ι → (X ⟶ affineLine k)) :
    Subfunctor X := ⨅ i, (zeroSubfunctor k).preimage (η i)

theorem vanishingSubfunctor_def {X : KFunctor k} {ι : Sort*} (η : ι → (X ⟶ affineLine k)) :
    vanishingSubfunctor η = ⨅ i, (zeroSubfunctor k).preimage (η i) := rfl

@[simp, grind =] theorem mem_vanishingSubfunctor_iff {X : KFunctor k} {ι : Sort*}
    {η : ι → (X ⟶ affineLine k)} {R : CommAlgCat.{u} k} {x : X.obj R} :
    x ∈ (vanishingSubfunctor η).obj R ↔ ∀ i, (η i).app R x = (0 : (R : Type u)) := by
  rw [vanishingSubfunctor_def, Subfunctor.iInf_obj, Set.mem_iInter]
  change (∀ i, (η i).app R x ∈ (zeroSubfunctor k).obj R) ↔ ∀ i, (η i).app R x = (0 : (R : Type u))
  rfl

/-- Every vanishing locus $V(\eta_i \mid i \in \iota)$ is a closed subfunctor. -/
theorem isClosedSubfunctor_vanishingSubfunctor {X : KFunctor k} {ι : Sort*}
    (η : ι → (X ⟶ affineLine k)) : IsClosedSubfunctor (vanishingSubfunctor η) :=
  IsClosedSubfunctor.iInf fun i ↦ isClosedSubfunctor_zeroSubfunctor.preimage (η i)

/-- The Zariski closure $\overline{Y} \subseteq X$ of a subfunctor $Y \subseteq X$. -/
def subfunctorClosure {X : KFunctor k} (Y : Subfunctor X) : Subfunctor X :=
  sInf { Z : Subfunctor X | Y ≤ Z ∧ IsClosedSubfunctor Z }

theorem subfunctorClosure_def {X : KFunctor k} (Y : Subfunctor X) :
    subfunctorClosure Y = sInf { Z : Subfunctor X | Y ≤ Z ∧ IsClosedSubfunctor Z } := rfl

theorem le_subfunctorClosure {X : KFunctor k} (Y : Subfunctor X) : Y ≤ subfunctorClosure Y :=
  le_sInf fun _ hZ ↦ hZ.1

theorem isClosedSubfunctor_subfunctorClosure {X : KFunctor k} (Y : Subfunctor X) :
    IsClosedSubfunctor (subfunctorClosure Y) := IsClosedSubfunctor.sInf fun _ hZ ↦ hZ.2

theorem subfunctorClosure_minimal {X : KFunctor k} {Y Z : Subfunctor X}
    (hYZ : Y ≤ Z) (hZ : IsClosedSubfunctor Z) : subfunctorClosure Y ≤ Z := sInf_le ⟨hYZ, hZ⟩

@[simp] theorem subfunctorClosure_eq_self_iff {X : KFunctor k} {Y : Subfunctor X} :
    subfunctorClosure Y = Y ↔ IsClosedSubfunctor Y :=
  ⟨fun h ↦ h ▸ isClosedSubfunctor_subfunctorClosure Y,
    fun hY ↦ le_antisymm (subfunctorClosure_minimal le_rfl hY) (le_subfunctorClosure Y)⟩

theorem subfunctorClosure_mono {X : KFunctor k} : Monotone (@subfunctorClosure k _ X) :=
  fun _ Y₂ h ↦ subfunctorClosure_minimal
    (h.trans (le_subfunctorClosure Y₂)) (isClosedSubfunctor_subfunctorClosure Y₂)

@[simp] theorem subfunctorClosure_idem {X : KFunctor k} (Y : Subfunctor X) :
    subfunctorClosure (subfunctorClosure Y) = subfunctorClosure Y :=
  subfunctorClosure_eq_self_iff.mpr (isClosedSubfunctor_subfunctorClosure Y)

/-- Vanishing ideal in $R$ of a subfunctor $W \subseteq h^R$. -/
def vanishingIdeal (R : CommAlgCat.{u} k) (W : Subfunctor (coyonedaAlg R)) : Ideal R where
  carrier := { r : R | ∀ (A : CommAlgCat.{u} k), ∀ φ ∈ W.obj A, φ.hom r = 0 }
  add_mem' ha hb A φ hφ := by simp [map_add, ha A φ hφ, hb A φ hφ]
  zero_mem' _ φ _ := map_zero φ.hom
  smul_mem' _ {r} hr A φ hφ := by
    have h0 : φ.hom r = 0 := hr A φ hφ
    change φ.hom (_ * r) = 0
    rw [map_mul, h0, mul_zero]

@[simp, grind =] theorem mem_vanishingIdeal_iff {R : CommAlgCat.{u} k}
    {W : Subfunctor (coyonedaAlg R)} {r : R} :
    r ∈ vanishingIdeal R W ↔ ∀ (A : CommAlgCat.{u} k), ∀ φ ∈ W.obj A, φ.hom r = 0 := Iff.rfl

/-- On $h^R$, the closure $\overline{W}$ equals $\mathcal{V}(\mathfrak{I}(W))$. -/
theorem subfunctorClosure_coyonedaAlg (R : CommAlgCat.{u} k) (W : Subfunctor (coyonedaAlg R)) :
    subfunctorClosure W = zeroLocusSubfunctor R (vanishingIdeal R W) := by
  refine le_antisymm
    (subfunctorClosure_minimal (fun A φ hφ r hr ↦ mem_vanishingIdeal_iff.mp hr A φ hφ)
      (isClosedSubfunctor_zeroLocusSubfunctor R _)) (le_sInf ?_)
  rintro Z ⟨hWZ, hZ⟩
  obtain ⟨𝔯, rfl⟩ := isClosedSubfunctor_coyonedaAlg_iff.mp hZ
  intro A φ hφ r hr
  refine hφ fun B ψ hψ ↦ hWZ B hψ hr

end ZeroAndClosure

end AlgebraicGeometry

end Papers.arxiv_2112_00327

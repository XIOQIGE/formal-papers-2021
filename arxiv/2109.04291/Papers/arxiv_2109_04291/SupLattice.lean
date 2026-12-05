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

public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Order.Closure
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Hom.CompleteLattice

import Mathlib.Data.Set.Lattice.Order

/-!
# Suplattices, Abstract Consequence Relations, and Powerset Monad Algebras

We formalize the category of suplattices, the adjoint characterization of suplattice morphisms,
the bijective correspondence among abstract consequence relations, closure operators, and
quotients of a suplattice, the canonical surjection--injection image factorization in `SupLat`,
and the categorical equivalence (and strict object-level bijection) between `SupLat` and the
Eilenberg--Moore category of algebras for the covariant powerset monad `setTypeMonad`, all in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_04291.SupLat`: Bundled category of suplattices (`CompleteLattice` carriers
  with join-preserving maps `sSupHom`), together with `completeLatticeOfSupSet`,
  `SupLat.Iso.mk`, `SupLat.isIso_iff_bijective`, `SupLat.epi_iff_surjective`,
  `SupLat.mono_iff_injective`, and `forgetSupLat`.
- `Papers.arxiv_2109_04291.rightAdj`, `Papers.arxiv_2109_04291.galoisConnection_rightAdj`,
  `Papers.arxiv_2109_04291.sSupHomOfGaloisConnection`,
  `Papers.arxiv_2109_04291.exists_rightAdjoint_iff_map_sSup`,
  `Papers.arxiv_2109_04291.surjective_iff_injective_rightAdj`,
  `Papers.arxiv_2109_04291.injective_iff_surjective_rightAdj`: Explicit right adjoints,
  recovery of left adjoints, order-embedding criteria, and the adjoint surjection--injection
  duality.
- `Papers.arxiv_2109_04291.SupConsequenceRel`, `Papers.arxiv_2109_04291.SupQuotient`,
  `Papers.arxiv_2109_04291.consequenceRelEquivClosureOperator`,
  `Papers.arxiv_2109_04291.closureOperatorEquivSupQuotient`,
  `Papers.arxiv_2109_04291.consequenceRelEquivSupQuotient`: Abstract consequence relations,
  suplattice quotients up to isomorphism, and their mutual bijections with closure operators.
- `Papers.arxiv_2109_04291.kerClosure`, `Papers.arxiv_2109_04291.imageSupLat`,
  `Papers.arxiv_2109_04291.factorSurj`, `Papers.arxiv_2109_04291.factorInj`,
  `Papers.arxiv_2109_04291.factorSurj_comp_factorInj`: Canonical surjection--injection image
  factorization of suplattice morphisms and its essential uniqueness.
- `Papers.arxiv_2109_04291.supLatToSetMonadAlg`,
  `Papers.arxiv_2109_04291.setMonadAlgToSupLat`,
  `Papers.arxiv_2109_04291.supLatEquivSetMonadAlg`,
  `Papers.arxiv_2109_04291.freeSupLat`, `Papers.arxiv_2109_04291.freeSupLatAdj`: Equivalence
  `SupLat ≌ setTypeMonad.Algebra` and the free--forgetful adjunction `freeSupLat ⊣ forgetSupLat`.

## Source correspondence

- Section 3 (`sec:acrsup`, lines 172--215): `SupLat`, `completeLatticeOfSupSet`,
  `forgetSupLat`, `botConstSSupHom_not_map_top`, `rightAdj`, `galoisConnection_rightAdj`,
  `sSupHomOfGaloisConnection`, `leftAdj_apply_eq_sInf`, `exists_rightAdjoint_iff_map_sSup`,
  `injective_iff_orderEmbedding_of_galoisConnection_left`,
  `injective_iff_orderEmbedding_of_galoisConnection_right`.
- Lemma 3.1 (`lem:surinclus`, lines 199--213): `surjective_iff_injective_rightAdj`,
  `injective_iff_surjective_rightAdj`, `SupLat.surjective_iff_injective_rightAdj`,
  `SupLat.injective_iff_surjective_rightAdj`, `SupLat.epi_iff_surjective`,
  `SupLat.mono_iff_injective`.
- Section 3 & Lemma 3.2 (`lem:bijecpoint`, lines 219--288): `SupConsequenceRel`,
  `SupSurjOut`, `SupQuotient`, `consequenceRelEquivClosureOperator`,
  `closureClosedsCompleteLattice`, `closureOperatorEquivSupQuotient`,
  `consequenceRelEquivSupQuotient`, `isClosed_iff_forall_entails_le`, `entails_closure`.
- Example 3.3 (`exp:imagefactor`, lines 289--323): `kerClosure`, `imageSupLat`,
  `factorSurj`, `factorInj`, `factorInjRightAdj`, `galoisConnection_factorInj`,
  `factorSurj_comp_factorInj`, `factorSurj_surjective`, `factorInj_injective`,
  `imageFactorization_iso`, `imageFactorization_iso_unique`.
- Section 3 (`sec:acrsup`, lines 331--342): `supLatToSetMonadAlg`, `setMonadAlgToSupLat`,
  `supLatToSetMonadAlg_obj_setMonadAlgToSupLat_obj`,
  `setMonadAlgToSupLat_obj_supLatToSetMonadAlg_obj`, `supLatEquivSetMonadAlg`,
  `freeSupLat`, `freeSupLatAdj`, `freeSupLatAdjToMonadIsoSetTypeMonad`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04291

open CategoryTheory Order Function Set

universe u v

/-! ### Part 1: Suplattices and the Category `SupLat` -/

/-- Object-level equivalence between suplattices and complete lattices: any partially ordered
type `P` equipped with arbitrary suprema (`SupSet P` satisfying `IsLUB s (sSup s)` for every
`s : Set P`) carries a canonical `CompleteLattice` structure with the same order and `sSup`. -/
@[instance_reducible]
def completeLatticeOfSupSet (P : Type u) [PartialOrder P] [SupSet P]
    (hLUB : ∀ s : Set P, IsLUB s (sSup s)) : CompleteLattice P :=
  completeLatticeOfSup P hLUB

/-- Two `CompleteLattice` structures on the same type are equal whenever they induce the same
partial order. -/
theorem completeLattice_ext {α : Type u} {L₁ L₂ : CompleteLattice α}
    (hle : ∀ x y : α, (@LE.le α L₁.toLE x y) ↔ (@LE.le α L₂.toLE x y)) : L₁ = L₂ := by
  have hLat : L₁.toLattice = L₂.toLattice := Lattice.ext hle
  rcases L₁ with @⟨lat₁, ⟨t₁⟩, lub₁, ⟨i₁⟩, glb₁, bdd₁⟩
  rcases L₂ with @⟨lat₂, ⟨t₂⟩, lub₂, ⟨i₂⟩, glb₂, bdd₂⟩
  dsimp at hLat
  subst hLat
  rcases bdd₁ with @⟨@⟨⟨top₁⟩, lt₁⟩, @⟨⟨bot₁⟩, lb₁⟩⟩
  rcases bdd₂ with @⟨@⟨⟨top₂⟩, lt₂⟩, @⟨⟨bot₂⟩, lb₂⟩⟩
  have ht : top₁ = top₂ := @le_antisymm α lat₁.toPartialOrder _ _ (lt₂ top₁) (lt₁ top₂)
  have hb : bot₁ = bot₂ := @le_antisymm α lat₁.toPartialOrder _ _ (lb₁ bot₂) (lb₂ bot₁)
  have hs : t₁ = t₂ :=
    funext fun s ↦ @IsLUB.unique α lat₁.toPartialOrder s _ _ (lub₁ s) (lub₂ s)
  have hi : i₁ = i₂ :=
    funext fun s ↦ @IsGLB.unique α lat₁.toPartialOrder s _ _ (glb₁ s) (glb₂ s)
  subst ht hb hs hi
  rfl

/-- Bundled suplattices in universe `u`: complete lattices considered as objects of the category
whose morphisms preserve arbitrary joins (`sSupHom`). -/
structure SupLat : Type (u + 1) where
  /-- Construct a bundled `SupLat` from a carrier type and its `CompleteLattice` instance. -/
  of ::
  /-- The underlying carrier type of the suplattice. -/
  carrier : Type u
  /-- The complete lattice structure on `carrier`. -/
  [str : CompleteLattice carrier]

attribute [instance] SupLat.str

initialize_simps_projections SupLat (carrier → coe, -str)

namespace SupLat

/-- Coercion from a bundled suplattice to its underlying carrier type. -/
instance instCoeSort : CoeSort SupLat.{u} (Type u) :=
  ⟨SupLat.carrier⟩

attribute [coe] SupLat.carrier

/-- The carrier of `SupLat.of P` is definitionally `P`. -/
theorem coe_of (P : Type u) [CompleteLattice P] : (SupLat.of P : Type u) = P :=
  rfl

/-- `PUnit` provides a canonical inhabited instance for `SupLat`. -/
instance instInhabited : Inhabited SupLat.{u} :=
  ⟨of PUnit⟩

/-- Two bundled suplattices with identical carriers and identical partial orders are equal. -/
theorem ext_of_le {P Q : SupLat.{u}} (hc : P.carrier = Q.carrier)
    (hle : ∀ x y : P.carrier,
      (@LE.le P.carrier P.str.toLE x y) ↔ (@LE.le Q.carrier Q.str.toLE (hc ▸ x) (hc ▸ y))) :
    P = Q := by
  rcases P with ⟨P, strP⟩
  rcases Q with ⟨Q, strQ⟩
  dsimp at hc
  subst hc
  congr
  exact completeLattice_ext hle

/-- Large category structure on `SupLat.{u}` whose morphisms are join-preserving maps `sSupHom`,
composed in diagrammatic order. -/
instance instLargeCategory : LargeCategory.{u} SupLat.{u} where
  Hom P Q := sSupHom P Q
  id P := sSupHom.id P
  comp f g := g.comp f

/-- Concrete category structure on `SupLat.{u}` via `sSupHom`, enabling function coercion and
pointwise extensionality on morphisms. -/
instance instConcreteCategory : ConcreteCategory.{u} SupLat.{u} (fun P Q ↦ sSupHom P Q) where
  hom f := f
  ofHom f := f

/-- Pointwise extensionality for morphisms in `SupLat`. -/
@[ext]
theorem hom_ext {P Q : SupLat.{u}} {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-- Underlying `sSupHom` of a morphism in `SupLat`. -/
abbrev toSSupHom {P Q : SupLat.{u}} (f : P ⟶ Q) : sSupHom P Q :=
  ConcreteCategory.hom (C := SupLat.{u}) f

/-- Package a `sSupHom` between complete lattices as a morphism in `SupLat`. -/
abbrev ofHom {P Q : Type u} [CompleteLattice P] [CompleteLattice Q] (f : sSupHom P Q) :
    of P ⟶ of Q :=
  ConcreteCategory.ofHom (C := SupLat.{u}) f

/-- Applying the identity morphism in `SupLat` acts as the identity function. -/
theorem id_apply (P : SupLat.{u}) (x : P) : (𝟙 P : P ⟶ P) x = x :=
  rfl

/-- Applying a composite morphism `f ≫ g` in `SupLat` evaluates `g (f x)`. -/
theorem comp_apply {P Q R : SupLat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (x : P) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- Applying `SupLat.ofHom f` evaluates `f`. -/
@[simp]
theorem ofHom_apply {P Q : Type u} [CompleteLattice P] [CompleteLattice Q]
    (f : sSupHom P Q) (x : P) : (ofHom f : of P ⟶ of Q) x = f x :=
  rfl

/-- Every morphism in `SupLat` preserves arbitrary suprema (`sSup`). -/
theorem hom_map_sSup {P Q : SupLat.{u}} (f : P ⟶ Q) (s : Set P) :
    f (sSup s) = sSup (f '' s) :=
  map_sSup (toSSupHom f) s

/-- Every morphism in `SupLat` preserves indexed suprema (`iSup`). -/
theorem hom_map_iSup {P Q : SupLat.{u}} {ι : Sort*} (f : P ⟶ Q) (g : ι → P) :
    f (⨆ i, g i) = ⨆ i, f (g i) :=
  map_iSup (toSSupHom f) g

/-- Every morphism in `SupLat` preserves binary joins (`⊔`). -/
theorem hom_map_sup {P Q : SupLat.{u}} (f : P ⟶ Q) (x y : P) :
    f (x ⊔ y) = f x ⊔ f y :=
  map_sup (toSSupHom f) x y

/-- Every morphism in `SupLat` preserves the bottom element (`⊥`). -/
theorem hom_map_bot {P Q : SupLat.{u}} (f : P ⟶ Q) :
    f (⊥ : P) = ⊥ :=
  map_bot (toSSupHom f)

/-- Every morphism in `SupLat` is monotone. -/
theorem hom_monotone {P Q : SupLat.{u}} (f : P ⟶ Q) : Monotone f :=
  OrderHomClass.mono (toSSupHom f)

/-- Construct an isomorphism in `SupLat` from an order isomorphism `P ≃o Q`. -/
@[simps]
def Iso.mk {P Q : SupLat.{u}} (e : P ≃o Q) : P ≅ Q where
  hom := ConcreteCategory.ofHom (e : sSupHom P Q)
  inv := ConcreteCategory.ofHom (e.symm : sSupHom Q P)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Extract an order isomorphism `P ≃o Q` from an isomorphism `P ≅ Q` in `SupLat`. -/
@[simps]
def isoToOrderIso {P Q : SupLat.{u}} (i : P ≅ Q) : P ≃o Q where
  toFun := i.hom
  invFun := i.inv
  left_inv x := ConcreteCategory.congr_hom i.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom i.inv_hom_id y
  map_rel_iff' {x y} := by
    dsimp
    constructor
    · intro hle
      have h1 : i.inv (i.hom x) ≤ i.inv (i.hom y) := hom_monotone i.inv hle
      have hx : i.inv (i.hom x) = x := ConcreteCategory.congr_hom i.hom_inv_id x
      have hy : i.inv (i.hom y) = y := ConcreteCategory.congr_hom i.hom_inv_id y
      rwa [hx, hy] at h1
    · exact fun hle ↦ hom_monotone i.hom hle

/-- A morphism in `SupLat` is an isomorphism if and only if its underlying function is bijective. -/
theorem isIso_iff_bijective {P Q : SupLat.{u}} (f : P ⟶ Q) :
    IsIso f ↔ Function.Bijective f := by
  constructor
  · intro _
    exact (isoToOrderIso (asIso f)).bijective
  · intro hbij
    let e := Equiv.ofBijective f hbij
    have hmono : ∀ x y : P, f x ≤ f y ↔ x ≤ y := by
      intro x y
      constructor
      · intro hle
        have hsup : f (x ⊔ y) = f y := by
          rw [hom_map_sup, sup_eq_right.mpr hle]
        exact sup_eq_right.mp (hbij.1 hsup)
      · exact fun hle ↦ hom_monotone f hle
    let oe : P ≃o Q := { e with map_rel_iff' := hmono _ _ }
    exact ⟨⟨ConcreteCategory.ofHom (oe.symm : sSupHom Q P),
      by ext x; exact oe.symm_apply_apply x,
      by ext y; exact oe.apply_symm_apply y⟩⟩

end SupLat

/-- The forgetful functor `U_P : SupLat.{u} ⥤ Type u` sending a suplattice to its carrier set and
a suplattice morphism to its underlying function. -/
@[simps]
def forgetSupLat : SupLat.{u} ⥤ Type u where
  obj P := P.carrier
  map f := ↾(f : _ → _)

/-- Concrete witness distinguishing `SupLat` morphisms from `CompleteLatticeHom`: the constant-`⊥`
map on `Set Bool` is a suplattice morphism (`sSupHom`), yet it does not preserve `⊤` or `sInf ∅`. -/
theorem botConstSSupHom_not_map_top :
    ∃ f : SupLat.of (Set Bool) ⟶ SupLat.of (Set Bool),
      f (⊤ : Set Bool) ≠ (⊤ : Set Bool) ∧
      f (sInf (∅ : Set (Set Bool))) ≠ sInf (f '' (∅ : Set (Set Bool))) := by
  refine ⟨SupLat.ofHom (⊥ : sSupHom (Set Bool) (Set Bool)), ?_, ?_⟩
  · intro h
    have hmem : true ∈ (⊤ : Set Bool) := trivial
    rw [← h] at hmem
    exact hmem
  · rw [Set.image_empty, sInf_empty]
    intro h
    have hmem : true ∈ (⊤ : Set Bool) := trivial
    rw [← h] at hmem
    exact hmem

/-! ### Part 2: Adjoint Characterization and Surjection--Injection Duality -/

/-- The explicit right adjoint `f_* : sInfHom Q P` of a suplattice morphism `f : sSupHom P Q`,
given by `f_*(y) = sSup {x : P | f x ≤ y}`. -/
def rightAdj {P : Type u} {Q : Type v} [CompleteLattice P] [CompleteLattice Q]
    (f : sSupHom P Q) : sInfHom Q P where
  toFun y := sSup {x : P | f x ≤ y}
  map_sInf' T := by
    apply le_antisymm
    · refine sSup_le fun x hx ↦ le_sInf ?_
      rintro _ ⟨y, hy, rfl⟩
      exact le_sSup (le_sInf_iff.mp hx y hy)
    · refine le_sSup ?_
      change f (sInf ((fun y : Q ↦ sSup {x : P | f x ≤ y}) '' T)) ≤ sInf T
      rw [le_sInf_iff]
      intro y hy
      have hxy : sInf ((fun y' : Q ↦ sSup {x : P | f x ≤ y'}) '' T) ≤ sSup {x : P | f x ≤ y} :=
        sInf_le (mem_image_of_mem _ hy)
      calc
        f (sInf ((fun y' : Q ↦ sSup {x : P | f x ≤ y'}) '' T))
          ≤ f (sSup {x : P | f x ≤ y}) := OrderHomClass.mono f hxy
        _ = sSup (f '' {x : P | f x ≤ y}) := map_sSup f _
        _ ≤ y := sSup_le fun _ ⟨x', hx', hfx'⟩ ↦ hfx' ▸ hx'

/-- Explicit formula for `rightAdj f` at `y`. -/
@[simp, grind =]
theorem rightAdj_apply {P : Type u} {Q : Type v} [CompleteLattice P] [CompleteLattice Q]
    (f : sSupHom P Q) (y : Q) : rightAdj f y = sSup {x : P | f x ≤ y} :=
  rfl

/-- Every suplattice morphism `f : sSupHom P Q` forms a Galois connection `f ⊣ rightAdj f`, i.e.
`f x ≤ y ↔ x ≤ rightAdj f y`. -/
theorem galoisConnection_rightAdj {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] (f : sSupHom P Q) :
    GaloisConnection f (rightAdj f) := by
  intro x y
  constructor
  · exact fun h ↦ le_sSup h
  · intro h
    calc
      f x ≤ f (sSup {x' : P | f x' ≤ y}) := OrderHomClass.mono f h
      _ = sSup (f '' {x' : P | f x' ≤ y}) := map_sSup f _
      _ ≤ y := sSup_le fun _ ⟨x', hx', hfx'⟩ ↦ hfx' ▸ hx'

/-- Any left adjoint `f : P → Q` in a Galois connection `GaloisConnection f g` between complete
lattices preserves arbitrary joins and hence defines a `sSupHom P Q`. -/
def sSupHomOfGaloisConnection {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] {f : P → Q} {g : Q → P}
    (gc : GaloisConnection f g) : sSupHom P Q where
  toFun := f
  map_sSup' _ := gc.l_sSup_eq_sSup_image

/-- Evaluation of `sSupHomOfGaloisConnection gc` is `f`. -/
@[simp, grind =]
theorem sSupHomOfGaloisConnection_apply {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] {f : P → Q} {g : Q → P}
    (gc : GaloisConnection f g) (x : P) : sSupHomOfGaloisConnection gc x = f x :=
  rfl

/-- In any Galois connection `GaloisConnection f g` between complete lattices, the left adjoint
is recovered from the right adjoint by `f x = sInf {y : Q | x ≤ g y}`. -/
theorem leftAdj_apply_eq_sInf {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] {f : P → Q} {g : Q → P}
    (gc : GaloisConnection f g) (x : P) : f x = sInf {y : Q | x ≤ g y} :=
  gc.isLeast_l.isGLB.sInf_eq.symm

/-- `x ↦ sInf {y : Q | x ≤ g y}` is left adjoint to any meet-preserving map `g : sInfHom Q P`. -/
theorem galoisConnection_sInf_of_sInfHom {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] (g : sInfHom Q P) :
    GaloisConnection (fun x : P ↦ sInf {y : Q | x ≤ g y}) g := by
  intro x y
  constructor
  · intro h
    have h1 : g (sInf {y' : Q | x ≤ g y'}) ≤ g y := OrderHomClass.mono g h
    rw [map_sInf g] at h1
    refine le_trans ?_ h1
    refine le_sInf fun z hz ↦ ?_
    rcases (Set.mem_image g {y' : Q | x ≤ g y'} z).mp hz with ⟨y', hy', rfl⟩
    exact hy'
  · exact fun h ↦ sInf_le h

/-- Construct the explicit left adjoint `sSupHom P Q` of a meet-preserving map `g : sInfHom Q P`,
given by `x ↦ sInf {y : Q | x ≤ g y}`. -/
def leftAdjOfSInfHom {P : Type u} {Q : Type v} [CompleteLattice P] [CompleteLattice Q]
    (g : sInfHom Q P) : sSupHom P Q :=
  sSupHomOfGaloisConnection (galoisConnection_sInf_of_sInfHom g)

/-- Evaluation of `leftAdjOfSInfHom g` at `x`. -/
@[simp, grind =]
theorem leftAdjOfSInfHom_apply {P : Type u} {Q : Type v} [CompleteLattice P] [CompleteLattice Q]
    (g : sInfHom Q P) (x : P) : leftAdjOfSInfHom g x = sInf {y : Q | x ≤ g y} :=
  rfl

/-- `leftAdjOfSInfHom g` is left adjoint to `g`. -/
theorem galoisConnection_leftAdjOfSInfHom {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] (g : sInfHom Q P) :
    GaloisConnection (leftAdjOfSInfHom g) g :=
  galoisConnection_sInf_of_sInfHom g

/-- Adjoint functor theorem for suplattices: a function `f : P → Q` between complete lattices
preserves arbitrary suprema if and only if it admits a right adjoint `g : Q → P`. -/
theorem exists_rightAdjoint_iff_map_sSup {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] (f : P → Q) :
    (∃ g : Q → P, GaloisConnection f g) ↔ ∀ s : Set P, f (sSup s) = sSup (f '' s) := by
  constructor
  · rintro ⟨g, gc⟩ s
    exact gc.l_sSup_eq_sSup_image
  · intro h
    exact ⟨rightAdj ⟨f, h⟩, galoisConnection_rightAdj ⟨f, h⟩⟩

/-- A left adjoint `f` in a Galois connection between complete lattices is injective if and only
if it is an order embedding (`∀ x y, f x ≤ f y ↔ x ≤ y`). -/
theorem injective_iff_orderEmbedding_of_galoisConnection_left {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] {f : P → Q} {g : Q → P}
    (gc : GaloisConnection f g) :
    Function.Injective f ↔ ∀ x y : P, f x ≤ f y ↔ x ≤ y := by
  constructor
  · intro hinj x y
    constructor
    · intro hle
      have hsup : f (x ⊔ y) = f y := by
        rw [gc.l_sup, sup_eq_right.mpr hle]
      exact sup_eq_right.mp (hinj hsup)
    · exact fun hle ↦ gc.monotone_l hle
  · intro hemb x y hxy
    exact le_antisymm ((hemb x y).mp hxy.le) ((hemb y x).mp hxy.ge)

/-- A right adjoint `g` in a Galois connection between complete lattices is injective if and only
if it is an order embedding (`∀ x y, g x ≤ g y ↔ x ≤ y`). -/
theorem injective_iff_orderEmbedding_of_galoisConnection_right {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] {f : P → Q} {g : Q → P}
    (gc : GaloisConnection f g) :
    Function.Injective g ↔ ∀ x y : Q, g x ≤ g y ↔ x ≤ y := by
  constructor
  · intro hinj x y
    constructor
    · intro hle
      have hinf : g (x ⊓ y) = g x := by
        rw [gc.u_inf, inf_eq_left.mpr hle]
      exact inf_eq_left.mp (hinj hinf)
    · exact fun hle ↦ gc.monotone_u hle
  · intro hemb x y hxy
    exact le_antisymm ((hemb x y).mp hxy.le) ((hemb y x).mp hxy.ge)

/-- When a suplattice morphism `f : sSupHom P Q` is surjective, `f ∘ rightAdj f = id`. -/
theorem apply_rightAdj_of_surjective {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] {f : sSupHom P Q}
    (hsurj : Function.Surjective f) (y : Q) : f (rightAdj f y) = y := by
  apply le_antisymm
  · exact (galoisConnection_rightAdj f).l_u_le y
  · obtain ⟨x, rfl⟩ := hsurj y
    exact OrderHomClass.mono f ((galoisConnection_rightAdj f).le_u_l x)

/-- When a suplattice morphism `f : sSupHom P Q` is injective, `rightAdj f ∘ f = id`. -/
theorem rightAdj_apply_of_injective {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] {f : sSupHom P Q}
    (hinj : Function.Injective f) (x : P) : rightAdj f (f x) = x := by
  have hemb :=
    (injective_iff_orderEmbedding_of_galoisConnection_left (galoisConnection_rightAdj f)).mp hinj
  apply le_antisymm
  · rw [← hemb]
    exact (galoisConnection_rightAdj f).l_u_le (f x)
  · exact (galoisConnection_rightAdj f).le_u_l x

/-- Surjection--injection duality for suplattice morphisms (first half): a suplattice morphism
`f : sSupHom P Q` is surjective if and only if its right adjoint `rightAdj f` is injective. -/
theorem surjective_iff_injective_rightAdj {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] (f : sSupHom P Q) :
    Function.Surjective f ↔ Function.Injective (rightAdj f) := by
  constructor
  · intro hsurj y₁ y₂ h
    calc
      y₁ = f (rightAdj f y₁) := (apply_rightAdj_of_surjective hsurj y₁).symm
      _ = f (rightAdj f y₂) := congrArg f h
      _ = y₂ := apply_rightAdj_of_surjective hsurj y₂
  · intro hinj y
    refine ⟨rightAdj f y, ?_⟩
    apply hinj
    exact (galoisConnection_rightAdj f).u_l_u_eq_u y

/-- Surjection--injection duality for suplattice morphisms (second half): a suplattice morphism
`f : sSupHom P Q` is injective if and only if its right adjoint `rightAdj f` is surjective. -/
theorem injective_iff_surjective_rightAdj {P : Type u} {Q : Type v}
    [CompleteLattice P] [CompleteLattice Q] (f : sSupHom P Q) :
    Function.Injective f ↔ Function.Surjective (rightAdj f) := by
  constructor
  · intro hinj x
    exact ⟨f x, rightAdj_apply_of_injective hinj x⟩
  · intro hsurj x₁ x₂ h
    obtain ⟨y₁, rfl⟩ := hsurj x₁
    obtain ⟨y₂, rfl⟩ := hsurj x₂
    have h₁ := (galoisConnection_rightAdj f).u_l_u_eq_u y₁
    have h₂ := (galoisConnection_rightAdj f).u_l_u_eq_u y₂
    calc
      rightAdj f y₁ = rightAdj f (f (rightAdj f y₁)) := h₁.symm
      _ = rightAdj f (f (rightAdj f y₂)) := congrArg (rightAdj f) h
      _ = rightAdj f y₂ := h₂

namespace SupLat

/-- Right adjoint of a morphism `f : P ⟶ Q` in `SupLat.{u}`. -/
def homRightAdj {P Q : SupLat.{u}} (f : P ⟶ Q) : sInfHom Q P :=
  rightAdj (toSSupHom f)

/-- Evaluation of `SupLat.homRightAdj f` at `y`. -/
@[simp, grind =]
theorem homRightAdj_apply {P Q : SupLat.{u}} (f : P ⟶ Q) (y : Q) :
    homRightAdj f y = sSup {x : P | f x ≤ y} :=
  rfl

/-- Galois connection `f ⊣ homRightAdj f` for a morphism `f : P ⟶ Q` in `SupLat.{u}`. -/
theorem galoisConnection_homRightAdj {P Q : SupLat.{u}} (f : P ⟶ Q) :
    GaloisConnection f (homRightAdj f) :=
  galoisConnection_rightAdj (toSSupHom f)

/-- A morphism in `SupLat.{u}` is surjective iff its right adjoint is injective. -/
theorem surjective_iff_injective_rightAdj {P Q : SupLat.{u}} (f : P ⟶ Q) :
    Function.Surjective f ↔ Function.Injective (homRightAdj f) :=
  Papers.arxiv_2109_04291.surjective_iff_injective_rightAdj (toSSupHom f)

/-- A morphism in `SupLat.{u}` is injective iff its right adjoint is surjective. -/
theorem injective_iff_surjective_rightAdj {P Q : SupLat.{u}} (f : P ⟶ Q) :
    Function.Injective f ↔ Function.Surjective (homRightAdj f) :=
  Papers.arxiv_2109_04291.injective_iff_surjective_rightAdj (toSSupHom f)

/-- Auxiliary join-preserving map `Q ⟶ of (ULift.{u} Prop)` sending `y` to `¬ (y ≤ q₀)`. -/
private noncomputable def notLeHom (Q : SupLat.{u}) (q₀ : Q) : Q ⟶ of (ULift.{u} Prop) :=
  ofHom
    { toFun := fun y ↦ ULift.up (¬ y ≤ q₀)
      map_sSup' := fun S ↦ by
        apply ULift.down_injective
        change (¬ sSup S ≤ q₀) = (sSup ((fun y : Q ↦ ULift.up (¬ y ≤ q₀)) '' S)).down
        rw [ULift.down_sSup, sSup_Prop_eq]
        apply propext
        constructor
        · intro h
          rw [sSup_le_iff] at h
          push Not at h
          obtain ⟨x, hx, hxle⟩ := h
          exact ⟨¬ x ≤ q₀, ⟨x, hx, rfl⟩, hxle⟩
        · rintro ⟨w, ⟨x, hx, hxw⟩, hw⟩ h
          have hxeq : (¬ x ≤ q₀) = w := congrArg ULift.down hxw
          exact (hxeq.symm ▸ hw) ((le_sSup hx).trans h) }

/-- Auxiliary join-preserving map `of (ULift.{u} Prop) ⟶ P` sending `True` to `x` and
`False` to `⊥`. -/
private noncomputable def propIndicatorHom (P : SupLat.{u}) (x : P) :
    of (ULift.{u} Prop) ⟶ P := by
  classical
  exact ofHom
    { toFun := fun p ↦ if p.down then x else ⊥
      map_sSup' := fun S ↦ by
        by_cases h : ∃ p ∈ S, p.down
        · have hsSup : (sSup S).down := by
            rw [ULift.down_sSup, sSup_Prop_eq]
            obtain ⟨p, hpS, hp⟩ := h
            exact ⟨p.down, hpS, hp⟩
          rw [ite_eq_left_iff.mpr fun hc ↦ (hc hsSup).elim]
          apply le_antisymm
          · obtain ⟨p, hpS, hp⟩ := h
            refine le_sSup ⟨p, hpS, ?_⟩
            exact ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim
          · refine sSup_le ?_
            rintro _ ⟨p, _, rfl⟩
            dsimp only
            split_ifs
            · exact le_rfl
            · exact bot_le
        · have hsSup : ¬ (sSup S).down := by
            rw [ULift.down_sSup, sSup_Prop_eq]
            rintro ⟨q, hqS, hq⟩
            exact h ⟨ULift.up q, hqS, hq⟩
          rw [ite_eq_right_iff.mpr fun hc ↦ (hsSup hc).elim]
          apply le_antisymm bot_le
          refine sSup_le ?_
          rintro _ ⟨p, hpS, rfl⟩
          dsimp only
          have hp : ¬ p.down := fun hp ↦ h ⟨p, hpS, hp⟩
          rw [ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim] }

/-- Categorical epimorphisms in `SupLat.{u}` coincide with surjective suplattice morphisms. -/
theorem epi_iff_surjective {P Q : SupLat.{u}} (f : P ⟶ Q) :
    Epi f ↔ Function.Surjective f := by
  constructor
  · intro hEpi y₀
    let g₁ := notLeHom Q (f (homRightAdj f y₀))
    let g₂ := notLeHom Q y₀
    have hfg : f ≫ g₁ = f ≫ g₂ := by
      ext x
      change (¬ f x ≤ f (homRightAdj f y₀)) ↔ (¬ f x ≤ y₀)
      refine not_congr ?_
      constructor
      · exact fun h ↦ h.trans ((galoisConnection_homRightAdj f).l_u_le y₀)
      · exact fun h ↦ hom_monotone f ((galoisConnection_homRightAdj f x y₀).mp h)
    have hg : g₁ = g₂ := (cancel_epi f).mp hfg
    have hy₀ : (g₁ y₀).down = (g₂ y₀).down :=
      congrArg ULift.down (ConcreteCategory.congr_hom hg y₀)
    change (¬ y₀ ≤ f (homRightAdj f y₀)) = (¬ y₀ ≤ y₀) at hy₀
    have hle : y₀ ≤ f (homRightAdj f y₀) := by
      by_contra hnot
      have hfalse : ¬ y₀ ≤ y₀ := Eq.mp hy₀ hnot
      exact hfalse le_rfl
    exact ⟨homRightAdj f y₀,
      le_antisymm ((galoisConnection_homRightAdj f).l_u_le y₀) hle⟩
  · intro hsurj
    refine ⟨fun {R} g₁ g₂ hfg ↦ ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ConcreteCategory.congr_hom hfg x

/-- Categorical monomorphisms in `SupLat.{u}` coincide with injective suplattice morphisms. -/
theorem mono_iff_injective {P Q : SupLat.{u}} (f : P ⟶ Q) :
    Mono f ↔ Function.Injective f := by
  classical
  constructor
  · intro hMono x₁ x₂ hfx
    let g₁ := propIndicatorHom P x₁
    let g₂ := propIndicatorHom P x₂
    have hgf : g₁ ≫ f = g₂ ≫ f := by
      ext p
      change f (if p.down then x₁ else ⊥) = f (if p.down then x₂ else ⊥)
      split_ifs
      · exact hfx
      · rfl
    have hg : g₁ = g₂ := (cancel_mono f).mp hgf
    have ht := ConcreteCategory.congr_hom hg (ULift.up True)
    simpa [g₁, g₂, propIndicatorHom] using ht
  · intro hinj
    refine ⟨fun {R} g₁ g₂ hgf ↦ ?_⟩
    ext r
    exact hinj (ConcreteCategory.congr_hom hgf r)

end SupLat

/-! ### Part 3: Consequence Relations, Closure Operators, and Quotients -/

/-- An abstract consequence relation on a suplattice `P`: a preorder `rel` (`⊢`) on `P` extending
`≥` (`y ≤ x → rel x y`) and closed under arbitrary suprema (`rel x (sSup {y | rel x y})`). -/
structure SupConsequenceRel (P : Type u) [CompleteLattice P] : Type u where
  /-- The underlying binary entailment relation `x ⊢ y` on `P`. -/
  rel : P → P → Prop
  /-- Reflexivity: `x ⊢ x`. -/
  refl : ∀ x : P, rel x x
  /-- Transitivity: `x ⊢ y` and `y ⊢ z` imply `x ⊢ z`. -/
  trans : ∀ {x y z : P}, rel x y → rel y z → rel x z
  /-- Containment of the dual lattice order `≥`: `y ≤ x` implies `x ⊢ y`. -/
  ge_sub : ∀ {x y : P}, y ≤ x → rel x y
  /-- Join-closure of consequences: `x ⊢ sSup {y : P | x ⊢ y}`. -/
  sSup_closed : ∀ x : P, rel x (sSup {y : P | rel x y})

namespace SupConsequenceRel

/-- Readability alias for `c.rel x y` ("`x` implies `y` under `c`"). -/
abbrev Entails {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P) (x y : P) : Prop :=
  c.rel x y

/-- Unfolding lemma for `SupConsequenceRel.Entails`. -/
@[simp, grind =]
theorem entails_def {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P) (x y : P) :
    c.Entails x y ↔ c.rel x y :=
  Iff.rfl

/-- Extensionality of abstract consequence relations on `P`. -/
@[ext]
theorem ext {P : Type u} [CompleteLattice P] {c₁ c₂ : SupConsequenceRel P}
    (h : ∀ x y : P, c₁.rel x y ↔ c₂.rel x y) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  funext x y
  exact propext (h x y)

/-- Reflexivity of `c.rel` as a `@[simp]` lemma. -/
@[simp]
theorem rel_self {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P) (x : P) :
    c.rel x x :=
  c.refl x

/-- Any subset of `{y | c.rel x y}` has its supremum entailed by `x`. -/
theorem rel_sSup {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P) (x : P)
    {S : Set P} (hS : ∀ y ∈ S, c.rel x y) : c.rel x (sSup S) :=
  c.trans (c.sSup_closed x) (c.ge_sub (sSup_le_sSup hS))

/-- Every element entails `⊥`. -/
@[simp]
theorem rel_bot {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P) (x : P) :
    c.rel x ⊥ :=
  c.ge_sub bot_le

/-- Binary join of consequences: `x ⊢ y` and `x ⊢ z` imply `x ⊢ y ⊔ z`. -/
theorem rel_sup {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P) {x y z : P}
    (hy : c.rel x y) (hz : c.rel x z) : c.rel x (y ⊔ z) := by
  rw [← sSup_pair]
  exact c.rel_sSup x fun w hw ↦ by
    rcases hw with rfl | rfl
    · exact hy
    · exact hz

/-- Associated closure operator `γ(x) = sSup {y : P | c.rel x y}` of an abstract consequence
relation `c` on `P`. -/
def toClosureOperator {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P) :
    ClosureOperator P :=
  ClosureOperator.mk₂ (fun x ↦ sSup {y : P | c.rel x y})
    (fun x ↦ le_sSup (c.refl x))
    (fun _ y hxy ↦ sSup_le fun _ hxz ↦ le_sSup
      (c.trans (c.sSup_closed y) (c.trans (c.ge_sub hxy) hxz)))

/-- Explicit formula for `c.toClosureOperator x`. -/
@[simp, grind =]
theorem toClosureOperator_apply {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P)
    (x : P) : c.toClosureOperator x = sSup {y : P | c.rel x y} :=
  rfl

/-- Every element implies its closure under `c`. -/
theorem entails_closure {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P) (x : P) :
    c.Entails x (c.toClosureOperator x) :=
  c.sSup_closed x

/-- `x` entails `y` under `c` if and only if `y ≤ c.toClosureOperator x`. -/
theorem rel_iff_le_toClosureOperator {P : Type u} [CompleteLattice P] (c : SupConsequenceRel P)
    (x y : P) : c.rel x y ↔ y ≤ c.toClosureOperator x :=
  ⟨fun h ↦ le_sSup h, fun h ↦ c.trans (c.sSup_closed x) (c.ge_sub h)⟩

/-- An element `w : P` is closed under `c.toClosureOperator` if and only if every `y` entailed
by `w` satisfies `y ≤ w`. -/
theorem isClosed_iff_forall_entails_le {P : Type u} [CompleteLattice P]
    (c : SupConsequenceRel P) (w : P) :
    c.toClosureOperator.IsClosed w ↔ ∀ y : P, c.Entails w y → y ≤ w := by
  rw [ClosureOperator.isClosed_iff_closure_le, toClosureOperator_apply, sSup_le_iff]
  rfl

/-- Abstract consequence relation `x ⊢_j y ↔ y ≤ j x` induced by a closure operator `j` on `P`. -/
def ofClosureOperator {P : Type u} [CompleteLattice P] (j : ClosureOperator P) :
    SupConsequenceRel P where
  rel x y := y ≤ j x
  refl x := j.le_closure x
  trans {x _ _} hxy hyz := hyz.trans ((j.monotone hxy).trans_eq (j.idempotent x))
  ge_sub {x _} hyx := hyx.trans (j.le_closure x)
  sSup_closed _ := sSup_le fun _ hy ↦ hy

/-- Unfolding lemma for `SupConsequenceRel.ofClosureOperator`. -/
@[simp, grind =]
theorem ofClosureOperator_rel {P : Type u} [CompleteLattice P] (j : ClosureOperator P)
    (x y : P) : (ofClosureOperator j).rel x y ↔ y ≤ j x :=
  Iff.rfl

end SupConsequenceRel

/-- Bijective correspondence between abstract consequence relations and closure operators on a
suplattice `P`. -/
def consequenceRelEquivClosureOperator (P : Type u) [CompleteLattice P] :
    SupConsequenceRel P ≃ ClosureOperator P where
  toFun := SupConsequenceRel.toClosureOperator
  invFun := SupConsequenceRel.ofClosureOperator
  left_inv c := by
    ext x y
    exact (c.rel_iff_le_toClosureOperator x y).symm
  right_inv j := by
    ext x
    change sSup {y : P | y ≤ j x} = j x
    exact le_antisymm (sSup_le fun _ hy ↦ hy) (le_sSup le_rfl)

/-- Applying `consequenceRelEquivClosureOperator P` takes `c` to `c.toClosureOperator`. -/
@[simp, grind =]
theorem consequenceRelEquivClosureOperator_apply {P : Type u} [CompleteLattice P]
    (c : SupConsequenceRel P) (x : P) :
    consequenceRelEquivClosureOperator P c x = sSup {y : P | c.rel x y} :=
  rfl

/-- Applying `(consequenceRelEquivClosureOperator P).symm` takes `j` to `y ≤ j x`. -/
@[simp, grind =]
theorem consequenceRelEquivClosureOperator_symm_rel {P : Type u} [CompleteLattice P]
    (j : ClosureOperator P) (x y : P) :
    ((consequenceRelEquivClosureOperator P).symm j).rel x y ↔ y ≤ j x :=
  Iff.rfl

/-- Canonical `CompleteLattice` structure on the subtype `j.Closeds` of closed theories of a
closure operator `j : ClosureOperator P`, lifted via the Galois insertion `j.gi`. Joins in
`j.Closeds` are computed by applying `j` to the join in `P`, while meets agree with `P`. -/
instance closureClosedsCompleteLattice {P : Type u} [CompleteLattice P] (j : ClosureOperator P) :
    CompleteLattice j.Closeds :=
  j.gi.liftCompleteLattice

/-- In the lattice of closed theories `j.Closeds`, arbitrary joins are computed as the closure
`j (sSup (Subtype.val '' S))` of the join in `P`. -/
@[simp, grind =]
theorem closureCloseds_coe_sSup {P : Type u} [CompleteLattice P] (j : ClosureOperator P)
    (S : Set j.Closeds) : ((sSup S : j.Closeds) : P) = j (sSup (Subtype.val '' S)) :=
  rfl

/-- In the lattice of closed theories `j.Closeds`, arbitrary meets coincide with meets in `P`. -/
@[simp, grind =]
theorem closureCloseds_coe_sInf {P : Type u} [CompleteLattice P] (j : ClosureOperator P)
    (S : Set j.Closeds) : ((sInf S : j.Closeds) : P) = sInf (Subtype.val '' S) :=
  rfl

/-- Bundled suplattice `P_j` of closed theories associated to a closure operator `j` on `P`. -/
abbrev closedTheoriesSupLat {P : SupLat.{u}} (j : ClosureOperator P) : SupLat.{u} :=
  SupLat.of j.Closeds

/-- The canonical surjective suplattice morphism `j^* : P ⟶ closedTheoriesSupLat j` sending `x`
to its closure `⟨j x, j.isClosed_closure x⟩`. -/
def closureQuotientHom {P : SupLat.{u}} (j : ClosureOperator P) : P ⟶ closedTheoriesSupLat j :=
  SupLat.ofHom (sSupHomOfGaloisConnection j.gi.gc)

/-- Evaluation of `closureQuotientHom j` on `x : P`. -/
@[simp, grind =]
theorem closureQuotientHom_apply_coe {P : SupLat.{u}} (j : ClosureOperator P) (x : P) :
    (closureQuotientHom j x : P) = j x :=
  rfl

/-- `closureQuotientHom j` is surjective onto `closedTheoriesSupLat j`. -/
theorem closureQuotientHom_surjective {P : SupLat.{u}} (j : ClosureOperator P) :
    Function.Surjective (closureQuotientHom j) :=
  j.gi.l_surjective

/-- The right adjoint `j_*` of `closureQuotientHom j` is the subtype inclusion `j.Closeds → P`. -/
@[simp, grind =]
theorem homRightAdj_closureQuotientHom_apply {P : SupLat.{u}} (j : ClosureOperator P)
    (w : j.Closeds) : SupLat.homRightAdj (closureQuotientHom j) w = (w : P) :=
  (SupLat.galoisConnection_homRightAdj (closureQuotientHom j)).u_unique j.gi.gc fun _ ↦ rfl

/-- Raw representative of a suplattice surjection out of `P` in `SupLat.{u}`. -/
structure SupSurjOut (P : SupLat.{u}) : Type (u + 1) where
  /-- Codomain suplattice `Q`. -/
  cod : SupLat.{u}
  /-- Underlying suplattice morphism `e^* : P ⟶ Q`. -/
  hom : P ⟶ cod
  /-- Surjectivity of `hom`. -/
  surj : Function.Surjective hom

/-- Equivalence of surjections out of `P`: `s₁` and `s₂` represent the same quotient if there is
an isomorphism `iso : s₁.cod ≅ s₂.cod` in `SupLat.{u}` with `s₁.hom ≫ iso.hom = s₂.hom`. -/
def SupSurjOut.EquivRel {P : SupLat.{u}} (s₁ s₂ : SupSurjOut P) : Prop :=
  ∃ iso : s₁.cod ≅ s₂.cod, s₁.hom ≫ iso.hom = s₂.hom

/-- Setoid structure on `SupSurjOut P` identifying isomorphic surjections under `P`. -/
instance supSurjOutSetoid (P : SupLat.{u}) : Setoid (SupSurjOut P) where
  r := SupSurjOut.EquivRel
  iseqv :=
    { refl := fun s ↦ ⟨Iso.refl s.cod, Category.comp_id s.hom⟩
      symm := fun ⟨iso, h⟩ ↦ ⟨iso.symm, by
        rw [← h, Category.assoc, Iso.symm_hom, iso.hom_inv_id, Category.comp_id]⟩
      trans := fun ⟨iso₁, h₁⟩ ⟨iso₂, h₂⟩ ↦ ⟨iso₁.trans iso₂, by
        rw [Iso.trans_hom, ← Category.assoc, h₁, h₂]⟩ }

/-- A quotient of a suplattice `P` in `SupLat.{u}`: an isomorphism class of surjective suplattice
morphisms out of `P`. -/
def SupQuotient (P : SupLat.{u}) : Type (u + 1) :=
  Quotient (supSurjOutSetoid P)

/-- Construct a `SupQuotient P` from a target suplattice `Q`, a morphism `e : P ⟶ Q`, and a proof
that `e` is surjective. -/
def SupQuotient.mk {P Q : SupLat.{u}} (e : P ⟶ Q) (he : Function.Surjective e) :
    SupQuotient P :=
  Quotient.mk (supSurjOutSetoid P) ⟨Q, e, he⟩

/-- Two surjective morphisms out of `P` determine the same `SupQuotient P` if and only if they
are intertwined by an isomorphism in `SupLat.{u}`. -/
@[simp]
theorem SupQuotient.mk_eq_mk_iff {P Q₁ Q₂ : SupLat.{u}} (e₁ : P ⟶ Q₁)
    (he₁ : Function.Surjective e₁) (e₂ : P ⟶ Q₂) (he₂ : Function.Surjective e₂) :
    SupQuotient.mk e₁ he₁ = SupQuotient.mk e₂ he₂ ↔ ∃ iso : Q₁ ≅ Q₂, e₁ ≫ iso.hom = e₂ :=
  Quotient.eq

/-- Closure operator `x ↦ e_* (e^* x)` induced by any morphism `e : P ⟶ Q` in `SupLat.{u}`
(which in particular defines the closure operator of a quotient when `e` is surjective, and the
kernel closure operator in general). -/
def kerClosure {P Q : SupLat.{u}} (e : P ⟶ Q) : ClosureOperator P :=
  (SupLat.galoisConnection_homRightAdj e).closureOperator

/-- Explicit evaluation of `kerClosure e` at `x : P`. -/
@[simp, grind =]
theorem kerClosure_apply {P Q : SupLat.{u}} (e : P ⟶ Q) (x : P) :
    kerClosure e x = SupLat.homRightAdj e (e x) :=
  rfl

/-- Applying `e` after `kerClosure e` leaves `e x` unchanged (`e^* e_* e^* x = e^* x`). -/
@[grind =]
theorem apply_kerClosure {P Q : SupLat.{u}} (e : P ⟶ Q) (x : P) :
    e (kerClosure e x) = e x :=
  (SupLat.galoisConnection_homRightAdj e).l_u_l_eq_l x

/-- Closure operator on `P` extracted well-definedly from a suplattice quotient
`q : SupQuotient P`. -/
def SupQuotient.toClosureOperator {P : SupLat.{u}} (q : SupQuotient P) : ClosureOperator P :=
  Quotient.liftOn q (fun s ↦ kerClosure s.hom) fun s₁ s₂ ⟨iso, hcomp⟩ ↦ by
    ext x
    have hgc₁ := SupLat.galoisConnection_homRightAdj s₁.hom
    have hgc₂ := SupLat.galoisConnection_homRightAdj s₂.hom
    apply le_antisymm
    · rw [kerClosure_apply, kerClosure_apply, ← hgc₂.le_iff_le, ← hcomp, SupLat.comp_apply]
      exact SupLat.hom_monotone iso.hom (apply_kerClosure s₁.hom x).le
    · rw [kerClosure_apply, kerClosure_apply, ← hgc₁.le_iff_le]
      let a := s₁.hom (SupLat.homRightAdj s₂.hom (s₂.hom x))
      let b := s₁.hom x
      change a ≤ b
      have hle : s₂.hom (SupLat.homRightAdj s₂.hom (s₂.hom x)) ≤ s₂.hom x :=
        (apply_kerClosure s₂.hom x).le
      have h1 : iso.hom a = s₂.hom (SupLat.homRightAdj s₂.hom (s₂.hom x)) :=
        ConcreteCategory.congr_hom hcomp _
      have h2 : iso.hom b = s₂.hom x := ConcreteCategory.congr_hom hcomp x
      rw [← h1, ← h2] at hle
      have hinv : iso.inv (iso.hom a) ≤ iso.inv (iso.hom b) := SupLat.hom_monotone iso.inv hle
      have ha : iso.inv (iso.hom a) = a := ConcreteCategory.congr_hom iso.hom_inv_id a
      have hb : iso.inv (iso.hom b) = b := ConcreteCategory.congr_hom iso.hom_inv_id b
      rwa [ha, hb] at hinv

/-- Evaluating `SupQuotient.toClosureOperator` on `SupQuotient.mk e he` yields `kerClosure e`. -/
@[simp, grind =]
theorem SupQuotient.toClosureOperator_mk {P Q : SupLat.{u}} (e : P ⟶ Q)
    (he : Function.Surjective e) :
    (SupQuotient.mk e he).toClosureOperator = kerClosure e :=
  rfl

/-- Canonical order isomorphism `Q ≃o (kerClosure e).Closeds` for any surjective morphism
`e : P ⟶ Q` in `SupLat.{u}`, given by restricting the right adjoint `e_*`. -/
def surjectionOrderIsoCloseds {P Q : SupLat.{u}} (e : P ⟶ Q) (he : Function.Surjective e) :
    Q ≃o (kerClosure e).Closeds where
  toFun q :=
    ⟨SupLat.homRightAdj e q, by
      rw [(kerClosure e).isClosed_iff]
      exact (SupLat.galoisConnection_homRightAdj e).u_l_u_eq_u q⟩
  invFun w := e w.1
  left_inv q := apply_rightAdj_of_surjective he q
  right_inv w := by ext; exact w.2.closure_eq
  map_rel_iff' {q₁ q₂} := by
    have hinj := (SupLat.surjective_iff_injective_rightAdj e).mp he
    exact (injective_iff_orderEmbedding_of_galoisConnection_right
      (SupLat.galoisConnection_homRightAdj e)).mp hinj q₁ q₂

/-- Bijective correspondence between closure operators on a suplattice `P` and quotients
`SupQuotient P` in `SupLat.{u}`. -/
def closureOperatorEquivSupQuotient (P : SupLat.{u}) :
    ClosureOperator P ≃ SupQuotient P where
  toFun j := SupQuotient.mk (closureQuotientHom j) (closureQuotientHom_surjective j)
  invFun := SupQuotient.toClosureOperator
  left_inv j := by
    ext x
    change SupLat.homRightAdj (closureQuotientHom j) (closureQuotientHom j x) = j x
    rw [homRightAdj_closureQuotientHom_apply, closureQuotientHom_apply_coe]
  right_inv q := by
    refine Quotient.inductionOn q fun s ↦ ?_
    change SupQuotient.mk (closureQuotientHom (kerClosure s.hom))
      (closureQuotientHom_surjective (kerClosure s.hom)) = SupQuotient.mk s.hom s.surj
    rw [SupQuotient.mk_eq_mk_iff]
    refine ⟨(SupLat.Iso.mk (surjectionOrderIsoCloseds s.hom s.surj)).symm, ?_⟩
    ext x
    exact apply_kerClosure s.hom x

/-- Composite bijective correspondence between abstract consequence relations on `P` and
quotients `SupQuotient P` of `P` in `SupLat.{u}`. -/
def consequenceRelEquivSupQuotient (P : SupLat.{u}) :
    SupConsequenceRel P ≃ SupQuotient P :=
  (consequenceRelEquivClosureOperator P).trans (closureOperatorEquivSupQuotient P)

/-! ### Part 4: Image Factorization in `SupLat` -/

/-- The image suplattice `P_ε` of a morphism `e : P ⟶ Q` in `SupLat.{u}`, defined as the
lattice of closed elements of the kernel closure operator `kerClosure e`. -/
abbrev imageSupLat {P Q : SupLat.{u}} (e : P ⟶ Q) : SupLat.{u} :=
  closedTheoriesSupLat (kerClosure e)

/-- The surjective factor `ε^* : P ⟶ imageSupLat e` in the canonical image factorization of
`e : P ⟶ Q`. -/
def factorSurj {P Q : SupLat.{u}} (e : P ⟶ Q) : P ⟶ imageSupLat e :=
  closureQuotientHom (kerClosure e)

/-- Explicit right adjoint `y ↦ ⟨e_* (e^* (e_* y)), _⟩` of the injective factor
`imageSupLat e ⟶ Q`. -/
def factorInjRightAdj {P Q : SupLat.{u}} (e : P ⟶ Q) : Q → (kerClosure e).Closeds :=
  fun y ↦ ⟨SupLat.homRightAdj e y, by
    rw [(kerClosure e).isClosed_iff]
    change SupLat.homRightAdj e (e (SupLat.homRightAdj e y)) = SupLat.homRightAdj e y
    exact (SupLat.galoisConnection_homRightAdj e).u_l_u_eq_u y⟩

/-- `factorInjRightAdj e y` coincides with `ε^*(e_*(y)) = e_* e^* e_* y` as in the source proof. -/
@[simp, grind =]
theorem factorInjRightAdj_coe {P Q : SupLat.{u}} (e : P ⟶ Q) (y : Q) :
    (factorInjRightAdj e y : P) = kerClosure e (SupLat.homRightAdj e y) :=
  ((SupLat.galoisConnection_homRightAdj e).u_l_u_eq_u y).symm

/-- Galois connection `(fun w : (kerClosure e).Closeds ↦ e w.1) ⊣ factorInjRightAdj e`. -/
theorem galoisConnection_factorInj {P Q : SupLat.{u}} (e : P ⟶ Q) :
    GaloisConnection (fun w : (kerClosure e).Closeds ↦ e w.1) (factorInjRightAdj e) :=
  fun w y ↦ SupLat.galoisConnection_homRightAdj e w.1 y

/-- The injective factor `e_ε^* : imageSupLat e ⟶ Q` in the canonical image factorization of
`e : P ⟶ Q`, restricting `e` to `imageSupLat e`. -/
def factorInj {P Q : SupLat.{u}} (e : P ⟶ Q) : imageSupLat e ⟶ Q :=
  SupLat.ofHom (sSupHomOfGaloisConnection (galoisConnection_factorInj e))

/-- Evaluation of `factorInj e` on `w : imageSupLat e`. -/
@[simp, grind =]
theorem factorInj_apply {P Q : SupLat.{u}} (e : P ⟶ Q) (w : (kerClosure e).Closeds) :
    factorInj e w = e w.1 :=
  rfl

/-- `factorInjRightAdj e` is equal to `SupLat.homRightAdj (factorInj e)`. -/
@[simp]
theorem homRightAdj_factorInj {P Q : SupLat.{u}} (e : P ⟶ Q) (y : Q) :
    SupLat.homRightAdj (factorInj e) y = factorInjRightAdj e y :=
  (SupLat.galoisConnection_homRightAdj (factorInj e)).u_unique
    (galoisConnection_factorInj e) fun _ ↦ rfl

/-- Image factorization identity `factorSurj e ≫ factorInj e = e` in `SupLat.{u}`. -/
@[simp, reassoc]
theorem factorSurj_comp_factorInj {P Q : SupLat.{u}} (e : P ⟶ Q) :
    factorSurj e ≫ factorInj e = e := by
  ext x
  exact apply_kerClosure e x

/-- `factorSurj e` is surjective. -/
theorem factorSurj_surjective {P Q : SupLat.{u}} (e : P ⟶ Q) :
    Function.Surjective (factorSurj e) :=
  closureQuotientHom_surjective (kerClosure e)

/-- `factorInj e` is injective. -/
theorem factorInj_injective {P Q : SupLat.{u}} (e : P ⟶ Q) :
    Function.Injective (factorInj e) := by
  intro w₁ w₂ h
  apply Subtype.ext
  exact w₁.2.closure_eq.symm.trans ((congrArg (SupLat.homRightAdj e) h).trans w₂.2.closure_eq)

/-- Categorical epimorphism instance on `factorSurj e`. -/
instance factorSurj_epi {P Q : SupLat.{u}} (e : P ⟶ Q) : Epi (factorSurj e) :=
  (SupLat.epi_iff_surjective (factorSurj e)).mpr (factorSurj_surjective e)

/-- Categorical monomorphism instance on `factorInj e`. -/
instance factorInj_mono {P Q : SupLat.{u}} (e : P ⟶ Q) : Mono (factorInj e) :=
  (SupLat.mono_iff_injective (factorInj e)).mpr (factorInj_injective e)

/-- Essential uniqueness of surjection--injection factorizations in `SupLat.{u}`: for any
factorization `e = p ≫ m` with `p` surjective and `m` injective, there is a mediating isomorphism
`iso : imageSupLat e ≅ R` commuting with both triangles (`factorSurj e ≫ iso.hom = p` and
`iso.hom ≫ m = factorInj e`). -/
def imageFactorization_iso {P Q R : SupLat.{u}} (e : P ⟶ Q) (p : P ⟶ R) (m : R ⟶ Q)
    (hp : Function.Surjective p) (hm : Function.Injective m) (hpm : p ≫ m = e) :
    { iso : imageSupLat e ≅ R //
      factorSurj e ≫ iso.hom = p ∧ iso.hom ≫ m = factorInj e } := by
  have hker : kerClosure p = kerClosure e := by
    ext x
    have hgcP := SupLat.galoisConnection_homRightAdj p
    have hgcE := SupLat.galoisConnection_homRightAdj e
    have hembM := (injective_iff_orderEmbedding_of_galoisConnection_left
      (SupLat.galoisConnection_homRightAdj m)).mp hm
    apply le_antisymm
    · rw [kerClosure_apply, kerClosure_apply, ← hgcE.le_iff_le, ← hpm, SupLat.comp_apply]
      exact SupLat.hom_monotone m (apply_kerClosure p x).le
    · rw [kerClosure_apply, kerClosure_apply, ← hgcP.le_iff_le, ← hembM]
      have hle : e (SupLat.homRightAdj e (e x)) ≤ e x := (apply_kerClosure e x).le
      have h1 : m (p (SupLat.homRightAdj e (e x))) = e (SupLat.homRightAdj e (e x)) :=
        ConcreteCategory.congr_hom hpm _
      have h2 : m (p x) = e x := ConcreteCategory.congr_hom hpm x
      rwa [h1, h2]
  let oe₁ : R ≃o (kerClosure p).Closeds := surjectionOrderIsoCloseds p hp
  let oe₂ : (kerClosure p).Closeds ≃o (kerClosure e).Closeds :=
    { toFun := fun w ↦ ⟨w.1, hker ▸ w.2⟩
      invFun := fun w ↦ ⟨w.1, hker.symm ▸ w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let iso : imageSupLat e ≅ R := SupLat.Iso.mk (oe₁.trans oe₂).symm
  have htri₁ : factorSurj e ≫ iso.hom = p := by
    ext x
    change p (kerClosure e x) = p x
    rw [← hker]
    exact apply_kerClosure p x
  have htri₂ : iso.hom ≫ m = factorInj e := by
    rw [← cancel_epi (factorSurj e), ← Category.assoc, htri₁, hpm, factorSurj_comp_factorInj]
  exact ⟨iso, htri₁, htri₂⟩

/-- Uniqueness of the mediating isomorphism between any surjection--injection factorization of `e`
and the canonical factorization `factorSurj e ≫ factorInj e`. -/
theorem imageFactorization_iso_unique {P Q R : SupLat.{u}} (e : P ⟶ Q) (p : P ⟶ R)
    {i₁ i₂ : imageSupLat e ≅ R}
    (h₁ : factorSurj e ≫ i₁.hom = p) (h₂ : factorSurj e ≫ i₂.hom = p) :
    i₁ = i₂ := by
  ext w
  exact ConcreteCategory.congr_hom ((cancel_epi (factorSurj e)).mp (h₁.trans h₂.symm)) w

/-! ### Part 5: Covariant Powerset Monad and Equivalence `SupLat ≌ setTypeMonad.Algebra` -/

/-- The `setTypeMonad`-algebra associated to a suplattice `P`, with structure map `sSup`. -/
def supLatToSetMonadAlgObj (P : SupLat.{u}) : Monad.setTypeMonad.{u}.Algebra where
  A := P.carrier
  a := ↾(sSup : Set P.carrier → P.carrier)
  unit := by ext x; exact sSup_singleton
  assoc := by
    ext 𝒜
    let ℬ : Set (Set P.carrier) := 𝒜
    change sSup (⋃₀ ℬ) = sSup (sSup '' ℬ)
    rw [sSup_sUnion, sSup_image]

/-- Functor `SupLat.{u} ⥤ setTypeMonad.{u}.Algebra` equipping a suplattice `P` with its supremum
structure map `sSup : Set P → P`. -/
def supLatToSetMonadAlg : SupLat.{u} ⥤ Monad.setTypeMonad.{u}.Algebra where
  obj := supLatToSetMonadAlgObj
  map {P Q} f :=
    { f := ↾(f : P.carrier → Q.carrier)
      h := by ext S; exact (SupLat.hom_map_sSup f S).symm }

/-- Carrier of `supLatToSetMonadAlg.obj P` is `P.carrier`. -/
@[simp, grind =]
theorem supLatToSetMonadAlg_obj_A (P : SupLat.{u}) :
    (supLatToSetMonadAlg.obj P).A = P.carrier :=
  rfl

/-- Structure map of `supLatToSetMonadAlg.obj P` evaluates `sSup`. -/
@[simp, grind =]
theorem supLatToSetMonadAlg_obj_a_apply (P : SupLat.{u}) (S : Set P.carrier) :
    (dsimp% (supLatToSetMonadAlg.obj P).a S) = sSup S :=
  rfl

/-- Underlying partial order on the carrier `α.A` of an Eilenberg--Moore algebra `α` for
`setTypeMonad.{u}`, given by `x ≤ y ↔ α.a {x, y} = y`. -/
@[instance_reducible]
def partialOrderOfSetMonadAlg (α : Monad.setTypeMonad.{u}.Algebra) : PartialOrder α.A where
  le x y := α.a ({x, y} : Set α.A) = y
  le_refl x := by
    have hunit : α.a ({x} : Set α.A) = x := congrArg (fun g : α.A ⟶ α.A ↦ g x) α.unit
    rw [Set.pair_eq_singleton, hunit]
  le_antisymm x y hxy hyx := by rw [← hyx, Set.pair_comm, hxy]
  le_trans x y z hxy hyz := by
    let σ : Set α.A → α.A := α.a
    have hunit : ∀ a : α.A, σ {a} = a := fun a ↦ congrArg (fun g : α.A ⟶ α.A ↦ g a) α.unit
    have hassoc : ∀ 𝒜 : Set (Set α.A), σ (⋃₀ 𝒜) = σ (σ '' 𝒜) := fun 𝒜 ↦
      congrArg (fun g : Set (Set α.A) ⟶ α.A ↦ g 𝒜) α.assoc
    change σ {x, y} = y at hxy; change σ {y, z} = z at hyz; change σ {x, z} = z
    let 𝒜₁ : Set (Set α.A) := {{x, y}, {y, z}}
    have hu₁ : ⋃₀ 𝒜₁ = ({x, y, z} : Set α.A) := by ext w; aesop
    have himg₁ : σ '' 𝒜₁ = ({y, z} : Set α.A) := by
      ext w; simp only [𝒜₁, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨T, rfl | rfl, rfl⟩
        · exact Or.inl hxy
        · exact Or.inr hyz
      · rintro (rfl | rfl)
        · exact ⟨{x, w}, Or.inl rfl, hxy⟩
        · exact ⟨{y, w}, Or.inr rfl, hyz⟩
    let 𝒜₂ : Set (Set α.A) := {{x}, {y, z}}
    have hu₂ : ⋃₀ 𝒜₂ = ({x, y, z} : Set α.A) := by ext w; aesop
    have himg₂ : σ '' 𝒜₂ = ({x, z} : Set α.A) := by
      ext w; simp only [𝒜₂, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨T, rfl | rfl, rfl⟩
        · exact Or.inl (hunit x)
        · exact Or.inr hyz
      · rintro (rfl | rfl)
        · exact ⟨{w}, Or.inl rfl, hunit w⟩
        · exact ⟨{y, w}, Or.inr rfl, hyz⟩
    rw [← himg₂, ← hassoc 𝒜₂, hu₂, ← hu₁, hassoc 𝒜₁, himg₁, hyz]

/-- Construct a `CompleteLattice` on the carrier `α.A` of any Eilenberg--Moore algebra `α` for
`setTypeMonad.{u}`: the partial order is `partialOrderOfSetMonadAlg α` and arbitrary suprema are
given directly by `sSup S = α.a S`. -/
@[instance_reducible]
def completeLatticeOfSetMonadAlg (α : Monad.setTypeMonad.{u}.Algebra) :
    CompleteLattice α.A :=
  let _ : PartialOrder α.A := partialOrderOfSetMonadAlg α
  let _ : SupSet α.A := ⟨fun S ↦ α.a S⟩
  completeLatticeOfSup α.A fun S ↦ by
    let σ : Set α.A → α.A := α.a
    have hunit : ∀ a : α.A, σ {a} = a := fun a ↦ congrArg (fun g : α.A ⟶ α.A ↦ g a) α.unit
    have hassoc : ∀ 𝒜 : Set (Set α.A), σ (⋃₀ 𝒜) = σ (σ '' 𝒜) := fun 𝒜 ↦
      congrArg (fun g : Set (Set α.A) ⟶ α.A ↦ g 𝒜) α.assoc
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · change σ {x, σ S} = σ S
      let 𝒜 : Set (Set α.A) := {{x}, S}
      have hu : ⋃₀ 𝒜 = S := by ext w; aesop
      have himg : σ '' 𝒜 = {x, σ S} := by
        ext w; simp only [𝒜, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨T, rfl | rfl, rfl⟩
          · exact Or.inl (hunit x)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨{w}, Or.inl rfl, hunit w⟩
          · exact ⟨S, Or.inr rfl, rfl⟩
      rw [← himg, ← hassoc 𝒜, hu]
    · change σ {σ S, y} = y
      let 𝒜 : Set (Set α.A) := (fun x ↦ ({x, y} : Set α.A)) '' S ∪ {{y}}
      have hu : ⋃₀ 𝒜 = S ∪ {y} := by ext w; aesop
      have himg : σ '' 𝒜 = {y} := by
        ext w; simp only [𝒜, Set.mem_image, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨T, (⟨x, hxS, rfl⟩ | rfl), rfl⟩
          · exact hy hxS
          · exact hunit y
        · rintro rfl
          exact ⟨{w}, Or.inr rfl, hunit w⟩
      let ℬ : Set (Set α.A) := {S, {y}}
      have huℬ : ⋃₀ ℬ = S ∪ {y} := by ext w; simp [ℬ]
      have himgℬ : σ '' ℬ = {σ S, y} := by
        ext w; simp only [ℬ, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨T, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (hunit y)
        · rintro (rfl | rfl)
          · exact ⟨S, Or.inl rfl, rfl⟩
          · exact ⟨{w}, Or.inr rfl, hunit w⟩
      rw [← himgℬ, ← hassoc ℬ, huℬ, ← hu, hassoc 𝒜, himg, hunit]

/-- In `completeLatticeOfSetMonadAlg α`, the supremum `sSup S` is definitionally `α.a S`. -/
@[simp, grind =]
theorem completeLatticeOfSetMonadAlg_sSup (α : Monad.setTypeMonad.{u}.Algebra) (S : Set α.A) :
    @sSup α.A (completeLatticeOfSetMonadAlg α).toSupSet S = α.a S :=
  rfl

/-- In `completeLatticeOfSetMonadAlg α`, `x ≤ y` iff `α.a {x, y} = y`. -/
theorem completeLatticeOfSetMonadAlg_le_iff (α : Monad.setTypeMonad.{u}.Algebra) (x y : α.A) :
    @LE.le α.A (completeLatticeOfSetMonadAlg α).toLE x y ↔ α.a ({x, y} : Set α.A) = y :=
  Iff.rfl

/-- Functor `setTypeMonad.{u}.Algebra ⥤ SupLat.{u}` sending a powerset-monad algebra `(X, α)`
to `X` equipped with `completeLatticeOfSetMonadAlg α`. -/
def setMonadAlgToSupLat : Monad.setTypeMonad.{u}.Algebra ⥤ SupLat.{u} where
  obj α := @SupLat.of α.A (completeLatticeOfSetMonadAlg α)
  map {α β} φ :=
    let _ : CompleteLattice α.A := completeLatticeOfSetMonadAlg α
    let _ : CompleteLattice β.A := completeLatticeOfSetMonadAlg β
    SupLat.ofHom
      { toFun := φ.f
        map_sSup' := fun S ↦ (congrArg (fun g : Set α.A ⟶ β.A ↦ g S) φ.h).symm }

/-- Carrier of `setMonadAlgToSupLat.obj α` is `α.A`. -/
@[simp, grind =]
theorem setMonadAlgToSupLat_obj_carrier (α : Monad.setTypeMonad.{u}.Algebra) :
    (setMonadAlgToSupLat.obj α).carrier = α.A :=
  rfl

/-- Strict object-level inverse law: `supLatToSetMonadAlg.obj (setMonadAlgToSupLat.obj α) = α`. -/
@[simp]
theorem supLatToSetMonadAlg_obj_setMonadAlgToSupLat_obj
    (α : Monad.setTypeMonad.{u}.Algebra) :
    supLatToSetMonadAlg.obj (setMonadAlgToSupLat.obj α) = α := by
  rcases α with ⟨A, a, unit, assoc⟩
  have ha : ↾(@sSup A (completeLatticeOfSetMonadAlg ⟨A, a, unit, assoc⟩).toSupSet) = a := by
    ext S; rfl
  change Monad.Algebra.mk A
    (↾(@sSup A (completeLatticeOfSetMonadAlg ⟨A, a, unit, assoc⟩).toSupSet)) _ _ =
    Monad.Algebra.mk A a unit assoc
  congr

/-- Strict object-level inverse law: `setMonadAlgToSupLat.obj (supLatToSetMonadAlg.obj P) = P`,
using `completeLattice_ext` (`CompleteLattice` structures with identical `≤` are equal). -/
@[simp]
theorem setMonadAlgToSupLat_obj_supLatToSetMonadAlg_obj (P : SupLat.{u}) :
    setMonadAlgToSupLat.obj (supLatToSetMonadAlg.obj P) = P := by
  have hle : ∀ x y : P.carrier,
      @LE.le P.carrier (completeLatticeOfSetMonadAlg (supLatToSetMonadAlg.obj P)).toLE x y ↔
      x ≤ y := by
    intro x y
    change sSup ({x, y} : Set P.carrier) = y ↔ x ≤ y
    rw [sSup_pair, sup_eq_right]
  have hstr : completeLatticeOfSetMonadAlg (supLatToSetMonadAlg.obj P) = P.str :=
    completeLattice_ext hle
  cases P
  dsimp [setMonadAlgToSupLat] at hstr ⊢
  congr

/-- Component isomorphism `P ≅ setMonadAlgToSupLat.obj (supLatToSetMonadAlg.obj P)` in `SupLat`
with underlying identity map on `P.carrier`. -/
def supLatSetMonadUnitApp (P : SupLat.{u}) :
    P ≅ setMonadAlgToSupLat.obj (supLatToSetMonadAlg.obj P) where
  hom :=
    ({ toFun := _root_.id
       map_sSup' := fun S ↦ by
         change sSup S = sSup (_root_.id '' S)
         rw [Set.image_id] } :
      sSupHom P (setMonadAlgToSupLat.obj (supLatToSetMonadAlg.obj P)))
  inv :=
    ({ toFun := _root_.id
       map_sSup' := fun S ↦ by
         change sSup S = sSup (_root_.id '' S)
         rw [Set.image_id] } :
      sSupHom (setMonadAlgToSupLat.obj (supLatToSetMonadAlg.obj P)) P)
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

/-- Explicit natural isomorphism `𝟭 SupLat.{u} ≅ supLatToSetMonadAlg ⋙ setMonadAlgToSupLat`
whose components preserve the underlying identity function on carriers. -/
def supLatSetMonadUnitIso :
    𝟭 SupLat.{u} ≅ supLatToSetMonadAlg.{u} ⋙ setMonadAlgToSupLat.{u} :=
  NatIso.ofComponents supLatSetMonadUnitApp (fun _ ↦ by ext x; rfl)

/-- Component isomorphism `supLatToSetMonadAlg.obj (setMonadAlgToSupLat.obj α) ≅ α` in
`setTypeMonad.Algebra` with underlying identity map on `α.A`. -/
def supLatSetMonadCounitApp (α : Monad.setTypeMonad.{u}.Algebra) :
    supLatToSetMonadAlg.obj (setMonadAlgToSupLat.obj α) ≅ α where
  hom :=
    { f := ↾(_root_.id : α.A → α.A)
      h := by
        ext S
        let T : Set α.A := S
        change α.a (_root_.id '' T) = α.a T
        rw [Set.image_id] }
  inv :=
    { f := ↾(_root_.id : α.A → α.A)
      h := by
        ext S
        let T : Set α.A := S
        change α.a (_root_.id '' T) = α.a T
        rw [Set.image_id] }
  hom_inv_id := by apply Monad.Algebra.Hom.ext; ext x; rfl
  inv_hom_id := by apply Monad.Algebra.Hom.ext; ext x; rfl

/-- Explicit natural isomorphism `setMonadAlgToSupLat ⋙ supLatToSetMonadAlg ≅ 𝟭 _`
whose components are identity carrier maps. -/
def supLatSetMonadCounitIso :
    setMonadAlgToSupLat.{u} ⋙ supLatToSetMonadAlg.{u} ≅
      𝟭 Monad.setTypeMonad.{u}.Algebra :=
  NatIso.ofComponents supLatSetMonadCounitApp
    (fun _ ↦ by apply Monad.Algebra.Hom.ext; ext x; rfl)

/-- Categorical equivalence (and strict object-level bijection) between `SupLat.{u}` and the
Eilenberg--Moore category `setTypeMonad.{u}.Algebra` of algebras for the covariant powerset
monad. -/
def supLatEquivSetMonadAlg : SupLat.{u} ≌ Monad.setTypeMonad.{u}.Algebra where
  functor := supLatToSetMonadAlg
  inverse := setMonadAlgToSupLat
  unitIso := supLatSetMonadUnitIso
  counitIso := supLatSetMonadCounitIso
  functor_unitIso_comp _ := by apply Monad.Algebra.Hom.ext; ext x; rfl

/-- Natural isomorphism witnessing that `supLatToSetMonadAlg` commutes with the forgetful
functors to `Type u`, together with strict object-level equality. -/
def supLatToSetMonadAlgCompForgetIso :
    supLatToSetMonadAlg.{u} ⋙ Monad.setTypeMonad.{u}.forget ≅ forgetSupLat.{u} :=
  NatIso.ofComponents (fun P ↦ Iso.refl P.carrier) (fun _ ↦ by ext x; rfl)

/-- Natural isomorphism witnessing that `setMonadAlgToSupLat` commutes with the forgetful
functors to `Type u`, together with strict object-level equality. -/
def setMonadAlgToSupLatCompForgetIso :
    setMonadAlgToSupLat.{u} ⋙ forgetSupLat.{u} ≅ Monad.setTypeMonad.{u}.forget :=
  NatIso.ofComponents (fun α ↦ Iso.refl α.A) (fun _ ↦ by ext x; rfl)

/-- The free suplattice functor `P : Type u ⥤ SupLat.{u}` sending a set `X` to its powerset
`SupLat.of (Set X)` ordered by inclusion, and `f : X ⟶ Y` to direct image `Set.image f`. -/
def freeSupLat : Type u ⥤ SupLat.{u} where
  obj X := SupLat.of (Set X)
  map {X Y} f := SupLat.ofHom
    { toFun := Set.image f
      map_sSup' := fun _ ↦ Set.image_sUnion }
  map_id X := by
    ext S x
    change x ∈ (𝟙 X : X → X) '' S ↔ x ∈ S
    simp
  map_comp {X Y Z} f g := by
    ext S z
    change z ∈ (f ≫ g : X → Z) '' S ↔ z ∈ g '' (f '' S)
    rw [Set.image_image]
    rfl

/-- Carrier of `freeSupLat.obj X` is `Set X`. -/
@[simp, grind =]
theorem freeSupLat_obj_carrier (X : Type u) : (freeSupLat.obj X).carrier = Set X :=
  rfl

/-- Morphism action of `freeSupLat` on `f : X ⟶ Y` sends `S : Set X` to `f '' S`. -/
@[simp, grind =]
theorem freeSupLat_map_apply {X Y : Type u} (f : X ⟶ Y) (S : Set X) :
    (dsimp% freeSupLat.map f S) = f '' S :=
  rfl

/-- Join-extension morphism `SupLat.of (Set X) ⟶ P` induced by any function `h : X → P`,
sending `S : Set X` to `sSup (h '' S)`. -/
def extendToSupLat {X : Type u} {P : SupLat.{u}} (h : X → P.carrier) :
    SupLat.of (Set X) ⟶ P :=
  SupLat.ofHom
    { toFun := fun S ↦ @sSup P.carrier P.str.toSupSet (h '' S)
      map_sSup' := fun 𝒜 ↦ by
        change sSup (h '' sSup 𝒜) = sSup ((fun S ↦ sSup (h '' S)) '' 𝒜)
        rw [Set.sSup_eq_sUnion, Set.image_sUnion, sSup_sUnion]
        apply le_antisymm
        · refine iSup₂_le fun T hT ↦ ?_
          obtain ⟨S, hS𝒜, rfl⟩ := hT
          exact le_sSup ⟨S, hS𝒜, rfl⟩
        · refine sSup_le ?_
          rintro _ ⟨S, hS𝒜, rfl⟩
          exact le_iSup₂_of_le (h '' S) ⟨S, hS𝒜, rfl⟩ le_rfl }

/-- Evaluation of `extendToSupLat h` at `S : Set X`. -/
@[simp, grind =]
theorem extendToSupLat_apply {X : Type u} {P : SupLat.{u}} (h : X → P.carrier) (S : Set X) :
    extendToSupLat h S = @sSup P.carrier P.str.toSupSet (h '' S) :=
  rfl

/-- The free--forgetful adjunction `freeSupLat ⊣ forgetSupLat`, exhibiting `Set X` as the free
suplattice generated by `X`. -/
def freeSupLatAdj : freeSupLat.{u} ⊣ forgetSupLat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X P ↦
        { toFun := fun g ↦ ↾fun x ↦ g ({x} : Set X)
          invFun := fun h ↦ extendToSupLat (fun x ↦ h x)
          left_inv := fun g ↦ by
            let g' : SupLat.of (Set X) ⟶ P := g
            ext S
            change @sSup P.carrier P.str.toSupSet ((fun x : X ↦ g' ({x} : Set X)) '' S) = g' S
            have hS : S = sSup ((fun x : X ↦ ({x} : Set X)) '' S) := by
              rw [Set.sSup_eq_sUnion]; ext x; simp
            conv_rhs => rw [hS]
            rw [SupLat.hom_map_sSup g', Set.image_image]
          right_inv := fun h ↦ by
            let h' : X → P.carrier := fun x ↦ h x
            ext x
            change @sSup P.carrier P.str.toSupSet (h' '' ({x} : Set X)) = h' x
            rw [Set.image_singleton]
            exact sSup_singleton }
      homEquiv_naturality_left_symm := fun {X' X P} f h ↦ by
        let h' : X → P.carrier := fun x ↦ h x
        let f' : X' → X := fun x' ↦ f x'
        ext S
        let T : Set X' := S
        change @sSup P.carrier P.str.toSupSet ((fun x' ↦ h' (f' x')) '' T) =
          @sSup P.carrier P.str.toSupSet (h' '' (f' '' T))
        rw [Set.image_image]
      homEquiv_naturality_right := fun {X P Q} g k ↦ by ext x; rfl }

/-- Unit of `freeSupLatAdj` sends `x : X` to the singleton `{x} : Set X`. -/
@[simp, grind =]
theorem freeSupLatAdj_unit_app_apply (X : Type u) (x : X) :
    (dsimp% freeSupLatAdj.{u}.unit.app X x) = ({x} : Set X) :=
  rfl

/-- Counit of `freeSupLatAdj` at `P` is `sSup : Set P → P`. -/
@[simp, grind =]
theorem freeSupLatAdj_counit_app_apply (P : SupLat.{u}) (S : Set P.carrier) :
    (dsimp% freeSupLatAdj.{u}.counit.app P S) = @sSup P.carrier P.str.toSupSet S := by
  change extendToSupLat (fun x : P.carrier ↦ x) S = @sSup P.carrier P.str.toSupSet S
  rw [extendToSupLat_apply, Set.image_id']

/-- Monad isomorphism identifying the monad `freeSupLatAdj.toMonad` induced by the free--forgetful
suplattice adjunction with the covariant powerset monad `CategoryTheory.Monad.setTypeMonad`. -/
def freeSupLatAdjToMonadIsoSetTypeMonad :
    freeSupLatAdj.{u}.toMonad ≅ Monad.setTypeMonad.{u} :=
  MonadIso.mk
    (NatIso.ofComponents
      (fun X ↦
        { hom := ↾(_root_.id : Set X → Set X)
          inv := ↾(_root_.id : Set X → Set X) })
      (fun _ ↦ by ext S; rfl))
    (fun _ ↦ by ext x; rfl)
    (fun X ↦ by
      ext 𝒜
      let ℬ : Set (Set X) := 𝒜
      have hLHS : ((freeSupLatAdj.{u}.toMonad.μ.app X) 𝒜 : Set X) =
          freeSupLatAdj.{u}.counit.app (freeSupLat.obj X) ℬ := rfl
      have hRHS : (⋃₀ ((_root_.id : Set X → Set X) '' ℬ) : Set X) = ⋃₀ ℬ := by
        rw [Set.image_id]
      exact (hLHS.trans (freeSupLatAdj_counit_app_apply (freeSupLat.obj X) ℬ)).trans
        ((Set.sSup_eq_sUnion (S := ℬ)).trans hRHS.symm))

end Papers.arxiv_2109_04291

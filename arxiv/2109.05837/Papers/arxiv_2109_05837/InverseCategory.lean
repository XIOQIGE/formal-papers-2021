module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostia Chardonnet, Louis Lemonnier, Benoît
   Valiron, "Categorical Semantics of Reversible Pattern-Matching", arXiv:2109.05837,
   https://arxiv.org/abs/2109.05837, DOI: https://doi.org/10.4204/EPTCS.351.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Data.PFun
public import Mathlib.Data.Set.Image
public import TauCeti.CategoryTheory.Dagger.Basic

/-!
# Restriction, Inverse, and Join Inverse Categories (`arXiv:2109.05837`, Section 2)

This module formalizes restriction categories, restriction functors, inverse categories,
restriction and inverse compatibility, the canonical partial order on hom-sets, joins,
and zero morphisms from Section 2 of Chardonnet, Lemonnier,
and Valiron (`arXiv:2109.05837`).

Note on composition order: Mathlib's `CategoryTheory` uses diagrammatic composition
`f ≫ g` for mathematical `g ∘ f`.

## Main definitions

- `RestrictionCategory`, `IsTotal`: restriction structure (`def:restr`).
- `trivialRestrictionCategory`, `Pfn`: total restriction structure and the category of sets
  and partial functions (Section 2.1 Example).
- `IsRestrictionFunctor`: restriction-preserving functors (`def:restfun`).
- `InverseCategory`, `InverseCategory.toDaggerCategory`: inverse categories (`def:invcat`)
  and their induced `TauCeti.DaggerCategory` structure.
- `ResCompat`, `InvCompat`, `SetResCompat`, `SetInvCompat`: restriction and inverse
  compatibility (`def:restcomp`).
- `ResLE`: partial order `f ≤ g` on parallel morphisms (`def:order`).
- `JoinRestrictionCategory`, `JoinInverseCategory`: join restriction and join inverse
  categories (`def:join`), together with `binJoin` and `zeroHom` (`def:zero`).

## Main results

- `pinv_unique`, `idem_eq_res`, `functor_pinv`, `functor_isRestrictionFunctor`: uniqueness
  of partial inverses, restriction characterization of idempotents, and automatic preservation
  of partial inverses and restrictions by any functor between inverse categories.
- `resLE_refl`, `resLE_trans`, `resLE_antisymm`, `resLE_comp_left`, `resLE_comp_right`:
  partial order properties (`prop:order`).
- `invCompat_of_has_upper_bound`: any two morphisms with a common upper bound in an inverse
  category must be inverse-compatible (explaining why join inverse categories take joins of
  inverse-compatible sets rather than arbitrary restriction-compatible sets).
- `zero_comp`, `comp_zero`, `pinv_zero`, `res_zero`: zero morphism laws (`lem:zeros`).
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory

universe u v u' v'

/-! ### Section 2.1: Restriction Categories and Restriction Functors -/

/-- A restriction structure on a category (`def:restr`, Cockett–Lack 2002).
In diagrammatic order `f ≫ g` (= `g ∘ f`), the four axioms are:
1. `res f ≫ f = f` (`f ∘ f̄ = f`),
2. `res f ≫ res g = res g ≫ res f` (`f̄ ∘ ḡ = ḡ ∘ f̄`),
3. `res (res g ≫ f) = res g ≫ res f` (`(f ∘ ḡ)̄ = f̄ ∘ ḡ`),
4. `f ≫ res h = res (f ≫ h) ≫ f` (`h̄ ∘ f = f ∘ (h ∘ f)̄`). -/
class RestrictionCategory (C : Type u) [Category.{v} C] : Type max u v where
  /-- The restriction operator mapping `f : A ⟶ B` to a partial identity `res f : A ⟶ A`. -/
  res : ∀ {A B : C}, (A ⟶ B) → (A ⟶ A)
  /-- Axiom R1 (`eq:basic`): `f ∘ f̄ = f`. -/
  res_comp_self : ∀ {A B : C} (f : A ⟶ B), res f ≫ f = f
  /-- Axiom R2 (`eq:comm`): restrictions on the same domain commute. -/
  res_comm : ∀ {A B D : C} (f : A ⟶ B) (g : A ⟶ D), res f ≫ res g = res g ≫ res f
  /-- Axiom R3 (`eq:comp`): `(f ∘ ḡ)̄ = f̄ ∘ ḡ`. -/
  res_comp_res : ∀ {A B D : C} (f : A ⟶ B) (g : A ⟶ D), res (res g ≫ f) = res g ≫ res f
  /-- Axiom R4 (`eq:left`): `h̄ ∘ f = f ∘ (h ∘ f)̄`. -/
  comp_res : ∀ {A B D : C} (f : A ⟶ B) (h : B ⟶ D), f ≫ res h = res (f ≫ h) ≫ f

export RestrictionCategory (res res_comp_self res_comm res_comp_res comp_res)

attribute [scoped simp] RestrictionCategory.res_comp_self

section RestrictionAPI

variable {C : Type u} [Category.{v} C] [RestrictionCategory C]

/-- A morphism `f : A ⟶ B` is total if `res f = 𝟙 A` (`def:restr`). -/
def IsTotal {A B : C} (f : A ⟶ B) : Prop :=
  res f = 𝟙 A

theorem isTotal_iff {A B : C} (f : A ⟶ B) : IsTotal f ↔ res f = 𝟙 A := Iff.rfl

theorem IsTotal.eq {A B : C} {f : A ⟶ B} (h : IsTotal f) : res f = 𝟙 A := h

@[simp] theorem res_idem {A B : C} (f : A ⟶ B) : res f ≫ res f = res f := by
  have h := res_comp_res f f
  rw [res_comp_self] at h
  exact h.symm

@[simp] theorem res_res {A B : C} (f : A ⟶ B) : res (res f) = res f := by
  have h := res_comp_res (𝟙 A) f
  rw [Category.comp_id] at h
  have hid : res (𝟙 A) = 𝟙 A := by
    have h1 := res_comp_self (𝟙 A)
    rwa [Category.comp_id] at h1
  rw [hid, Category.comp_id] at h
  exact h

@[simp] theorem res_id (A : C) : res (𝟙 A) = 𝟙 A := by
  have h := res_comp_self (𝟙 A)
  rwa [Category.comp_id] at h

theorem isTotal_id (A : C) : IsTotal (𝟙 A) := res_id A

theorem res_comp_res_right {A B D : C} (f : A ⟶ B) (g : A ⟶ D) :
    res (res g ≫ f) = res f ≫ res g := by
  rw [res_comp_res, res_comm]

theorem res_comp_absorb {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    res (f ≫ g) ≫ res f = res (f ≫ g) := by
  calc res (f ≫ g) ≫ res f
      = res f ≫ res (f ≫ g) := res_comm _ _
    _ = res (res f ≫ (f ≫ g)) := (res_comp_res _ _).symm
    _ = res (f ≫ g) := by rw [← Category.assoc, res_comp_self]

theorem res_comp_eq {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    res (f ≫ g) = res (f ≫ res g) := by
  rw [comp_res, res_comp_res, res_comp_absorb]

theorem res_comp_of_isTotal {A B D : C} {f : A ⟶ B} {g : B ⟶ D} (hg : IsTotal g) :
    res (f ≫ g) = res f := by
  rw [res_comp_eq, hg, Category.comp_id]

theorem isTotal_comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsTotal f) (hg : IsTotal g) : IsTotal (f ≫ g) := by
  unfold IsTotal at *
  rw [res_comp_of_isTotal hg, hf]

theorem isTotal_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] : IsTotal f := by
  unfold IsTotal
  have h : res f ≫ f = 𝟙 A ≫ f := by rw [res_comp_self, Category.id_comp]
  exact (cancel_mono f).mp h

end RestrictionAPI

/-- Trivial (total) restriction structure on any category (`res f = 𝟙 A`, Section 2.1 Example). -/
@[instance_reducible]
def trivialRestrictionCategory (C : Type u) [Category.{v} C] : RestrictionCategory C where
  res := fun {A _} _ ↦ 𝟙 A
  res_comp_self := fun f ↦ Category.id_comp f
  res_comm := fun _ _ ↦ rfl
  res_comp_res := fun _ _ ↦ by simp
  comp_res := fun f _ ↦ by simp

/-- The category `Pfn` of sets (types in `Type u`) and partial functions (`PFun`),
from the Section 2.1 Example. -/
structure Pfn : Type (u + 1) where
  /-- Underlying carrier type of an object in `Pfn`. -/
  carrier : Type u

instance : Category.{u} Pfn.{u} where
  Hom A B := A.carrier →. B.carrier
  id A := PFun.id A.carrier
  comp f g := g.comp f
  id_comp f := PFun.comp_id f
  comp_id f := PFun.id_comp f
  assoc f g h := (PFun.comp_assoc h g f).symm

/-- Restriction of a partial function `f : α →. β` to the partial identity on its domain. -/
def pfnRes {α β : Type u} (f : α →. β) : α →. α :=
  fun x ↦ ⟨(f x).Dom, fun _ ↦ x⟩

private theorem mem_pfnRes {α β : Type u} (f : α →. β) (x y : α) :
    y ∈ pfnRes f x ↔ (f x).Dom ∧ y = x := by
  simp [pfnRes, Part.mem_mk_iff, eq_comm]

private theorem mem_pfun_comp {α β γ : Type u} (g : β →. γ) (f : α →. β) (x : α) (z : γ) :
    z ∈ g.comp f x ↔ ∃ y, y ∈ f x ∧ z ∈ g y :=
  Part.mem_bind_iff

instance : RestrictionCategory Pfn.{u} where
  res f := pfnRes f
  res_comp_self {A B} (f : A.carrier →. B.carrier) := by
    refine PFun.ext fun x y ↦ ?_
    change y ∈ f.comp (pfnRes f) x ↔ y ∈ f x
    rw [mem_pfun_comp]
    constructor
    · rintro ⟨z, hz, hfy⟩
      rcases (mem_pfnRes f x z).mp hz with ⟨_, rfl⟩
      exact hfy
    · intro hy
      exact ⟨x, (mem_pfnRes f x x).mpr ⟨Part.dom_iff_mem.mpr ⟨y, hy⟩, rfl⟩, hy⟩
  res_comm {A B D} (f : A.carrier →. B.carrier) (g : A.carrier →. D.carrier) := by
    refine PFun.ext fun x y ↦ ?_
    change y ∈ (pfnRes g).comp (pfnRes f) x ↔ y ∈ (pfnRes f).comp (pfnRes g) x
    simp only [mem_pfun_comp, mem_pfnRes]
    constructor
    · rintro ⟨_, ⟨hf, rfl⟩, hg, rfl⟩
      exact ⟨_, ⟨hg, rfl⟩, hf, rfl⟩
    · rintro ⟨_, ⟨hg, rfl⟩, hf, rfl⟩
      exact ⟨_, ⟨hf, rfl⟩, hg, rfl⟩
  res_comp_res {A B D} (f : A.carrier →. B.carrier) (g : A.carrier →. D.carrier) := by
    refine PFun.ext fun x y ↦ ?_
    change y ∈ pfnRes (f.comp (pfnRes g)) x ↔ y ∈ (pfnRes f).comp (pfnRes g) x
    simp only [mem_pfnRes, mem_pfun_comp, Part.dom_iff_mem]
    constructor
    · rintro ⟨⟨w, _, ⟨hg, rfl⟩, hfw⟩, rfl⟩
      exact ⟨_, ⟨hg, rfl⟩, ⟨w, hfw⟩, rfl⟩
    · rintro ⟨_, ⟨hg, rfl⟩, ⟨w, hfw⟩, rfl⟩
      exact ⟨⟨w, _, ⟨hg, rfl⟩, hfw⟩, rfl⟩
  comp_res {A B D} (f : A.carrier →. B.carrier) (h : B.carrier →. D.carrier) := by
    refine PFun.ext fun x y ↦ ?_
    change y ∈ (pfnRes h).comp f x ↔ y ∈ f.comp (pfnRes (h.comp f)) x
    simp only [mem_pfun_comp, mem_pfnRes, Part.dom_iff_mem]
    constructor
    · rintro ⟨_, hfz, ⟨w, hhw⟩, rfl⟩
      exact ⟨x, ⟨⟨w, _, hfz, hhw⟩, rfl⟩, hfz⟩
    · rintro ⟨_, ⟨⟨w, z', hfz', hhw⟩, rfl⟩, hfz⟩
      have hzz : z' = y := Part.mem_unique hfz' hfz
      subst hzz
      exact ⟨_, hfz, ⟨w, hhw⟩, rfl⟩

/-- A functor `F : C ⥤ D` between restriction categories is a restriction functor if
`res (F.map f) = F.map (res f)` for every morphism `f` (`def:restfun`). -/
def IsRestrictionFunctor {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D]
    [RestrictionCategory C] [RestrictionCategory D] (F : C ⥤ D) : Prop :=
  ∀ {A B : C} (f : A ⟶ B), res (F.map f) = F.map (res f)

/-! ### Section 2.2: Inverse Categories -/

/-- An inverse category (`def:invcat`): a restriction category where every morphism
`f : A ⟶ B` has a partial inverse `pinv f : B ⟶ A` satisfying `f ≫ pinv f = res f`
(`f° ∘ f = f̄`) and `pinv f ≫ f = res (pinv f)` (`f ∘ f° = (f°)̄`).
Uniqueness of `pinv f` is proved as `pinv_unique`. -/
class InverseCategory (C : Type u) [Category.{v} C] [RestrictionCategory C] : Type max u v where
  /-- The partial inverse operator `f ↦ f°`. -/
  pinv : ∀ {A B : C}, (A ⟶ B) → (B ⟶ A)
  /-- `f° ∘ f = f̄`. -/
  comp_pinv : ∀ {A B : C} (f : A ⟶ B), f ≫ pinv f = res f
  /-- `f ∘ f° = (f°)̄`. -/
  pinv_comp : ∀ {A B : C} (f : A ⟶ B), pinv f ≫ f = res (pinv f)

export InverseCategory (pinv comp_pinv pinv_comp)

attribute [scoped simp] InverseCategory.comp_pinv InverseCategory.pinv_comp

section InverseAPI

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [InverseCategory C]

/-- Uniqueness of partial inverses (`def:invcat`): if `g` satisfies `f ≫ g = res f` and
`g ≫ f = res g`, then `g = pinv f`. -/
theorem pinv_unique {A B : C} {f : A ⟶ B} {g : B ⟶ A}
    (h₁ : f ≫ g = res f) (h₂ : g ≫ f = res g) : g = pinv f := by
  have hg_le : res g ≫ pinv f = g := by
    calc res g ≫ pinv f
        = (g ≫ f) ≫ pinv f := by rw [h₂]
      _ = g ≫ (f ≫ pinv f) := Category.assoc _ _ _
      _ = g ≫ res f := by rw [comp_pinv]
      _ = g ≫ (f ≫ g) := by rw [h₁]
      _ = (g ≫ f) ≫ g := (Category.assoc _ _ _).symm
      _ = res g ≫ g := by rw [h₂]
      _ = g := res_comp_self g
  have hf_le : res (pinv f) ≫ g = pinv f := by
    calc res (pinv f) ≫ g
        = (pinv f ≫ f) ≫ g := by rw [pinv_comp]
      _ = pinv f ≫ (f ≫ g) := Category.assoc _ _ _
      _ = pinv f ≫ res f := by rw [h₁]
      _ = pinv f ≫ (f ≫ pinv f) := by rw [comp_pinv]
      _ = (pinv f ≫ f) ≫ pinv f := (Category.assoc _ _ _).symm
      _ = res (pinv f) ≫ pinv f := by rw [pinv_comp]
      _ = pinv f := res_comp_self _
  have hres_eq : res g = res (pinv f) := by
    have hr₁ : res g = res g ≫ res (pinv f) := by
      conv_lhs => rw [← hg_le]
      rw [res_comp_res]
    have hr₂ : res (pinv f) = res (pinv f) ≫ res g := by
      conv_lhs => rw [← hf_le]
      rw [res_comp_res]
    rw [hr₁, res_comm, ← hr₂]
  rw [← hg_le, hres_eq, res_comp_self]

@[simp] theorem pinv_pinv {A B : C} (f : A ⟶ B) : pinv (pinv f) = f :=
  (pinv_unique (pinv_comp f) (comp_pinv f)).symm

@[simp] theorem pinv_id (A : C) : pinv (𝟙 A) = 𝟙 A :=
  (pinv_unique (by simp) (by simp)).symm

@[simp] theorem pinv_res {A B : C} (f : A ⟶ B) : pinv (res f) = res f :=
  (pinv_unique (by simp) (by simp)).symm

@[simp] theorem pinv_comp_eq {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    pinv (f ≫ g) = pinv g ≫ pinv f := by
  symm
  refine pinv_unique ?_ ?_
  · calc (f ≫ g) ≫ (pinv g ≫ pinv f)
        = f ≫ (g ≫ pinv g) ≫ pinv f := by simp only [Category.assoc]
      _ = f ≫ res g ≫ pinv f := by rw [comp_pinv]
      _ = (f ≫ res g) ≫ pinv f := by simp only [Category.assoc]
      _ = (res (f ≫ g) ≫ f) ≫ pinv f := by rw [comp_res]
      _ = res (f ≫ g) ≫ (f ≫ pinv f) := Category.assoc _ _ _
      _ = res (f ≫ g) ≫ res f := by rw [comp_pinv]
      _ = res (f ≫ g) := res_comp_absorb f g
  · calc (pinv g ≫ pinv f) ≫ (f ≫ g)
        = pinv g ≫ (pinv f ≫ f) ≫ g := by simp only [Category.assoc]
      _ = pinv g ≫ res (pinv f) ≫ g := by rw [pinv_comp]
      _ = (pinv g ≫ res (pinv f)) ≫ g := by simp only [Category.assoc]
      _ = (res (pinv g ≫ pinv f) ≫ pinv g) ≫ g := by rw [comp_res]
      _ = res (pinv g ≫ pinv f) ≫ (pinv g ≫ g) := Category.assoc _ _ _
      _ = res (pinv g ≫ pinv f) ≫ res (pinv g) := by rw [pinv_comp]
      _ = res (pinv g ≫ pinv f) := res_comp_absorb (pinv g) (pinv f)

theorem pinv_eq_inv {A B : C} (f : A ⟶ B) [IsIso f] : pinv f = inv f :=
  (pinv_unique
    (by rw [IsIso.hom_inv_id, isTotal_of_isIso f])
    (by rw [IsIso.inv_hom_id, isTotal_of_isIso (inv f)])).symm

/-- Every idempotent in an inverse category is a restriction idempotent (`e = res e`). -/
theorem idem_eq_res {A : C} {e : A ⟶ A} (he : e ≫ e = e) : e = res e := by
  have h1 : e ≫ res e = res e := by
    calc e ≫ res e
        = e ≫ (e ≫ pinv e) := by rw [comp_pinv]
      _ = (e ≫ e) ≫ pinv e := (Category.assoc _ _ _).symm
      _ = e ≫ pinv e := by rw [he]
      _ = res e := comp_pinv e
  have h2 : e ≫ res e = e := by
    rw [comp_res, he, res_comp_self]
  exact h2.symm.trans h1

/-- Generalized inverse characterization: if `f ≫ g ≫ f = f` and `g ≫ f ≫ g = g`, then
`g = pinv f`. -/
theorem pinv_eq_of_regular {A B : C} {f : A ⟶ B} {g : B ⟶ A}
    (hfgf : f ≫ g ≫ f = f) (hgfg : g ≫ f ≫ g = g) : g = pinv f := by
  have he₁ : f ≫ g = res (f ≫ g) := idem_eq_res (by
    calc (f ≫ g) ≫ (f ≫ g) = (f ≫ g ≫ f) ≫ g := by simp only [Category.assoc]
      _ = f ≫ g := by rw [hfgf])
  have he₂ : g ≫ f = res (g ≫ f) := idem_eq_res (by
    calc (g ≫ f) ≫ (g ≫ f) = (g ≫ f ≫ g) ≫ f := by simp only [Category.assoc]
      _ = g ≫ f := by rw [hgfg])
  have hrf : res f = res (f ≫ g) := by
    have hle₁ : res f = res (f ≫ g) ≫ res f := by
      conv_lhs => rw [← hfgf, ← Category.assoc, he₁]
      rw [res_comp_res]
    have hle₂ : res (f ≫ g) = res (f ≫ g) ≫ res f := (res_comp_absorb f g).symm
    exact hle₁.trans hle₂.symm
  have hrg : res g = res (g ≫ f) := by
    have hle₁ : res g = res (g ≫ f) ≫ res g := by
      conv_lhs => rw [← hgfg, ← Category.assoc, he₂]
      rw [res_comp_res]
    have hle₂ : res (g ≫ f) = res (g ≫ f) ≫ res g := (res_comp_absorb g f).symm
    exact hle₁.trans hle₂.symm
  exact pinv_unique (he₁.trans hrf.symm) (he₂.trans hrg.symm)

/-- Every functor between inverse categories preserves partial inverses. -/
theorem functor_pinv {D : Type u'} [Category.{v'} D]
    [RestrictionCategory D] [InverseCategory D]
    (F : C ⥤ D) {A B : C} (f : A ⟶ B) :
    F.map (pinv f) = pinv (F.map f) := by
  refine pinv_eq_of_regular ?_ ?_
  · rw [← F.map_comp, ← F.map_comp, ← Category.assoc, comp_pinv, res_comp_self]
  · rw [← F.map_comp, ← F.map_comp, ← Category.assoc, pinv_comp, res_comp_self]

/-- Every functor between inverse categories is automatically a restriction functor. -/
theorem functor_isRestrictionFunctor {D : Type u'} [Category.{v'} D]
    [RestrictionCategory D] [InverseCategory D]
    (F : C ⥤ D) : IsRestrictionFunctor F := by
  intro A B f
  rw [← comp_pinv, ← functor_pinv, ← F.map_comp, comp_pinv]

/-- Every inverse category canonically induces a `TauCeti.DaggerCategory` with `dagger = pinv`. -/
@[instance_reducible]
def InverseCategory.toDaggerCategory : TauCeti.DaggerCategory C where
  dagger := pinv
  dagger_id := pinv_id
  dagger_comp := fun f g ↦ pinv_comp_eq f g
  dagger_dagger := pinv_pinv

end InverseAPI

/-! ### Section 2.3 & 2.4: Compatibility, Partial Order, Joins, and Zero Morphisms -/

section OrderAndCompat

variable {C : Type u} [Category.{v} C] [RestrictionCategory C]

/-- Restriction compatibility `f ⌣ g` (`def:restcomp`): `f ∘ ḡ = g ∘ f̄`,
i.e., `res g ≫ f = res f ≫ g` in diagrammatic order. -/
def ResCompat {A B : C} (f g : A ⟶ B) : Prop :=
  res g ≫ f = res f ≫ g

theorem resCompat_iff {A B : C} (f g : A ⟶ B) :
    ResCompat f g ↔ res g ≫ f = res f ≫ g := Iff.rfl

/-- A set of parallel morphisms is restriction-compatible if its elements are pairwise
restriction-compatible (`def:restcomp`). -/
def SetResCompat {A B : C} (S : Set (A ⟶ B)) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, ResCompat f g

theorem setResCompat_iff {A B : C} (S : Set (A ⟶ B)) :
    SetResCompat S ↔ ∀ f ∈ S, ∀ g ∈ S, ResCompat f g := Iff.rfl

/-- Canonical partial order `f ≤ g` on parallel morphisms (`def:order`): `g ∘ f̄ = f`,
i.e., `res f ≫ g = f` in diagrammatic order. -/
def ResLE {A B : C} (f g : A ⟶ B) : Prop :=
  res f ≫ g = f

theorem resLE_iff {A B : C} (f g : A ⟶ B) : ResLE f g ↔ res f ≫ g = f := Iff.rfl

theorem resCompat_refl {A B : C} (f : A ⟶ B) : ResCompat f f := by
  unfold ResCompat
  rfl

theorem resCompat_symm {A B : C} {f g : A ⟶ B} (h : ResCompat f g) : ResCompat g f := h.symm

theorem resLE_refl {A B : C} (f : A ⟶ B) : ResLE f f := res_comp_self f

theorem resLE_res {A B : C} {f g : A ⟶ B} (h : ResLE f g) :
    res f ≫ res g = res f := by
  calc res f ≫ res g
      = res (res f ≫ g) := (res_comp_res g f).symm
    _ = res f := by rw [h]

theorem resLE_trans {A B : C} {f g h : A ⟶ B}
    (hfg : ResLE f g) (hgh : ResLE g h) : ResLE f h := by
  unfold ResLE at *
  calc res f ≫ h
      = (res f ≫ res g) ≫ h := by rw [resLE_res hfg]
    _ = res f ≫ (res g ≫ h) := Category.assoc _ _ _
    _ = res f ≫ g := by rw [hgh]
    _ = f := hfg

theorem resLE_antisymm {A B : C} {f g : A ⟶ B}
    (hfg : ResLE f g) (hgf : ResLE g f) : f = g := by
  calc f = res f ≫ g := hfg.symm
    _ = res f ≫ (res g ≫ f) := by rw [hgf]
    _ = (res f ≫ res g) ≫ f := (Category.assoc _ _ _).symm
    _ = (res g ≫ res f) ≫ f := by rw [res_comm]
    _ = res g ≫ (res f ≫ f) := Category.assoc _ _ _
    _ = res g ≫ f := by rw [res_comp_self]
    _ = g := hgf

/-- Left composition (postcomposition in diagrammatic order) preserves `≤` (`prop:order`). -/
theorem resLE_comp_right {A B D : C} {f g : A ⟶ B} (hfg : ResLE f g) (h : B ⟶ D) :
    ResLE (f ≫ h) (g ≫ h) := by
  unfold ResLE at *
  calc res (f ≫ h) ≫ (g ≫ h)
      = (res (f ≫ h) ≫ res f) ≫ (g ≫ h) := by rw [res_comp_absorb]
    _ = res (f ≫ h) ≫ ((res f ≫ g) ≫ h) := by simp only [Category.assoc]
    _ = res (f ≫ h) ≫ (f ≫ h) := by rw [hfg]
    _ = f ≫ h := res_comp_self _

/-- Right composition (precomposition in diagrammatic order) preserves `≤` (`prop:order`). -/
theorem resLE_comp_left {A B D : C} (h : D ⟶ A) {f g : A ⟶ B} (hfg : ResLE f g) :
    ResLE (h ≫ f) (h ≫ g) := by
  unfold ResLE at *
  calc res (h ≫ f) ≫ (h ≫ g)
      = (res (h ≫ f) ≫ h) ≫ g := (Category.assoc _ _ _).symm
    _ = (h ≫ res f) ≫ g := by rw [← comp_res]
    _ = h ≫ (res f ≫ g) := Category.assoc _ _ _
    _ = h ≫ f := by rw [hfg]

theorem resCompat_of_le_common {A B : C} {f g u : A ⟶ B}
    (hf : ResLE f u) (hg : ResLE g u) : ResCompat f g := by
  unfold ResCompat ResLE at *
  calc res g ≫ f
      = res g ≫ (res f ≫ u) := by rw [hf]
    _ = (res g ≫ res f) ≫ u := (Category.assoc _ _ _).symm
    _ = (res f ≫ res g) ≫ u := by rw [res_comm]
    _ = res f ≫ (res g ≫ u) := Category.assoc _ _ _
    _ = res f ≫ g := by rw [hg]

theorem comp_res_le {A B D : C} (f : A ⟶ B) (g : A ⟶ D) : ResLE (res g ≫ f) f := by
  unfold ResLE
  rw [res_comp_res, Category.assoc, res_comp_self]

theorem res_le_res {A B : C} {f g : A ⟶ B} (h : ResLE f g) : ResLE (res f) (res g) := by
  unfold ResLE
  rw [res_res]
  exact resLE_res h

theorem eq_res_of_le_res {A B : C} {s : A ⟶ A} {h : A ⟶ B} (hs : ResLE s (res h)) :
    s = res s := by
  have h1 : res s = res (res s ≫ res h) := by rw [hs]
  rw [res_comp_res, res_res] at h1
  exact hs.symm.trans h1.symm

theorem resCompat_comp_left {A B D : C} (h : D ⟶ A) {f g : A ⟶ B} (hfg : ResCompat f g) :
    ResCompat (h ≫ f) (h ≫ g) := by
  unfold ResCompat at *
  calc res (h ≫ g) ≫ (h ≫ f)
      = (res (h ≫ g) ≫ h) ≫ f := (Category.assoc _ _ _).symm
    _ = (h ≫ res g) ≫ f := by rw [← comp_res]
    _ = h ≫ (res g ≫ f) := Category.assoc _ _ _
    _ = h ≫ (res f ≫ g) := by rw [hfg]
    _ = (h ≫ res f) ≫ g := (Category.assoc _ _ _).symm
    _ = (res (h ≫ f) ≫ h) ≫ g := by rw [comp_res]
    _ = res (h ≫ f) ≫ (h ≫ g) := Category.assoc _ _ _

theorem resCompat_comp_right {A B D : C} (h : B ⟶ D) {f g : A ⟶ B} (hfg : ResCompat f g) :
    ResCompat (f ≫ h) (g ≫ h) := by
  unfold ResCompat at *
  calc res (g ≫ h) ≫ (f ≫ h)
      = (res (g ≫ h) ≫ res g) ≫ (f ≫ h) := by rw [res_comp_absorb]
    _ = res (g ≫ h) ≫ ((res g ≫ f) ≫ h) := by simp only [Category.assoc]
    _ = res (g ≫ h) ≫ ((res f ≫ g) ≫ h) := by rw [hfg]
    _ = (res (g ≫ h) ≫ res f) ≫ (g ≫ h) := by simp only [Category.assoc]
    _ = (res f ≫ res (g ≫ h)) ≫ (g ≫ h) := by rw [res_comm]
    _ = res f ≫ (res (g ≫ h) ≫ (g ≫ h)) := Category.assoc _ _ _
    _ = res f ≫ (g ≫ h) := by rw [res_comp_self]
    _ = (res f ≫ g) ≫ h := (Category.assoc _ _ _).symm
    _ = (res g ≫ f) ≫ h := by rw [← hfg]
    _ = res g ≫ (f ≫ h) := Category.assoc _ _ _
    _ = res g ≫ (res (f ≫ h) ≫ (f ≫ h)) := by rw [res_comp_self]
    _ = (res g ≫ res (f ≫ h)) ≫ (f ≫ h) := (Category.assoc _ _ _).symm
    _ = (res (f ≫ h) ≫ res g) ≫ (f ≫ h) := by rw [res_comm]
    _ = res (f ≫ h) ≫ ((res g ≫ f) ≫ h) := by simp only [Category.assoc]
    _ = res (f ≫ h) ≫ ((res f ≫ g) ≫ h) := by rw [hfg]
    _ = (res (f ≫ h) ≫ res f) ≫ (g ≫ h) := by simp only [Category.assoc]
    _ = res (f ≫ h) ≫ (g ≫ h) := by rw [res_comp_absorb]

end OrderAndCompat

section InvOrderAndCompat

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [InverseCategory C]

/-- Inverse compatibility `f ≍ g` (`def:restcomp`): `f ⌣ g` and `f° ⌣ g°`. -/
def InvCompat {A B : C} (f g : A ⟶ B) : Prop :=
  ResCompat f g ∧ ResCompat (pinv f) (pinv g)

theorem invCompat_iff {A B : C} (f g : A ⟶ B) :
    InvCompat f g ↔ ResCompat f g ∧ ResCompat (pinv f) (pinv g) := Iff.rfl

/-- A set of parallel morphisms is inverse-compatible if its elements are pairwise
inverse-compatible (`def:restcomp`). -/
def SetInvCompat {A B : C} (S : Set (A ⟶ B)) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, InvCompat f g

theorem setInvCompat_iff {A B : C} (S : Set (A ⟶ B)) :
    SetInvCompat S ↔ ∀ f ∈ S, ∀ g ∈ S, InvCompat f g := Iff.rfl

theorem setInvCompat_mono {A B : C} {S T : Set (A ⟶ B)} (hST : S ⊆ T) (hT : SetInvCompat T) :
    SetInvCompat S :=
  fun f hf g hg ↦ hT f (hST hf) g (hST hg)

theorem invCompat_refl {A B : C} (f : A ⟶ B) : InvCompat f f :=
  ⟨resCompat_refl f, resCompat_refl (pinv f)⟩

theorem InvCompat.symm {A B : C} {f g : A ⟶ B} (h : InvCompat f g) : InvCompat g f :=
  ⟨h.1.symm, h.2.symm⟩

theorem invCompat_symm {A B : C} {f g : A ⟶ B} (h : InvCompat f g) : InvCompat g f :=
  h.symm

theorem setInvCompat_empty {A B : C} : SetInvCompat (∅ : Set (A ⟶ B)) :=
  fun _ hf ↦ False.elim hf

theorem setInvCompat_singleton {A B : C} (f : A ⟶ B) : SetInvCompat ({f} : Set (A ⟶ B)) := by
  intro x hx y hy
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx hy
  exact invCompat_refl _

theorem setInvCompat_pair {A B : C} {f g : A ⟶ B} (h : InvCompat f g) :
    SetInvCompat ({f, g} : Set (A ⟶ B)) := by
  intro x hx y hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact invCompat_refl _
  · exact h
  · exact InvCompat.symm h
  · exact invCompat_refl _

/-- Partial inversion is monotone with respect to `ResLE`. -/
theorem resLE_pinv {A B : C} {f g : A ⟶ B} (h : ResLE f g) : ResLE (pinv f) (pinv g) := by
  unfold ResLE at *
  calc res (pinv f) ≫ pinv g
      = (pinv f ≫ f) ≫ pinv g := by rw [pinv_comp]
    _ = pinv f ≫ (f ≫ pinv g) := Category.assoc _ _ _
    _ = pinv f ≫ ((res f ≫ g) ≫ pinv g) := by rw [h]
    _ = pinv f ≫ (res f ≫ (g ≫ pinv g)) := by simp only [Category.assoc]
    _ = pinv f ≫ (res f ≫ res g) := by rw [comp_pinv]
    _ = pinv f ≫ res f := by rw [resLE_res h]
    _ = pinv f ≫ (f ≫ pinv f) := by rw [comp_pinv]
    _ = (pinv f ≫ f) ≫ pinv f := (Category.assoc _ _ _).symm
    _ = res (pinv f) ≫ pinv f := by rw [pinv_comp]
    _ = pinv f := res_comp_self _

theorem resLE_pinv_iff {A B : C} {f g : A ⟶ B} :
    ResLE (pinv f) (pinv g) ↔ ResLE f g :=
  ⟨fun h ↦ by simpa only [pinv_pinv] using resLE_pinv h, resLE_pinv⟩

/-- Any two morphisms in an inverse category that admit a common upper bound are
necessarily inverse-compatible (`f ≍ g`). Consequently, a join `f ∨ g` can exist in an
inverse category only when `f ≍ g`. -/
theorem invCompat_of_has_upper_bound {A B : C} {f g u : A ⟶ B}
    (hf : ResLE f u) (hg : ResLE g u) : InvCompat f g :=
  ⟨resCompat_of_le_common hf hg, resCompat_of_le_common (resLE_pinv hf) (resLE_pinv hg)⟩

theorem invCompat_comp_left {A B D : C} (h : D ⟶ A) {f g : A ⟶ B} (hfg : InvCompat f g) :
    InvCompat (h ≫ f) (h ≫ g) := by
  refine ⟨resCompat_comp_left h hfg.1, ?_⟩
  rw [pinv_comp_eq, pinv_comp_eq]
  exact resCompat_comp_right (pinv h) hfg.2

theorem invCompat_comp_right {A B D : C} (h : B ⟶ D) {f g : A ⟶ B} (hfg : InvCompat f g) :
    InvCompat (f ≫ h) (g ≫ h) := by
  refine ⟨resCompat_comp_right h hfg.1, ?_⟩
  rw [pinv_comp_eq, pinv_comp_eq]
  exact resCompat_comp_left (pinv h) hfg.2

theorem invCompat_res {A B : C} (f g : A ⟶ B) : InvCompat (res f) (res g) := by
  refine ⟨?_, ?_⟩
  · unfold ResCompat
    rw [res_res, res_res, res_comm]
  · unfold ResCompat
    rw [pinv_res, pinv_res, res_res, res_res, res_comm]

theorem invCompat_pinv {A B : C} {f g : A ⟶ B} (hfg : InvCompat f g) :
    InvCompat (pinv f) (pinv g) :=
  ⟨hfg.2, by simpa only [pinv_pinv] using hfg.1⟩

theorem setInvCompat_res {A B : C} (S : Set (A ⟶ B)) : SetInvCompat (res '' S) := by
  rintro _ ⟨f, _, rfl⟩ _ ⟨g, _, rfl⟩
  exact invCompat_res f g

theorem setInvCompat_comp_left {A B D : C} (g : D ⟶ A) {S : Set (A ⟶ B)} (hS : SetInvCompat S) :
    SetInvCompat ((g ≫ ·) '' S) := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
  exact invCompat_comp_left g (hS f₁ hf₁ f₂ hf₂)

theorem setInvCompat_comp_right {A B D : C} (f : B ⟶ D) {S : Set (A ⟶ B)} (hS : SetInvCompat S) :
    SetInvCompat ((· ≫ f) '' S) := by
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
  exact invCompat_comp_right f (hS s₁ hs₁ s₂ hs₂)

theorem setInvCompat_pinv {A B : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S) :
    SetInvCompat (pinv '' S) := by
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
  exact invCompat_pinv (hS s₁ hs₁ s₂ hs₂)

end InvOrderAndCompat

/-- A join restriction category (`def:join`, Guo 2012): every restriction-compatible set
of parallel morphisms has a join commuting with restriction and composition. -/
class JoinRestrictionCategory (C : Type u) [Category.{v} C] [RestrictionCategory C] :
    Type max u v where
  /-- Join of a restriction-compatible set of parallel morphisms. -/
  rJoin : ∀ {A B : C} (S : Set (A ⟶ B)), SetResCompat S → (A ⟶ B)
  /-- Upper bound axiom (`eq:joinleqright`). -/
  le_rJoin : ∀ {A B : C} {S : Set (A ⟶ B)} (hS : SetResCompat S) {s : A ⟶ B},
    s ∈ S → ResLE s (rJoin S hS)
  /-- Least upper bound axiom (`eq:joinleqleft`). -/
  rJoin_le : ∀ {A B : C} {S : Set (A ⟶ B)} (hS : SetResCompat S) {t : A ⟶ B},
    (∀ s ∈ S, ResLE s t) → ResLE (rJoin S hS) t
  /-- Restriction commutes with joins (`eq:joinres`). -/
  res_rJoin : ∀ {A B : C} {S : Set (A ⟶ B)} (hS : SetResCompat S)
    (hSr : SetResCompat (res '' S)),
    res (rJoin S hS) = rJoin (res '' S) hSr
  /-- Postcomposition commutes with joins (`eq:joincompleft`). -/
  rJoin_comp : ∀ {A B D : C} {S : Set (A ⟶ B)} (hS : SetResCompat S) (f : B ⟶ D)
    (hSf : SetResCompat ((· ≫ f) '' S)),
    rJoin S hS ≫ f = rJoin ((· ≫ f) '' S) hSf
  /-- Precomposition commutes with joins (`eq:joincompright`). -/
  comp_rJoin : ∀ {A B D : C} (g : D ⟶ A) {S : Set (A ⟶ B)} (hS : SetResCompat S)
    (hSg : SetResCompat ((g ≫ ·) '' S)),
    g ≫ rJoin S hS = rJoin ((g ≫ ·) '' S) hSg

/-- A join inverse category (`def:join`, Guo 2012 / Kaarsgaard–Axelsen–Glück 2017): an inverse
category equipped with joins for all inverse-compatible sets of parallel morphisms. -/
class JoinInverseCategory (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] : Type max u v where
  /-- Join `⋁ S` of an inverse-compatible set `S` of parallel morphisms. -/
  sJoin : ∀ {A B : C} (S : Set (A ⟶ B)), SetInvCompat S → (A ⟶ B)
  /-- Upper bound axiom (`eq:joinleqright`): `s ≤ ⋁ S` for all `s ∈ S`. -/
  le_sJoin : ∀ {A B : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S) {s : A ⟶ B},
    s ∈ S → ResLE s (sJoin S hS)
  /-- Least upper bound axiom (`eq:joinleqleft`): if `∀ s ∈ S, s ≤ t` then `⋁ S ≤ t`. -/
  sJoin_le : ∀ {A B : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S) {t : A ⟶ B},
    (∀ s ∈ S, ResLE s t) → ResLE (sJoin S hS) t
  /-- Restriction commutes with joins (`eq:joinres`). -/
  res_sJoin : ∀ {A B : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S),
    res (sJoin S hS) = sJoin (res '' S) (setInvCompat_res S)
  /-- Postcomposition commutes with joins (`eq:joincompleft`, `f ∘ (⋁ S) = ⋁ (f ∘ s)`). -/
  sJoin_comp : ∀ {A B D : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S) (f : B ⟶ D),
    sJoin S hS ≫ f = sJoin ((· ≫ f) '' S) (setInvCompat_comp_right f hS)
  /-- Precomposition commutes with joins (`eq:joincompright`, `(⋁ S) ∘ g = ⋁ (s ∘ g)`). -/
  comp_sJoin : ∀ {A B D : C} (g : D ⟶ A) {S : Set (A ⟶ B)} (hS : SetInvCompat S),
    g ≫ sJoin S hS = sJoin ((g ≫ ·) '' S) (setInvCompat_comp_left g hS)

export JoinInverseCategory (sJoin le_sJoin sJoin_le res_sJoin sJoin_comp comp_sJoin)

section JoinInverseAPI

variable {C : Type u} [Category.{v} C]
variable [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]

/-- Uniqueness of joins: any least upper bound of `S` equals `sJoin S hS`. -/
theorem sJoin_eq_of_isLUB {A B : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S) {u : A ⟶ B}
    (hub : ∀ s ∈ S, ResLE s u) (hlub : ∀ t, (∀ s ∈ S, ResLE s t) → ResLE u t) :
    sJoin S hS = u :=
  resLE_antisymm (sJoin_le hS hub) (hlub _ (fun _ hs ↦ le_sJoin hS hs))

theorem sJoin_congr {A B : C} {S T : Set (A ⟶ B)} (hS : SetInvCompat S) (hT : SetInvCompat T)
    (hST : S = T) : sJoin S hS = sJoin T hT := by
  subst hST
  exact sJoin_eq_of_isLUB hS (fun _ hs ↦ le_sJoin hT hs) (fun _ ht ↦ sJoin_le hT ht)

theorem sJoin_singleton {A B : C} (f : A ⟶ B) (h : SetInvCompat ({f} : Set (A ⟶ B))) :
    sJoin {f} h = f :=
  sJoin_eq_of_isLUB h
    (fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs]; exact resLE_refl f)
    (fun t ht ↦ ht f (Set.mem_singleton f))

/-- Partial inversion commutes with joins: `(⋁ S)° = ⋁ (S°)`. -/
theorem pinv_sJoin {A B : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S) :
    pinv (sJoin S hS) = sJoin (pinv '' S) (setInvCompat_pinv hS) := by
  symm
  refine sJoin_eq_of_isLUB (setInvCompat_pinv hS) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact resLE_pinv (le_sJoin hS hs)
  · intro t ht
    have hle : ResLE (sJoin S hS) (pinv t) := sJoin_le hS fun s hs ↦ by
      have := resLE_pinv (ht (pinv s) ⟨s, hs, rfl⟩)
      simpa only [pinv_pinv] using this
    simpa only [pinv_pinv] using resLE_pinv hle

/-- Zero morphism `0_{A, B} := ⋁ ∅` (`def:zero`). -/
def zeroHom (A B : C) : A ⟶ B :=
  sJoin (∅ : Set (A ⟶ B)) setInvCompat_empty

theorem zeroHom_eq_sJoin (A B : C) :
    zeroHom A B = sJoin (∅ : Set (A ⟶ B)) setInvCompat_empty := by rfl

/-- `0_{A, B}` is the bottom element of `ResLE`. -/
theorem zeroHom_le {A B : C} (f : A ⟶ B) : ResLE (zeroHom A B) f :=
  sJoin_le setInvCompat_empty (fun _ hs ↦ False.elim hs)

theorem eq_zeroHom_of_le {A B : C} {f : A ⟶ B} (h : ResLE f (zeroHom A B)) :
    f = zeroHom A B :=
  resLE_antisymm h (zeroHom_le f)

/-- Zero morphism law (`lem:zeros`): `f ∘ 0 = 0` (`zeroHom A B ≫ f = zeroHom A D`). -/
@[simp] theorem zeroHom_comp {A B D : C} (f : B ⟶ D) :
    zeroHom A B ≫ f = zeroHom A D := by
  unfold zeroHom
  rw [sJoin_comp]
  exact sJoin_congr _ _ (Set.image_empty _)

/-- Zero morphism law (`lem:zeros`): `0 ∘ g = 0` (`g ≫ zeroHom A B = zeroHom D B`). -/
@[simp] theorem comp_zeroHom {A B D : C} (g : D ⟶ A) :
    g ≫ zeroHom A B = zeroHom D B := by
  unfold zeroHom
  rw [comp_sJoin]
  exact sJoin_congr _ _ (Set.image_empty _)

/-- Zero morphism law (`lem:zeros`): `0_{A, B}° = 0_{B, A}`. -/
@[simp] theorem pinv_zeroHom (A B : C) :
    pinv (zeroHom A B) = zeroHom B A := by
  unfold zeroHom
  rw [pinv_sJoin]
  exact sJoin_congr _ _ (Set.image_empty _)

/-- Zero morphism law (`lem:zeros`): `res (0_{A, B}) = 0_{A, A}`. -/
@[simp] theorem res_zeroHom (A B : C) :
    res (zeroHom A B) = zeroHom A A := by
  unfold zeroHom
  rw [res_sJoin]
  exact sJoin_congr _ _ (Set.image_empty _)

/-- Binary join `f ∨ g` of two inverse-compatible parallel morphisms. -/
def binJoin {A B : C} (f g : A ⟶ B) (h : InvCompat f g) : A ⟶ B :=
  sJoin {f, g} (setInvCompat_pair h)

theorem le_binJoin_left {A B : C} {f g : A ⟶ B} (h : InvCompat f g) :
    ResLE f (binJoin f g h) :=
  le_sJoin (setInvCompat_pair h) (Set.mem_insert f {g})

theorem le_binJoin_right {A B : C} {f g : A ⟶ B} (h : InvCompat f g) :
    ResLE g (binJoin f g h) :=
  le_sJoin (setInvCompat_pair h) (Set.mem_insert_of_mem f (Set.mem_singleton g))

theorem binJoin_le {A B : C} {f g t : A ⟶ B} (h : InvCompat f g)
    (hf : ResLE f t) (hg : ResLE g t) : ResLE (binJoin f g h) t :=
  sJoin_le (setInvCompat_pair h) fun s hs ↦ by
    rcases hs with rfl | rfl
    · exact hf
    · exact hg

theorem binJoin_comm {A B : C} {f g : A ⟶ B} (h : InvCompat f g) :
    binJoin f g h = binJoin g f (InvCompat.symm h) :=
  sJoin_congr _ _ (Set.pair_comm f g)

theorem binJoin_self {A B : C} (f : A ⟶ B) :
    binJoin f f (invCompat_refl f) = f :=
  resLE_antisymm (binJoin_le _ (resLE_refl f) (resLE_refl f)) (le_binJoin_left _)

theorem binJoin_eq_right_of_le {A B : C} {f g : A ⟶ B} (h : InvCompat f g) (hle : ResLE f g) :
    binJoin f g h = g :=
  resLE_antisymm (binJoin_le h hle (resLE_refl g)) (le_binJoin_right h)

theorem binJoin_eq_left_of_le {A B : C} {f g : A ⟶ B} (h : InvCompat f g) (hle : ResLE g f) :
    binJoin f g h = f :=
  resLE_antisymm (binJoin_le h (resLE_refl f) hle) (le_binJoin_left h)

theorem invCompat_zero_left {A B : C} (f : A ⟶ B) : InvCompat (zeroHom A B) f :=
  invCompat_of_has_upper_bound (zeroHom_le f) (resLE_refl f)

theorem invCompat_zero_right {A B : C} (f : A ⟶ B) : InvCompat f (zeroHom A B) :=
  InvCompat.symm (invCompat_zero_left f)

theorem binJoin_zero_left {A B : C} (f : A ⟶ B) (h : InvCompat (zeroHom A B) f) :
    binJoin (zeroHom A B) f h = f :=
  binJoin_eq_right_of_le h (zeroHom_le f)

theorem binJoin_zero_right {A B : C} (f : A ⟶ B) (h : InvCompat f (zeroHom A B)) :
    binJoin f (zeroHom A B) h = f :=
  binJoin_eq_left_of_le h (zeroHom_le f)

theorem binJoin_comp {A B D : C} {f g : A ⟶ B} (h : InvCompat f g) (k : B ⟶ D) :
    binJoin f g h ≫ k = binJoin (f ≫ k) (g ≫ k) (invCompat_comp_right k h) := by
  unfold binJoin
  rw [sJoin_comp]
  exact sJoin_congr _ _ (Set.image_pair (· ≫ k) f g)

theorem comp_binJoin {A B D : C} (k : D ⟶ A) {f g : A ⟶ B} (h : InvCompat f g) :
    k ≫ binJoin f g h = binJoin (k ≫ f) (k ≫ g) (invCompat_comp_left k h) := by
  unfold binJoin
  rw [comp_sJoin]
  exact sJoin_congr _ _ (Set.image_pair (k ≫ ·) f g)

theorem res_binJoin {A B : C} {f g : A ⟶ B} (h : InvCompat f g) :
    res (binJoin f g h) = binJoin (res f) (res g) (invCompat_res f g) := by
  unfold binJoin
  rw [res_sJoin]
  exact sJoin_congr _ _ (Set.image_pair res f g)

theorem pinv_binJoin {A B : C} {f g : A ⟶ B} (h : InvCompat f g) :
    pinv (binJoin f g h) = binJoin (pinv f) (pinv g) (invCompat_pinv h) := by
  unfold binJoin
  rw [pinv_sJoin]
  exact sJoin_congr _ _ (Set.image_pair pinv f g)

/-- If every element of an inverse-compatible set `S` is either `x` or `0`, and `x ∈ S`,
then `⋁ S = x`. -/
theorem sJoin_eq_of_mem_of_subset_zero {A B : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S)
    {x : A ⟶ B} (hx : x ∈ S) (hrest : ∀ s ∈ S, s = x ∨ s = zeroHom A B) :
    sJoin S hS = x := by
  refine resLE_antisymm (sJoin_le hS ?_) (le_sJoin hS hx)
  intro s hs
  rcases hrest s hs with rfl | rfl
  · exact resLE_refl _
  · exact zeroHom_le x

/-- If every element of `S` equals `0`, then `⋁ S = 0`. -/
theorem sJoin_eq_zero_of_forall_eq_zero {A B : C} {S : Set (A ⟶ B)} (hS : SetInvCompat S)
    (hzero : ∀ s ∈ S, s = zeroHom A B) :
    sJoin S hS = zeroHom A B :=
  eq_zeroHom_of_le (sJoin_le hS fun s hs ↦ by rw [hzero s hs]; exact resLE_refl _)

end JoinInverseAPI

end Papers.arxiv_2109_05837

end

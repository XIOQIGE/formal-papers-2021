module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo Ochs, "Each closure operator induces
a topology and vice-versa ("version for children")", arXiv:2107.11301v1,
https://arxiv.org/abs/2107.11301. Original paper copyright (c) 2021 Eduardo Ochs, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.Subobject.Types

/-!
# Subobjects, Toposes with Inclusions (`Inc1`–`Inc7`), and Subset Lattices

This module formalizes Section 1 and Subsection 1.1 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`):

- **Subobjects, equivalence, containment, and pullback classification**: `MonoOverOps.Contained`
  ($f \subseteq g$), `MonoOverOps.Equiv` ($f \equiv g$), automatic monicity of mediating arrows
  (`MonoOverOps.mono_mediating`), the benchmark example of equivalent monomorphisms into `Fin 4`,
  and classifier pullback comprehension `ClassifierOps.sigmaMonoOver` ($\sigma(\varphi) =
  \varphi^{-1}(\top)$) satisfying $m \equiv \sigma(\chi_m)$ and $\chi_{\sigma(\varphi)} = \varphi$.
- **Toposes with inclusions (`Inc1`–`Inc7`)**: `InclusionStructure`, `ToposWithInclusions`, subset
  partial order `InclusionStructure.IsSubset`, canonical representatives `canObj`/`can`,
  inclusion-preserving pullbacks `pullbackObj`/`pullbackInc`, typed carriers `SubsetObj` and
  `InclusionOver`, strict commutativity of intersections `B ∩ C = C ∩ B` as equal objects of `E`,
  order isomorphisms `SubsetObj ℐ D ≃o InclusionOver ℐ D ≃o Subobject D`, classification bijection
  `(D ⟶ ℐ.classifier.Ω) ≃ SubsetObj ℐ D`, and categorical equivalence
  `InclusionOver ℐ D ≌ MonoOver D`.

## Main declarations

- `Papers.arxiv_2107_11301.MonoOverOps.Contained`,
  `Papers.arxiv_2107_11301.MonoOverOps.Equiv`,
  `Papers.arxiv_2107_11301.ClassifierOps.sigmaMonoOver`
- `Papers.arxiv_2107_11301.InclusionStructure`,
  `Papers.arxiv_2107_11301.ToposWithInclusions`,
  `Papers.arxiv_2107_11301.SubsetObj`,
  `Papers.arxiv_2107_11301.InclusionOver`
- `Papers.arxiv_2107_11301.InclusionStructure.IsSubset`,
  `Papers.arxiv_2107_11301.InclusionStructure.inc`,
  `Papers.arxiv_2107_11301.InclusionStructure.interObj`,
  `Papers.arxiv_2107_11301.InclusionStructure.interObj_comm`,
  `Papers.arxiv_2107_11301.SubsetObj.orderIsoInclusionOver`,
  `Papers.arxiv_2107_11301.InclusionOver.orderIsoSubobject`,
  `Papers.arxiv_2107_11301.SubsetObj.orderIsoSubobject`,
  `Papers.arxiv_2107_11301.InclusionStructure.predEquivSubset`,
  `Papers.arxiv_2107_11301.InclusionOver.equivalenceMonoOver`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - Section 1 (`\label{inclusions}`): `MonoOverOps.Contained`, `MonoOverOps.Equiv`,
    `MonoOverOps.mono_mediating`, `Fin4Subobjects.subobjectsExampleF_equiv_G`,
    `Fin4Subobjects.subobjectsExampleG_equiv_H`, `Fin4Subobjects.subobjectsExampleG_ne_H`,
    `ClassifierOps.sigmaMonoOver`, `ClassifierOps.equiv_sigmaMonoOver_χ`,
    `ClassifierOps.χ_sigmaMonoOver`.
  - Section 1.1 (`\label{inclusions-precisely}`): `InclusionStructure`, `ToposWithInclusions`,
    `InclusionStructure.IsSubset`, `InclusionStructure.existsUnique_inc_of_mono`,
    `InclusionStructure.interObj`, `InclusionStructure.interObj_comm`, `SubsetObj`, `InclusionOver`,
    `SubsetObj.orderIsoInclusionOver`, `InclusionOver.orderIsoSubobject`,
    `SubsetObj.orderIsoSubobject`, `InclusionStructure.predEquivSubset`,
    `InclusionOver.equivalenceMonoOver`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory Category Limits ConcreteCategory

universe v u

private lemma subobject_mk_eq_of_eq {E : Type u} [Category.{v} E] {A D : E} {m₁ m₂ : A ⟶ D}
    [Mono m₁] [Mono m₂] (h : m₁ = m₂) : Subobject.mk m₁ = Subobject.mk m₂ := by
  subst h; rfl

private lemma classifier_χ_eq_of_eq {E : Type u} [Category.{v} E] (𝒞 : Subobject.Classifier E)
    {A D : E} {m₁ m₂ : A ⟶ D} [Mono m₁] [Mono m₂] (h : m₁ = m₂) : 𝒞.χ m₁ = 𝒞.χ m₂ := by
  subst h; rfl

/-! ### 1. Subobjects, Equivalence, Containment, and Pullback Classification -/

namespace MonoOverOps
section General
variable {E : Type u} [Category.{v} E] {D : E}

/-- Any mediating morphism `m : A ⟶ B` satisfying `m ≫ g = f` for a monomorphism `f : A ⟶ D` is
automatically a monomorphism. -/
theorem mono_mediating {A B : E} {f : A ⟶ D} {g : B ⟶ D} [Mono f] (m : A ⟶ B)
    (hm : m ≫ g = f) : Mono m := mono_of_mono_fac hm

/-- Underlying left morphism of any arrow in `MonoOver D` is a monomorphism. -/
theorem mono_hom_left {f g : MonoOver D} (k : f ⟶ g) : Mono k.hom.left :=
  mono_mediating k.hom.left (MonoOver.w k)

/-- Containment `f ⊆ g` of monomorphisms with codomain `D`, defined by `Nonempty (f ⟶ g)`. -/
def Contained (f g : MonoOver D) : Prop := Nonempty (f ⟶ g)

theorem contained_def (f g : MonoOver D) : Contained f g ↔ Nonempty (f ⟶ g) := Iff.rfl

/-- Characterization of `Contained f g` via a mediating morphism `(f : E) ⟶ (g : E)`. -/
theorem contained_iff_exists (f g : MonoOver D) :
    Contained f g ↔ ∃ m : (f : E) ⟶ (g : E), m ≫ g.arrow = f.arrow :=
  ⟨fun ⟨k⟩ ↦ ⟨k.hom.left, MonoOver.w k⟩, fun ⟨m, hm⟩ ↦ ⟨MonoOver.homMk m hm⟩⟩

/-- Characterization of `Contained f g` via a mediating monomorphism `(f : E) ⟶ (g : E)`. -/
theorem contained_iff_exists_mono (f g : MonoOver D) :
    Contained f g ↔ ∃ (m : (f : E) ⟶ (g : E)) (_ : Mono m), m ≫ g.arrow = f.arrow :=
  ⟨fun h ↦ let ⟨m, hm⟩ := (contained_iff_exists f g).mp h; ⟨m, mono_mediating m hm, hm⟩,
    fun ⟨m, _, hm⟩ ↦ (contained_iff_exists f g).mpr ⟨m, hm⟩⟩

@[simp, grind =] theorem contained_iff_subobject_le (f g : MonoOver D) :
    Contained f g ↔ Subobject.mk f.arrow ≤ Subobject.mk g.arrow := by
  rw [contained_iff_exists]
  exact ⟨fun ⟨m, hm⟩ ↦ Subobject.mk_le_mk_of_comm m hm,
    fun h ↦ ⟨Subobject.ofMkLEMk f.arrow g.arrow h, Subobject.ofMkLEMk_comp h⟩⟩

theorem Contained.refl (f : MonoOver D) : Contained f f := ⟨𝟙 f⟩

theorem Contained.trans {f g h : MonoOver D} (hfg : Contained f g) (hgh : Contained g h) :
    Contained f h := let ⟨k₁⟩ := hfg; let ⟨k₂⟩ := hgh; ⟨k₁ ≫ k₂⟩

/-- Equivalence `f ≡ g` of monomorphisms with codomain `D`, defined by `Nonempty (f ≅ g)`. -/
def Equiv (f g : MonoOver D) : Prop := Nonempty (f ≅ g)

theorem equiv_def (f g : MonoOver D) : Equiv f g ↔ Nonempty (f ≅ g) := Iff.rfl

/-- Characterization of `Equiv f g` via a domain isomorphism commuting with the monomorphisms. -/
theorem equiv_iff_exists_iso (f g : MonoOver D) :
    Equiv f g ↔ ∃ e : (f : E) ≅ (g : E), e.hom ≫ g.arrow = f.arrow :=
  ⟨fun ⟨i⟩ ↦ ⟨(MonoOver.forget D ⋙ Over.forget D).mapIso i, MonoOver.w i.hom⟩,
    fun ⟨e, he⟩ ↦ ⟨MonoOver.isoMk e he⟩⟩

@[simp, grind =] theorem equiv_iff_subobject_eq (f g : MonoOver D) :
    Equiv f g ↔ Subobject.mk f.arrow = Subobject.mk g.arrow := by
  rw [equiv_iff_exists_iso]
  exact ⟨fun ⟨e, he⟩ ↦ Subobject.mk_eq_mk_of_comm f.arrow g.arrow e he,
    fun h ↦ ⟨Subobject.isoOfMkEqMk f.arrow g.arrow h, Subobject.ofMkLEMk_comp h.le⟩⟩

/-- Mutual containment `f ⊆ g ∧ g ⊆ f` holds if and only if `f ≡ g`. -/
theorem equiv_iff_contained_and_contained (f g : MonoOver D) :
    Equiv f g ↔ Contained f g ∧ Contained g f := by
  rw [equiv_iff_subobject_eq, contained_iff_subobject_le, contained_iff_subobject_le,
    le_antisymm_iff]

theorem Equiv.refl (f : MonoOver D) : Equiv f f := ⟨Iso.refl f⟩

theorem Equiv.symm {f g : MonoOver D} (h : Equiv f g) : Equiv g f :=
  let ⟨i⟩ := h; ⟨i.symm⟩

theorem Equiv.trans {f g h : MonoOver D} (hfg : Equiv f g) (hgh : Equiv g h) : Equiv f h :=
  let ⟨i₁⟩ := hfg; let ⟨i₂⟩ := hgh; ⟨i₁ ≪≫ i₂⟩

end General
end MonoOverOps

namespace Fin4Subobjects

/-- Two-element carrier `{20, 40}` in `ℕ` for the benchmark subobject example into `Fin 4`. -/
abbrev SubobjectsExampleDomA : Type := { n : ℕ // n = 20 ∨ n = 40 }

/-- Two-element subset `{1, 3} ⊆ Fin 4` (representing `{2, 4} ⊆ {1, 2, 3, 4}`). -/
abbrev SubobjectsExampleDomBC : Type := { i : Fin 4 // i = 1 ∨ i = 3 }

/-- Monomorphism `{20, 40} ⟶ Fin 4` sending `20 ↦ 1` and `40 ↦ 3`. -/
def subobjectsExampleMapF : SubobjectsExampleDomA ⟶ Fin 4 :=
  ↾fun x ↦ if x.1 = 20 then 1 else 3

/-- Literal subset inclusion `{1, 3} ↪ Fin 4` sending `i ↦ i.1`. -/
def subobjectsExampleMapG : SubobjectsExampleDomBC ⟶ Fin 4 := ↾Subtype.val

/-- Swapped monomorphism `{1, 3} ⟶ Fin 4` sending `1 ↦ 3` and `3 ↦ 1`. -/
def subobjectsExampleMapH : SubobjectsExampleDomBC ⟶ Fin 4 :=
  ↾fun i ↦ if i.1 = 1 then 3 else 1

/-- `subobjectsExampleMapF` is a monomorphism in `Type`. -/
instance mono_subobjectsExampleMapF : Mono subobjectsExampleMapF := by
  rw [mono_iff_injective]; rintro ⟨_, rfl | rfl⟩ ⟨_, rfl | rfl⟩ h <;>
    simp [subobjectsExampleMapF] at h <;> rfl

/-- `subobjectsExampleMapG` is a monomorphism in `Type`. -/
instance mono_subobjectsExampleMapG : Mono subobjectsExampleMapG :=
  (mono_iff_injective _).mpr Subtype.val_injective

/-- `subobjectsExampleMapH` is a monomorphism in `Type`. -/
instance mono_subobjectsExampleMapH : Mono subobjectsExampleMapH := by
  rw [mono_iff_injective]; rintro ⟨_, rfl | rfl⟩ ⟨_, rfl | rfl⟩ h <;>
    simp [subobjectsExampleMapH] at h <;> rfl

/-- In `MonoOver (Fin 4)`, `subobjectsExampleMapF` (`{20, 40} ↣ {1, 2, 3, 4}`) is equivalent to
the inclusion `subobjectsExampleMapG` (`{2, 4} ↪ {1, 2, 3, 4}`). -/
theorem subobjectsExampleF_equiv_G :
    MonoOverOps.Equiv (MonoOver.mk subobjectsExampleMapF)
      (MonoOver.mk subobjectsExampleMapG) := by
  rw [MonoOverOps.equiv_iff_exists_iso]
  refine ⟨{ hom := ↾fun x ↦ if x.1 = 20 then ⟨1, Or.inl rfl⟩ else ⟨3, Or.inr rfl⟩
            inv := ↾fun i ↦ if i.1 = 1 then ⟨20, Or.inl rfl⟩ else ⟨40, Or.inr rfl⟩
            hom_inv_id := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun ⟨_, hx⟩ ↦ by
              rcases hx with rfl | rfl <;> rfl
            inv_hom_id := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun ⟨_, hi⟩ ↦ by
              rcases hi with rfl | rfl <;> rfl },
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun ⟨_, hx⟩ ↦ by
      rcases hx with rfl | rfl <;> rfl⟩

/-- In `MonoOver (Fin 4)`, the inclusion `subobjectsExampleMapG` and the swapped monomorphism
`subobjectsExampleMapH` are equivalent subobjects. -/
theorem subobjectsExampleG_equiv_H :
    MonoOverOps.Equiv (MonoOver.mk subobjectsExampleMapG)
      (MonoOver.mk subobjectsExampleMapH) := by
  rw [MonoOverOps.equiv_iff_exists_iso]
  refine ⟨{ hom := ↾fun i ↦ if i.1 = 1 then ⟨3, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
            inv := ↾fun i ↦ if i.1 = 1 then ⟨3, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩
            hom_inv_id := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun ⟨_, hi⟩ ↦ by
              rcases hi with rfl | rfl <;> rfl
            inv_hom_id := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun ⟨_, hi⟩ ↦ by
              rcases hi with rfl | rfl <;> rfl },
    ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun ⟨_, hi⟩ ↦ by
      rcases hi with rfl | rfl <;> rfl⟩

/-- Although `subobjectsExampleMapG` and `subobjectsExampleMapH` are equivalent in
`MonoOver (Fin 4)` and share the same domain, they are distinct objects of `MonoOver (Fin 4)`. -/
theorem subobjectsExampleG_ne_H :
    MonoOver.mk subobjectsExampleMapG ≠ MonoOver.mk subobjectsExampleMapH := fun h ↦ by
  have hsig := congrArg
    (fun x : MonoOver (Fin 4) ↦ (⟨x.obj.left, x.arrow⟩ : Σ A : Type, A ⟶ Fin 4)) h
  have harrow : subobjectsExampleMapG = subobjectsExampleMapH :=
    eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  exact absurd (ConcreteCategory.congr_hom harrow ⟨1, Or.inl rfl⟩) (by decide)

end Fin4Subobjects

namespace ClassifierOps
section PullbackClassification
variable {E : Type u} [Category.{v} E] [HasPullbacks E]

/-- Pullback monomorphism `σ(φ) = φ⁻¹(⊤)` in `MonoOver B` classified by `φ : B ⟶ 𝒞.Ω`. -/
noncomputable def sigmaMonoOver (𝒞 : Subobject.Classifier E) {B : E} (φ : B ⟶ 𝒞.Ω) :
    MonoOver B :=
  (MonoOver.pullback φ).obj (MonoOver.mk 𝒞.truth)

theorem sigmaMonoOver_def (𝒞 : Subobject.Classifier E) {B : E} (φ : B ⟶ 𝒞.Ω) :
    sigmaMonoOver 𝒞 φ = (MonoOver.pullback φ).obj (MonoOver.mk 𝒞.truth) := rfl

@[simp, grind =] theorem subobject_mk_sigmaMonoOver_arrow (𝒞 : Subobject.Classifier E) {B : E}
    (φ : B ⟶ 𝒞.Ω) : Subobject.mk (sigmaMonoOver 𝒞 φ).arrow = 𝒞.predEquiv B φ :=
  (Subobject.pullback_obj_mk (IsPullback.of_hasPullback 𝒞.truth φ)).symm

/-- Every monomorphism `m : A ⟶ B` is equivalent in `MonoOver B` to `σ(χ_m)`. -/
theorem equiv_sigmaMonoOver_χ (𝒞 : Subobject.Classifier E) {A B : E} (m : A ⟶ B) [Mono m] :
    MonoOverOps.Equiv (MonoOver.mk m) (sigmaMonoOver 𝒞 (𝒞.χ m)) := by simp

/-- The characteristic morphism of `σ(φ)` recovers `φ`. -/
@[simp, grind =] theorem χ_sigmaMonoOver (𝒞 : Subobject.Classifier E) {B : E} (φ : B ⟶ 𝒞.Ω) :
    𝒞.χ (sigmaMonoOver 𝒞 φ).arrow = φ :=
  (𝒞.predEquiv B).injective <| by rw [Subobject.Classifier.predEquiv_χ,
    subobject_mk_sigmaMonoOver_arrow]

end PullbackClassification
end ClassifierOps

/-! ### 2. Toposes with Inclusions (`Inc1`–`Inc7`) -/

/-- An inclusion structure on a category `E` with finite limits equips `E` with a subobject
classifier `classifier`, a distinguished class `isInclusion` of monomorphisms containing all
identities, canonical inclusion representatives `can` for monomorphisms, and an inclusion-preserving
pullback operation `pullbackObj`/`pullbackInc` obeying axioms `Inc1`–`Inc6`. -/
structure InclusionStructure (E : Type u) [Category.{v} E] [HasFiniteLimits E] where
  /-- Chosen subobject classifier of `E`, with truth arrow `truth : Ω₀ ⟶ Ω`. -/
  classifier : Subobject.Classifier E
  /-- Distinguished class `Incs(E)` of inclusion morphisms in `E`. -/
  isInclusion : MorphismProperty E
  /-- Every inclusion morphism is a monomorphism. -/
  mono_of_isInclusion : ∀ {C D : E} (i : C ⟶ D), isInclusion i → Mono i
  /-- Every identity morphism `𝟙 D` is an inclusion. -/
  id_isInclusion : ∀ (D : E), isInclusion (𝟙 D)
  /-- **Inc1**: Between any two objects `C, D : E` there is at most one inclusion morphism. -/
  inc_ext : ∀ {C D : E} {i₁ i₂ : C ⟶ D}, isInclusion i₁ → isInclusion i₂ → i₁ = i₂
  /-- **Inc2** (object part): Canonical subset object `dom(can(f))` associated to `f : A ⟶ D`. -/
  canObj : ∀ {A D : E} (f : A ⟶ D) [Mono f], E
  /-- **Inc2** (inclusion arrow): Canonical inclusion `can(f) : canObj f ⟶ D`. -/
  can : ∀ {A D : E} (f : A ⟶ D) [Mono f], canObj f ⟶ D
  /-- `can f` is an inclusion morphism. -/
  isInclusion_can : ∀ {A D : E} (f : A ⟶ D) [Mono f], isInclusion (can f)
  /-- Mediating isomorphism `A ≅ canObj f` witnessing `f ≡ can(f)`. -/
  canIso : ∀ {A D : E} (f : A ⟶ D) [Mono f], A ≅ canObj f
  /-- Commutativity `(canIso f).hom ≫ can f = f`. -/
  canIso_hom_comp_can : ∀ {A D : E} (f : A ⟶ D) [Mono f], (canIso f).hom ≫ can f = f
  /-- **Inc2** (uniqueness): Any object `B` admitting an inclusion `g : B ⟶ D` equivalent to `f`
  equals `canObj f`. -/
  eq_canObj_of_isInclusion_of_iso : ∀ {A B D : E} (f : A ⟶ D) [Mono f] (g : B ⟶ D),
    isInclusion g → (∃ e : A ≅ B, e.hom ≫ g = f) → B = canObj f
  /-- **Inc3**: The composite of two inclusions is an inclusion. -/
  comp_isInclusion : ∀ {B C D : E} {i : B ⟶ C} {j : C ⟶ D},
    isInclusion i → isInclusion j → isInclusion (i ≫ j)
  /-- **Inc4**: Any mediating morphism between two inclusions into `D` is an inclusion. -/
  isInclusion_of_comp_isInclusion : ∀ {B C D : E} (m : B ⟶ C) {f : B ⟶ D} {g : C ⟶ D},
    isInclusion f → isInclusion g → m ≫ g = f → isInclusion m
  /-- **Inc5**: The truth morphism `classifier.truth : classifier.Ω₀ ⟶ classifier.Ω` is an
  inclusion. -/
  truth_isInclusion : isInclusion classifier.truth
  /-- **Inc6** (pullback object): Canonical preimage object `f⁻¹(B)` of an inclusion `g : B ⟶ C`
  along `f : A ⟶ C`. -/
  pullbackObj : ∀ {A B C : E} (_f : A ⟶ C) {g : B ⟶ C}, isInclusion g → E
  /-- **Inc6** (left wall): Canonical preimage inclusion `f⁻¹(g) : pullbackObj f hg ⟶ A`. -/
  pullbackInc : ∀ {A B C : E} (f : A ⟶ C) {g : B ⟶ C} (hg : isInclusion g), pullbackObj f hg ⟶ A
  /-- **Inc6** (top wall): Canonical top projection `pullbackObj f hg ⟶ B` over `f` and `g`. -/
  pullbackTop : ∀ {A B C : E} (f : A ⟶ C) {g : B ⟶ C} (hg : isInclusion g), pullbackObj f hg ⟶ B
  /-- **Inc6** (left wall is an inclusion): `pullbackInc f hg` is an inclusion. -/
  isInclusion_pullbackInc : ∀ {A B C : E} (f : A ⟶ C) {g : B ⟶ C} (hg : isInclusion g),
    isInclusion (pullbackInc f hg)
  /-- **Inc6** (pullback universal property): `pullbackInc f hg` and `pullbackTop f hg` form a
  pullback square over `f` and `g`. -/
  isPullback_pullbackInc : ∀ {A B C : E} (f : A ⟶ C) {g : B ⟶ C} (hg : isInclusion g),
    IsPullback (pullbackInc f hg) (pullbackTop f hg) f g

/-- A *topos with inclusions* is an elementary topos `E` endowed with an `InclusionStructure E`. -/
structure ToposWithInclusions (E : Type u) [Category.{v} E] [IsElementaryTopos E] extends
  InclusionStructure E

/-- Coercion from `ToposWithInclusions E` to `InclusionStructure E`. -/
instance instCoeToposWithInclusions (E : Type u) [Category.{v} E] [IsElementaryTopos E] :
    Coe (ToposWithInclusions E) (InclusionStructure E) := ⟨ToposWithInclusions.toInclusionStructure⟩

namespace InclusionStructure
section CoreAPI
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] (ℐ : InclusionStructure E)

attribute [reassoc (attr := simp), grind =] canIso_hom_comp_can

/-- Multiplicative morphism property structure on `ℐ.isInclusion`. -/
instance instIsMultiplicativeIsInclusion : ℐ.isInclusion.IsMultiplicative where
  id_mem := ℐ.id_isInclusion
  comp_mem _ _ hi hj := ℐ.comp_isInclusion hi hj

/-- **Inc1** as `Subsingleton` of the subtype of inclusions `C ⟶ D`. -/
instance instSubsingletonInclusionSubtype (C D : E) :
    Subsingleton { i : C ⟶ D // ℐ.isInclusion i } :=
  ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Subtype.ext (ℐ.inc_ext h₁ h₂)⟩

/-- Monicity of `ℐ.can f` for every monomorphism `f : A ⟶ D`. -/
instance mono_can {A D : E} (f : A ⟶ D) [Mono f] : Mono (ℐ.can f) :=
  ℐ.mono_of_isInclusion (ℐ.can f) (ℐ.isInclusion_can f)

/-- Monicity of `ℐ.pullbackInc f hg` for every `f : A ⟶ C` and inclusion `g : B ⟶ C`. -/
instance mono_pullbackInc {A B C : E} (f : A ⟶ C) {g : B ⟶ C} (hg : ℐ.isInclusion g) :
    Mono (ℐ.pullbackInc f hg) :=
  ℐ.mono_of_isInclusion (ℐ.pullbackInc f hg) (ℐ.isInclusion_pullbackInc f hg)

private lemma isInclusion_eqToHom_comp {B₁ B₂ D : E} (h : B₁ = B₂) {g : B₂ ⟶ D}
    (hg : ℐ.isInclusion g) : ℐ.isInclusion (eqToHom h ≫ g) := by subst h; simpa using hg

/-- Subset relation `C ⊆ D` on objects of `E`, asserting the existence of an inclusion `C ⟶ D`. -/
def IsSubset (C D : E) : Prop := ∃ i : C ⟶ D, ℐ.isInclusion i

theorem isSubset_def (C D : E) : ℐ.IsSubset C D ↔ ∃ i : C ⟶ D, ℐ.isInclusion i := Iff.rfl

/-- Canonical inclusion morphism `C ⟶ D` witnessing `h : ℐ.IsSubset C D`. -/
noncomputable def inc {C D : E} (h : ℐ.IsSubset C D) : C ⟶ D := h.choose

@[simp] theorem isInclusion_inc {C D : E} (h : ℐ.IsSubset C D) : ℐ.isInclusion (ℐ.inc h) :=
  h.choose_spec

/-- Every canonical inclusion `ℐ.inc h` is a monomorphism. -/
instance mono_inc {C D : E} (h : ℐ.IsSubset C D) : Mono (ℐ.inc h) :=
  ℐ.mono_of_isInclusion (ℐ.inc h) (ℐ.isInclusion_inc h)

/-- By `Inc1`, any inclusion `i : C ⟶ D` equals `ℐ.inc h`. -/
theorem eq_inc_of_isInclusion {C D : E} {i : C ⟶ D} (hi : ℐ.isInclusion i)
    (h : ℐ.IsSubset C D) : i = ℐ.inc h := ℐ.inc_ext hi (ℐ.isInclusion_inc h)

@[simp] theorem isSubset_refl (D : E) : ℐ.IsSubset D D := ⟨𝟙 D, ℐ.id_isInclusion D⟩

@[simp, grind =] theorem inc_refl (D : E) : ℐ.inc (ℐ.isSubset_refl D) = 𝟙 D :=
  (ℐ.eq_inc_of_isInclusion (ℐ.id_isInclusion D) (ℐ.isSubset_refl D)).symm

/-- **Inc3** (subset transitivity): `B ⊆ C` and `C ⊆ D` imply `B ⊆ D`. -/
theorem IsSubset.trans {ℐ : InclusionStructure E} {B C D : E}
    (hBC : ℐ.IsSubset B C) (hCD : ℐ.IsSubset C D) : ℐ.IsSubset B D :=
  ⟨ℐ.inc hBC ≫ ℐ.inc hCD, ℐ.comp_isInclusion (ℐ.isInclusion_inc hBC) (ℐ.isInclusion_inc hCD)⟩

/-- **Inc3** (arrow composition): `ℐ.inc hBC ≫ ℐ.inc hCD = ℐ.inc (hBC.trans hCD)`. -/
@[reassoc (attr := simp), grind =]
theorem inc_comp_inc {B C D : E} (hBC : ℐ.IsSubset B C) (hCD : ℐ.IsSubset C D) :
    ℐ.inc hBC ≫ ℐ.inc hCD = ℐ.inc (hBC.trans hCD) :=
  ℐ.eq_inc_of_isInclusion
    (ℐ.comp_isInclusion (ℐ.isInclusion_inc hBC) (ℐ.isInclusion_inc hCD)) (hBC.trans hCD)

/-- Antisymmetry of `IsSubset`: if `C ⊆ D` and `D ⊆ C`, then `C = D` as objects of `E`. -/
theorem IsSubset.antisymm {ℐ : InclusionStructure E} {C D : E}
    (hCD : ℐ.IsSubset C D) (hDC : ℐ.IsSubset D C) : C = D := by
  let i : C ⟶ D := ℐ.inc hCD; let j : D ⟶ C := ℐ.inc hDC
  have hij : i ≫ j = 𝟙 C :=
    ℐ.inc_ext (ℐ.comp_isInclusion (ℐ.isInclusion_inc hCD) (ℐ.isInclusion_inc hDC))
      (ℐ.id_isInclusion C)
  have hji : j ≫ i = 𝟙 D :=
    ℐ.inc_ext (ℐ.comp_isInclusion (ℐ.isInclusion_inc hDC) (ℐ.isInclusion_inc hCD))
      (ℐ.id_isInclusion D)
  have hC := ℐ.eq_canObj_of_isInclusion_of_iso (𝟙 D) i (ℐ.isInclusion_inc hCD)
    ⟨⟨j, i, hji, hij⟩, hji⟩
  have hD := ℐ.eq_canObj_of_isInclusion_of_iso (𝟙 D) (𝟙 D) (ℐ.id_isInclusion D)
    ⟨Iso.refl D, comp_id (𝟙 D)⟩
  exact hC.trans hD.symm

/-- Any inclusion `i : C ⟶ D` that is an isomorphism forces `C = D`. -/
theorem eq_of_isInclusion_of_isIso {C D : E} {i : C ⟶ D} (hi : ℐ.isInclusion i) [IsIso i] :
    C = D :=
  IsSubset.antisymm ⟨i, hi⟩
    ⟨inv i, ℐ.isInclusion_of_comp_isInclusion (inv i) (ℐ.id_isInclusion D) hi (IsIso.inv_hom_id i)⟩

/-- **Inc4** in subset form: `Subobject.mk (ℐ.inc hBD) ≤ Subobject.mk (ℐ.inc hCD) ↔ B ⊆ C`. -/
theorem subobject_mk_inc_le_iff {B C D : E} (hBD : ℐ.IsSubset B D) (hCD : ℐ.IsSubset C D) :
    Subobject.mk (ℐ.inc hBD) ≤ Subobject.mk (ℐ.inc hCD) ↔ ℐ.IsSubset B C :=
  ⟨fun h ↦ ⟨Subobject.ofMkLEMk _ _ h, ℐ.isInclusion_of_comp_isInclusion _
      (ℐ.isInclusion_inc hBD) (ℐ.isInclusion_inc hCD) (Subobject.ofMkLEMk_comp h)⟩,
    fun hBC ↦ Subobject.mk_le_mk_of_comm (ℐ.inc hBC) (ℐ.inc_ext
      (ℐ.comp_isInclusion (ℐ.isInclusion_inc hBC) (ℐ.isInclusion_inc hCD))
      (ℐ.isInclusion_inc hBD))⟩

@[reassoc (attr := simp), grind =]
theorem canIso_inv_comp {A D : E} (f : A ⟶ D) [Mono f] : (ℐ.canIso f).inv ≫ f = ℐ.can f := by
  rw [Iso.inv_comp_eq, canIso_hom_comp_can]

@[simp, grind =] theorem subobject_mk_can {A D : E} (f : A ⟶ D) [Mono f] :
    Subobject.mk (ℐ.can f) = Subobject.mk f :=
  (Subobject.mk_eq_mk_of_comm f (ℐ.can f) (ℐ.canIso f) (ℐ.canIso_hom_comp_can f)).symm

/-- Every monomorphism `f : A ⟶ D` is equivalent in `MonoOver D` to `ℐ.can f`. -/
theorem equiv_can {A D : E} (f : A ⟶ D) [Mono f] :
    MonoOverOps.Equiv (MonoOver.mk f) (MonoOver.mk (ℐ.can f)) := by simp

/-- If `g : B ⟶ D` is already an inclusion, then `ℐ.canObj g = B`. -/
theorem canObj_eq_self_of_isInclusion {B D : E} {g : B ⟶ D} (hg : ℐ.isInclusion g) :
    @canObj E _ _ ℐ B D g (ℐ.mono_of_isInclusion g hg) = B := by
  let _ : Mono g := ℐ.mono_of_isInclusion g hg
  exact (ℐ.eq_canObj_of_isInclusion_of_iso g g hg ⟨Iso.refl B, id_comp g⟩).symm

/-- If `g : B ⟶ D` is already an inclusion, then `ℐ.can g` agrees with `g` along `eqToHom`. -/
theorem can_eq_self_of_isInclusion {B D : E} {g : B ⟶ D} (hg : ℐ.isInclusion g) :
    @can E _ _ ℐ B D g (ℐ.mono_of_isInclusion g hg) =
      eqToHom (ℐ.canObj_eq_self_of_isInclusion hg) ≫ g := by
  let _ : Mono g := ℐ.mono_of_isInclusion g hg
  exact ℐ.inc_ext (ℐ.isInclusion_can g)
    (ℐ.isInclusion_eqToHom_comp (ℐ.canObj_eq_self_of_isInclusion hg) hg)

/-- Canonical subset objects `ℐ.canObj f₁` and `ℐ.canObj f₂` are equal iff `f₁` and `f₂` represent
the same subobject of `D`. -/
theorem canObj_eq_iff_subobject_eq {A₁ A₂ D : E} (f₁ : A₁ ⟶ D) [Mono f₁]
    (f₂ : A₂ ⟶ D) [Mono f₂] : ℐ.canObj f₁ = ℐ.canObj f₂ ↔ Subobject.mk f₁ = Subobject.mk f₂ := by
  refine ⟨fun hObj ↦ ?_, fun hSub ↦ ?_⟩
  · have hcan := ℐ.inc_ext (ℐ.isInclusion_can f₁)
      (ℐ.isInclusion_eqToHom_comp hObj (ℐ.isInclusion_can f₂))
    rw [← ℐ.subobject_mk_can f₁, ← ℐ.subobject_mk_can f₂, subobject_mk_eq_of_eq hcan]
    exact Subobject.mk_eq_mk_of_comm _ _ (eqToIso hObj) rfl
  · let e : A₂ ≅ A₁ := Subobject.isoOfMkEqMk f₂ f₁ hSub.symm
    have he : e.hom ≫ f₁ = f₂ := Subobject.ofMkLEMk_comp hSub.symm.le
    refine ℐ.eq_canObj_of_isInclusion_of_iso f₂ (ℐ.can f₁) (ℐ.isInclusion_can f₁)
      ⟨e ≪≫ ℐ.canIso f₁, ?_⟩
    rw [Iso.trans_hom, assoc, ℐ.canIso_hom_comp_can, he]

/-- Equivalent monomorphisms into `D` have identical canonical subset objects `canObj`. -/
theorem canObj_eq_of_equiv {A₁ A₂ D : E} (f₁ : A₁ ⟶ D) [Mono f₁] (f₂ : A₂ ⟶ D) [Mono f₂]
    (h : MonoOverOps.Equiv (MonoOver.mk f₁) (MonoOver.mk f₂)) : ℐ.canObj f₁ = ℐ.canObj f₂ :=
  (ℐ.canObj_eq_iff_subobject_eq f₁ f₂).mpr ((MonoOverOps.equiv_iff_subobject_eq _ _).mp h)

/-- **Inc2** (existence and uniqueness): for every monomorphism `f : A ⟶ D`, there exists a unique
object `B : E` admitting an inclusion `g : B ⟶ D` and a mediating isomorphism `e : A ≅ B` with
`e.hom ≫ g = f`. -/
theorem existsUnique_inc_of_mono {A D : E} (f : A ⟶ D) [Mono f] :
    ∃! B : E, ∃ (g : B ⟶ D) (_ : ℐ.isInclusion g) (e : A ≅ B), e.hom ≫ g = f :=
  ⟨ℐ.canObj f, ⟨ℐ.can f, ℐ.isInclusion_can f, ℐ.canIso f, ℐ.canIso_hom_comp_can f⟩,
    fun _ ⟨g, hg, e, he⟩ ↦ ℐ.eq_canObj_of_isInclusion_of_iso f g hg ⟨e, he⟩⟩

/-- `Subobject.mk (ℐ.pullbackInc f hg)` equals `(Subobject.pullback f).obj (Subobject.mk g)`. -/
theorem subobject_mk_pullbackInc {A B C : E} (f : A ⟶ C) {g : B ⟶ C} (hg : ℐ.isInclusion g) :
    let _ : Mono g := ℐ.mono_of_isInclusion g hg
    Subobject.mk (ℐ.pullbackInc f hg) = (Subobject.pullback f).obj (Subobject.mk g) := by
  let _ : Mono g := ℐ.mono_of_isInclusion g hg
  exact (Subobject.pullback_obj_mk (ℐ.isPullback_pullbackInc f hg).flip).symm

/-- **Inc7** (intersection object): `B ∩ C` defined via the `Inc6` pullback `b⁻¹(C)`. -/
abbrev interObj {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (_hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : E := ℐ.pullbackObj b hc

/-- Left inclusion `B ∩ C ⟶ B` of the intersection of two inclusions into `D`. -/
abbrev interIncLeft {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : ℐ.interObj hb hc ⟶ B := ℐ.pullbackInc b hc

/-- Upper projection `B ∩ C ⟶ C` of the intersection pullback square. -/
abbrev interIncRight {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : ℐ.interObj hb hc ⟶ C := ℐ.pullbackTop b hc

theorem isInclusion_interIncLeft {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : ℐ.isInclusion (ℐ.interIncLeft hb hc) :=
  ℐ.isInclusion_pullbackInc b hc

/-- **Inc7** (upper wall is an inclusion): `interIncRight hb hc : B ∩ C ⟶ C` is an inclusion. -/
theorem isInclusion_interIncRight {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : ℐ.isInclusion (ℐ.interIncRight hb hc) :=
  ℐ.isInclusion_of_comp_isInclusion (ℐ.interIncRight hb hc)
    (ℐ.comp_isInclusion (ℐ.isInclusion_interIncLeft hb hc) hb) hc
    (ℐ.isPullback_pullbackInc b hc).w.symm

/-- Composite inclusion `B ∩ C ⟶ D` into the common ambient object `D`. -/
abbrev interInc {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : ℐ.interObj hb hc ⟶ D :=
  ℐ.interIncLeft hb hc ≫ b

theorem isInclusion_interInc {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : ℐ.isInclusion (ℐ.interInc hb hc) :=
  ℐ.comp_isInclusion (ℐ.isInclusion_interIncLeft hb hc) hb

/-- Monicity of `ℐ.interInc hb hc`. -/
instance mono_interInc {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : Mono (ℐ.interInc hb hc) :=
  ℐ.mono_of_isInclusion _ (ℐ.isInclusion_interInc hb hc)

/-- **Inc7** (strict commutativity of intersections): by `Inc2` and `Inc6`, `B ∩ C` and `C ∩ B` are
the exact same object of `E`, not merely isomorphic subobjects. -/
theorem interObj_comm {B C D : E} {b : B ⟶ D} {c : C ⟶ D}
    (hb : ℐ.isInclusion b) (hc : ℐ.isInclusion c) : ℐ.interObj hb hc = ℐ.interObj hc hb := by
  let _ : Mono b := ℐ.mono_of_isInclusion b hb; let _ : Mono c := ℐ.mono_of_isInclusion c hc
  have hpb₁ := ℐ.isPullback_pullbackInc b hc; have hpb₂ := (ℐ.isPullback_pullbackInc c hb).flip
  let e : ℐ.interObj hb hc ≅ ℐ.interObj hc hb := IsPullback.isoIsPullback _ _ hpb₁ hpb₂
  have he : e.hom ≫ ℐ.interInc hc hb = ℐ.interInc hb hc := by
    have hfst := IsPullback.isoIsPullback_hom_fst _ _ hpb₁ hpb₂
    calc e.hom ≫ ℐ.pullbackInc c hb ≫ c
        = e.hom ≫ ℐ.pullbackTop c hb ≫ b := by rw [(ℐ.isPullback_pullbackInc c hb).w]
      _ = (e.hom ≫ ℐ.pullbackTop c hb) ≫ b := (assoc _ _ _).symm
      _ = ℐ.interInc hb hc := by rw [hfst]
  exact (ℐ.canObj_eq_self_of_isInclusion (ℐ.isInclusion_interInc hb hc)).symm.trans
    (ℐ.eq_canObj_of_isInclusion_of_iso (ℐ.interInc hb hc) (ℐ.interInc hc hb)
      (ℐ.isInclusion_interInc hc hb) ⟨e, he⟩).symm

end CoreAPI
end InclusionStructure

/-- Uniqueness of the mediating isomorphism `e : A ≅ B` between equivalent monomorphisms. -/
theorem InclusionStructure.iso_ext_of_comp_eq {E : Type u} [Category.{v} E]
    {A B D : E} {f : A ⟶ D} {g : B ⟶ D} [Mono g]
    {e₁ e₂ : A ≅ B} (h₁ : e₁.hom ≫ g = f) (h₂ : e₂.hom ≫ g = f) : e₁ = e₂ :=
  Iso.ext ((cancel_mono g).mp (h₁.trans h₂.symm))

/-! ### 3. Typed Subset and Inclusion Carriers (`SubsetObj` and `InclusionOver`) -/

/-- Type `Subsets(D)` of objects `obj : E` satisfying `obj ⊆ D` with respect to `ℐ`. -/
@[ext] structure SubsetObj {E : Type u} [Category.{v} E] [HasFiniteLimits E]
    (ℐ : InclusionStructure E) (D : E) where
  /-- Underlying object `C : E` of the subset. -/
  obj : E
  /-- Proof that `obj ⊆ D` with respect to `ℐ`. -/
  isSubset : ℐ.IsSubset obj D

/-- Type `Incs(D)` of monomorphisms over `D` whose underlying arrow is an inclusion. -/
structure InclusionOver {E : Type u} [Category.{v} E] [HasFiniteLimits E]
    (ℐ : InclusionStructure E) (D : E) where
  /-- Underlying monomorphism over `D`. -/
  monoOver : MonoOver D
  /-- Proof that `monoOver.arrow` is an inclusion morphism. -/
  isInclusion : ℐ.isInclusion monoOver.arrow

namespace SubsetObj
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {ℐ : InclusionStructure E} {D : E}

/-- Underlying object coercion `SubsetObj ℐ D → E`. -/
instance instCoeOut : CoeOut (SubsetObj ℐ D) E := ⟨SubsetObj.obj⟩

/-- Canonical inclusion arrow `S.obj ⟶ D` of `S : SubsetObj ℐ D`. -/
noncomputable def inc (S : SubsetObj ℐ D) : S.obj ⟶ D := ℐ.inc S.isSubset

theorem inc_def (S : SubsetObj ℐ D) : S.inc = ℐ.inc S.isSubset := rfl

@[simp] theorem isInclusion_inc (S : SubsetObj ℐ D) : ℐ.isInclusion S.inc :=
  ℐ.isInclusion_inc S.isSubset

/-- `S.inc` is a monomorphism. -/
instance mono_inc (S : SubsetObj ℐ D) : Mono S.inc := ℐ.mono_inc S.isSubset

/-- Partial order on `SubsetObj ℐ D` given by `S ≤ T ↔ ℐ.IsSubset S.obj T.obj`. -/
instance instPartialOrder : PartialOrder (SubsetObj ℐ D) where
  le S T := ℐ.IsSubset S.obj T.obj
  le_refl S := ℐ.isSubset_refl S.obj
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := SubsetObj.ext (h₁.antisymm h₂)

theorem le_iff {S T : SubsetObj ℐ D} : S ≤ T ↔ ℐ.IsSubset S.obj T.obj := Iff.rfl

/-- Mediating inclusion morphism `S.obj ⟶ T.obj` when `S ≤ T`. -/
noncomputable def incOfLE {S T : SubsetObj ℐ D} (h : S ≤ T) : S.obj ⟶ T.obj := ℐ.inc h

@[simp] theorem isInclusion_incOfLE {S T : SubsetObj ℐ D} (h : S ≤ T) :
    ℐ.isInclusion (S.incOfLE h) := ℐ.isInclusion_inc h

@[reassoc (attr := simp), grind =]
theorem incOfLE_comp_inc {S T : SubsetObj ℐ D} (h : S ≤ T) : S.incOfLE h ≫ T.inc = S.inc :=
  ℐ.inc_ext (ℐ.comp_isInclusion (S.isInclusion_incOfLE h) T.isInclusion_inc) S.isInclusion_inc

/-- Top subset `⟨D, ℐ.isSubset_refl D⟩` of `D`. -/
instance instOrderTop : OrderTop (SubsetObj ℐ D) where
  top := ⟨D, ℐ.isSubset_refl D⟩
  le_top S := S.isSubset

/-- Default `Inhabited` instance on `SubsetObj ℐ D`, given by `⊤`. -/
instance instInhabited : Inhabited (SubsetObj ℐ D) := ⟨⊤⟩

@[simp, grind =] theorem top_obj : (⊤ : SubsetObj ℐ D).obj = D := rfl

@[simp, grind =] theorem inc_top : (⊤ : SubsetObj ℐ D).inc = 𝟙 D := ℐ.inc_refl D

end SubsetObj

namespace InclusionOver
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {ℐ : InclusionStructure E} {D : E}

/-- Underlying arrow `(c.monoOver : E) ⟶ D` of `c : InclusionOver ℐ D`. -/
abbrev arrow (c : InclusionOver ℐ D) : (c.monoOver : E) ⟶ D := c.monoOver.arrow

/-- By `Inc1`, two inclusions over `D` are equal iff their domain objects in `E` are equal. -/
@[ext] theorem ext {c d : InclusionOver ℐ D} (h : (c.monoOver : E) = (d.monoOver : E)) : c = d := by
  rcases c with ⟨⟨⟨B₁, ⟨⟨⟩⟩, g₁⟩, _⟩, hg₁⟩; rcases d with ⟨⟨⟨B₂, ⟨⟨⟩⟩, g₂⟩, _⟩, hg₂⟩
  change B₁ = B₂ at h; subst h; cases ℐ.inc_ext hg₁ hg₂; rfl

/-- Constructor for `InclusionOver ℐ D` from an inclusion `g : B ⟶ D`. -/
def ofArrow {B : E} (g : B ⟶ D) (hg : ℐ.isInclusion g) : InclusionOver ℐ D :=
  let _ : Mono g := ℐ.mono_of_isInclusion g hg; ⟨MonoOver.mk g, hg⟩

@[simp, grind =] theorem ofArrow_coe {B : E} (g : B ⟶ D) (hg : ℐ.isInclusion g) :
    ((ofArrow g hg).monoOver : E) = B := rfl

@[simp, grind =] theorem ofArrow_arrow {B : E} (g : B ⟶ D) (hg : ℐ.isInclusion g) :
    (ofArrow g hg).arrow = g := rfl

/-- Partial order on `InclusionOver ℐ D` given by `MonoOverOps.Contained`. -/
instance instPartialOrder : PartialOrder (InclusionOver ℐ D) where
  le c d := MonoOverOps.Contained c.monoOver d.monoOver
  le_refl c := MonoOverOps.Contained.refl c.monoOver
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm c d h₁ h₂ := by
    obtain ⟨m₁, hm₁⟩ := (MonoOverOps.contained_iff_exists c.monoOver d.monoOver).mp h₁
    obtain ⟨m₂, hm₂⟩ := (MonoOverOps.contained_iff_exists d.monoOver c.monoOver).mp h₂
    exact InclusionOver.ext <| InclusionStructure.IsSubset.antisymm
      ⟨m₁, ℐ.isInclusion_of_comp_isInclusion m₁ c.isInclusion d.isInclusion hm₁⟩
      ⟨m₂, ℐ.isInclusion_of_comp_isInclusion m₂ d.isInclusion c.isInclusion hm₂⟩

theorem le_iff_contained {c d : InclusionOver ℐ D} :
    c ≤ d ↔ MonoOverOps.Contained c.monoOver d.monoOver := Iff.rfl

/-- Top inclusion `𝟙 D` in `InclusionOver ℐ D`. -/
instance instOrderTop : OrderTop (InclusionOver ℐ D) where
  top := ofArrow (𝟙 D) (ℐ.id_isInclusion D)
  le_top c := (MonoOverOps.contained_iff_exists _ _).mpr ⟨c.arrow, comp_id c.arrow⟩

/-- Default `Inhabited` instance on `InclusionOver ℐ D`, given by `⊤`. -/
instance instInhabited : Inhabited (InclusionOver ℐ D) := ⟨⊤⟩

end InclusionOver

/-! ### 4. Order Isomorphisms, Intersections, Classification, and Categorical Equivalence -/

section SubsetEquivalences
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] (ℐ : InclusionStructure E)

/-- Order isomorphism `SubsetObj ℐ D ≃o InclusionOver ℐ D` identifying subsets with inclusions. -/
noncomputable def SubsetObj.orderIsoInclusionOver (D : E) :
    SubsetObj ℐ D ≃o InclusionOver ℐ D where
  toFun S := InclusionOver.ofArrow S.inc S.isInclusion_inc
  invFun c := ⟨(c.monoOver : E), ⟨c.arrow, c.isInclusion⟩⟩
  left_inv _ := SubsetObj.ext rfl
  right_inv _ := InclusionOver.ext rfl
  map_rel_iff' {S T} := by
    change MonoOverOps.Contained (InclusionOver.ofArrow S.inc S.isInclusion_inc).monoOver
      (InclusionOver.ofArrow T.inc T.isInclusion_inc).monoOver ↔ ℐ.IsSubset S.obj T.obj
    rw [MonoOverOps.contained_iff_subobject_le]
    exact ℐ.subobject_mk_inc_le_iff S.isSubset T.isSubset

@[simp, grind =] theorem SubsetObj.orderIsoInclusionOver_apply {D : E} (S : SubsetObj ℐ D) :
    SubsetObj.orderIsoInclusionOver ℐ D S = InclusionOver.ofArrow S.inc S.isInclusion_inc := rfl

@[simp, grind =] theorem SubsetObj.orderIsoInclusionOver_symm_obj {D : E}
    (c : InclusionOver ℐ D) : ((SubsetObj.orderIsoInclusionOver ℐ D).symm c).obj =
      (c.monoOver : E) := rfl

/-- Order isomorphism `InclusionOver ℐ D ≃o Subobject D` via `Subobject.mk` and `can`. -/
noncomputable def InclusionOver.orderIsoSubobject (D : E) :
    InclusionOver ℐ D ≃o Subobject D where
  toFun c := Subobject.mk c.arrow
  invFun P := InclusionOver.ofArrow (ℐ.can P.arrow) (ℐ.isInclusion_can P.arrow)
  left_inv c := InclusionOver.ext <|
    ((ℐ.canObj_eq_iff_subobject_eq _ _).mpr (Subobject.mk_arrow _)).trans
      (ℐ.canObj_eq_self_of_isInclusion c.isInclusion)
  right_inv P := (ℐ.subobject_mk_can P.arrow).trans (Subobject.mk_arrow P)
  map_rel_iff' {c d} := (MonoOverOps.contained_iff_subobject_le c.monoOver d.monoOver).symm

@[simp, grind =] theorem InclusionOver.orderIsoSubobject_apply {D : E} (c : InclusionOver ℐ D) :
    InclusionOver.orderIsoSubobject ℐ D c = Subobject.mk c.arrow := rfl

@[simp, grind =] theorem InclusionOver.orderIsoSubobject_symm_apply {D : E} (P : Subobject D) :
    (InclusionOver.orderIsoSubobject ℐ D).symm P =
      InclusionOver.ofArrow (ℐ.can P.arrow) (ℐ.isInclusion_can P.arrow) := rfl

/-- Order isomorphism `SubsetObj ℐ D ≃o Subobject D` identifying subsets with subobjects. -/
noncomputable def SubsetObj.orderIsoSubobject (D : E) : SubsetObj ℐ D ≃o Subobject D :=
  (SubsetObj.orderIsoInclusionOver ℐ D).trans (InclusionOver.orderIsoSubobject ℐ D)

@[simp, grind =] theorem SubsetObj.orderIsoSubobject_apply {D : E} (S : SubsetObj ℐ D) :
    SubsetObj.orderIsoSubobject ℐ D S = Subobject.mk S.inc := rfl

@[simp, grind =] theorem SubsetObj.orderIsoSubobject_symm_obj {D : E} (P : Subobject D) :
    ((SubsetObj.orderIsoSubobject ℐ D).symm P).obj = ℐ.canObj P.arrow := rfl

/-- Categorical equivalence `InclusionOver ℐ D ≌ MonoOver D` whose round-trip on any monomorphism
`f : MonoOver D` returns `can(f) ≡ f`. -/
noncomputable def InclusionOver.equivalenceMonoOver (D : E) :
    InclusionOver ℐ D ≌ MonoOver D where
  functor := { obj c := c.monoOver, map h := Classical.choice h.down.down,
               map_id _ := Subsingleton.elim _ _, map_comp _ _ := Subsingleton.elim _ _ }
  inverse :=
    { obj f := InclusionOver.ofArrow (ℐ.can f.arrow) (ℐ.isInclusion_can f.arrow)
      map {f g} k := homOfLE <| by
        change MonoOverOps.Contained (InclusionOver.ofArrow (ℐ.can f.arrow) _).monoOver
          (InclusionOver.ofArrow (ℐ.can g.arrow) _).monoOver
        rw [MonoOverOps.contained_iff_subobject_le]
        change Subobject.mk (ℐ.can f.arrow) ≤ Subobject.mk (ℐ.can g.arrow)
        rw [ℐ.subobject_mk_can, ℐ.subobject_mk_can]
        exact (MonoOverOps.contained_iff_subobject_le f g).mp ⟨k⟩ }
  unitIso := NatIso.ofComponents fun c ↦ eqToIso <| InclusionOver.ext <|
    (ℐ.canObj_eq_self_of_isInclusion c.isInclusion).symm
  counitIso := NatIso.ofComponents
    (fun f ↦ MonoOver.isoMk (ℐ.canIso f.arrow).symm (ℐ.canIso_inv_comp f.arrow))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Round-trip of `f : MonoOver D` through `InclusionOver.equivalenceMonoOver ℐ D` yields a
monomorphism over `D` equivalent to `f` (`can(f) ≡ f`). -/
theorem InclusionOver.equiv_equivalenceMonoOver_roundTrip {D : E} (f : MonoOver D) :
    MonoOverOps.Equiv f (((InclusionOver.equivalenceMonoOver ℐ D).inverse ⋙
      (InclusionOver.equivalenceMonoOver ℐ D).functor).obj f) :=
  ⟨((InclusionOver.equivalenceMonoOver ℐ D).counitIso.app f).symm⟩

namespace InclusionStructure

/-- Canonical subset `canSubset f : SubsetObj ℐ D` associated to a monomorphism `f : A ⟶ D`. -/
@[implicit_reducible] def canSubset {A D : E} (f : A ⟶ D) [Mono f] : SubsetObj ℐ D :=
  ⟨ℐ.canObj f, ⟨ℐ.can f, ℐ.isInclusion_can f⟩⟩

@[simp, grind =] theorem canSubset_obj {A D : E} (f : A ⟶ D) [Mono f] :
    (ℐ.canSubset f).obj = ℐ.canObj f := rfl

@[simp, grind =] theorem inc_canSubset {A D : E} (f : A ⟶ D) [Mono f] :
    (ℐ.canSubset f).inc = ℐ.can f := (ℐ.eq_inc_of_isInclusion (ℐ.isInclusion_can f) _).symm

theorem orderIsoSubobject_canSubset {A D : E} (f : A ⟶ D) [Mono f] :
    SubsetObj.orderIsoSubobject ℐ D (ℐ.canSubset f) = Subobject.mk f := by
  rw [SubsetObj.orderIsoSubobject_apply, subobject_mk_eq_of_eq (ℐ.inc_canSubset f),
    ℐ.subobject_mk_can]

/-- Preimage subset `f⁻¹(S) : SubsetObj ℐ A` of `S : SubsetObj ℐ C` along `f : A ⟶ C` (`Inc6`). -/
@[implicit_reducible] noncomputable def pullbackSubset {A C : E} (f : A ⟶ C)
    (S : SubsetObj ℐ C) : SubsetObj ℐ A :=
  ⟨ℐ.pullbackObj f S.isInclusion_inc,
    ⟨ℐ.pullbackInc f S.isInclusion_inc, ℐ.isInclusion_pullbackInc f S.isInclusion_inc⟩⟩

@[simp, grind =] theorem pullbackSubset_obj {A C : E} (f : A ⟶ C) (S : SubsetObj ℐ C) :
    (ℐ.pullbackSubset f S).obj = ℐ.pullbackObj f S.isInclusion_inc := rfl

@[simp, grind =] theorem inc_pullbackSubset {A C : E} (f : A ⟶ C) (S : SubsetObj ℐ C) :
    (ℐ.pullbackSubset f S).inc = ℐ.pullbackInc f S.isInclusion_inc :=
  (ℐ.eq_inc_of_isInclusion (ℐ.isInclusion_pullbackInc f S.isInclusion_inc) _).symm

theorem orderIsoSubobject_pullbackSubset {A C : E} (f : A ⟶ C)
    (S : SubsetObj ℐ C) :
    SubsetObj.orderIsoSubobject ℐ A (ℐ.pullbackSubset f S) =
      (Subobject.pullback f).obj (SubsetObj.orderIsoSubobject ℐ C S) := by
  rw [SubsetObj.orderIsoSubobject_apply, SubsetObj.orderIsoSubobject_apply,
    subobject_mk_eq_of_eq (ℐ.inc_pullbackSubset f S),
    ℐ.subobject_mk_pullbackInc f S.isInclusion_inc]

@[simp, grind =] theorem pullbackSubset_id {C : E} (S : SubsetObj ℐ C) :
    ℐ.pullbackSubset (𝟙 C) S = S :=
  (SubsetObj.orderIsoSubobject ℐ C).injective <| by
    rw [orderIsoSubobject_pullbackSubset, Subobject.pullback_id]

/-- Contravariant functoriality `(f ≫ g)⁻¹(S) = f⁻¹(g⁻¹(S))` as an equality of subsets. -/
theorem pullbackSubset_comp {A B C : E} (f : A ⟶ B) (g : B ⟶ C) (S : SubsetObj ℐ C) :
    ℐ.pullbackSubset (f ≫ g) S = ℐ.pullbackSubset f (ℐ.pullbackSubset g S) :=
  (SubsetObj.orderIsoSubobject ℐ A).injective <| by
    rw [orderIsoSubobject_pullbackSubset, orderIsoSubobject_pullbackSubset,
      orderIsoSubobject_pullbackSubset, Subobject.pullback_comp]

@[simp, grind =] theorem pullbackSubset_top {A C : E} (f : A ⟶ C) : ℐ.pullbackSubset f ⊤ = ⊤ := by
  apply (SubsetObj.orderIsoSubobject ℐ A).injective
  have htop : ∀ X : E, SubsetObj.orderIsoSubobject ℐ X ⊤ = ⊤ := fun X ↦ by
    rw [SubsetObj.orderIsoSubobject_apply, subobject_mk_eq_of_eq SubsetObj.inc_top,
      ← Subobject.top_eq_id]
  rw [orderIsoSubobject_pullbackSubset, htop C, htop A, Subobject.pullback_top]

/-- Truth subset `1 ⊆ Ω` (`Inc5`). -/
@[implicit_reducible] def truthSubset : SubsetObj ℐ ℐ.classifier.Ω :=
  ⟨ℐ.classifier.Ω₀, ⟨ℐ.classifier.truth, ℐ.truth_isInclusion⟩⟩

@[simp, grind =] theorem truthSubset_obj : ℐ.truthSubset.obj = ℐ.classifier.Ω₀ := rfl

@[simp, grind =] theorem inc_truthSubset : ℐ.truthSubset.inc = ℐ.classifier.truth :=
  (ℐ.eq_inc_of_isInclusion ℐ.truth_isInclusion _).symm

/-- Subset `σ(φ) = φ⁻¹(⊤) : SubsetObj ℐ B` classified by a predicate `φ : B ⟶ ℐ.classifier.Ω`. -/
@[implicit_reducible] noncomputable def sigmaSubset {B : E}
    (φ : B ⟶ ℐ.classifier.Ω) : SubsetObj ℐ B := ℐ.pullbackSubset φ ℐ.truthSubset

theorem sigmaSubset_def {B : E} (φ : B ⟶ ℐ.classifier.Ω) :
    ℐ.sigmaSubset φ = ℐ.pullbackSubset φ ℐ.truthSubset := rfl

/-- Characteristic morphism `χ_S : B ⟶ ℐ.classifier.Ω` of a subset `S : SubsetObj ℐ B`. -/
noncomputable def χSubset {B : E} (S : SubsetObj ℐ B) : B ⟶ ℐ.classifier.Ω := ℐ.classifier.χ S.inc

theorem χSubset_def {B : E} (S : SubsetObj ℐ B) : ℐ.χSubset S = ℐ.classifier.χ S.inc := rfl

theorem orderIsoSubobject_sigmaSubset {B : E} (φ : B ⟶ ℐ.classifier.Ω) :
    SubsetObj.orderIsoSubobject ℐ B (ℐ.sigmaSubset φ) = ℐ.classifier.predEquiv B φ := by
  rw [sigmaSubset_def, orderIsoSubobject_pullbackSubset, SubsetObj.orderIsoSubobject_apply,
    subobject_mk_eq_of_eq ℐ.inc_truthSubset, Subobject.Classifier.predEquiv_apply]

/-- For every subset `S : SubsetObj ℐ B`, `σ(χ_S) = S` on the nose. -/
@[simp, grind =] theorem sigmaSubset_χSubset {B : E} (S : SubsetObj ℐ B) :
    ℐ.sigmaSubset (ℐ.χSubset S) = S :=
  (SubsetObj.orderIsoSubobject ℐ B).injective <| by
    rw [orderIsoSubobject_sigmaSubset, χSubset_def, Subobject.Classifier.predEquiv_χ,
      SubsetObj.orderIsoSubobject_apply]

/-- For every morphism `φ : B ⟶ ℐ.classifier.Ω`, `χ_{σ(φ)} = φ`. -/
@[simp, grind =] theorem χSubset_sigmaSubset {B : E} (φ : B ⟶ ℐ.classifier.Ω) :
    ℐ.χSubset (ℐ.sigmaSubset φ) = φ :=
  (ℐ.classifier.predEquiv B).injective <| by
    rw [χSubset_def, Subobject.Classifier.predEquiv_χ, ← SubsetObj.orderIsoSubobject_apply,
      orderIsoSubobject_sigmaSubset]

/-- Contravariant naturality `σ(f ≫ φ) = f⁻¹(σ(φ))`. -/
theorem sigmaSubset_comp {A B : E} (f : A ⟶ B) (φ : B ⟶ ℐ.classifier.Ω) :
    ℐ.sigmaSubset (f ≫ φ) = ℐ.pullbackSubset f (ℐ.sigmaSubset φ) := by
  rw [sigmaSubset_def, pullbackSubset_comp, sigmaSubset_def]

@[simp, grind =] theorem χSubset_pullbackSubset {A B : E} (f : A ⟶ B) (S : SubsetObj ℐ B) :
    ℐ.χSubset (ℐ.pullbackSubset f S) = f ≫ ℐ.χSubset S := by
  conv_lhs => rw [← ℐ.sigmaSubset_χSubset S, ← ℐ.sigmaSubset_comp, ℐ.χSubset_sigmaSubset]

@[simp, grind =] theorem χSubset_top (B : E) :
    ℐ.χSubset (⊤ : SubsetObj ℐ B) = ℐ.classifier.trueConst B := by
  rw [χSubset_def, classifier_χ_eq_of_eq ℐ.classifier SubsetObj.inc_top]; exact ℐ.classifier.χ_id B

@[simp, grind =] theorem sigmaSubset_trueConst (B : E) :
    ℐ.sigmaSubset (ℐ.classifier.trueConst B) = ⊤ := by
  rw [← ℐ.χSubset_top B, ℐ.sigmaSubset_χSubset]

@[simp, grind =] theorem sigmaSubset_id : ℐ.sigmaSubset (𝟙 ℐ.classifier.Ω) = ℐ.truthSubset :=
  pullbackSubset_id ℐ ℐ.truthSubset

/-- Classification equivalence `(B ⟶ ℐ.classifier.Ω) ≃ SubsetObj ℐ B`. -/
noncomputable def predEquivSubset (B : E) : (B ⟶ ℐ.classifier.Ω) ≃ SubsetObj ℐ B :=
  ⟨ℐ.sigmaSubset, ℐ.χSubset, ℐ.χSubset_sigmaSubset, ℐ.sigmaSubset_χSubset⟩

@[simp, grind =] theorem predEquivSubset_apply {B : E} (φ : B ⟶ ℐ.classifier.Ω) :
    ℐ.predEquivSubset B φ = ℐ.sigmaSubset φ := rfl

@[simp, grind =] theorem predEquivSubset_symm_apply {B : E} (S : SubsetObj ℐ B) :
    (ℐ.predEquivSubset B).symm S = ℐ.χSubset S := rfl

/-- Intersection `S ∩ T : SubsetObj ℐ D` defined via `Inc7` (`interObj`). -/
@[implicit_reducible] noncomputable def interSubset {D : E} (S T : SubsetObj ℐ D) :
    SubsetObj ℐ D :=
  ⟨ℐ.interObj S.isInclusion_inc T.isInclusion_inc,
    ⟨ℐ.interInc S.isInclusion_inc T.isInclusion_inc,
      ℐ.isInclusion_interInc S.isInclusion_inc T.isInclusion_inc⟩⟩

@[simp, grind =] theorem interSubset_obj {D : E} (S T : SubsetObj ℐ D) :
    (ℐ.interSubset S T).obj = ℐ.interObj S.isInclusion_inc T.isInclusion_inc := rfl

theorem orderIsoSubobject_interSubset {D : E} (S T : SubsetObj ℐ D) :
    SubsetObj.orderIsoSubobject ℐ D (ℐ.interSubset S T) =
      SubsetObj.orderIsoSubobject ℐ D S ⊓ SubsetObj.orderIsoSubobject ℐ D T := by
  rw [SubsetObj.orderIsoSubobject_apply, SubsetObj.orderIsoSubobject_apply,
    SubsetObj.orderIsoSubobject_apply]
  have hinc : (ℐ.interSubset S T).inc = ℐ.interInc S.isInclusion_inc T.isInclusion_inc :=
    (ℐ.eq_inc_of_isInclusion (ℐ.isInclusion_interInc S.isInclusion_inc T.isInclusion_inc) _).symm
  rw [subobject_mk_eq_of_eq hinc,
    ← Subobject.map_mk (ℐ.pullbackInc S.inc T.isInclusion_inc) S.inc,
    ℐ.subobject_mk_pullbackInc S.inc T.isInclusion_inc]
  exact (Subobject.inf_eq_map_pullback' (MonoOver.mk S.inc) (Subobject.mk T.inc)).symm

end InclusionStructure

/-- Meet-semilattice structure on `SubsetObj ℐ D` given by `Inc7` intersection `interSubset`. -/
noncomputable instance SubsetObj.instSemilatticeInf {ℐ : InclusionStructure E} {D : E} :
    SemilatticeInf (SubsetObj ℐ D) where
  inf := ℐ.interSubset
  inf_le_left _ _ := (SubsetObj.orderIsoSubobject ℐ D).le_iff_le.mp <| by
    rw [ℐ.orderIsoSubobject_interSubset]; exact _root_.inf_le_left
  inf_le_right _ _ := (SubsetObj.orderIsoSubobject ℐ D).le_iff_le.mp <| by
    rw [ℐ.orderIsoSubobject_interSubset]; exact _root_.inf_le_right
  le_inf _ _ _ h₁ h₂ := (SubsetObj.orderIsoSubobject ℐ D).le_iff_le.mp <| by
    rw [ℐ.orderIsoSubobject_interSubset]
    exact _root_.le_inf ((SubsetObj.orderIsoSubobject ℐ D).monotone h₁)
      ((SubsetObj.orderIsoSubobject ℐ D).monotone h₂)

@[simp, grind =] theorem SubsetObj.inf_obj {D : E} (S T : SubsetObj ℐ D) :
    (S ⊓ T : SubsetObj ℐ D).obj = ℐ.interObj S.isInclusion_inc T.isInclusion_inc := rfl

theorem SubsetObj.orderIsoSubobject_inf {D : E} (S T : SubsetObj ℐ D) :
    SubsetObj.orderIsoSubobject ℐ D (S ⊓ T) =
      SubsetObj.orderIsoSubobject ℐ D S ⊓ SubsetObj.orderIsoSubobject ℐ D T :=
  ℐ.orderIsoSubobject_interSubset S T

/-- Characteristic morphism of an intersection: `χ_{S ∩ T} = ⟨χ_S, χ_T⟩ ≫ conjHom`. -/
@[simp, grind =] theorem InclusionStructure.χSubset_inf {D : E} (S T : SubsetObj ℐ D) :
    ℐ.χSubset (S ⊓ T) = Limits.prod.lift (ℐ.χSubset S) (ℐ.χSubset T) ≫ ℐ.classifier.conjHom :=
  (ℐ.classifier.predEquiv D).injective <| by
    rw [Subobject.Classifier.predEquiv_conjHom, χSubset_def, χSubset_def, χSubset_def,
      Subobject.Classifier.predEquiv_χ, Subobject.Classifier.predEquiv_χ,
      Subobject.Classifier.predEquiv_χ, ← SubsetObj.orderIsoSubobject_apply,
      SubsetObj.orderIsoSubobject_inf, SubsetObj.orderIsoSubobject_apply,
      SubsetObj.orderIsoSubobject_apply]

/-- Preimage commutes with binary intersections: `f⁻¹(S ∩ T) = f⁻¹(S) ∩ f⁻¹(T)`. -/
@[simp, grind =] theorem InclusionStructure.pullbackSubset_inf {A C : E} (f : A ⟶ C)
    (S T : SubsetObj ℐ C) :
    ℐ.pullbackSubset f (S ⊓ T) = ℐ.pullbackSubset f S ⊓ ℐ.pullbackSubset f T := by
  apply (ℐ.predEquivSubset A).symm.injective
  rw [predEquivSubset_symm_apply, predEquivSubset_symm_apply, χSubset_pullbackSubset,
    χSubset_inf, χSubset_inf, χSubset_pullbackSubset, χSubset_pullbackSubset, ← assoc]
  congr 1; apply Limits.prod.hom_ext <;> simp

/-- Pulling back `S : SubsetObj ℐ D` along `T.inc` has underlying object `(T ⊓ S).obj`. -/
theorem InclusionStructure.pullbackSubset_inc_obj {D : E} (S T : SubsetObj ℐ D) :
    (ℐ.pullbackSubset T.inc S).obj = (T ⊓ S : SubsetObj ℐ D).obj := rfl

/-- Bottom subset `⊥ : SubsetObj ℐ D` when `E` has an initial object in `[InitialMonoClass E]`. -/
noncomputable instance SubsetObj.instOrderBot [HasInitial E] [InitialMonoClass E]
    {ℐ : InclusionStructure E} {D : E} : OrderBot (SubsetObj ℐ D) where
  bot := ℐ.canSubset (initial.to D)
  bot_le _ := (SubsetObj.orderIsoSubobject ℐ D).le_iff_le.mp <| by
    rw [ℐ.orderIsoSubobject_canSubset, ← Subobject.bot_eq_initial_to]; exact bot_le

/-- Meet-semilattice structure on `InclusionOver ℐ D` transported from `SubsetObj ℐ D`. -/
noncomputable instance InclusionOver.instSemilatticeInf {ℐ : InclusionStructure E} {D : E} :
    SemilatticeInf (InclusionOver ℐ D) where
  inf c d := SubsetObj.orderIsoInclusionOver ℐ D
    ((SubsetObj.orderIsoInclusionOver ℐ D).symm c ⊓ (SubsetObj.orderIsoInclusionOver ℐ D).symm d)
  inf_le_left _ _ := (SubsetObj.orderIsoInclusionOver ℐ D).symm.le_iff_le.mp <| by
    rw [OrderIso.symm_apply_apply]; exact _root_.inf_le_left
  inf_le_right _ _ := (SubsetObj.orderIsoInclusionOver ℐ D).symm.le_iff_le.mp <| by
    rw [OrderIso.symm_apply_apply]; exact _root_.inf_le_right
  le_inf _ _ _ h₁ h₂ := (SubsetObj.orderIsoInclusionOver ℐ D).symm.le_iff_le.mp <| by
    rw [OrderIso.symm_apply_apply]
    exact _root_.le_inf ((SubsetObj.orderIsoInclusionOver ℐ D).symm.monotone h₁)
      ((SubsetObj.orderIsoInclusionOver ℐ D).symm.monotone h₂)

end SubsetEquivalences

end Papers.arxiv_2107_11301

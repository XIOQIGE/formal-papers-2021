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

public import Papers.arxiv_2107_11301.Inclusions

import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Sites.CartesianClosed

/-!
# Inclusion-Equipped Functor Toposes (`SubsetPresheaf`, `SubsetSet`) and Internal Connectives

This module formalizes Subsections 1.2 and 1.3 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`):

- **Inclusion-equipped functor toposes (`SubsetPresheaf` and `SubsetSet`)**: genuine subfunctor-pair
  carrier `SubsetPresheaf`, equivalence `SubsetPresheaf.{w} C ≌ (C ⥤ Type w)`, elementary topos
  structure, literal subset inclusions `SubsetPresheaf.isInclusion` (`IncSC`) and restriction
  naturality, modified truth terminal `truthTerminalObj` ($1_\top$) making `truth : 1_⊤ ⟶ Ω` an
  inclusion (`Inc5`), unconditional `InclusionStructure` and `ToposWithInclusions` instances for
  every small category `C`, specialization `SubsetSet` equivalent to `Type u`, and `[Nontrivial]`
  separation witnesses.
- **Internal conjunction and implication via equalizers**: characterization of `Classifier.conjHom`
  ($\wedge$) via `Eq(id_Ω × id_Ω, ⊤_Ω × ⊤_Ω)` and `Classifier.impHom` (${\to}$) via `Eq(π₁, ∧)`,
  together with explicit truth-table evaluations in `Type u` and `Bool`.

## Main declarations

- `Papers.arxiv_2107_11301.SubsetPresheaf`,
  `Papers.arxiv_2107_11301.SubsetPresheaf.equivalenceFunctor`,
  `Papers.arxiv_2107_11301.SubsetPresheaf.inclusionStructure`,
  `Papers.arxiv_2107_11301.SubsetPresheaf.toposWithInclusions`,
  `Papers.arxiv_2107_11301.SubsetSet`,
  `Papers.arxiv_2107_11301.SubsetSet.equivalenceType`
- `Papers.arxiv_2107_11301.predEquiv_conjHom_eq_mk_equalizer`,
  `Papers.arxiv_2107_11301.InclusionStructure.sigmaSubset_conjHom_eq_canSubset_equalizer`,
  `Papers.arxiv_2107_11301.predEquiv_impHom_eq_mk_equalizer`,
  `Papers.arxiv_2107_11301.InclusionStructure.sigmaSubset_impHom_eq_canSubset_equalizer`,
  `Papers.arxiv_2107_11301.TypesTruth.conjHom_truthTable`,
  `Papers.arxiv_2107_11301.TypesTruth.impHom_truthTable`,
  `Papers.arxiv_2107_11301.TypesTruth.conjHom_boolTruthTable`,
  `Papers.arxiv_2107_11301.TypesTruth.impHom_boolTruthTable`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - Section 1.2 (`\label{inclusions-SetC}`): `SubsetPresheaf`,
    `SubsetPresheaf.equivalenceFunctor`, `SubsetPresheaf.isInclusion`,
    `SubsetPresheaf.restriction_apply_of_isInclusion`, `SubsetPresheaf.classifier`,
    `SubsetPresheaf.inclusionStructure`, `SubsetPresheaf.toposWithInclusions`, `SubsetSet`,
    `SubsetSet.equivalenceType`.
  - Section 1.3 (`\label{and-and-implies}`): `predEquiv_conjHom_eq_mk_equalizer`,
    `InclusionStructure.sigmaSubset_conjHom_eq_canSubset_equalizer`,
    `predEquiv_impHom_eq_mk_equalizer`,
    `InclusionStructure.sigmaSubset_impHom_eq_canSubset_equalizer`,
    `TypesTruth.conjHom_truthTable`, `TypesTruth.impHom_truthTable`,
    `TypesTruth.conjHom_boolTruthTable`, `TypesTruth.impHom_boolTruthTable`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory Category Limits ConcreteCategory

universe w v u

/-! ### 1. Toposes of the Form `Set^C` (`SubsetPresheaf` and `SubsetSet`) -/

/-- Genuine subfunctor-pair carrier for the inclusion-equipped functor category `Set^C`: an object
consists of an ambient functor `ambient : C ⥤ Type w` together with a subfunctor
`subfunctor : Subfunctor ambient` cutting out literal subset fibers `A(u) ⊆ ambient.obj u`. -/
structure SubsetPresheaf (C : Type u) [Category.{v} C] where
  /-- Ambient functor providing the ambient carrier sets at each object `u : C`. -/
  ambient : C ⥤ Type w
  /-- Subfunctor specifying the subset `A(u) ⊆ ambient.obj u` closed under `ambient.map`. -/
  subfunctor : Subfunctor ambient

namespace SubsetPresheaf
section CategoryAndEquivalence
variable {C : Type u} [Category.{v} C]

/-- Underlying functor `C ⥤ Type w` of `X : SubsetPresheaf.{w} C`. -/
abbrev toFunctor (X : SubsetPresheaf.{w} C) : C ⥤ Type w := X.subfunctor.toFunctor

/-- Two objects of `SubsetPresheaf.{w} C` with equal ambient functors and subsets are equal. -/
theorem ext_of_ambient_eq {X Y : SubsetPresheaf.{w} C} (h : X.ambient = Y.ambient)
    (hs : ∀ (u : C) (x : X.ambient.obj u),
      x ∈ X.subfunctor.obj u ↔
        cast (congrArg (fun F : C ⥤ Type w ↦ F.obj u) h) x ∈ Y.subfunctor.obj u) : X = Y := by
  rcases X with ⟨F, A⟩; rcases Y with ⟨G, B⟩
  change F = G at h; subst h; congr; ext u x; exact hs u x

/-- Category structure on `SubsetPresheaf.{w} C` via `X.toFunctor ⟶ Y.toFunctor`. -/
instance instCategory : Category (SubsetPresheaf.{w} C) where
  Hom X Y := X.subfunctor.toFunctor ⟶ Y.subfunctor.toFunctor
  id X := 𝟙 X.subfunctor.toFunctor
  comp f g := f ≫ g

@[ext] theorem hom_ext {X Y : SubsetPresheaf.{w} C} {f g : X ⟶ Y}
    (h : ∀ (u : C) (a : X.subfunctor.obj u), f.app u a = g.app u a) : f = g :=
  NatTrans.ext <| funext fun u ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext (h u)

/-- Canonical embedding `(C ⥤ Type w) → SubsetPresheaf.{w} C` sending `F` to `⟨F, ⊤⟩`. -/
def ofFunctor (F : C ⥤ Type w) : SubsetPresheaf.{w} C := ⟨F, ⊤⟩

theorem ofFunctor_def (F : C ⥤ Type w) : ofFunctor F = ⟨F, ⊤⟩ := rfl

@[simp, grind =] theorem ofFunctor_ambient (F : C ⥤ Type w) : (ofFunctor F).ambient = F := rfl

@[simp, grind =] theorem ofFunctor_subfunctor (F : C ⥤ Type w) :
    (ofFunctor F).subfunctor = ⊤ := rfl

/-- Forgetful functor `SubsetPresheaf.{w} C ⥤ (C ⥤ Type w)` sending `X` to `X.toFunctor`. -/
abbrev forgetToFunctor : SubsetPresheaf.{w} C ⥤ (C ⥤ Type w) where
  obj X := X.subfunctor.toFunctor
  map f := f

variable (C) in
/-- Categorical equivalence `SubsetPresheaf.{w} C ≌ (C ⥤ Type w)` sending `X` to
`X.subfunctor.toFunctor` and `F` to `⟨F, ⊤⟩`. -/
def equivalenceFunctor : SubsetPresheaf.{w} C ≌ (C ⥤ Type w) where
  functor := forgetToFunctor
  inverse :=
    { obj F := ⟨F, ⊤⟩
      map g := { app u := ↾fun x ↦ ⟨g.app u x.1, trivial⟩
                 naturality _ _ v := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦
                   Subtype.ext (NatTrans.naturality_apply g v x.1) } }
  unitIso := NatIso.ofComponents fun _ ↦
    { hom := { app _ := ↾fun a ↦ ⟨a, trivial⟩ }, inv := { app _ := ↾fun a ↦ a.1 } }
  counitIso := NatIso.ofComponents fun _ ↦
    { hom := { app _ := ↾Subtype.val }, inv := { app _ := ↾fun x ↦ ⟨x, trivial⟩ } }

/-- `SubsetPresheaf.{w} C` has all finite limits, transported from `C ⥤ Type w`. -/
instance instHasFiniteLimits : HasFiniteLimits (SubsetPresheaf.{w} C) where
  out _ _ _ := Adjunction.hasLimitsOfShape_of_equivalence (equivalenceFunctor.{w} C).functor

/-- Monomorphisms in `SubsetPresheaf.{w} C` are componentwise injective natural transformations. -/
theorem mono_iff_injective_app {X Y : SubsetPresheaf.{w} C} (f : X ⟶ Y) :
    Mono f ↔ ∀ (u : C), Function.Injective (f.app u) := by
  have hff : Mono f ↔ Mono ((equivalenceFunctor.{w} C).functor.map f) :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ (equivalenceFunctor.{w} C).functor.mono_of_mono_map ‹_›⟩
  rw [hff, NatTrans.mono_iff_mono_app]
  exact forall_congr' fun u ↦ mono_iff_injective (f.app u)

/-- **IncSC**: A morphism `i : X ⟶ Y` in `SubsetPresheaf.{w} C` is an inclusion if `X` and `Y`
share the same ambient functor and `i_u(a) = a` in the ambient set at every object `u : C`. -/
def isInclusion : MorphismProperty (SubsetPresheaf.{w} C) := fun X Y i ↦
  X.ambient = Y.ambient ∧ ∀ (u : C) (a : X.subfunctor.obj u), HEq (i.app u a).1 a.1

theorem isInclusion_def {X Y : SubsetPresheaf.{w} C} (i : X ⟶ Y) :
    isInclusion i ↔
      X.ambient = Y.ambient ∧ ∀ (u : C) (a : X.subfunctor.obj u), HEq (i.app u a).1 a.1 := Iff.rfl

@[simp, grind =] theorem isInclusion_mk_iff {F : C ⥤ Type w} {A B : Subfunctor F}
    (i : (⟨F, A⟩ : SubsetPresheaf.{w} C) ⟶ ⟨F, B⟩) :
    isInclusion i ↔ ∀ (u : C) (a : A.obj u), (i.app u a).1 = a.1 := by simp [isInclusion]

/-- Restriction naturality: for any inclusion `i : ⟨F, A⟩ ⟶ ⟨F, B⟩`, morphism `v : u ⟶ u'` in `C`,
and `a ∈ A(u)`, the action of `A(v)` agrees with `B(v)` in `F(u')`. -/
theorem restriction_apply_of_isInclusion {F : C ⥤ Type w} {A B : Subfunctor F}
    {i : (⟨F, A⟩ : SubsetPresheaf.{w} C) ⟶ ⟨F, B⟩} (hi : isInclusion i)
    {u u' : C} (v : u ⟶ u') (a : A.obj u) :
    (A.toFunctor.map v a).1 = (B.toFunctor.map v (i.app u a)).1 := by
  have hval := congrArg Subtype.val (NatTrans.naturality_apply i v a)
  rwa [(isInclusion_mk_iff i).mp hi u' (A.toFunctor.map v a)] at hval

/-- Every inclusion in `SubsetPresheaf.{w} C` is a monomorphism. -/
theorem mono_of_isInclusion {X Y : SubsetPresheaf.{w} C} (i : X ⟶ Y) (hi : isInclusion i) :
    Mono i := by
  rw [mono_iff_injective_app]; intro u a₁ a₂ heq
  have hval : (i.app u a₁).1 = (i.app u a₂).1 := congrArg Subtype.val heq
  exact Subtype.ext (eq_of_heq ((hi.2 u a₁).symm.trans (hval ▸ hi.2 u a₂)))

/-- **Inc1** for `SubsetPresheaf.{w} C`: at most one inclusion exists between `X` and `Y`. -/
theorem inc_ext {X Y : SubsetPresheaf.{w} C} {i₁ i₂ : X ⟶ Y}
    (h₁ : isInclusion i₁) (h₂ : isInclusion i₂) : i₁ = i₂ :=
  hom_ext fun u a ↦ Subtype.ext <| eq_of_heq ((h₁.2 u a).trans (h₂.2 u a).symm)

/-- Composition `(forgetToFunctor.map f) ≫ Y.subfunctor.ι` into `Y.ambient`. -/
abbrev compAmbient {X Y : SubsetPresheaf.{w} C} (f : X ⟶ Y) : X.toFunctor ⟶ Y.ambient :=
  forgetToFunctor.map f ≫ Y.subfunctor.ι

/-- Monicity of `compAmbient f` for a monomorphism `f : X ⟶ Y`. -/
theorem mono_compAmbient {X Y : SubsetPresheaf.{w} C} (f : X ⟶ Y) [Mono f] :
    Mono (compAmbient f) :=
  (NatTrans.mono_iff_mono_app _).mpr fun u ↦ (mono_iff_injective _).mpr fun _ _ h ↦
    ((mono_iff_injective_app f).mp inferInstance u) (Subtype.ext h)

/-- Canonical subset object `⟨Y.ambient, range (f ≫ Y.subfunctor.ι)⟩` for `f : X ⟶ Y`. -/
@[implicit_reducible] def canObj {X Y : SubsetPresheaf.{w} C} (f : X ⟶ Y) : SubsetPresheaf.{w} C :=
  ⟨Y.ambient, Subfunctor.range (compAmbient f)⟩

/-- Canonical inclusion `canObj f ⟶ Y` in `SubsetPresheaf.{w} C`. -/
def can {X Y : SubsetPresheaf.{w} C} (f : X ⟶ Y) : canObj f ⟶ Y :=
  Subfunctor.homOfLe ((Subfunctor.range_comp_le (forgetToFunctor.map f)
    Y.subfunctor.ι).trans_eq (Subfunctor.range_ι Y.subfunctor))

theorem isInclusion_can {X Y : SubsetPresheaf.{w} C} (f : X ⟶ Y) : isInclusion (can f) :=
  ⟨rfl, fun _ _ ↦ HEq.rfl⟩

/-- Mediating isomorphism `X ≅ canObj f` for a monomorphism `f : X ⟶ Y`. -/
noncomputable def canIso {X Y : SubsetPresheaf.{w} C} (f : X ⟶ Y) [Mono f] : X ≅ canObj f :=
  let _ : Mono (compAmbient f) := mono_compAmbient f
  let i := asIso (Subfunctor.toRange (compAmbient f))
  { hom := i.hom, inv := i.inv, hom_inv_id := i.hom_inv_id, inv_hom_id := i.inv_hom_id }

theorem canIso_hom_comp_can {X Y : SubsetPresheaf.{w} C} (f : X ⟶ Y) [Mono f] :
    (canIso f).hom ≫ can f = f :=
  hom_ext fun _ x ↦ Subtype.ext (Subfunctor.toRange_app_val (compAmbient f) x)

theorem eq_canObj_of_isInclusion_of_iso {X Z Y : SubsetPresheaf.{w} C}
    (f : X ⟶ Y) (g : Z ⟶ Y) (hg : isInclusion g) (he : ∃ e : X ≅ Z, e.hom ≫ g = f) :
    Z = canObj f := by
  obtain ⟨e, heg⟩ := he; rcases Z with ⟨G, S⟩; rcases Y with ⟨M, B⟩; rcases hg with ⟨hGM, hgval⟩
  change G = M at hGM; subst hGM
  have hgι : forgetToFunctor.map g ≫ B.ι = S.ι :=
    NatTrans.ext <| funext fun u ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun z ↦
      eq_of_heq (hgval u z)
  refine ext_of_ambient_eq rfl fun u x ↦ ?_
  change x ∈ S.obj u ↔ x ∈ (Subfunctor.range (compAmbient f)).obj u
  rw [(congrArg compAmbient heg).symm.trans ((assoc _ _ _).trans (congrArg _ hgι))]
  refine ⟨fun hx ↦ ⟨(forgetToFunctor.mapIso e).inv.app u ⟨x, hx⟩, ?_⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ (e.hom.app u a).2⟩
  exact congrArg Subtype.val <| ConcreteCategory.congr_hom
    (NatTrans.congr_app (forgetToFunctor.mapIso e).inv_hom_id u) ⟨x, hx⟩

/-- Preimage subfunctor `{a ∈ A(u) | f_u(a) ∈ range(g_u)}` on `A.ambient`. -/
def preimageSubfunctor {A B D : SubsetPresheaf.{w} C} (f : A ⟶ D) (g : B ⟶ D) :
    Subfunctor A.ambient where
  obj u := { x : A.ambient.obj u | ∃ hx : x ∈ A.subfunctor.obj u,
    f.app u ⟨x, hx⟩ ∈ Set.range (g.app u) }
  map {u u'} v x := by
    rintro ⟨hx, b, hb⟩
    refine ⟨A.subfunctor.map v hx, B.toFunctor.map v b, ?_⟩
    exact (NatTrans.naturality_apply g v b).trans
      ((congrArg (D.toFunctor.map v) hb).trans (NatTrans.naturality_apply f v ⟨x, hx⟩).symm)

/-- Chosen preimage section in `B(u)` for `x ∈ (preimageSubfunctor f g)(u)`. -/
noncomputable def preimageLift {A B D : SubsetPresheaf.{w} C} (f : A ⟶ D) (g : B ⟶ D)
    (u : C) (x : (preimageSubfunctor f g).obj u) : B.subfunctor.obj u := x.2.2.choose

private lemma preimageLift_spec {A B D : SubsetPresheaf.{w} C} (f : A ⟶ D) (g : B ⟶ D)
    (u : C) (x : (preimageSubfunctor f g).obj u) :
    g.app u (preimageLift f g u x) = f.app u ⟨x.1, x.2.1⟩ := x.2.2.choose_spec

/-- **Inc6** preimage object `f⁻¹(B)` in `SubsetPresheaf.{w} C`. -/
abbrev pullbackObj {A B D : SubsetPresheaf.{w} C} (f : A ⟶ D) {g : B ⟶ D}
    (_hg : isInclusion g) : SubsetPresheaf.{w} C := ⟨A.ambient, preimageSubfunctor f g⟩

/-- **Inc6** left wall inclusion `pullbackObj f hg ⟶ A` in `SubsetPresheaf.{w} C`. -/
def pullbackInc {A B D : SubsetPresheaf.{w} C} (f : A ⟶ D) {g : B ⟶ D}
    (hg : isInclusion g) : pullbackObj f hg ⟶ A := Subfunctor.homOfLe fun _ _ h ↦ h.1

theorem isInclusion_pullbackInc {A B D : SubsetPresheaf.{w} C} (f : A ⟶ D) {g : B ⟶ D}
    (hg : isInclusion g) : isInclusion (pullbackInc f hg) := ⟨rfl, fun _ _ ↦ HEq.rfl⟩

/-- **Inc6** top projection `pullbackObj f hg ⟶ B` in `SubsetPresheaf.{w} C`. -/
noncomputable def pullbackTop {A B D : SubsetPresheaf.{w} C} (f : A ⟶ D) {g : B ⟶ D}
    (hg : isInclusion g) : pullbackObj f hg ⟶ B where
  app u := ↾(preimageLift f g u)
  naturality {u u'} v := by
    have hinj := (mono_iff_injective_app g).mp (mono_of_isInclusion g hg) u'
    refine ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦ hinj ?_
    let x' : (preimageSubfunctor f g).obj u' :=
      ⟨A.ambient.map v x.1, (preimageSubfunctor f g).map v x.2⟩
    change g.app u' (preimageLift f g u' x') = g.app u' (B.toFunctor.map v (preimageLift f g u x))
    rw [preimageLift_spec f g u' x', NatTrans.naturality_apply g v (preimageLift f g u x),
      preimageLift_spec f g u x]
    exact NatTrans.naturality_apply f v ⟨x.1, x.2.1⟩

/-- **Inc6** pullback square proof in `SubsetPresheaf.{w} C`. -/
theorem isPullback_pullbackInc {A B D : SubsetPresheaf.{w} C} (f : A ⟶ D) {g : B ⟶ D}
    (hg : isInclusion g) : IsPullback (pullbackInc f hg) (pullbackTop f hg) f g := by
  have hinj : ∀ u, Function.Injective (g.app u) :=
    (mono_iff_injective_app g).mp (mono_of_isInclusion g hg)
  have hw : pullbackInc f hg ≫ f = pullbackTop f hg ≫ g :=
    hom_ext fun u x ↦ by dsimp [pullbackInc, pullbackTop]; exact (preimageLift_spec f g u x).symm
  refine IsPullback.of_map (F := (equivalenceFunctor.{w} C).functor) hw
    (IsPullback.of_forall_isPullback_app fun u ↦ ?_)
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app hw u,
    fun _ _ h ↦ Subtype.ext (by have hv := congrArg Subtype.val h.1; exact hv), fun a b hab ↦ ?_⟩
  let x : (preimageSubfunctor f g).obj u := ⟨a.1, a.2, b, hab.symm⟩
  exact ⟨x, Subtype.ext rfl, hinj u ((preimageLift_spec f g u x).trans hab)⟩

end CategoryAndEquivalence

section SmallCategoryTopos
variable (C : Type u) [SmallCategory C]

/-- Underlying cosieve truth-value functor `u ↦ Sieve (Opposite.op u)` on a small category `C`. -/
def omegaFunctor : C ⥤ Type u := (opOpEquivalence C).inverse ⋙ Functor.sieves Cᵒᵖ

/-- Singleton truth subfunctor `u ↦ {⊤}` of `omegaFunctor C`. -/
def truthSubfunctor : Subfunctor (omegaFunctor C) where
  obj u := {(⊤ : Sieve (Opposite.op u))}
  map {_ _} _ := by rintro _ rfl; exact Sieve.pullback_top

/-- Truth-value object `Ω = ⟨omegaFunctor C, ⊤⟩` in `SubsetPresheaf.{u} C`. -/
@[implicit_reducible] def omegaObj : SubsetPresheaf.{u} C := ⟨omegaFunctor C, ⊤⟩

/-- Modified terminal object `1_⊤ = ⟨omegaFunctor C, truthSubfunctor C⟩` in
`SubsetPresheaf.{u} C` sharing the same ambient functor as `omegaObj C`. -/
@[implicit_reducible] def truthTerminalObj : SubsetPresheaf.{u} C :=
  ⟨omegaFunctor C, truthSubfunctor C⟩

/-- Literal inclusion `truthHom : 1_⊤ ⟶ Ω` in `SubsetPresheaf.{u} C`. -/
def truthHom : truthTerminalObj C ⟶ omegaObj C := Subfunctor.homOfLe le_top

theorem isInclusion_truthHom : isInclusion (truthHom C) := ⟨rfl, fun _ _ ↦ HEq.rfl⟩

/-- `truthTerminalObj C` is a terminal object in `SubsetPresheaf.{u} C`. -/
def isTerminalTruthTerminalObj : IsTerminal (truthTerminalObj C) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app u := ↾fun _ ↦ ⟨(⊤ : Sieve (Opposite.op u)), rfl⟩
               naturality _ _ _ := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦
                 Subtype.ext Sieve.pullback_top.symm })
    (fun _ m ↦ hom_ext fun u a ↦ Subtype.ext (m.app u a).2)

/-- Explicit subobject classifier on `SubsetPresheaf.{u} C` with `Ω₀ = truthTerminalObj C`,
`Ω = omegaObj C`, and literal inclusion `truth = truthHom C`. -/
@[implicit_reducible] noncomputable def classifier : Subobject.Classifier (SubsetPresheaf.{u} C) :=
  let 𝒞₁ : Subobject.Classifier (SubsetPresheaf.{u} C) :=
    ((Presheaf.classifier Cᵒᵖ).ofEquivalence
      (Equivalence.congrLeft (opOpEquivalence C))).ofEquivalence (equivalenceFunctor.{u} C).symm
  𝒞₁.ofIso (Iso.refl (omegaObj C)) (𝒞₁.isTerminalΩ₀.uniqueUpToIso (isTerminalTruthTerminalObj C))
    (isTerminalTruthTerminalObj C).from (truthHom C) (hom_ext fun _ a ↦ Subtype.ext a.2)

@[simp, grind =] theorem classifier_Ω : (classifier C).Ω = omegaObj C := rfl

@[simp, grind =] theorem classifier_Ω₀ : (classifier C).Ω₀ = truthTerminalObj C := rfl

@[simp, grind =] theorem classifier_truth : (classifier C).truth = truthHom C := rfl

/-- Every `SubsetPresheaf.{u} C` on a small category `C` has a subobject classifier. -/
instance instHasSubobjectClassifier : HasSubobjectClassifier (SubsetPresheaf.{u} C) :=
  ⟨⟨classifier C⟩⟩

/-- Every `SubsetPresheaf.{u} C` on a small category `C` is an elementary topos. -/
instance instIsElementaryTopos : IsElementaryTopos (SubsetPresheaf.{u} C) :=
  let cmc : CartesianMonoidalCategory (SubsetPresheaf.{u} C) := .ofHasFiniteProducts
  @IsElementaryTopos.ofCartesianClosed (SubsetPresheaf.{u} C) _ _ cmc
    (@cartesianClosedOfEquiv (C ⥤ Type u) _ _ (SubsetPresheaf.{u} C) _ cmc
      (equivalenceFunctor.{u} C).symm inferInstance) _

/-- Build an `InclusionStructure (SubsetPresheaf.{w} C)` from any subobject classifier whose
`truth` arrow is a literal inclusion (`isInclusion`). -/
@[implicit_reducible] noncomputable def inclusionStructureOfClassifier
    {C' : Type u} [Category.{v} C'] (𝒞 : Subobject.Classifier (SubsetPresheaf.{w} C'))
    (htruth : isInclusion 𝒞.truth) : InclusionStructure (SubsetPresheaf.{w} C') where
  classifier := 𝒞
  isInclusion := isInclusion
  mono_of_isInclusion := mono_of_isInclusion
  id_isInclusion _ := ⟨rfl, fun _ _ ↦ HEq.rfl⟩
  inc_ext := inc_ext
  canObj f _ := canObj f
  can f _ := can f
  isInclusion_can f _ := isInclusion_can f
  canIso f _ := canIso f
  canIso_hom_comp_can f _ := canIso_hom_comp_can f
  eq_canObj_of_isInclusion_of_iso f _ g hg he := eq_canObj_of_isInclusion_of_iso f g hg he
  comp_isInclusion := fun {_ _ _ i _} hi hj ↦
    ⟨hi.1.trans hj.1, fun u a ↦ (hj.2 u (i.app u a)).trans (hi.2 u a)⟩
  isInclusion_of_comp_isInclusion := fun {_ _ _} m {f g} hf hg hmg ↦
    ⟨hf.1.trans hg.1.symm, fun u b ↦ by
      have hcomp := congrArg Subtype.val (congr_hom (NatTrans.congr_app hmg u) b)
      exact (hg.2 u (m.app u b)).symm.trans (hcomp ▸ hf.2 u b)⟩
  truth_isInclusion := htruth
  pullbackObj := fun {_ _ _} f {_} hg ↦ pullbackObj f hg
  pullbackInc := fun {_ _ _} f {_} hg ↦ pullbackInc f hg
  pullbackTop := fun {_ _ _} f {_} hg ↦ pullbackTop f hg
  isInclusion_pullbackInc := fun {_ _ _} f {_} hg ↦ isInclusion_pullbackInc f hg
  isPullback_pullbackInc := fun {_ _ _} f {_} hg ↦ isPullback_pullbackInc f hg

/-- Unconditional `InclusionStructure` on `SubsetPresheaf.{u} C` for every small category `C`,
satisfying all axioms `Inc1`–`Inc7`. -/
@[implicit_reducible] noncomputable def inclusionStructure :
    InclusionStructure (SubsetPresheaf.{u} C) :=
  inclusionStructureOfClassifier (classifier C) (isInclusion_truthHom C)

@[simp, grind =] theorem inclusionStructure_classifier :
    (inclusionStructure C).classifier = classifier C := rfl

@[simp, grind =] theorem inclusionStructure_isInclusion :
    (inclusionStructure C).isInclusion = isInclusion := rfl

/-- Canonical `ToposWithInclusions` structure on `SubsetPresheaf.{u} C`. -/
noncomputable def toposWithInclusions : ToposWithInclusions (SubsetPresheaf.{u} C) :=
  ⟨inclusionStructure C⟩

/-- Empty-subfunctor initial object `⟨(Functor.const C).obj PEmpty, ⊥⟩` in
`SubsetPresheaf.{u} C`. -/
def emptyObj : SubsetPresheaf.{u} C := ⟨(Functor.const C).obj PEmpty.{u + 1}, ⊥⟩

/-- `emptyObj C` is initial in `SubsetPresheaf.{u} C`. -/
def isInitialEmptyObj : IsInitial (emptyObj C) :=
  IsInitial.ofUniqueHom
    (fun _ ↦ { app _ := ↾fun x ↦ False.elim x.2
               naturality _ _ _ := ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun x ↦
                 False.elim x.2 })
    (fun _ _ ↦ hom_ext fun _ x ↦ False.elim x.2)

/-- `SubsetPresheaf.{u} C` has an initial object. -/
instance instHasInitial : HasInitial (SubsetPresheaf.{u} C) := (isInitialEmptyObj C).hasInitial

/-- Strict initial objects in `SubsetPresheaf.{u} C`. -/
instance instHasStrictInitialObjects : HasStrictInitialObjects (SubsetPresheaf.{u} C) where
  out {I X} f hI := by
    have heI : ∀ u : C, IsEmpty (I.toFunctor.obj u) := fun u ↦
      ⟨fun a ↦ False.elim ((hI.to (emptyObj C)).app u a).2⟩
    have heX : ∀ u : C, IsEmpty (X.toFunctor.obj u) := fun u ↦ ⟨fun x ↦ (heI u).false (f.app u x)⟩
    have _ : IsIso ((equivalenceFunctor.{u} C).functor.map f) := by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun u ↦ ?_
      rw [isIso_iff_bijective]; exact ⟨fun x ↦ (heX u).elim x, fun y ↦ (heI u).elim y⟩
    exact isIso_of_fully_faithful (equivalenceFunctor.{u} C).functor f

variable {C} in
/-- For any object `X : SubsetPresheaf.{u} C` possessing at least one section `a ∈ X(u)`, `⊥ < ⊤`
in `SubsetObj (inclusionStructure C) X`. -/
theorem bot_lt_top_subsetObj_of_nonempty
    {X : SubsetPresheaf.{u} C} {u : C} (ha : Nonempty (X.subfunctor.obj u)) :
    (⊥ : SubsetObj (inclusionStructure C) X) < ⊤ := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  obtain ⟨a⟩ := ha; rcases X with ⟨F, A⟩
  have hobj : canObj (initial.to (⟨F, A⟩ : SubsetPresheaf.{u} C)) = ⟨F, A⟩ :=
    congrArg SubsetObj.obj h
  have hsub : Subfunctor.range (compAmbient (initial.to (⟨F, A⟩ : SubsetPresheaf.{u} C))) = A := by
    injection hobj
  have hmem : a.1 ∈ (Subfunctor.range (compAmbient (initial.to ⟨F, A⟩))).obj u := by
    rw [hsub]; exact a.2
  obtain ⟨z, _⟩ := hmem
  exact (((isInitialEmptyObj C).uniqueUpToIso initialIsInitial).inv.app u z).2

end SmallCategoryTopos
end SubsetPresheaf

/-- Inclusion-equipped category of sets `SubsetSet.{u}`, defined as `SubsetPresheaf.{u}` over the
one-object discrete category `Discrete PUnit.{u + 1}`. -/
abbrev SubsetSet : Type (u + 1) := SubsetPresheaf.{u} (Discrete PUnit.{u + 1})

namespace SubsetSet

/-- Categorical equivalence `SubsetSet.{u} ≌ Type u` evaluating at `⟨PUnit.unit⟩`. -/
def equivalenceType : SubsetSet.{u} ≌ Type u where
  functor := { obj X := X.subfunctor.obj ⟨PUnit.unit⟩, map f := f.app ⟨PUnit.unit⟩ }
  inverse :=
    { obj A := ⟨(Functor.const _).obj A, ⊤⟩
      map g := { app _ := ↾fun x ↦ ⟨g x.1, trivial⟩
                 naturality := fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f ↦ by rw [Subsingleton.elim f (𝟙 _)]; simp } }
  unitIso := NatIso.ofComponents fun _ ↦
    { hom := { app := fun ⟨⟨⟩⟩ ↦ ↾fun a ↦ ⟨a, trivial⟩
               naturality := fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f ↦ by rw [Subsingleton.elim f (𝟙 _)]; simp }
      inv := { app := fun ⟨⟨⟩⟩ ↦ ↾fun a ↦ a.1
               naturality := fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f ↦ by rw [Subsingleton.elim f (𝟙 _)]; simp } }
  counitIso := NatIso.ofComponents fun _ ↦ { hom := ↾Subtype.val, inv := ↾fun x ↦ ⟨x, trivial⟩ }

/-- Canonical `InclusionStructure` on `SubsetSet.{u}`. -/
@[implicit_reducible] noncomputable def inclusionStructure : InclusionStructure SubsetSet.{u} :=
  SubsetPresheaf.inclusionStructure (Discrete PUnit.{u + 1})

/-- Canonical `ToposWithInclusions` structure on `SubsetSet.{u}`. -/
noncomputable def toposWithInclusions : ToposWithInclusions SubsetSet.{u} :=
  SubsetPresheaf.toposWithInclusions (Discrete PUnit.{u + 1})

/-- Strict inequality `⊥ < ⊤` on `SubsetObj` of `Ω` in `SubsetSet.{u}`. -/
theorem bot_lt_top_subsetObj_omega :
    (⊥ : SubsetObj inclusionStructure.{u} inclusionStructure.{u}.classifier.Ω) < ⊤ :=
  let u₀ : Discrete PUnit.{u + 1} := ⟨PUnit.unit⟩
  have hne : Nonempty (inclusionStructure.{u}.classifier.Ω.subfunctor.obj u₀) :=
    ⟨⟨(⊤ : Sieve (Opposite.op u₀)), trivial⟩⟩
  SubsetPresheaf.bot_lt_top_subsetObj_of_nonempty hne

/-- `[Nontrivial]` separation witness: subsets of `Ω` in `SubsetSet.{u}` satisfy `⊥ < ⊤`. -/
instance instNontrivialSubsetObjOmega :
    Nontrivial (SubsetObj inclusionStructure.{u} inclusionStructure.{u}.classifier.Ω) :=
  ⟨⟨⊥, ⊤, bot_lt_top_subsetObj_omega.ne⟩⟩

end SubsetSet

/-! ### 2. Internal `And` and `Implies` via Equalizers and `Set` Truth Tables -/

section EqualizerConnectives
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

/-- In any category with finite limits and subobject classifier `𝒞`, the subobject of `Ω ⨯ Ω`
classified by `𝒞.conjHom` (`∧`) equals the equalizer subobject `Eq(id_Ω × id_Ω, ⊤_Ω × ⊤_Ω)`. -/
theorem predEquiv_conjHom_eq_mk_equalizer (𝒞 : Subobject.Classifier E) :
    𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω) 𝒞.conjHom =
      Subobject.mk (equalizer.ι (Limits.prod.map (𝟙 𝒞.Ω) (𝟙 𝒞.Ω))
        (Limits.prod.map (𝒞.trueConst 𝒞.Ω) (𝒞.trueConst 𝒞.Ω))) := by
  rw [Subobject.Classifier.conjHom_def, Subobject.Classifier.predEquiv_χ]
  let f₁ := Limits.prod.map (𝟙 𝒞.Ω) (𝟙 𝒞.Ω)
  let f₂ := Limits.prod.map (𝒞.trueConst 𝒞.Ω) (𝒞.trueConst 𝒞.Ω)
  have hw₁ : Limits.prod.lift 𝒞.truth 𝒞.truth ≫ f₁ = Limits.prod.lift 𝒞.truth 𝒞.truth ≫ f₂ := by
    apply Limits.prod.hom_ext <;> simp [f₁, f₂]
  refine le_antisymm
    (Subobject.mk_le_mk_of_comm (equalizer.lift (Limits.prod.lift 𝒞.truth 𝒞.truth) hw₁)
      (equalizer.lift_ι _ _))
    (Subobject.mk_le_mk_of_comm (equalizer.ι f₁ f₂ ≫ 𝒞.χ₀ (Limits.prod 𝒞.Ω 𝒞.Ω)) ?_)
  have hcond := equalizer.condition f₁ f₂
  have hid : f₁ = 𝟙 (Limits.prod 𝒞.Ω 𝒞.Ω) := by apply Limits.prod.hom_ext <;> simp [f₁]
  have hf₂ : f₂ = 𝒞.χ₀ (Limits.prod 𝒞.Ω 𝒞.Ω) ≫ Limits.prod.lift 𝒞.truth 𝒞.truth := by
    apply Limits.prod.hom_ext <;> simp [f₂, ← Subobject.Classifier.trueConst_def]
  exact ((assoc _ _ _).trans (congrArg (equalizer.ι f₁ f₂ ≫ ·) hf₂.symm)).trans
    (hcond.symm.trans ((congrArg (equalizer.ι f₁ f₂ ≫ ·) hid).trans (comp_id _)))

theorem χ_equalizer_prod_id_trueConst (𝒞 : Subobject.Classifier E) :
    𝒞.χ (equalizer.ι (Limits.prod.map (𝟙 𝒞.Ω) (𝟙 𝒞.Ω))
      (Limits.prod.map (𝒞.trueConst 𝒞.Ω) (𝒞.trueConst 𝒞.Ω))) = 𝒞.conjHom :=
  (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).injective <| by
    rw [Subobject.Classifier.predEquiv_χ, predEquiv_conjHom_eq_mk_equalizer]

/-- In any category with finite limits and subobject classifier `𝒞`, the subobject of `Ω ⨯ Ω`
classified by `𝒞.impHom` (`→`) equals the equalizer subobject `Eq(π₁, ∧)`. -/
theorem predEquiv_impHom_eq_mk_equalizer (𝒞 : Subobject.Classifier E) :
    𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω) 𝒞.impHom =
      Subobject.mk (equalizer.ι Limits.prod.fst 𝒞.conjHom) := by
  rw [Subobject.Classifier.impHom_def, Subobject.Classifier.predEquiv_χ]
  exact le_antisymm
    (Subobject.mk_le_mk_of_comm
      (equalizer.lift (equalizer.ι 𝒞.conjHom Limits.prod.fst)
        (equalizer.condition 𝒞.conjHom Limits.prod.fst).symm)
      (equalizer.lift_ι _ _))
    (Subobject.mk_le_mk_of_comm
      (equalizer.lift (equalizer.ι Limits.prod.fst 𝒞.conjHom)
        (equalizer.condition Limits.prod.fst 𝒞.conjHom).symm)
      (equalizer.lift_ι _ _))

theorem χ_equalizer_fst_conjHom (𝒞 : Subobject.Classifier E) :
    𝒞.χ (equalizer.ι Limits.prod.fst 𝒞.conjHom) = 𝒞.impHom :=
  (𝒞.predEquiv (Limits.prod 𝒞.Ω 𝒞.Ω)).injective <| by
    rw [Subobject.Classifier.predEquiv_χ, predEquiv_impHom_eq_mk_equalizer]

end EqualizerConnectives

namespace InclusionStructure
section EqualizerSubsets
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] (ℐ : InclusionStructure E)

/-- In a category with inclusions `ℐ`, the subset `σ(∧) ⊆ Ω ⨯ Ω` classified by
`ℐ.classifier.conjHom` equals `canSubset` of `equalizer.ι (id_Ω × id_Ω) (⊤_Ω × ⊤_Ω)`. -/
theorem sigmaSubset_conjHom_eq_canSubset_equalizer :
    ℐ.sigmaSubset ℐ.classifier.conjHom =
      ℐ.canSubset (equalizer.ι (Limits.prod.map (𝟙 ℐ.classifier.Ω) (𝟙 ℐ.classifier.Ω))
        (Limits.prod.map (ℐ.classifier.trueConst ℐ.classifier.Ω)
          (ℐ.classifier.trueConst ℐ.classifier.Ω))) :=
  (SubsetObj.orderIsoSubobject ℐ (Limits.prod ℐ.classifier.Ω ℐ.classifier.Ω)).injective <| by
    rw [orderIsoSubobject_sigmaSubset, orderIsoSubobject_canSubset,
      predEquiv_conjHom_eq_mk_equalizer]

/-- In a category with inclusions `ℐ`, the subset `σ(→) ⊆ Ω ⨯ Ω` classified by
`ℐ.classifier.impHom` equals `canSubset` of `equalizer.ι Limits.prod.fst ℐ.classifier.conjHom`. -/
theorem sigmaSubset_impHom_eq_canSubset_equalizer :
    ℐ.sigmaSubset ℐ.classifier.impHom =
      ℐ.canSubset (equalizer.ι Limits.prod.fst ℐ.classifier.conjHom) :=
  (SubsetObj.orderIsoSubobject ℐ (Limits.prod ℐ.classifier.Ω ℐ.classifier.Ω)).injective <| by
    rw [orderIsoSubobject_sigmaSubset, orderIsoSubobject_canSubset,
      predEquiv_impHom_eq_mk_equalizer]

end EqualizerSubsets
end InclusionStructure

namespace TypesTruth

/-- First projection `(ULift.{u} Prop × ULift.{u} Prop) ⟶ Types.classifier.{u}.Ω`. -/
def omegaPairFst : (ULift.{u} Prop × ULift.{u} Prop) ⟶ Types.classifier.{u}.Ω := ↾fun pq ↦ pq.1

/-- Second projection `(ULift.{u} Prop × ULift.{u} Prop) ⟶ Types.classifier.{u}.Ω`. -/
def omegaPairSnd : (ULift.{u} Prop × ULift.{u} Prop) ⟶ Types.classifier.{u}.Ω := ↾fun pq ↦ pq.2

/-- Canonical comparison morphism from the Cartesian product `ULift.{u} Prop × ULift.{u} Prop` to
the categorical binary product `Limits.prod Types.classifier.{u}.Ω Types.classifier.{u}.Ω` in
`Type u`. -/
noncomputable def omegaProdPairHom :
    (ULift.{u} Prop × ULift.{u} Prop) ⟶
      Limits.prod Types.classifier.{u}.Ω Types.classifier.{u}.Ω :=
  Limits.prod.lift omegaPairFst.{u} omegaPairSnd.{u}

/-- Truth-value embedding `Bool ⟶ Types.classifier.{0}.Ω` sending `false ↦ False`, `true ↦ True`. -/
def boolToOmega : Bool ⟶ Types.classifier.{0}.Ω := ↾fun b ↦ ULift.up (b = true)

/-- Product embedding `(Bool × Bool) ⟶ Limits.prod Types.classifier.{0}.Ω Types.classifier.{0}.Ω`.
-/
noncomputable def boolProdPairHom :
    (Bool × Bool) ⟶ Limits.prod Types.classifier.{0}.Ω Types.classifier.{0}.Ω :=
  Limits.prod.lift ((↾fun pq : Bool × Bool ↦ pq.1) ≫ boolToOmega)
    ((↾fun pq : Bool × Bool ↦ pq.2) ≫ boolToOmega)

private lemma predEquiv_mem_subobjectEquivSet {X : Type u}
    (φ : X ⟶ Types.classifier.{u}.Ω) (x : X) :
    x ∈ _root_.Types.subobjectEquivSet X (Types.classifier.{u}.predEquiv X φ) ↔ (φ x).down := by
  obtain ⟨U, m, _, rfl⟩ := Types.classifier.{u}.surjective_χ φ
  rw [Types.classifier.{u}.predEquiv_χ]
  change x ∈ Set.range (Subobject.mk m).arrow ↔ ∃ u : U, m u = x
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨(Subobject.underlyingIso m).hom w,
      (ConcreteCategory.congr_hom (Subobject.underlyingIso_hom_comp_eq_mk m) w).trans hw⟩,
    fun ⟨u, hu⟩ ↦ ⟨(Subobject.underlyingIso m).inv u, ?_⟩⟩
  have hinv : (Subobject.underlyingIso m).inv ≫ (Subobject.mk m).arrow = m := by
    rw [Iso.inv_comp_eq]; exact (Subobject.underlyingIso_hom_comp_eq_mk m).symm
  exact (ConcreteCategory.congr_hom hinv u).trans hu

private lemma prod_lift_impHom_down_iff {X : Type u}
    (φ ψ : X ⟶ Types.classifier.{u}.Ω) (x : X) :
    ((Limits.prod.lift φ ψ ≫ Types.classifier.{u}.impHom) x).down ↔
      ((φ x).down → (ψ x).down) := by
  let pt : PUnit.{u + 1} ⟶ X := ↾fun _ ↦ x
  have htrue : ((Limits.prod.lift φ ψ ≫ Types.classifier.{u}.impHom) x).down ↔
      pt ≫ Limits.prod.lift φ ψ ≫ Types.classifier.{u}.impHom =
        Types.classifier.{u}.trueConst PUnit.{u + 1} :=
    ⟨fun h ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun ⟨⟩ ↦
        ULift.ext (propext (iff_true_intro h)),
      fun h ↦ of_eq_true (congrArg ULift.down (ConcreteCategory.congr_hom h PUnit.unit))⟩
  have hpt : pt ≫ Limits.prod.lift φ ψ = Limits.prod.lift (pt ≫ φ) (pt ≫ ψ) := by
    apply Limits.prod.hom_ext <;> simp
  rw [htrue, ← assoc, hpt, ← Types.classifier.{u}.predEquiv_le_iff_impHom]
  refine ⟨fun h hp ↦ ?_, fun hpq ↦ ?_⟩
  · have htop : pt ≫ φ = Types.classifier.{u}.trueConst PUnit.{u + 1} :=
      ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun ⟨⟩ ↦
        ULift.ext (propext (iff_true_intro hp))
    rw [htop, Types.classifier.{u}.predEquiv_trueConst, top_le_iff,
      ← Types.classifier.{u}.predEquiv_trueConst PUnit.{u + 1},
      (Types.classifier.{u}.predEquiv PUnit.{u + 1}).apply_eq_iff_eq] at h
    exact of_eq_true (congrArg ULift.down (ConcreteCategory.congr_hom h PUnit.unit))
  · refine le_of_forall_le fun R hR ↦ ?_
    rw [Types.classifier.{u}.le_predEquiv_iff] at hR ⊢
    refine ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun r ↦ ?_
    exact ULift.ext (propext (iff_true_intro
      (hpq (of_eq_true (congrArg ULift.down (ConcreteCategory.congr_hom hR r))))))

/-- Explicit truth table for `conjHom` in `Type u`:
`{(P, Q) ∈ Ω × Ω | P ∧ Q} = {(⊤, ⊤)}`. -/
theorem conjHom_truthTable :
    _root_.Types.subobjectEquivSet (ULift.{u} Prop × ULift.{u} Prop)
      (Types.classifier.{u}.predEquiv _ (omegaProdPairHom.{u} ≫ Types.classifier.{u}.conjHom)) =
      {(ULift.up True, ULift.up True)} := by
  ext ⟨⟨p⟩, ⟨q⟩⟩
  rw [omegaProdPairHom, Types.classifier.{u}.predEquiv_conjHom,
    (_root_.Types.subobjectEquivSet _).map_inf, Set.mem_inter_iff,
    predEquiv_mem_subobjectEquivSet, predEquiv_mem_subobjectEquivSet, Set.mem_singleton_iff,
    Prod.mk.injEq, ULift.up.injEq, ULift.up.injEq]
  exact ⟨fun ⟨hp, hq⟩ ↦ ⟨eq_true hp, eq_true hq⟩,
    fun ⟨hp, hq⟩ ↦ ⟨of_eq_true hp, of_eq_true hq⟩⟩

/-- Explicit truth table for `impHom` in `Type u`:
`{(P, Q) ∈ Ω × Ω | P → Q} = {(⊥, ⊥), (⊥, ⊤), (⊤, ⊤)}`. -/
theorem impHom_truthTable :
    _root_.Types.subobjectEquivSet (ULift.{u} Prop × ULift.{u} Prop)
      (Types.classifier.{u}.predEquiv _ (omegaProdPairHom.{u} ≫ Types.classifier.{u}.impHom)) =
      {(ULift.up False, ULift.up False), (ULift.up False, ULift.up True),
        (ULift.up True, ULift.up True)} := by
  classical
  ext ⟨⟨p⟩, ⟨q⟩⟩
  rw [predEquiv_mem_subobjectEquivSet, omegaProdPairHom, prod_lift_impHom_down_iff]
  change (p → q) ↔ _
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma boolPairFst_down (pq : Bool × Bool) :
    (((↾fun pq : Bool × Bool ↦ pq.1) ≫ boolToOmega) pq).down = (pq.1 = true) := rfl

private lemma boolPairSnd_down (pq : Bool × Bool) :
    (((↾fun pq : Bool × Bool ↦ pq.2) ≫ boolToOmega) pq).down = (pq.2 = true) := rfl

/-- Explicit `{0, 1}`/`Bool` truth table for `conjHom`:
`{(P, Q) ∈ {0, 1} × {0, 1} | P ∧ Q} = {(1, 1)}`. -/
theorem conjHom_boolTruthTable :
    _root_.Types.subobjectEquivSet (Bool × Bool)
      (Types.classifier.{0}.predEquiv _ (boolProdPairHom ≫ Types.classifier.{0}.conjHom)) =
      {(true, true)} := by
  ext ⟨b₁, b₂⟩
  rw [boolProdPairHom, Types.classifier.{0}.predEquiv_conjHom,
    (_root_.Types.subobjectEquivSet _).map_inf, Set.mem_inter_iff,
    predEquiv_mem_subobjectEquivSet, predEquiv_mem_subobjectEquivSet,
    boolPairFst_down, boolPairSnd_down]
  cases b₁ <;> cases b₂ <;> simp

/-- Explicit `{0, 1}`/`Bool` truth table for `impHom`:
`{(P, Q) ∈ {0, 1} × {0, 1} | P → Q} = {(0, 0), (0, 1), (1, 1)}`. -/
theorem impHom_boolTruthTable :
    _root_.Types.subobjectEquivSet (Bool × Bool)
      (Types.classifier.{0}.predEquiv _ (boolProdPairHom ≫ Types.classifier.{0}.impHom)) =
      {(false, false), (false, true), (true, true)} := by
  ext ⟨b₁, b₂⟩
  rw [predEquiv_mem_subobjectEquivSet, boolProdPairHom, prod_lift_impHom_down_iff,
    boolPairFst_down, boolPairSnd_down]
  cases b₁ <;> cases b₂ <;> simp

end TypesTruth

end Papers.arxiv_2107_11301

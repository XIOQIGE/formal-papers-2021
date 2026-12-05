module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import PaperLib.LinearAlgebra.Projective.Kaplansky
public import PaperLib.RingTheory.Flat.ProjectiveDescent.FaithfullyFlat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Categorical and Algebraic Background for Well-Ordered Flag Spaces

This module formalizes Sections 2.1–2.20 (`AG_Paper.tex`, lines 273–772) of Nathaniel Gallup,
*Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`), organized into two
companion modules: this module covers Sections 2.1–2.18 (category theory, preorders, adapted maps,
direct sums, free and finite modules, projective descent, prime localizations, and faithful
flatness), and `Papers.arxiv_2112_00327.Background.Descent` covers Section 2.19–2.20
(Demazure–Gabriel Lemma 3.14 and the Grothendieck Amitsur complex).

## Main declarations

* Whiskering, fully faithful functors, limits, filtered colimits, equalizers, adjoints, preorders:
  `CategoryTheory.isIso_whiskerRight_of_isIso`, `CategoryTheory.isIso_whiskerLeft_of_isIso`,
  `CategoryTheory.isIso_whiskerRight_and_whiskerLeft`, `CategoryTheory.Functor.isIso_iff_isIso_map`,
  `CategoryTheory.Functor.nonempty_iso_iff_of_fullyFaithful`,
  `CategoryTheory.Functor.comp_eq_comp_iff_of_faithful`,
  `CategoryTheory.Functor.FullyFaithful.comp_eq_comp_iff`,
  `CategoryTheory.Functor.full_and_faithful_whiskeringRight_obj`,
  `CategoryTheory.Limits.evaluation_jointly_reflects_nonempty_isLimit`,
  `CategoryTheory.Limits.evaluation_jointly_reflects_nonempty_isColimit`,
  `CategoryTheory.Limits.nonempty_isLimit_iff_evaluation`,
  `CategoryTheory.Limits.nonempty_isColimit_iff_evaluation`,
  `CategoryTheory.Limits.Types.FilteredColimit.isColimitOfInjectiveAndRangeEqUniv`,
  `CategoryTheory.Limits.Types.FilteredColimit.nonempty_isColimit_of_injective_and_iUnion_range`,
  `CategoryTheory.Limits.Types.FilteredColimit.injective_map_of_injective_ι`,
  `CategoryTheory.Limits.Types.FilteredColimit.exists_filtered_isColimit_not_injective_ι`,
  `CategoryTheory.Limits.Types.FilteredColimit.nonempty_isColimit_iff_of_injective_map`,
  `CategoryTheory.Limits.Types.nonempty_isLimit_fork_iff`,
  `CategoryTheory.Limits.Types.nonempty_isLimit_fork_ofHom_iff`,
  `CategoryTheory.Adjunction.comp_homEquiv_apply`,
  `CategoryTheory.Adjunction.existsUnique_rightAdjoint_iso`,
  `CategoryTheory.Adjunction.existsUnique_leftAdjoint_iso`,
  `CategoryTheory.Adjunction.isLimitMapCone`, `CategoryTheory.Adjunction.isColimitMapCocone`,
  `CategoryTheory.subsingleton_hom_of_preorder`, `CategoryTheory.isFiltered_iff_of_preorder`.
* Pushouts, adapted maps, direct sums, free/finite/projective modules, localizations, flatness:
  `Algebra.FinitePresentation.includeLeft_toRingHom`,
  `RingHom.FinitePresentation.includeLeft_tensorProduct`, `LinearMap.IsAdapted`,
  `LinearMap.isAdapted_def`, `LinearMap.isAdapted_iff_isBaseChange`, `RingHom.IsAdapted`,
  `RingHom.isAdapted_def`, `RingHom.IsAdapted.forall_existsUnique`,
  `RingHom.isAdapted_algebraMap_iff`, `TensorProduct.iteratedBaseChangeEquiv`,
  `Submodule.baseChange_subtype_injective_of_isCompl`, `IsCompl.baseChange`,
  `Submodule.injective_and_exists_isCompl_baseChange_of_exists_isCompl`,
  `DirectSum.IsInternal.baseChange_subtype_injective`, `DirectSum.IsInternal.baseChange`,
  `Finsupp.baseChangeEquiv`, `Finsupp.isBaseChange_mapRange`, `Finsupp.isAdapted_mapRange`,
  `Finsupp.map_baseChange_eq_span_image`, `Module.Free.rank_baseChange_eq`,
  `Module.Free.rank_baseChange_eq'`, `Module.Finite.baseChange`, `Module.Finite.of_isBaseChange`,
  `Module.Projective.baseChange_and_descent`,
  `RingHom.IsAdapted.projective_iff_of_faithfullyFlat`,
  `Localization.existsUnique_localRingHom_comp_algebraMap`, `Localization.eq_localRingHom_iff`,
  `Module.Projective.free_localizedModule_atPrime`,
  `Module.Projective.free_and_lift_rank_localizedModule_baseChange`,
  `Module.Projective.rank_localizedModule_baseChange`,
  `Module.Projective.free_and_lift_rank_localizedModule_of_faithfullyFlat`,
  `Module.Projective.rankAtStalk_baseChange_eq`, `Module.Flat.tfae_faithfullyFlat`,
  `RingHom.Flat.tfae_faithfullyFlat`, `Algebra.TensorProduct.includeLeft_flat`,
  `Algebra.TensorProduct.includeLeft_faithfullyFlat`, `RingHom.Flat.includeLeft_tensorProduct`,
  `RingHom.FaithfullyFlat.includeLeft_tensorProduct`.

## Source correspondence

* Sections 2.1–2.10 (`AG_Paper.tex`, lines 277–480):
  `\label{lem: precomposition of a natural isomorphism with a functor}` (290),
  `\label{lem: objects are isomorphic iff their images under a fully faithful functor are`
  `isomorphic}` (304), `\label{lem: fully faithful functors preserve and reflect commutative`
  `squares}` (309), `\label{thm: pushforwards of fully faithful functors are also fully`
  `faithful}` (319), `\label{prop: limits and colimits in functor categories}` (360),
  `\label{prop: filtered colimits of sets}` (371), `\label{prop: characterization of equalizers`
  `in set}` (416), `\label{thm: composition of adjoints are adjoints}` (448),
  `\label{thm: adjoints are unique}` (462), Right Adjoints Preserve Limits (472), thin
  preorders (506): `CategoryTheory.isIso_whiskerRight_of_isIso`,
  `CategoryTheory.isIso_whiskerLeft_of_isIso`, `CategoryTheory.isIso_whiskerRight_and_whiskerLeft`,
  `CategoryTheory.Functor.isIso_iff_isIso_map`,
  `CategoryTheory.Functor.nonempty_iso_iff_of_fullyFaithful`,
  `CategoryTheory.Functor.comp_eq_comp_iff_of_faithful`,
  `CategoryTheory.Functor.FullyFaithful.comp_eq_comp_iff`,
  `CategoryTheory.Functor.full_and_faithful_whiskeringRight_obj`,
  `CategoryTheory.Limits.evaluation_jointly_reflects_nonempty_isLimit`,
  `CategoryTheory.Limits.evaluation_jointly_reflects_nonempty_isColimit`,
  `CategoryTheory.Limits.nonempty_isLimit_iff_evaluation`,
  `CategoryTheory.Limits.nonempty_isColimit_iff_evaluation`,
  `CategoryTheory.Limits.Types.FilteredColimit.isColimitOfInjectiveAndRangeEqUniv`,
  `CategoryTheory.Limits.Types.FilteredColimit.nonempty_isColimit_of_injective_and_iUnion_range`,
  `CategoryTheory.Limits.Types.FilteredColimit.injective_map_of_injective_ι`,
  `CategoryTheory.Limits.Types.FilteredColimit.exists_filtered_isColimit_not_injective_ι`,
  `CategoryTheory.Limits.Types.FilteredColimit.nonempty_isColimit_iff_of_injective_map`,
  `CategoryTheory.Limits.Types.nonempty_isLimit_fork_iff`,
  `CategoryTheory.Limits.Types.nonempty_isLimit_fork_ofHom_iff`,
  `CategoryTheory.Adjunction.comp_homEquiv_apply`,
  `CategoryTheory.Adjunction.existsUnique_rightAdjoint_iso`,
  `CategoryTheory.Adjunction.existsUnique_leftAdjoint_iso`,
  `CategoryTheory.Adjunction.isLimitMapCone`, `CategoryTheory.Adjunction.isColimitMapCocone`,
  `CategoryTheory.subsingleton_hom_of_preorder`, `CategoryTheory.isFiltered_iff_of_preorder`.
* Sections 2.12–2.18 (`AG_Paper.tex`, lines 512–735):
  `\label{lem: finitely presented is preserved by pushouts}` (547),
  `\label{def: adapted function}` (570), Change of Rings Twice (576),
  `\label{eq: extension of scalars preserves direct sums}` (585),
  `\label{prop: extension of scalars applied to direct summands are direct summands}` (591),
  `\label{prop: isomorphism between direct sum tensor ring extension and free module}` (609),
  `\label{cor: extension of scalars preserves free rank}` (615),
  `\label{prop: extension of scalars preserves finitely generated}` (624),
  `\label{thm: extension of scalars and projectivity}` (637),
  `\label{lem: localization and homomorphisms}` (664),
  `\label{prop: rank and localizations of projective modules}` (681),
  `\label{prop: equivalent characterizations of faithful flatness}` (713),
  `\label{lem: flatness is preserved by pushouts}` (729):
  `Algebra.FinitePresentation.includeLeft_toRingHom`,
  `RingHom.FinitePresentation.includeLeft_tensorProduct`, `LinearMap.IsAdapted`,
  `LinearMap.isAdapted_def`, `LinearMap.isAdapted_iff_isBaseChange`, `RingHom.IsAdapted`,
  `RingHom.isAdapted_def`, `RingHom.IsAdapted.forall_existsUnique`,
  `RingHom.isAdapted_algebraMap_iff`, `TensorProduct.iteratedBaseChangeEquiv`,
  `Submodule.baseChange_subtype_injective_of_isCompl`, `IsCompl.baseChange`,
  `Submodule.injective_and_exists_isCompl_baseChange_of_exists_isCompl`,
  `DirectSum.IsInternal.baseChange_subtype_injective`, `DirectSum.IsInternal.baseChange`,
  `Finsupp.baseChangeEquiv`, `Finsupp.isBaseChange_mapRange`, `Finsupp.isAdapted_mapRange`,
  `Finsupp.map_baseChange_eq_span_image`, `Module.Free.rank_baseChange_eq`,
  `Module.Free.rank_baseChange_eq'`, `Module.Finite.baseChange`, `Module.Finite.of_isBaseChange`,
  `Module.Projective.baseChange_and_descent`,
  `RingHom.IsAdapted.projective_iff_of_faithfullyFlat`,
  `Localization.existsUnique_localRingHom_comp_algebraMap`, `Localization.eq_localRingHom_iff`,
  `Module.Projective.free_localizedModule_atPrime`,
  `Module.Projective.free_and_lift_rank_localizedModule_baseChange`,
  `Module.Projective.rank_localizedModule_baseChange`,
  `Module.Projective.free_and_lift_rank_localizedModule_of_faithfullyFlat`,
  `Module.Projective.rankAtStalk_baseChange_eq`, `Module.Flat.tfae_faithfullyFlat`,
  `RingHom.Flat.tfae_faithfullyFlat`, `Algebra.TensorProduct.includeLeft_flat`,
  `Algebra.TensorProduct.includeLeft_faithfullyFlat`, `RingHom.Flat.includeLeft_tensorProduct`,
  `RingHom.FaithfullyFlat.includeLeft_tensorProduct`.

## Formalization Notes

* Statement discrepancy in `\label{prop: filtered colimits of sets}` (`AG_Paper.tex`, lines
  371–397, `arXiv:2112.00327v1`): the proposition states without transition-map hypotheses that a
  cocone `(X, η)` over `D : I ⥤ Set` (`I` small filtered) is a colimit iff `(FC1)` each `η_i` is
  injective and `(FC2)` the images of `η_i` cover `X`. As noted on line 385, only the reverse
  implication `(FC1) ∧ (FC2) ⇒ IsColimit` is proved and used downstream (line 1769); it holds
  unconditionally
  (`CategoryTheory.Limits.Types.FilteredColimit.isColimitOfInjectiveAndRangeEqUniv` and
  `CategoryTheory.Limits.Types.FilteredColimit.nonempty_isColimit_of_injective_and_iUnion_range`).
  Without injective transition maps, the forward direction need not hold: on `Fin 2` (`0 ≤ 1`),
  the diagram `0 ↦ Bool`, `1 ↦ Unit`, `(0 ⟶ 1) ↦ fun _ ↦ ()` has colimit `Unit` with
  non-injective leg at `0`
  (`CategoryTheory.Limits.Types.FilteredColimit.exists_filtered_isColimit_not_injective_ι`).
  Injectivity of all `D.map f` is necessary whenever `(FC1)` holds
  (`CategoryTheory.Limits.Types.FilteredColimit.injective_map_of_injective_ι`), and suffices for
  the full biconditional
  (`CategoryTheory.Limits.Types.FilteredColimit.nonempty_isColimit_iff_of_injective_map`).
-/

@[expose] public section

namespace Papers.arxiv_2112_00327

open scoped _root_.TensorProduct

/-! ### 1. Whiskering, Fully Faithful Functors, and Pushforwards -/

namespace CategoryTheory

open _root_.CategoryTheory

section WhiskeringAndFullyFaithful

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
  {D : Type u₃} [Category.{v₃} D]

/-- Right whiskering of a natural isomorphism `η : E ⟶ F` with `G : C ⥤ D` is an isomorphism. -/
theorem isIso_whiskerRight_of_isIso {E F : B ⥤ C} (η : E ⟶ F) [IsIso η] (G : C ⥤ D) :
    IsIso (Functor.whiskerRight η G) :=
  inferInstance

/-- Left whiskering of `E : B ⥤ C` with a natural isomorphism `ε : G ⟶ H` is an isomorphism. -/
theorem isIso_whiskerLeft_of_isIso (E : B ⥤ C) {G H : C ⥤ D} (ε : G ⟶ H) [IsIso ε] :
    IsIso (Functor.whiskerLeft E ε) :=
  inferInstance

/-- Both `Functor.whiskerRight` and `Functor.whiskerLeft` preserve natural isomorphisms. -/
theorem isIso_whiskerRight_and_whiskerLeft {E F : B ⥤ C} {G H : C ⥤ D} (η : E ⟶ F) (ε : G ⟶ H)
    [IsIso η] [IsIso ε] :
    IsIso (Functor.whiskerRight η G) ∧ IsIso (Functor.whiskerLeft E ε) :=
  ⟨inferInstance, inferInstance⟩

/-- A fully faithful functor `F : C ⥤ D` preserves and reflects isomorphisms. -/
theorem Functor.isIso_iff_isIso_map (F : C ⥤ D) [F.Full] [F.Faithful] {x y : C} (f : x ⟶ y) :
    IsIso f ↔ IsIso (F.map f) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_fully_faithful F f⟩

/-- Under a fully faithful functor `F : C ⥤ D`, `x ≅ y` in `C` iff `F.obj x ≅ F.obj y` in `D`. -/
theorem Functor.nonempty_iso_iff_of_fullyFaithful (F : C ⥤ D) [F.Full] [F.Faithful] (x y : C) :
    Nonempty (x ≅ y) ↔ Nonempty (F.obj x ≅ F.obj y) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨F.mapIso e⟩, fun ⟨e⟩ ↦ ?_⟩
  have : IsIso (F.map (F.preimage e.hom)) := by rw [F.map_preimage]; infer_instance
  have : IsIso (F.preimage e.hom) := isIso_of_fully_faithful F (F.preimage e.hom)
  exact ⟨asIso (F.preimage e.hom)⟩

/-- A faithful functor preserves and reflects commutative squares. -/
theorem Functor.comp_eq_comp_iff_of_faithful (F : C ⥤ D) [F.Faithful] {w x y z : C}
    (f₁ : w ⟶ x) (g₁ : x ⟶ z) (f₂ : w ⟶ y) (g₂ : y ⟶ z) :
    f₁ ≫ g₁ = f₂ ≫ g₂ ↔ F.map f₁ ≫ F.map g₁ = F.map f₂ ≫ F.map g₂ := by
  rw [← F.map_comp, ← F.map_comp]
  exact ⟨congrArg F.map, fun h ↦ F.map_injective h⟩

/-- Bundled fully faithful functors preserve and reflect commutative squares. -/
theorem Functor.FullyFaithful.comp_eq_comp_iff {F : C ⥤ D} (hF : F.FullyFaithful) {w x y z : C}
    (f₁ : w ⟶ x) (g₁ : x ⟶ z) (f₂ : w ⟶ y) (g₂ : y ⟶ z) :
    f₁ ≫ g₁ = f₂ ≫ g₂ ↔ F.map f₁ ≫ F.map g₁ = F.map f₂ ≫ F.map g₂ := by
  rw [← F.map_comp, ← F.map_comp]
  exact ⟨congrArg F.map, fun h ↦ hF.map_injective h⟩

/-- Pushforward `(Functor.whiskeringRight B C D).obj F` along a fully faithful functor `F` is
both full and faithful. -/
theorem Functor.full_and_faithful_whiskeringRight_obj (B : Type u₁) [Category.{v₁} B]
    (F : C ⥤ D) [F.Full] [F.Faithful] :
    ((Functor.whiskeringRight B C D).obj F).Full ∧
      ((Functor.whiskeringRight B C D).obj F).Faithful :=
  ⟨inferInstance, inferInstance⟩

end WhiskeringAndFullyFaithful

/-! ### 2. Functor-Category Limits, Filtered Colimits of Sets, Equalizers, Adjoints, Preorders -/

namespace Limits

open _root_.CategoryTheory.Limits

section FunctorCategoryLimits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {I : Type u₁} [Category.{v₁} I] {C : Type u₂} [Category.{v₂} C]
  {E : Type u₃} [Category.{v₃} E]

/-- Evaluation at every `X : C` jointly reflects limit cones in `C ⥤ E`. -/
theorem evaluation_jointly_reflects_nonempty_isLimit {D : I ⥤ C ⥤ E} (c : Cone D)
    (hc : ∀ X : C, Nonempty (IsLimit (((evaluation C E).obj X).mapCone c))) :
    Nonempty (IsLimit c) :=
  ⟨evaluationJointlyReflectsLimits c fun X ↦ (hc X).some⟩

/-- Evaluation at every `X : C` jointly reflects colimit cocones in `C ⥤ E`. -/
theorem evaluation_jointly_reflects_nonempty_isColimit {D : I ⥤ C ⥤ E} (c : Cocone D)
    (hc : ∀ X : C, Nonempty (IsColimit (((evaluation C E).obj X).mapCocone c))) :
    Nonempty (IsColimit c) :=
  ⟨evaluationJointlyReflectsColimits c fun X ↦ (hc X).some⟩

/-- When `E` has limits of shape `I`, `c` is a limit cone in `C ⥤ E` iff its evaluation at every
`X : C` is a limit cone in `E`. -/
theorem nonempty_isLimit_iff_evaluation [HasLimitsOfShape I E] {D : I ⥤ C ⥤ E} (c : Cone D) :
    Nonempty (IsLimit c) ↔ ∀ X : C, Nonempty (IsLimit (((evaluation C E).obj X).mapCone c)) :=
  ⟨fun ⟨hc⟩ X ↦ ⟨isLimitOfPreserves ((evaluation C E).obj X) hc⟩,
    evaluation_jointly_reflects_nonempty_isLimit c⟩

/-- When `E` has colimits of shape `I`, `c` is a colimit cocone in `C ⥤ E` iff its evaluation at
every `X : C` is a colimit cocone in `E`. -/
theorem nonempty_isColimit_iff_evaluation [HasColimitsOfShape I E] {D : I ⥤ C ⥤ E}
    (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      ∀ X : C, Nonempty (IsColimit (((evaluation C E).obj X).mapCocone c)) :=
  ⟨fun ⟨hc⟩ X ↦ ⟨isColimitOfPreserves ((evaluation C E).obj X) hc⟩,
    evaluation_jointly_reflects_nonempty_isColimit c⟩

end FunctorCategoryLimits

namespace Types.FilteredColimit

open _root_.CategoryTheory.Limits.Types _root_.CategoryTheory.Limits.Types.FilteredColimit

section FilteredSets

universe v w u

/-- Unconditional sufficient criterion for filtered colimits in `Type u`: if `I` is filtered,
every leg `c.ι.app i` is injective, and their ranges cover `c.pt`, then `c` is a colimit cocone. -/
noncomputable def isColimitOfInjectiveAndRangeEqUniv {I : Type v} [Category.{w} I] [IsFiltered I]
    {D : I ⥤ Type u} (c : Cocone D) (hinj : ∀ i : I, Function.Injective (c.ι.app i))
    (hsurj : (⋃ i : I, Set.range (c.ι.app i)) = Set.univ) : IsColimit c :=
  isColimitOf' D c
    (fun x ↦ by
      obtain ⟨i, xi, rfl⟩ := Set.mem_iUnion.mp (hsurj.symm ▸ Set.mem_univ x)
      exact ⟨i, xi, rfl⟩)
    (fun i x y hxy ↦ ⟨i, 𝟙 i, by rw [hinj i hxy]⟩)

/-- `Nonempty` form of `isColimitOfInjectiveAndRangeEqUniv`. -/
theorem nonempty_isColimit_of_injective_and_iUnion_range {I : Type v} [Category.{w} I]
    [IsFiltered I] {D : I ⥤ Type u} (c : Cocone D)
    (hinj : ∀ i : I, Function.Injective (c.ι.app i))
    (hsurj : (⋃ i : I, Set.range (c.ι.app i)) = Set.univ) :
    Nonempty (IsColimit c) :=
  ⟨isColimitOfInjectiveAndRangeEqUniv c hinj hsurj⟩

/-- If every leg `c.ι.app i` of `c : Cocone D` in `Type u` is injective, then every transition map
`D.map f` is necessarily injective. -/
theorem injective_map_of_injective_ι {I : Type v} [Category.{w} I] {D : I ⥤ Type u} (c : Cocone D)
    (hinj : ∀ i : I, Function.Injective (c.ι.app i)) {i j : I} (f : i ⟶ j) :
    Function.Injective (D.map f) := fun x y hxy ↦
  hinj i <| by
    have hw := c.w f
    calc
      c.ι.app i x = (D.map f ≫ c.ι.app j) x := by rw [hw]
      _ = c.ι.app j (D.map f x) := rfl
      _ = c.ι.app j (D.map f y) := by rw [hxy]
      _ = (D.map f ≫ c.ι.app j) y := rfl
      _ = c.ι.app i y := by rw [hw]

private def collapseBoolDiagram : Fin 2 ⥤ Type where
  obj i := if i = 0 then Bool else Unit
  map {i j} f :=
    if hi : i = 0 then
      if hj : j = 0 then eqToHom (by rw [hi, hj])
      else
        eqToHom (by simp [hi]) ≫ TypeCat.ofHom (fun _ : Bool ↦ ()) ≫ eqToHom (by
          have hj1 : j = 1 := Fin.ext (by have := leOfHom f; omega)
          simp [hj1])
    else
      have hi1 : i = 1 := Fin.ext (by omega)
      have hj1 : j = 1 := Fin.ext (by have := leOfHom f; omega)
      eqToHom (by rw [hi1, hj1])
  map_id i := by by_cases hi : i = 0 <;> simp [hi]
  map_comp {i j k} f g := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    · rfl
    · simp
    · exact absurd (leOfHom g) (by decide)
    · simp
    · exact absurd (leOfHom f) (by decide)
    · exact absurd (leOfHom f) (by decide)
    · exact absurd (leOfHom g) (by decide)
    · rfl

private def collapseBoolCocone : Cocone collapseBoolDiagram where
  pt := Unit
  ι := { app := fun _ ↦ TypeCat.ofHom (fun _ ↦ ()), naturality := fun _ _ _ ↦ by ext; rfl }

/-- Counterexample showing that a colimit cocone of a small filtered diagram in `Type` need not
have injective legs when transition maps are not injective. -/
theorem exists_filtered_isColimit_not_injective_ι :
    ∃ (I : Type) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ Type) (c : Cocone D),
      Nonempty (IsColimit c) ∧
        (⋃ i : I, Set.range (c.ι.app i)) = Set.univ ∧
        ¬ ∀ i : I, Function.Injective (c.ι.app i) := by
  refine ⟨Fin 2, inferInstance, inferInstance, collapseBoolDiagram, collapseBoolCocone,
    ⟨?_⟩, ?_, ?_⟩
  · refine
      { desc := fun s ↦ TypeCat.ofHom (fun _ ↦ s.ι.app 1 ())
        fac := fun s j ↦ ?_
        uniq := fun s m hm ↦ ?_ }
    · fin_cases j
      · have hw := s.w (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        ext (b : Bool)
        exact ConcreteCategory.congr_hom hw b
      · ext (u : Unit); cases u; rfl
    · ext (u : Unit); cases u; exact ConcreteCategory.congr_hom (hm 1) ()
  · refine Set.eq_univ_of_forall fun u ↦ ?_
    cases u; exact Set.mem_iUnion.mpr ⟨1, (), rfl⟩
  · intro hinj
    have h0 : (true : collapseBoolDiagram.obj 0) = (false : collapseBoolDiagram.obj 0) :=
      hinj 0 rfl
    exact Bool.noConfusion h0

/-- Sharp repaired characterization of filtered colimits in `Type u` when all transition maps
`D.map f` are injective. -/
theorem nonempty_isColimit_iff_of_injective_map {I : Type v} [Category.{w} I] [IsFiltered I]
    {D : I ⥤ Type u} (c : Cocone D)
    (hmap : ∀ {i j : I} (f : i ⟶ j), Function.Injective (D.map f)) :
    Nonempty (IsColimit c) ↔
      (∀ i : I, Function.Injective (c.ι.app i)) ∧
        (⋃ i : I, Set.range (c.ι.app i)) = Set.univ := by
  refine ⟨fun ⟨hc⟩ ↦ ⟨fun i x y hxy ↦ ?_, ?_⟩,
    fun ⟨hinj, hsurj⟩ ↦ nonempty_isColimit_of_injective_and_iUnion_range c hinj hsurj⟩
  · obtain ⟨j, f, hf⟩ := (isColimit_eq_iff' hc x y).mp hxy
    exact hmap f hf
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, xi, hxi⟩ := jointly_surjective_of_isColimit hc x
    exact Set.mem_iUnion.mpr ⟨i, xi, hxi⟩

end FilteredSets

end Types.FilteredColimit

namespace Types

open _root_.CategoryTheory.Limits.Types

section Equalizers

universe u

/-- Characterization of equalizers in `Type u`: `Fork.ofι f w` is a limit cone iff `f` is injective
and `{y | h y = g y} ⊆ Set.range f`. -/
theorem nonempty_isLimit_fork_iff {X Y Z : Type u} (f : X ⟶ Y) {g h : Y ⟶ Z}
    (w : f ≫ g = f ≫ h) :
    Nonempty (IsLimit (Fork.ofι f w)) ↔
      Function.Injective f ∧ ∀ y : Y, h y = g y → y ∈ Set.range f := by
  rw [type_equalizer_iff_unique]
  refine ⟨fun huniq ↦ ⟨fun x₁ x₂ hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hinj, hsurj⟩ y hy ↦ ?_⟩
  · exact (huniq (f x₁) (ConcreteCategory.congr_hom w x₁)).unique rfl hx.symm
  · obtain ⟨x, hx, -⟩ := huniq y hy.symm; exact ⟨x, hx⟩
  · obtain ⟨x, hx⟩ := hsurj y hy.symm
    exact ⟨x, hx, fun x' hx' ↦ hinj (hx'.trans hx.symm)⟩

/-- Plain-function form of `nonempty_isLimit_fork_iff` for `g ∘ f = h ∘ f`. -/
theorem nonempty_isLimit_fork_ofHom_iff {X Y Z : Type u} (f : X → Y) (g h : Y → Z)
    (w : g ∘ f = h ∘ f) :
    Nonempty (IsLimit (Fork.ofι (TypeCat.ofHom f)
      (by ext x; exact congrFun w x : TypeCat.ofHom f ≫ TypeCat.ofHom g =
        TypeCat.ofHom f ≫ TypeCat.ofHom h))) ↔
      Function.Injective f ∧ ∀ y : Y, h y = g y → y ∈ Set.range f :=
  nonempty_isLimit_fork_iff (TypeCat.ofHom f) _

end Equalizers

end Types

end Limits

section AdjointsAndPreorders

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Under `adj₁.comp adj₂ : F ⋙ E ⊣ H ⋙ G`, `(adj₁.comp adj₂).homEquiv` factors as `adj₂.homEquiv`
followed by `adj₁.homEquiv`. -/
theorem Adjunction.comp_homEquiv_apply {B : Type u₁} [Category.{v₁} B]
    {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D]
    {F : B ⥤ C} {G : C ⥤ B} {E : C ⥤ D} {H : D ⥤ C}
    (adj₁ : F ⊣ G) (adj₂ : E ⊣ H) (X : B) (Y : D) (f : (F ⋙ E).obj X ⟶ Y) :
    (adj₁.comp adj₂).homEquiv X Y f = adj₁.homEquiv X (H.obj Y) (adj₂.homEquiv (F.obj X) Y f) := by
  rw [Adjunction.comp_homEquiv]; rfl

/-- Uniqueness of right adjoints up to a unique natural isomorphism compatible with `homEquiv`. -/
theorem Adjunction.existsUnique_rightAdjoint_iso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G H : D ⥤ C} (adj₁ : F ⊣ G) (adj₂ : F ⊣ H) :
    ∃! θ : G ≅ H, ∀ (X : C) (Y : D) (g : X ⟶ G.obj Y),
      adj₂.homEquiv X Y ((adj₁.homEquiv X Y).symm g) = g ≫ θ.hom.app Y := by
  refine ⟨adj₁.rightAdjointUniq adj₂, fun X Y g ↦ ?_, fun θ hθ ↦ ?_⟩
  · simp only [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit,
      _root_.CategoryTheory.Functor.map_comp, Adjunction.rightAdjointUniq,
      conjugateIsoEquiv_apply_hom, Iso.refl_hom, conjugateEquiv_apply_app, NatTrans.id_app,
      _root_.CategoryTheory.Functor.map_id, Category.id_comp]
    rw [adj₂.unit_naturality_assoc]
  · ext Y
    have h := hθ (G.obj Y) Y (𝟙 (G.obj Y))
    have h₀ : adj₂.homEquiv (G.obj Y) Y ((adj₁.homEquiv (G.obj Y) Y).symm (𝟙 (G.obj Y))) =
        (adj₁.rightAdjointUniq adj₂).hom.app Y := by
      simp [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit, Adjunction.rightAdjointUniq]
    simpa [h₀] using h.symm

/-- Uniqueness of left adjoints up to a unique natural isomorphism compatible with `homEquiv`. -/
theorem Adjunction.existsUnique_leftAdjoint_iso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F F' : C ⥤ D} {G : D ⥤ C} (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G) :
    ∃! θ : F ≅ F', ∀ (X : C) (Y : D) (f : F'.obj X ⟶ Y),
      adj₁.homEquiv X Y (θ.hom.app X ≫ f) = adj₂.homEquiv X Y f := by
  refine ⟨adj₁.leftAdjointUniq adj₂, fun X Y f ↦ ?_, fun θ hθ ↦ ?_⟩
  · simp [Adjunction.homEquiv_unit, ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app]
  · ext X
    have h := hθ X (F'.obj X) (𝟙 (F'.obj X))
    rw [Category.comp_id] at h
    have h₀ : adj₁.homEquiv X (F'.obj X) ((adj₁.leftAdjointUniq adj₂).hom.app X) =
        adj₂.homEquiv X (F'.obj X) (𝟙 (F'.obj X)) := by
      rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]; simp [Adjunction.homEquiv_unit]
    exact (adj₁.homEquiv X (F'.obj X)).injective (h.trans h₀.symm)

/-- Right adjoints preserve limit cones. -/
noncomputable def Adjunction.isLimitMapCone {I : Type u₃} [Category.{v₃} I]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {A : I ⥤ D} {c : Limits.Cone A}
    (hc : Limits.IsLimit c) : Limits.IsLimit (G.mapCone c) := by
  have := adj.rightAdjoint_preservesLimits
  exact Limits.isLimitOfPreserves G hc

/-- Left adjoints preserve colimit cocones. -/
noncomputable def Adjunction.isColimitMapCocone {I : Type u₃} [Category.{v₃} I]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {B : I ⥤ C} {c : Limits.Cocone B}
    (hc : Limits.IsColimit c) : Limits.IsColimit (F.mapCocone c) := by
  have := adj.leftAdjoint_preservesColimits
  exact Limits.isColimitOfPreserves F hc

/-- Every hom-type `x ⟶ y` in the category associated to a preordered set `P` is a subsingleton. -/
theorem subsingleton_hom_of_preorder {P : Type u₁} [Preorder P] (x y : P) :
    Subsingleton (x ⟶ y) :=
  inferInstance

/-- The thin category of a preorder `P` is filtered iff `P` is nonempty and directed. -/
theorem isFiltered_iff_of_preorder (P : Type u₁) [Preorder P] :
    IsFiltered P ↔ Nonempty P ∧ ∀ x y : P, ∃ z : P, x ≤ z ∧ y ≤ z := by
  refine ⟨fun h ↦ ⟨h.nonempty, fun x y ↦
    ⟨IsFiltered.max x y, leOfHom (IsFiltered.leftToMax x y),
      leOfHom (IsFiltered.rightToMax x y)⟩⟩, fun ⟨hne, hdir⟩ ↦ ?_⟩
  have : IsFilteredOrEmpty P :=
    { cocone_objs := fun x y ↦
        let ⟨z, hxz, hyz⟩ := hdir x y
        ⟨z, homOfLE hxz, homOfLE hyz, trivial⟩
      cocone_maps := fun {_ y} _ _ ↦ ⟨y, 𝟙 y, Subsingleton.elim _ _⟩ }
  exact { toIsFilteredOrEmpty := this, nonempty := hne }

end AdjointsAndPreorders

end CategoryTheory

/-! ### 3. Finitely Presented Pushouts, Adapted Maps, Direct Sums, Free and Finite Modules -/

section ChangeOfRings

universe u v w u₁ u₂ v₁ v₂

/-- If `T` is a finitely presented `R`-algebra, `S →ₐ[R] S ⊗[R] T` (`s ↦ s ⊗ₜ 1`) is finitely
presented. -/
theorem Algebra.FinitePresentation.includeLeft_toRingHom {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [Algebra.FinitePresentation R T] :
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).toRingHom.FinitePresentation := by
  change (algebraMap S (S ⊗[R] T)).FinitePresentation
  rw [RingHom.finitePresentation_algebraMap]; infer_instance

/-- Pushout preservation of `RingHom.FinitePresentation` along `φ : R →+* S` and `ψ : R →+* T`. -/
theorem RingHom.FinitePresentation.includeLeft_tensorProduct {R S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] (φ : R →+* S) {ψ : R →+* T} (hψ : ψ.FinitePresentation) :
    let _ : Algebra R S := φ.toAlgebra
    let _ : Algebra R T := ψ.toAlgebra
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).toRingHom.FinitePresentation := by
  algebraize [φ, ψ]; exact Algebra.FinitePresentation.includeLeft_toRingHom

section LinearAdapted

variable {R : Type*} (S : Type*) {M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
  [IsScalarTower R S N]

/-- An `R`-linear map `f : M →ₗ[R] N` is *adapted* to `S` if `f.liftBaseChange S` is bijective. -/
def LinearMap.IsAdapted (f : M →ₗ[R] N) : Prop :=
  Function.Bijective (f.liftBaseChange S)

theorem LinearMap.isAdapted_def (f : M →ₗ[R] N) :
    LinearMap.IsAdapted S f ↔ Function.Bijective (f.liftBaseChange S) :=
  Iff.rfl

@[simp, grind =]
theorem LinearMap.isAdapted_iff_isBaseChange (f : M →ₗ[R] N) :
    LinearMap.IsAdapted S f ↔ IsBaseChange S f :=
  IsBaseChange.iff_liftBaseChange_bijective.symm

end LinearAdapted

section RingHomAdapted

variable {A : Type u₁} {B : Type u₂} {M : Type v₁} {P : Type v₂} [CommSemiring A] [CommSemiring B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid P] [Module B P]

/-- A function `f : M → P` is *adapted* to `φ : A →+* B` if `f` is `φ`-semilinear and exhibits
`P` as the base change `B ⊗[A] M` along `φ`. -/
def RingHom.IsAdapted (φ : A →+* B) (f : M → P) : Prop :=
  ∃ (hadd : ∀ x y : M, f (x + y) = f x + f y)
    (hsmul : ∀ (a : A) (x : M), f (a • x) = φ a • f x),
    let _ : Algebra A B := φ.toAlgebra
    let _ : Module A P := Module.compHom P φ
    have : IsScalarTower A B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange B ({ toFun := f, map_add' := hadd, map_smul' := hsmul } : M →ₗ[A] P)

theorem RingHom.isAdapted_def (φ : A →+* B) (f : M → P) :
    RingHom.IsAdapted φ f ↔
      ∃ (hadd : ∀ x y : M, f (x + y) = f x + f y)
        (hsmul : ∀ (a : A) (x : M), f (a • x) = φ a • f x),
        let _ : Algebra A B := φ.toAlgebra
        let _ : Module A P := Module.compHom P φ
        have : IsScalarTower A B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        IsBaseChange B ({ toFun := f, map_add' := hadd, map_smul' := hsmul } : M →ₗ[A] P) :=
  Iff.rfl

theorem RingHom.IsAdapted.map_add {φ : A →+* B} {f : M → P} (hf : RingHom.IsAdapted φ f)
    (x y : M) : f (x + y) = f x + f y :=
  hf.choose x y

theorem RingHom.IsAdapted.map_smul {φ : A →+* B} {f : M → P} (hf : RingHom.IsAdapted φ f) (a : A)
    (x : M) : f (a • x) = φ a • f x :=
  hf.choose_spec.choose a x

/-- Universal-property characterization of `RingHom.IsAdapted φ f` into arbitrary `B`-modules. -/
theorem RingHom.IsAdapted.forall_existsUnique {φ : A →+* B} {f : M → P}
    (hf : RingHom.IsAdapted φ f) {Q : Type*} [AddCommMonoid Q] [Module B Q] (g : M →ₛₗ[φ] Q) :
    ∃! g' : P →ₗ[B] Q, ∀ x : M, g' (f x) = g x := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Module A P := Module.compHom P φ
  let _ : IsScalarTower A B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module A Q := Module.compHom Q φ
  let _ : IsScalarTower A B Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let fA : M →ₗ[A] P := { toFun := f, map_add' := hf.map_add, map_smul' := hf.map_smul }
  have hbc : IsBaseChange B fA := hf.choose_spec.choose_spec
  let gA : M →ₗ[A] Q := { toFun := g, map_add' := g.map_add, map_smul' := g.map_smul' }
  exact ⟨hbc.lift gA, fun x ↦ hbc.lift_eq gA x, fun g' hg' ↦
    hbc.algHom_ext g' (hbc.lift gA) fun x ↦ (hg' x).trans (hbc.lift_eq gA x).symm⟩

/-- Universal-property constructor for `RingHom.IsAdapted φ f`. -/
theorem RingHom.isAdapted_of_forall_existsUnique {φ : A →+* B} {f : M → P}
    (hadd : ∀ x y : M, f (x + y) = f x + f y)
    (hsmul : ∀ (a : A) (x : M), f (a • x) = φ a • f x)
    (huniv : ∀ (Q : Type (max u₁ u₂ v₁ v₂)) [AddCommMonoid Q] [Module B Q] (g : M →ₛₗ[φ] Q),
      ∃! g' : P →ₗ[B] Q, ∀ x : M, g' (f x) = g x) :
    RingHom.IsAdapted φ f := by
  refine ⟨hadd, hsmul, ?_⟩
  let _ : Algebra A B := φ.toAlgebra
  let _ : Module A P := Module.compHom P φ
  let _ : IsScalarTower A B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let fA : M →ₗ[A] P := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  refine IsBaseChange.of_lift_unique fA fun Q _ hMQ hBQ hTMQ g ↦ ?_
  let gφ : M →ₛₗ[φ] ULift.{u₁} Q :=
    { toFun := fun x ↦ ULift.up (g x)
      map_add' := fun x y ↦ congrArg ULift.up (g.map_add x y)
      map_smul' := fun a x ↦ congrArg ULift.up <|
        (g.map_smul' a x).trans (algebraMap_smul B a (g x)).symm }
  obtain ⟨g', hg', huniq⟩ := huniv (ULift.{u₁} Q) gφ
  let downL : ULift.{u₁} Q →ₗ[B] Q := ULift.moduleEquiv.toLinearMap
  let upL : Q →ₗ[B] ULift.{u₁} Q := ULift.moduleEquiv.symm.toLinearMap
  refine ⟨downL.comp g', LinearMap.ext fun x ↦ congrArg ULift.down (hg' x), fun g'' hg'' ↦ ?_⟩
  have heq : upL.comp g'' = g' :=
    huniq (upL.comp g'') fun x ↦ congrArg ULift.up (LinearMap.congr_fun hg'' x)
  exact LinearMap.ext fun p ↦ congrArg ULift.down (LinearMap.congr_fun heq p)

/-- For an `A`-linear map `f : M →ₗ[A] P` into a `B`-module over an `A`-algebra `B`, adaptedness
to `algebraMap A B` coincides with `IsBaseChange B f`. -/
@[simp, grind =]
theorem RingHom.isAdapted_algebraMap_iff [Algebra A B] [Module A P] [IsScalarTower A B P]
    (f : M →ₗ[A] P) :
    RingHom.IsAdapted (algebraMap A B) f ↔ IsBaseChange B f := by
  refine ⟨fun hf ↦ ?_, fun hbc ↦ ?_⟩
  · refine IsBaseChange.of_lift_unique f fun Q _ _ _ _ g ↦ ?_
    let gφ : M →ₛₗ[algebraMap A B] Q :=
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun a x ↦ (g.map_smul' a x).trans (algebraMap_smul B a (g x)).symm }
    obtain ⟨g', hg', huniq⟩ := hf.forall_existsUnique gφ
    exact ⟨g', LinearMap.ext hg', fun g'' hg'' ↦ huniq g'' (LinearMap.congr_fun hg'')⟩
  · refine RingHom.isAdapted_of_forall_existsUnique f.map_add
      (fun a x ↦ (f.map_smul a x).trans (algebraMap_smul B a (f x)).symm) fun Q _ _ g ↦ ?_
    let _ : Module A Q := Module.restrictScalars A B Q
    let _ : IsScalarTower A B Q := IsScalarTower.restrictScalars A B Q
    let gA : M →ₗ[A] Q :=
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun a x ↦ (g.map_smul' a x).trans (algebraMap_smul B a (g x)).symm }
    exact ⟨hbc.lift gA, fun x ↦ hbc.lift_eq gA x, fun g' hg' ↦
      hbc.algHom_ext g' (hbc.lift gA) fun x ↦ (hg' x).trans (hbc.lift_eq gA x).symm⟩

end RingHomAdapted

section IteratedBaseChange

variable (R S T M : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [AddCommMonoid M] [Module R M]

/-- Iterated base-change `T`-linear equivalence `T ⊗[S] (S ⊗[R] M) ≃ₗ[T] T ⊗[R] M`. -/
noncomputable def TensorProduct.iteratedBaseChangeEquiv : T ⊗[S] (S ⊗[R] M) ≃ₗ[T] T ⊗[R] M :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M

@[simp, grind =]
theorem TensorProduct.iteratedBaseChangeEquiv_tmul (t : T) (s : S) (m : M) :
    TensorProduct.iteratedBaseChangeEquiv R S T M (t ⊗ₜ[S] (s ⊗ₜ[R] m)) =
      (t * algebraMap S T s) ⊗ₜ[R] m := by
  rw [TensorProduct.iteratedBaseChangeEquiv,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
  rw [_root_.Algebra.smul_def, mul_comm]

@[simp, grind =]
theorem TensorProduct.iteratedBaseChangeEquiv_symm_tmul (t : T) (m : M) :
    (TensorProduct.iteratedBaseChangeEquiv R S T M).symm (t ⊗ₜ[R] m) = t ⊗ₜ[S] (1 ⊗ₜ[R] m) :=
  rfl

end IteratedBaseChange

section DirectSumsAndSummands

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (S : Type*) [CommRing S] [Algebra R S]

/-- If `IsCompl N N'`, then `N.subtype.baseChange S : S ⊗[R] N →ₗ[S] S ⊗[R] M` is injective. -/
theorem Submodule.baseChange_subtype_injective_of_isCompl {N N' : Submodule R M}
    (hNN' : IsCompl N N') : Function.Injective (N.subtype.baseChange S) := by
  let π : M →ₗ[R] N := Submodule.projectionOnto N N' hNN'
  have hπ : π ∘ₗ N.subtype = LinearMap.id :=
    LinearMap.ext (Submodule.projectionOnto_apply_left hNN')
  have hbc : (π.baseChange S) ∘ₗ (N.subtype.baseChange S) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hπ, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective fun x ↦ LinearMap.congr_fun hbc x

/-- Extension of scalars preserves complementary submodule pairs. -/
theorem IsCompl.baseChange {N N' : Submodule R M} (hNN' : IsCompl N N') :
    IsCompl (N.baseChange S) (N'.baseChange S) := by
  let π : M →ₗ[R] N := Submodule.projectionOnto N N' hNN'
  have hπ_left : π ∘ₗ N.subtype = LinearMap.id :=
    LinearMap.ext (Submodule.projectionOnto_apply_left hNN')
  have hπ_right : π ∘ₗ N'.subtype = 0 :=
    LinearMap.ext fun y ↦ Submodule.projectionOnto_apply_right hNN' y
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro z ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    have hkill : (π.baseChange S) (N'.subtype.baseChange S v) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπ_right]; simp
    have hu : (π.baseChange S) (N.subtype.baseChange S u) = u := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπ_left,
        LinearMap.baseChange_id, LinearMap.id_apply]
    rw [hv, hu] at hkill; simp [hkill]
  · rw [← Submodule.baseChange_sup, hNN'.sup_eq_top, Submodule.baseChange_top]

/-- Direct summands remain direct summands with injective scalar-extended inclusion map. -/
theorem Submodule.injective_and_exists_isCompl_baseChange_of_exists_isCompl {N : Submodule R M}
    (hN : ∃ N' : Submodule R M, IsCompl N N') :
    Function.Injective (N.subtype.baseChange S) ∧
      ∃ K' : Submodule S (S ⊗[R] M), IsCompl (N.baseChange S) K' := by
  obtain ⟨N', hNN'⟩ := hN
  exact ⟨Submodule.baseChange_subtype_injective_of_isCompl S hNN',
    N'.baseChange S, IsCompl.baseChange S hNN'⟩

private noncomputable def internalProj {P : Type*} [DecidableEq P] {N : P → Submodule R M}
    (hN : DirectSum.IsInternal N) (q : P) : M →ₗ[R] N q :=
  DirectSum.component R P (fun r ↦ N r) q ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN).symm.toLinearMap

private theorem internalProj_comp_subtype_same {P : Type*} [DecidableEq P] {N : P → Submodule R M}
    (hN : DirectSum.IsInternal N) (q : P) :
    internalProj hN q ∘ₗ (N q).subtype = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN
  have he : e.symm ((N q).subtype x) = DirectSum.lof R P (fun r ↦ N r) q x :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of N q x).symm
  change DirectSum.component R P (fun r ↦ N r) q (e.symm ((N q).subtype x)) = x
  rw [he, DirectSum.component.lof_self]

private theorem internalProj_comp_subtype_ne {P : Type*} [DecidableEq P] {N : P → Submodule R M}
    (hN : DirectSum.IsInternal N) {p q : P} (hpq : p ≠ q) :
    internalProj hN q ∘ₗ (N p).subtype = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN
  have he : e.symm ((N p).subtype x) = DirectSum.lof R P (fun r ↦ N r) p x :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of N p x).symm
  change DirectSum.component R P (fun r ↦ N r) q (e.symm ((N p).subtype x)) = 0
  rw [he, DirectSum.component.of]
  exact dite_eq_right hpq

/-- Each summand inclusion `(N p).subtype.baseChange S` of an internal direct sum is injective. -/
theorem DirectSum.IsInternal.baseChange_subtype_injective {P : Type*} [DecidableEq P]
    {N : P → Submodule R M} (hN : DirectSum.IsInternal N) (p : P) :
    Function.Injective ((N p).subtype.baseChange S) := by
  have hbc : ((internalProj hN p).baseChange S) ∘ₗ ((N p).subtype.baseChange S) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, internalProj_comp_subtype_same hN p, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective fun x ↦ LinearMap.congr_fun hbc x

/-- Extension of scalars preserves arbitrary internal direct sum decompositions of modules. -/
theorem DirectSum.IsInternal.baseChange {P : Type*} [DecidableEq P] {N : P → Submodule R M}
    (hN : DirectSum.IsInternal N) :
    DirectSum.IsInternal (fun p : P ↦ (N p).baseChange S) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum q hq
    obtain ⟨u, hu⟩ : v q ∈ LinearMap.range ((N q).subtype.baseChange S) := hv q hq
    have h0 : (internalProj hN q).baseChange S (∑ p ∈ s, v p) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at h0
    have hterm : ∀ p ∈ s, (internalProj hN q).baseChange S (v p) = if p = q then u else 0 :=
      fun p hp ↦ by
        by_cases hpq : p = q
        · subst hpq
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← hu, ← LinearMap.comp_apply,
            ← LinearMap.baseChange_comp, internalProj_comp_subtype_same hN p,
            LinearMap.baseChange_id, LinearMap.id_apply]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
          obtain ⟨up, hup⟩ : v p ∈ LinearMap.range ((N p).subtype.baseChange S) := hv p hp
          rw [← hup, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
            internalProj_comp_subtype_ne hN hpq]; simp
    have hu0 : u = 0 := by
      have hsum' : ∑ p ∈ s, (if p = q then u else 0) = 0 :=
        (Finset.sum_congr rfl hterm).symm.trans h0
      simpa [hq] using hsum'
    rw [← hu, hu0, map_zero]
  · rw [← Submodule.baseChange_iSup, hN.submodule_iSup_eq_top, Submodule.baseChange_top]

end DirectSumsAndSummands

section FreeAndFiniteModules

/-- Canonical `S`-linear equivalence `S ⊗[R] (I →₀ R) ≃ₗ[S] (I →₀ S)`. -/
noncomputable def Finsupp.baseChangeEquiv (R S I : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] : S ⊗[R] (I →₀ R) ≃ₗ[S] (I →₀ S) :=
  LinearEquiv.ofLinearMap
    ((Finsupp.mapRange.linearMap (Algebra.linearMap R S)).liftBaseChange S)
    (Finsupp.lsum S fun i : I ↦
      LinearMap.toSpanSingleton S (S ⊗[R] (I →₀ R)) (1 ⊗ₜ[R] Finsupp.single i 1))
    (Finsupp.lhom_ext' fun i ↦ LinearMap.ext fun s ↦ by simp [LinearMap.liftBaseChange_tmul])
    (TensorProduct.AlgebraTensorModule.curry_injective <|
      LinearMap.ext fun s ↦ Finsupp.lhom_ext' fun i ↦ LinearMap.ext fun r ↦ by
        change (Finsupp.lsum S fun j : I ↦
            LinearMap.toSpanSingleton S (S ⊗[R] (I →₀ R)) (1 ⊗ₜ[R] Finsupp.single j 1))
          (s • Finsupp.mapRange (algebraMap R S) (map_zero _) (Finsupp.single i r)) =
          s ⊗ₜ[R] Finsupp.single i r
        rw [Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply, mul_smul, algebraMap_smul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul,
          mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one])

@[simp, grind =]
theorem Finsupp.baseChangeEquiv_tmul (R S I : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (s : S) (a : I →₀ R) :
    Finsupp.baseChangeEquiv R S I (s ⊗ₜ[R] a) =
      s • Finsupp.mapRange (algebraMap R S) (map_zero _) a :=
  rfl

@[simp, grind =]
theorem Finsupp.baseChangeEquiv_symm_single (R S I : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (i : I) (s : S) :
    (Finsupp.baseChangeEquiv R S I).symm (Finsupp.single i s) = s ⊗ₜ[R] Finsupp.single i 1 := by
  simp [Finsupp.baseChangeEquiv, TensorProduct.smul_tmul']

/-- Coordinatewise scalar extension `(I →₀ R) →ₗ[R] (I →₀ S)` satisfies `IsBaseChange S`. -/
theorem Finsupp.isBaseChange_mapRange (R S I : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] :
    IsBaseChange S (Finsupp.mapRange.linearMap (Algebra.linearMap R S) : (I →₀ R) →ₗ[R] (I →₀ S)) :=
  IsBaseChange.of_equiv (Finsupp.baseChangeEquiv R S I) fun a ↦ by
    rw [Finsupp.baseChangeEquiv_tmul, one_smul]; rfl

/-- Coordinatewise application of `φ : R →+* S` on `(I →₀ R) → (I →₀ S)` is adapted to `φ`. -/
theorem Finsupp.isAdapted_mapRange {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (I : Type*) :
    RingHom.IsAdapted φ (Finsupp.mapRange φ φ.map_zero : (I →₀ R) → (I →₀ S)) := by
  let _ : Algebra R S := φ.toAlgebra
  exact (RingHom.isAdapted_algebraMap_iff
    (Finsupp.mapRange.linearMap (Algebra.linearMap R S) : (I →₀ R) →ₗ[R] (I →₀ S))).mpr
      (Finsupp.isBaseChange_mapRange R S I)

/-- The image of `N.baseChange S` under `Finsupp.baseChangeEquiv R S I` is the `S`-span of the
coordinatewise image of `N`. -/
theorem Finsupp.map_baseChange_eq_span_image {R S I : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (N : Submodule R (I →₀ R)) :
    (N.baseChange S).map (Finsupp.baseChangeEquiv R S I).toLinearMap =
      Submodule.span S (Finsupp.mapRange (algebraMap R S) (map_zero _) '' (N : Set (I →₀ R))) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨x, hx, ?_⟩
    exact ((Finsupp.baseChangeEquiv_tmul R S I 1 x).trans (one_smul S _)).symm
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.subset_span ⟨(1 : S) ⊗ₜ[R] x, Set.mem_image_of_mem _ hx, ?_⟩
    exact (Finsupp.baseChangeEquiv_tmul R S I 1 x).trans (one_smul S _)

/-- Extension of scalars to a nontrivial commutative ring preserves freeness and rank. -/
theorem Module.Free.rank_baseChange_eq {R : Type u} {S : Type v} {F : Type w} [CommRing R]
    [CommRing S] [Algebra R S] [Nontrivial S] [AddCommGroup F] [Module R F] [Module.Free R F] :
    Module.Free S (S ⊗[R] F) ∧
      Module.rank S (S ⊗[R] F) = Cardinal.lift.{v} (Module.rank R F) := by
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  exact ⟨inferInstance, Module.rank_baseChange⟩

/-- Same-universe form of `Module.Free.rank_baseChange_eq`. -/
theorem Module.Free.rank_baseChange_eq' {R : Type u} {S F : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Nontrivial S] [AddCommGroup F] [Module R F] [Module.Free R F] :
    Module.rank S (S ⊗[R] F) = Module.rank R F := by
  simpa using (Module.Free.rank_baseChange_eq (R := R) (S := S) (F := F)).2

/-- Extension of scalars preserves finite generation of modules. -/
theorem Module.Finite.baseChange (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [Module.Finite R M] : Module.Finite S (S ⊗[R] M) :=
  inferInstance

/-- Any `S`-module arising via `IsBaseChange S f` from a finite `R`-module is finite over `S`. -/
theorem Module.Finite.of_isBaseChange {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Module.Finite R M] [AddCommMonoid N]
    [Module R N] [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Module.Finite S N :=
  Module.Finite.equiv hf.equiv

end FreeAndFiniteModules

end ChangeOfRings

/-! ### 4. Projective Modules, Prime Localizations, and Stalk Ranks -/

section ProjectiveAndLocalization

universe u v w

/-- Extension of scalars preserves projectivity, and projectivity descends along faithfully flat
commutative algebra extensions (Raynaud–Gruson / Perry). -/
theorem Module.Projective.baseChange_and_descent (R : Type u) (S : Type v) (M : Type w)
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] :
    (Module.Projective R M → Module.Projective S (S ⊗[R] M)) ∧
      (Module.FaithfullyFlat R S → Module.Projective S (S ⊗[R] M) → Module.Projective R M) :=
  ⟨fun _ ↦ inferInstance, fun _ _ ↦
    PaperLib.Module.Projective.of_faithfullyFlat_tensorProduct R M S⟩

/-- Faithfully flat descent and preservation of projectivity along any adapted map. -/
theorem RingHom.IsAdapted.projective_iff_of_faithfullyFlat {R : Type u} {S : Type v} {M : Type w}
    {N : Type*} [CommRing R] [CommRing S] {φ : R →+* S} (hφ : φ.FaithfullyFlat)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {f : M → N}
    (hf : RingHom.IsAdapted φ f) :
    Module.Projective S N ↔ Module.Projective R M := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.FaithfullyFlat R S := hφ
  let fR : M →ₗ[R] N := { toFun := f, map_add' := hf.map_add, map_smul' := hf.map_smul }
  exact PaperLib.Module.projective_iff_of_isBaseChange_of_faithfullyFlat
    ((RingHom.isAdapted_algebraMap_iff fR).mp hf)

/-- Unique induced ring homomorphism `Localization.AtPrime (𝔮.comap φ) →+* Localization.AtPrime 𝔮`
commuting with `algebraMap`. -/
theorem Localization.existsUnique_localRingHom_comp_algebraMap {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) (𝔮 : Ideal S) [𝔮.IsPrime] :
    ∃! ψ : Localization.AtPrime (𝔮.comap φ) →+* Localization.AtPrime 𝔮,
      ψ.comp (algebraMap R (Localization.AtPrime (𝔮.comap φ))) =
        (algebraMap S (Localization.AtPrime 𝔮)).comp φ := by
  refine ⟨Localization.localRingHom (𝔮.comap φ) 𝔮 φ rfl,
    RingHom.ext fun x ↦ Localization.localRingHom_to_map (𝔮.comap φ) 𝔮 φ rfl x,
    fun ψ hψ ↦ IsLocalization.ringHom_ext (𝔮.comap φ).primeCompl (hψ.trans ?_)⟩
  exact (RingHom.ext fun x ↦ Localization.localRingHom_to_map (𝔮.comap φ) 𝔮 φ rfl x).symm

theorem Localization.eq_localRingHom_iff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (𝔮 : Ideal S) [𝔮.IsPrime]
    (ψ : Localization.AtPrime (𝔮.comap φ) →+* Localization.AtPrime 𝔮) :
    ψ = Localization.localRingHom (𝔮.comap φ) 𝔮 φ rfl ↔
      ψ.comp (algebraMap R (Localization.AtPrime (𝔮.comap φ))) =
        (algebraMap S (Localization.AtPrime 𝔮)).comp φ :=
  ⟨fun h ↦ h ▸ RingHom.ext fun x ↦ Localization.localRingHom_to_map (𝔮.comap φ) 𝔮 φ rfl x,
    fun h ↦ (Localization.existsUnique_localRingHom_comp_algebraMap φ 𝔮).unique h
      (RingHom.ext fun x ↦ Localization.localRingHom_to_map (𝔮.comap φ) 𝔮 φ rfl x)⟩

/-- By Kaplansky's theorem, the localization of any projective `R`-module `M` (of arbitrary,
possibly infinite rank) at any prime ideal `𝔭` is free over `Localization.AtPrime 𝔭`. -/
theorem Module.Projective.free_localizedModule_atPrime {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Projective R M] (𝔭 : Ideal R) [𝔭.IsPrime] :
    Module.Free (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl M) := by
  have : Module.Projective (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl M) :=
    Module.Projective.of_equiv' (LocalizedModule.equivTensorProduct 𝔭.primeCompl M).symm
  exact Module.Projective.free_of_isLocalRing

private noncomputable def localizedModuleBaseChangeEquiv (R S M : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] (𝔮 : PrimeSpectrum S) :
    let 𝔭 := 𝔮.comap (algebraMap R S)
    let _ : Algebra (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.asIdeal) :=
      Localization.AtPrime.algebraOfLiesOver 𝔭.asIdeal 𝔮.asIdeal
    LocalizedModule 𝔮.asIdeal.primeCompl (S ⊗[R] M) ≃ₗ[Localization.AtPrime 𝔮.asIdeal]
      Localization.AtPrime 𝔮.asIdeal ⊗[Localization.AtPrime 𝔭.asIdeal]
        LocalizedModule 𝔭.asIdeal.primeCompl M := by
  intro 𝔭 _
  exact LocalizedModule.equivTensorProduct _ _ ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S _ _ M) ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R _ _ _ M).symm ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
      (LocalizedModule.equivTensorProduct _ M).symm)

/-- For any projective `R`-module `M` (of arbitrary rank) and any `𝔮 : PrimeSpectrum S`, both
prime localizations are free and have equal lifted cardinal `Module.rank`. -/
theorem Module.Projective.free_and_lift_rank_localizedModule_baseChange {R : Type u} {S : Type v}
    {M : Type w} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [Module.Projective R M] (𝔮 : PrimeSpectrum S) :
    let 𝔭 := 𝔮.comap (algebraMap R S)
    Module.Free (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M) ∧
      Module.Free (Localization.AtPrime 𝔮.asIdeal)
        (LocalizedModule 𝔮.asIdeal.primeCompl (S ⊗[R] M)) ∧
      Cardinal.lift.{u}
          (Module.rank (Localization.AtPrime 𝔮.asIdeal)
            (LocalizedModule 𝔮.asIdeal.primeCompl (S ⊗[R] M))) =
        Cardinal.lift.{v}
          (Module.rank (Localization.AtPrime 𝔭.asIdeal)
            (LocalizedModule 𝔭.asIdeal.primeCompl M)) := by
  intro 𝔭
  have hfreeM : Module.Free (Localization.AtPrime 𝔭.asIdeal)
      (LocalizedModule 𝔭.asIdeal.primeCompl M) :=
    Module.Projective.free_localizedModule_atPrime 𝔭.asIdeal
  refine ⟨hfreeM, Module.Projective.free_localizedModule_atPrime 𝔮.asIdeal, ?_⟩
  let _ : Algebra (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver 𝔭.asIdeal 𝔮.asIdeal
  have : Nontrivial (Localization.AtPrime 𝔭.asIdeal) :=
    IsLocalization.AtPrime.nontrivial _ 𝔭.asIdeal
  have : Nontrivial (Localization.AtPrime 𝔮.asIdeal) :=
    IsLocalization.AtPrime.nontrivial _ 𝔮.asIdeal
  have he := LinearEquiv.lift_rank_eq (localizedModuleBaseChangeEquiv R S M 𝔮)
  rw [Module.rank_baseChange] at he
  have hL : Cardinal.lift.{u, max v w}
      (Module.rank (Localization.AtPrime 𝔮.asIdeal)
        (LocalizedModule 𝔮.asIdeal.primeCompl (S ⊗[R] M))) =
      Cardinal.lift.{max (max u v) w, max v w}
        (Module.rank (Localization.AtPrime 𝔮.asIdeal)
          (LocalizedModule 𝔮.asIdeal.primeCompl (S ⊗[R] M))) := by
    rw [← Cardinal.lift_umax.{max v w, u}]
  have hR : Cardinal.lift.{v, max u w}
      (Module.rank (Localization.AtPrime 𝔭.asIdeal)
        (LocalizedModule 𝔭.asIdeal.primeCompl M)) =
      Cardinal.lift.{max v w, max u w}
        (Module.rank (Localization.AtPrime 𝔭.asIdeal)
          (LocalizedModule 𝔭.asIdeal.primeCompl M)) := by
    rw [← Cardinal.lift_umax.{max u w, v}, Cardinal.lift_umax.{max u w, max v w}]
  have hR2 : Cardinal.lift.{max v w, max (max u v) w}
      (Cardinal.lift.{v, max u w}
        (Module.rank (Localization.AtPrime 𝔭.asIdeal)
          (LocalizedModule 𝔭.asIdeal.primeCompl M))) =
      Cardinal.lift.{max v w, max u w}
        (Module.rank (Localization.AtPrime 𝔭.asIdeal)
          (LocalizedModule 𝔭.asIdeal.primeCompl M)) := by
    rw [Cardinal.lift_lift]
  exact hL.trans ((he.trans hR2).trans hR.symm)

/-- Same-ring-universe form of `Module.Projective.free_and_lift_rank_localizedModule_baseChange`. -/
theorem Module.Projective.rank_localizedModule_baseChange {R S : Type u} {M : Type w} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module.Projective R M]
    (𝔮 : PrimeSpectrum S) :
    Module.rank (Localization.AtPrime 𝔮.asIdeal)
        (LocalizedModule 𝔮.asIdeal.primeCompl (S ⊗[R] M)) =
      Module.rank (Localization.AtPrime (𝔮.comap (algebraMap R S)).asIdeal)
        (LocalizedModule (𝔮.comap (algebraMap R S)).asIdeal.primeCompl M) :=
  Cardinal.lift_inj.mp
    (Module.Projective.free_and_lift_rank_localizedModule_baseChange
      (R := R) (S := S) (M := M) 𝔮).2.2

/-- Faithfully flat descent corollary for localized projective freeness and cardinal ranks. -/
theorem Module.Projective.free_and_lift_rank_localizedModule_of_faithfullyFlat {R : Type u}
    {S : Type v} {M : Type w} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup M] [Module R M] [Module.Projective S (S ⊗[R] M)] (𝔮 : PrimeSpectrum S) :
    let 𝔭 := 𝔮.comap (algebraMap R S)
    Module.Projective R M ∧
      Module.Free (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M) ∧
      Module.Free (Localization.AtPrime 𝔮.asIdeal)
        (LocalizedModule 𝔮.asIdeal.primeCompl (S ⊗[R] M)) ∧
      Cardinal.lift.{u}
          (Module.rank (Localization.AtPrime 𝔮.asIdeal)
            (LocalizedModule 𝔮.asIdeal.primeCompl (S ⊗[R] M))) =
        Cardinal.lift.{v}
          (Module.rank (Localization.AtPrime 𝔭.asIdeal)
            (LocalizedModule 𝔭.asIdeal.primeCompl M)) := by
  have : Module.Projective R M :=
    PaperLib.Module.Projective.of_faithfullyFlat_tensorProduct R M S
  exact ⟨this, Module.Projective.free_and_lift_rank_localizedModule_baseChange 𝔮⟩

/-- For any projective `R`-module `M` (without finite-generation assumptions), `Module.rankAtStalk`
is preserved under scalar extension along `algebraMap R S`. -/
theorem Module.Projective.rankAtStalk_baseChange_eq {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module.Projective R M] (𝔮 : PrimeSpectrum S) :
    Module.rankAtStalk (S ⊗[R] M) 𝔮 = Module.rankAtStalk M (𝔮.comap (algebraMap R S)) := by
  let 𝔭 := 𝔮.comap (algebraMap R S)
  have : Module.Free (Localization.AtPrime 𝔭.asIdeal)
      (LocalizedModule 𝔭.asIdeal.primeCompl M) :=
    Module.Projective.free_localizedModule_atPrime 𝔭.asIdeal
  let _ : Algebra (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver 𝔭.asIdeal 𝔮.asIdeal
  have : Nontrivial (Localization.AtPrime 𝔭.asIdeal) :=
    IsLocalization.AtPrime.nontrivial _ 𝔭.asIdeal
  have : Nontrivial (Localization.AtPrime 𝔮.asIdeal) :=
    IsLocalization.AtPrime.nontrivial _ 𝔮.asIdeal
  rw [Module.rankAtStalk, (localizedModuleBaseChangeEquiv R S M 𝔮).finrank_eq]
  exact Module.finrank_baseChange

end ProjectiveAndLocalization

/-! ### 5. Equivalent Characterizations and Pushout Permanence of Faithful Flatness -/

section FaithfullyFlatPermanence

universe u v

/-- Four-way `List.TFAE` characterizing faithful flatness of a flat `R`-algebra `S`. -/
theorem Module.Flat.tfae_faithfullyFlat (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] :
    List.TFAE
      [Module.FaithfullyFlat R S,
       ∀ (M : Type u) [AddCommGroup M] [Module R M], Subsingleton (S ⊗[R] M) → Subsingleton M,
       Function.Surjective (PrimeSpectrum.comap (algebraMap R S)),
       Function.Injective (algebraMap R S) ∧
         ∀ (M : Type u) [AddCommGroup M] [Module R M],
           Function.Injective (TensorProduct.mk R S M 1)] := by
  tfae_have 1 → 4
  | _ =>
    ⟨FaithfulSMul.algebraMap_injective R S, fun M _ _ ↦
      Module.FaithfullyFlat.tensorProduct_mk_injective M⟩
  tfae_have 4 → 2
  | ⟨_, hinj⟩, M, _, _, _ => (hinj M).subsingleton
  tfae_have 2 → 1
  | hrefl =>
    { submodule_ne_top := fun 𝔪 h𝔪 htop ↦ by
        let e : (S ⊗[R] (R ⧸ 𝔪)) ≃ₗ[R] (S ⧸ (𝔪 • (⊤ : Submodule R S))) :=
          TensorProduct.tensorQuotEquivQuotSMul S 𝔪
        have : Subsingleton (S ⧸ (𝔪 • (⊤ : Submodule R S))) := by rw [htop]; infer_instance
        have : Subsingleton (S ⊗[R] (R ⧸ 𝔪)) := e.toEquiv.injective.subsingleton
        have : Subsingleton (R ⧸ 𝔪) := hrefl (R ⧸ 𝔪) this
        exact h𝔪.ne_top ((Submodule.Quotient.subsingleton_iff (p := 𝔪)).mp this) }
  tfae_have 1 → 3
  | _ => PrimeSpectrum.comap_surjective_of_faithfullyFlat
  tfae_have 3 → 1
  | hsurj => Module.FaithfullyFlat.of_comap_surjective hsurj
  tfae_finish

/-- `RingHom` version of `Module.Flat.tfae_faithfullyFlat`. -/
theorem RingHom.Flat.tfae_faithfullyFlat {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : φ.Flat) :
    let _ : Algebra R S := φ.toAlgebra
    List.TFAE
      [φ.FaithfullyFlat,
       ∀ (M : Type u) [AddCommGroup M] [Module R M], Subsingleton (S ⊗[R] M) → Subsingleton M,
       Function.Surjective (PrimeSpectrum.comap φ),
       Function.Injective φ ∧
         ∀ (M : Type u) [AddCommGroup M] [Module R M],
           Function.Injective (TensorProduct.mk R S M 1)] := by
  algebraize [φ]; have : Module.Flat R S := hφ; exact Module.Flat.tfae_faithfullyFlat R S

/-- Pushout preservation of flatness along `S →ₐ[R] S ⊗[R] T` (`s ↦ s ⊗ₜ 1`). -/
theorem Algebra.TensorProduct.includeLeft_flat (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [Module.Flat R T] :
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).toRingHom.Flat := by
  change (algebraMap S (S ⊗[R] T)).Flat; rw [RingHom.flat_algebraMap_iff]; infer_instance

/-- Pushout preservation of faithful flatness along `S →ₐ[R] S ⊗[R] T` (`s ↦ s ⊗ₜ 1`). -/
theorem Algebra.TensorProduct.includeLeft_faithfullyFlat (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [Module.FaithfullyFlat R T] :
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).toRingHom.FaithfullyFlat := by
  change (algebraMap S (S ⊗[R] T)).FaithfullyFlat
  rw [RingHom.faithfullyFlat_algebraMap_iff]; infer_instance

/-- `RingHom.Flat` pushout preservation along `φ : R →+* S` and `ψ : R →+* T`. -/
theorem RingHom.Flat.includeLeft_tensorProduct {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] (φ : R →+* S) {ψ : R →+* T} (hψ : ψ.Flat) :
    let _ : Algebra R S := φ.toAlgebra
    let _ : Algebra R T := ψ.toAlgebra
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).toRingHom.Flat := by
  algebraize [φ, ψ]; have : Module.Flat R T := hψ
  exact Algebra.TensorProduct.includeLeft_flat R S T

/-- `RingHom.FaithfullyFlat` pushout preservation along `φ : R →+* S` and `ψ : R →+* T`. -/
theorem RingHom.FaithfullyFlat.includeLeft_tensorProduct {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] (φ : R →+* S) {ψ : R →+* T} (hψ : ψ.FaithfullyFlat) :
    let _ : Algebra R S := φ.toAlgebra
    let _ : Algebra R T := ψ.toAlgebra
    (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).toRingHom.FaithfullyFlat := by
  algebraize [φ, ψ]; have : Module.FaithfullyFlat R T := hψ
  exact Algebra.TensorProduct.includeLeft_faithfullyFlat R S T

end FaithfullyFlatPermanence

end Papers.arxiv_2112_00327

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Osmond, "On coslices and commas of
   locally finitely presentable categories", arXiv:2104.06537 (v1),
   https://arxiv.org/abs/2104.06537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Filtered
public import Papers.arxiv_2104_06537.CosliceLimits

/-!
# Connected, Filtered, and Coequalizer Colimits in Coslices and Finality

This module formalizes the second half of Section 1 (*Generalities about coslices and comma
categories*, lines 407–516) of Axel Osmond, *On coslices and commas of locally finitely presentable
categories* (`arXiv:2104.06537v1`), under standard Lean axioms on canonical Mathlib categorical
carriers (`CategoryTheory.Under`, `CategoryTheory.WithInitial`, `CategoryTheory.Functor.Final`,
`CategoryTheory.IsConnected`, and `CategoryTheory.IsFiltered`).

## Mathematical overview

1. **Connected, filtered, and coequalizer colimits in coslices**: When `I` is connected, the
   inclusion `WithInitial.incl : I ⥤ WithInitial I` is final (`WithInitialExt.final_incl`), yielding
   the canonical isomorphism chain
   `(colimit F).right ≅ colimit (Under.extendDiagram F)
     ≅ colimit (WithInitial.incl ⋙ Under.extendDiagram F) ≅ colimit (F ⋙ Under.forget A)`
   and preservation of connected colimits, filtered colimits, and coequalizers by `Under.forget A`,
   together with the explicit coequalizer cocone formula in `Under A`.
2. **Finality and filteredness along essentially surjective full functors**: Any essentially
   surjective full functor `F : I ⥤ J` out of a filtered category `I` is final, and its codomain
   `J` inherits filteredness.

## Main declarations

- **Connected, filtered, and coequalizer colimits in coslices**:
  `Papers.arxiv_2104_06537.WithInitialExt.structuredArrowStarEquiv`,
  `Papers.arxiv_2104_06537.WithInitialExt.final_incl`,
  `Papers.arxiv_2104_06537.WithInitialExt.final_incl_iff`,
  `Papers.arxiv_2104_06537.Under.colimitExtendDiagramIsoInclComp`,
  `Papers.arxiv_2104_06537.Under.colimitInclCompExtendDiagramIsoForget`,
  `Papers.arxiv_2104_06537.Under.colimitRightIsoForgetOfIsConnected`,
  `Papers.arxiv_2104_06537.Under.preservesColimitsOfShape_forget_of_final_incl`,
  `Papers.arxiv_2104_06537.Under.hasFilteredColimits`,
  `Papers.arxiv_2104_06537.Under.preservesFilteredColimitsOfSize_forget`,
  `Papers.arxiv_2104_06537.Under.preservesFilteredColimits_forget`,
  `Papers.arxiv_2104_06537.Under.preservesCoequalizers_forget`,
  `Papers.arxiv_2104_06537.Under.coequalizerCocone`,
  `Papers.arxiv_2104_06537.Under.isColimitCoequalizerCocone`,
  `Papers.arxiv_2104_06537.Under.coequalizerRightIso`,
  `Papers.arxiv_2104_06537.Under.preservesColimitsOfShape_map_of_isConnected`,
  `Papers.arxiv_2104_06537.Under.preservesFilteredColimitsOfSize_map`,
  `Papers.arxiv_2104_06537.Under.initialEquiv`,
  `Papers.arxiv_2104_06537.Under.map_initial_comp_initialEquiv_functor`.
- **Finality and filteredness under essentially surjective full functors**:
  `Papers.arxiv_2104_06537.isFiltered_of_isFiltered_of_essSurj_of_full`,
  `Papers.arxiv_2104_06537.final_of_isFiltered_of_essSurj_of_full`,
  `Papers.arxiv_2104_06537.final_and_isFiltered_of_essSurj_of_full`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 1 (`CosliceLFP.tex`, lines 407–516) & Section 2 (lines 1456–1484):
  - Lemma 1.3 (lines 432–442): `WithInitialExt.final_incl`, `WithInitialExt.final_incl_iff`,
    `Under.colimitExtendDiagramIsoInclComp`, `Under.colimitInclCompExtendDiagramIsoForget`,
    `Under.colimitRightIsoForgetOfIsConnected`,
    `Under.preservesColimitsOfShape_forget_of_final_incl`.
  - Corollary 1.4 (lines 458–460): `Under.hasFilteredColimitsOfSize`,
    `Under.hasFilteredColimits`, `Under.preservesFilteredColimitsOfSize_forget`,
    `Under.preservesFilteredColimits_forget`.
  - Corollary 1.5 & Remark on coequalizers (lines 462–479): `Under.hasCoequalizers`,
    `Under.preservesCoequalizers_forget`, `Under.coequalizerCocone`,
    `Under.isColimitCoequalizerCocone`, `Under.coequalizerRightIso`.
  - Lemma 1.6 (lines 483–515):
    `isFiltered_of_isFiltered_of_essSurj_of_full`,
    `final_of_isFiltered_of_essSurj_of_full`,
    `final_and_isFiltered_of_essSurj_of_full`.
  - Proposition 2.15 & initial-coslice transition (lines 1456–1484):
    `Under.preservesColimitsOfShape_map_of_isConnected`,
    `Under.preservesFilteredColimitsOfSize_map`, `Under.initialEquiv`,
    `Under.map_initial_comp_initialEquiv_functor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Connected, filtered, and coequalizer colimits in coslices -/

namespace WithInitialExt

section ConnectedFinality

universe v' u'

variable (I : Type u') [Category.{v'} I]

/-- For any category `I`, the comma category `StructuredArrow WithInitial.star WithInitial.incl`
is canonically equivalent to `I`, because every morphism `i ⟶ j` in `I` commutes uniquely with the
cone arrows `WithInitial.homTo i` and `WithInitial.homTo j` from the adjoined initial vertex. -/
@[simps]
def structuredArrowStarEquiv :
    I ≌ StructuredArrow (WithInitial.star : WithInitial I) WithInitial.incl where
  functor :=
    { obj i := StructuredArrow.mk (WithInitial.homTo i)
      map d := StructuredArrow.homMk d (Subsingleton.elim _ _) }
  inverse := StructuredArrow.proj WithInitial.star WithInitial.incl
  unitIso := Iso.refl (𝟭 I)
  counitIso := NatIso.ofComponents
    (fun x ↦ StructuredArrow.isoMk (Iso.refl x.right) (Subsingleton.elim _ _))
    (fun f ↦ StructuredArrow.hom_ext _ _ (by simp))

/-- When `I` is connected, the full inclusion `WithInitial.incl : I ⥤ WithInitial I` is final. -/
scoped instance final_incl [IsConnected I] : (WithInitial.incl : I ⥤ WithInitial I).Final where
  out
    | .star => isConnected_of_equivalent (WithInitialExt.structuredArrowStarEquiv I)
    | .of i =>
        let u : StructuredArrow (WithInitial.incl.obj i) WithInitial.incl :=
          StructuredArrow.mk (𝟙 (WithInitial.incl.obj i))
        @zigzag_isConnected _ _ ⟨u⟩ fun f g ↦
          Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single
              (show Zag f u from Or.inr
                ⟨StructuredArrow.homMk (WithInitial.down f.hom) (Category.id_comp _)⟩))
            (Relation.ReflTransGen.single
              (show Zag u g from Or.inl
                ⟨StructuredArrow.homMk (WithInitial.down g.hom) (Category.id_comp _)⟩))

/-- The inclusion `WithInitial.incl : I ⥤ WithInitial I` is final if and only if `I` is
connected. -/
theorem final_incl_iff : (WithInitial.incl : I ⥤ WithInitial I).Final ↔ IsConnected I :=
  ⟨fun _ ↦ isConnected_of_equivalent (WithInitialExt.structuredArrowStarEquiv I).symm,
    fun _ ↦ WithInitialExt.final_incl I⟩

end ConnectedFinality

end WithInitialExt

open scoped WithInitialExt

namespace Under

section ConnectedFilteredCoequalizers

universe w' w v u

variable {I : Type w} [Category.{w'} I] {C : Type u} [Category.{v} C]

/-- When `I` is connected and `F ⋙ Under.forget A` has a colimit in `C`, the cone-extended
diagram `Under.extendDiagram F` also has a colimit in `C` by finality of `WithInitial.incl`. -/
scoped instance (priority := 100) hasColimit_extendDiagram_of_isConnected {A : C}
    (F : I ⥤ CategoryTheory.Under A) [IsConnected I]
    [HasColimit (F ⋙ CategoryTheory.Under.forget A)] :
    HasColimit (Under.extendDiagram F) :=
  Functor.Final.hasColimit_of_comp (F := WithInitial.incl) (G := Under.extendDiagram F)

/-- First finality step for connected colimits in `Under A`: when `I` is connected,
`WithInitialExt.final_incl I` identifies `colimit (Under.extendDiagram F)` with
`colimit (WithInitial.incl ⋙ Under.extendDiagram F)`. -/
@[simps!] noncomputable def colimitExtendDiagramIsoInclComp {A : C}
    (F : I ⥤ CategoryTheory.Under A) [IsConnected I]
    [HasColimit (F ⋙ CategoryTheory.Under.forget A)] :
    colimit (Under.extendDiagram F) ≅ colimit (WithInitial.incl ⋙ Under.extendDiagram F) :=
  (Functor.Final.colimitIso WithInitial.incl (Under.extendDiagram F)).symm

/-- Second restriction step for connected colimits in `Under A`: identifying
`colimit (WithInitial.incl ⋙ Under.extendDiagram F)` with `colimit (F ⋙ Under.forget A)`. -/
@[simps!] noncomputable def colimitInclCompExtendDiagramIsoForget {A : C}
    (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (F ⋙ CategoryTheory.Under.forget A)] :
    colimit (WithInitial.incl ⋙ Under.extendDiagram F) ≅
      colimit (F ⋙ CategoryTheory.Under.forget A) :=
  HasColimit.isoOfNatIso (Under.inclCompExtendDiagramIso F)

/-- Complete three-step connected-colimit isomorphism chain in `Under A` deduced from
`WithInitialExt.final_incl`:
`(colimit F).right ≅ colimit (Under.extendDiagram F)
  ≅ colimit (WithInitial.incl ⋙ Under.extendDiagram F) ≅ colimit (F ⋙ Under.forget A)`. -/
@[simps!] noncomputable def colimitRightIsoForgetOfIsConnected {A : C}
    (F : I ⥤ CategoryTheory.Under A) [IsConnected I]
    [HasColimit (F ⋙ CategoryTheory.Under.forget A)] :
    (colimit F).right ≅ colimit (F ⋙ CategoryTheory.Under.forget A) :=
  Under.colimitRightIsoExtendDiagram F ≪≫ Under.colimitExtendDiagramIsoInclComp F ≪≫
    Under.colimitInclCompExtendDiagramIsoForget F

/-- Direct finality proof that `Under.forget A : Under A ⥤ C` preserves all colimits of connected
shape `I`, transferring any colimit cocone `c` of `F : I ⥤ Under A` across
`WithInitial.isColimitEquiv` and `Functor.Final.isColimitWhiskerEquiv WithInitial.incl`. -/
theorem preservesColimitsOfShape_forget_of_final_incl [IsConnected I] (A : C) :
    PreservesColimitsOfShape I (CategoryTheory.Under.forget A) where
  preservesColimit := { preserves {c} hc := ⟨(Functor.Final.isColimitWhiskerEquiv WithInitial.incl
    (WithInitial.coconeEquiv.functor.obj c)).symm (WithInitial.isColimitEquiv.symm hc)⟩ }

/-- If `C` has filtered colimits of size `(w', w)`, then so does every coslice `Under A`. -/
scoped instance hasFilteredColimitsOfSize [HasFilteredColimitsOfSize.{w', w} C] (A : C) :
    HasFilteredColimitsOfSize.{w', w} (CategoryTheory.Under A) where
  HasColimitsOfShape J _ _ := have := IsFiltered.isConnected J; inferInstance

/-- Specialization to default hom-universe filtered colimits: if `C` has filtered colimits, then
so does `Under A`. -/
theorem hasFilteredColimits [HasFilteredColimits C] (A : C) :
    HasFilteredColimits (CategoryTheory.Under A) :=
  Under.hasFilteredColimitsOfSize A

/-- The codomain functor `Under.forget A : Under A ⥤ C` preserves filtered colimits of any size
`(w', w)`. -/
theorem preservesFilteredColimitsOfSize_forget (A : C) :
    PreservesFilteredColimitsOfSize.{w', w} (CategoryTheory.Under.forget A) where
  preserves_filtered_colimits J _ _ :=
    have := IsFiltered.isConnected J
    Under.preservesColimitsOfShape_forget_of_final_incl A

/-- Specialization to default hom-universe filtered colimits: `Under.forget A : Under A ⥤ C`
preserves filtered colimits. -/
theorem preservesFilteredColimits_forget (A : C) :
    PreservesFilteredColimits (CategoryTheory.Under.forget A) :=
  Under.preservesFilteredColimitsOfSize_forget A

/-- If `C` has coequalizers, then so does every coslice `Under A`. -/
scoped instance hasCoequalizers [HasCoequalizers C] (A : C) :
    HasCoequalizers (CategoryTheory.Under A) :=
  inferInstance

/-- The codomain functor `Under.forget A : Under A ⥤ C` preserves coequalizers without assuming
`C` has coequalizers. -/
theorem preservesCoequalizers_forget (A : C) :
    PreservesColimitsOfShape WalkingParallelPair (CategoryTheory.Under.forget A) :=
  Under.preservesColimitsOfShape_forget_of_final_incl A

/-- Explicit coequalizer cofork for parallel morphisms `g g' : f₁ ⟶ f₂` in `Under A` whose
underlying morphisms `g.right g'.right : f₁.right ⟶ f₂.right` admit a coequalizer in `C`, with
vertex `f₂.hom ≫ coequalizer.π g.right g'.right : A ⟶ coequalizer g.right g'.right`. -/
@[simps!]
noncomputable def coequalizerCocone {A : C} {f₁ f₂ : CategoryTheory.Under A}
    (g g' : f₁ ⟶ f₂) [HasCoequalizer g.right g'.right] : Cofork g g' :=
  Cofork.ofπ
    (P := CategoryTheory.Under.mk (f₂.hom ≫ coequalizer.π g.right g'.right))
    (CategoryTheory.Under.homMk (coequalizer.π g.right g'.right) rfl)
    (CategoryTheory.Under.UnderMorphism.ext (coequalizer.condition g.right g'.right))

/-- Definitional formula for the vertex of `Under.coequalizerCocone`. -/
theorem coequalizerCocone_pt_def {A : C} {f₁ f₂ : CategoryTheory.Under A} (g g' : f₁ ⟶ f₂)
    [HasCoequalizer g.right g'.right] :
    (Under.coequalizerCocone g g').pt =
      CategoryTheory.Under.mk (f₂.hom ≫ coequalizer.π g.right g'.right) := rfl

/-- `Under.coequalizerCocone g g'` is a colimit cofork (coequalizer) of `g` and `g'` in
`Under A`. -/
noncomputable def isColimitCoequalizerCocone {A : C} {f₁ f₂ : CategoryTheory.Under A}
    (g g' : f₁ ⟶ f₂) [HasCoequalizer g.right g'.right] :
    IsColimit (Under.coequalizerCocone g g') :=
  Cofork.IsColimit.mk _
    (fun s ↦ CategoryTheory.Under.homMk
      (U := CategoryTheory.Under.mk (f₂.hom ≫ coequalizer.π g.right g'.right)) (V := s.pt)
      (coequalizer.desc s.π.right congr($(s.condition).right))
      (by dsimp; rw [Category.assoc, coequalizer.π_desc, CategoryTheory.Under.w]))
    (fun s ↦ CategoryTheory.Under.UnderMorphism.ext (coequalizer.π_desc _ _))
    (fun s m hm ↦ CategoryTheory.Under.UnderMorphism.ext <| coequalizer.hom_ext <|
      congr($(hm).right).trans (coequalizer.π_desc _ _).symm)

/-- Whenever `g.right` and `g'.right` have a coequalizer in `C`, `g` and `g'` have a coequalizer in
`Under A`. -/
scoped instance (priority := 100) hasCoequalizer_of_hasCoequalizer_right {A : C}
    {f₁ f₂ : CategoryTheory.Under A} (g g' : f₁ ⟶ f₂) [HasCoequalizer g.right g'.right] :
    HasCoequalizer g g' :=
  ⟨⟨Under.coequalizerCocone g g', Under.isColimitCoequalizerCocone g g'⟩⟩

/-- The codomain of `coequalizer g g'` in `Under A` is canonically isomorphic to
`coequalizer g.right g'.right` in `C`. -/
@[simps!]
noncomputable def coequalizerRightIso {A : C} {f₁ f₂ : CategoryTheory.Under A}
    (g g' : f₁ ⟶ f₂) [HasCoequalizer g.right g'.right] :
    (coequalizer g g').right ≅ coequalizer g.right g'.right :=
  (CategoryTheory.Under.forget A).mapIso
    (colimit.isoColimitCocone ⟨Under.coequalizerCocone g g', Under.isColimitCoequalizerCocone g g'⟩)

/-- Precomposition `Under.map f : Under B₂ ⥤ Under B₁` preserves colimits of any connected shape
`I`, because `Under.map f ⋙ Under.forget B₁ = Under.forget B₂` preserves `I`-colimits and
`Under.forget B₁` creates (hence reflects) `I`-colimits. -/
noncomputable scoped instance preservesColimitsOfShape_map_of_isConnected [IsConnected I]
    {B₁ B₂ : C} (f : B₁ ⟶ B₂) : PreservesColimitsOfShape I (CategoryTheory.Under.map f) := by
  have : PreservesColimitsOfShape I
      (CategoryTheory.Under.map f ⋙ CategoryTheory.Under.forget B₁) :=
    inferInstanceAs (PreservesColimitsOfShape I (CategoryTheory.Under.forget B₂))
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (CategoryTheory.Under.map f) (CategoryTheory.Under.forget B₁)

/-- `Under.map f : Under B₂ ⥤ Under B₁` preserves filtered colimits of any size `(w', w)`. -/
theorem preservesFilteredColimitsOfSize_map {B₁ B₂ : C} (f : B₁ ⟶ B₂) :
    PreservesFilteredColimitsOfSize.{w', w} (CategoryTheory.Under.map f) where
  preserves_filtered_colimits J _ _ := by have := IsFiltered.isConnected J; infer_instance

/-- Canonical equivalence `Under (⊥_ C) ≌ C` between the coslice under an initial object and `C`
itself, with forward functor `Under.forget (⊥_ C)`. -/
noncomputable def initialEquiv [HasInitial C] : CategoryTheory.Under (⊥_ C) ≌ C :=
  CategoryTheory.Under.equivalenceOfIsInitial initialIsInitial

/-- Definitional expansion of `Under.initialEquiv`. -/
theorem initialEquiv_def [HasInitial C] :
    (Under.initialEquiv (C := C)) =
      CategoryTheory.Under.equivalenceOfIsInitial initialIsInitial := rfl

@[simp, grind =] theorem initialEquiv_functor [HasInitial C] :
    (Under.initialEquiv (C := C)).functor = CategoryTheory.Under.forget (⊥_ C) := rfl
@[simp, grind =] theorem initialEquiv_inverse_obj [HasInitial C] (X : C) :
    (Under.initialEquiv (C := C)).inverse.obj X = CategoryTheory.Under.mk (initial.to X) := rfl
@[simp, grind =] theorem initialEquiv_inverse_map [HasInitial C] {X₁ X₂ : C} (g : X₁ ⟶ X₂) :
    ((Under.initialEquiv (C := C)).inverse.map g).right = g := rfl

/-- Strict intertwining `Under.map (initial.to B) ⋙ Under.initialEquiv.functor = Under.forget B`,
exhibiting `Under.forget B` as the transition functor along `initial.to B`. -/
@[grind =] theorem map_initial_comp_initialEquiv_functor [HasInitial C] (B : C) :
    CategoryTheory.Under.map (initial.to B) ⋙ (Under.initialEquiv (C := C)).functor =
      CategoryTheory.Under.forget B :=
  rfl

end ConnectedFilteredCoequalizers

end Under

/-! ### 2. Finality and filteredness under essentially surjective full functors -/

section EssSurjFullFiltered

universe v₁ v₂ u₁ u₂

variable {I : Type u₁} [Category.{v₁} I] {J : Type u₂} [Category.{v₂} J]

/-- If `F : I ⥤ J` is essentially surjective and full and `I` is filtered, then `J` is also
filtered. -/
theorem isFiltered_of_isFiltered_of_essSurj_of_full (F : I ⥤ J) [IsFiltered I] [F.EssSurj]
    [F.Full] : IsFiltered J := by
  have : Nonempty J := ⟨F.obj IsFiltered.nonempty.some⟩
  have : IsFilteredOrEmpty J :=
    { cocone_objs j₁ j₂ := ⟨F.obj (IsFiltered.max (F.objPreimage j₁) (F.objPreimage j₂)),
        (F.objObjPreimageIso j₁).inv ≫ F.map (IsFiltered.leftToMax _ _),
        (F.objObjPreimageIso j₂).inv ≫ F.map (IsFiltered.rightToMax _ _), trivial⟩
      cocone_maps {j₁ j₂} f g := by
        let w₁ := F.objObjPreimageIso j₁; let w₂ := F.objObjPreimageIso j₂
        let f' := F.preimage (w₁.hom ≫ f ≫ w₂.inv); let g' := F.preimage (w₁.hom ≫ g ≫ w₂.inv)
        refine ⟨F.obj (IsFiltered.coeq f' g'), w₂.inv ≫ F.map (IsFiltered.coeqHom f' g'), ?_⟩
        apply (Iso.cancel_iso_hom_left w₁ _ _).mp
        have hfg : F.map f' ≫ F.map (IsFiltered.coeqHom f' g') =
            F.map g' ≫ F.map (IsFiltered.coeqHom f' g') := by
          rw [← F.map_comp, IsFiltered.coeq_condition, F.map_comp]
        simpa [f', g', Category.assoc] using hfg }
  exact IsFiltered.mk

/-- If `F : I ⥤ J` is essentially surjective and full and `I` is filtered, then `F` is final. -/
theorem final_of_isFiltered_of_essSurj_of_full (F : I ⥤ J) [IsFiltered I] [F.EssSurj]
    [F.Full] : F.Final :=
  Functor.final_of_exists_of_isFiltered F
    (fun j ↦ ⟨F.objPreimage j, ⟨(F.objObjPreimageIso j).inv⟩⟩) fun {j _} s s' ↦ by
      let w := F.objObjPreimageIso j
      let e₁ := F.preimage (w.hom ≫ s); let e₂ := F.preimage (w.hom ≫ s')
      refine ⟨IsFiltered.coeq e₁ e₂, IsFiltered.coeqHom e₁ e₂, ?_⟩
      apply (Iso.cancel_iso_hom_left w _ _).mp
      have he : F.map e₁ ≫ F.map (IsFiltered.coeqHom e₁ e₂) =
          F.map e₂ ≫ F.map (IsFiltered.coeqHom e₁ e₂) := by
        rw [← F.map_comp, IsFiltered.coeq_condition, F.map_comp]
      simpa [e₁, e₂, Category.assoc] using he

/-- Combined statement: any essentially surjective full functor `F : I ⥤ J` out of a filtered
category `I` is final, and its codomain `J` is filtered. -/
theorem final_and_isFiltered_of_essSurj_of_full (F : I ⥤ J) [IsFiltered I] [F.EssSurj]
    [F.Full] : F.Final ∧ IsFiltered J :=
  ⟨final_of_isFiltered_of_essSurj_of_full F,
    isFiltered_of_isFiltered_of_essSurj_of_full F⟩

end EssSurjFullFiltered

end Papers.arxiv_2104_06537

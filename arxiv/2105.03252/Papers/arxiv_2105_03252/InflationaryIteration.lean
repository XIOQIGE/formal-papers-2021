module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Pitts, S. C. Steenkamp,
   "Constructing Initial Algebras Using Inflationary Iteration", arXiv:2105.03252,
   https://arxiv.org/abs/2105.03252, DOI: https://doi.org/10.4204/EPTCS.372.7. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Papers.arxiv_2105_03252.Size

/-!
# Inflationary Iteration and Initial Algebras

This module formalizes Sections 3 (second half) and 5 of Andrew M. Pitts and S. C. Steenkamp,
*"Constructing Initial Algebras Using Inflationary Iteration"* (`arXiv:2105.03252`):

- Section 3 (``, ``, ``):
  the constructive specification `IsInflationaryIteration` of an inflationary iteration
  `D_i = colim_{j < i} F(D_j)` over a size `κ`, existence and uniqueness via well-founded
  induction and recursion (`IsInflationaryIteration.unique`, `inflIter`,
  `isInflationaryIteration_inflIter`), and the colimit injection identities (`inflIterIncl`,
  `inflIter_map_comp_incl`, `incl_comp_map`, `inflIter_hom_ext`).
- Section 3 (``, ``): the constructive initial-algebra
  theorem (`inflIterAlgebra`, `isInitial_inflIterAlgebra`) and existence of free `F`-algebras
  left adjoint to `Endofunctor.Algebra.forget F` (`freeAlgebraFunctor`, `freeAlgebraAdjunction`).
- Section 5: dualization to `Cᵒᵖ`, constructing the deflationary iteration `deflIter` and proving
  that its limit carries a terminal `F`-coalgebra (`deflIterCoalgebra`,
  `isTerminal_deflIterCoalgebra`).

## Main declarations

- `SemiDiagram.restrict`, `SemiDiagram.restrictSub`, `SemiDiagram.mapFunctor`,
  `IsInflationaryIterationUpTo`, `IsInflationaryIteration`, `IsInflationaryIterationUpTo.unique`,
  `IsInflationaryIteration.unique`, `inflIterUpTo`, `inflIter`,
  `isInflationaryIteration_inflIter`: inflationary iteration over a size.
- `inflIterIncl`, `inflIter_map_comp_incl`, `incl_comp_map`, `inflIter_hom_ext`: colimit
  cocone injections and joint epimorphicity.
- `inflIterColimit`, `inflIterAlgStr`, `inflIterAlgebra`, `IsUpToAlgHom`,
  `isInitial_inflIterAlgebra`: constructive initial `F`-algebra theorem.
- `freeAlgebraFunctor`, `freeAlgebraAdjunction`: free `F`-algebras via `Y ↦ F(Y) ⨿ X`.
- `deflIter`, `deflIterLimit`, `deflIterCoalgebra`, `isTerminal_deflIterCoalgebra`: dual final
  `F`-coalgebra via `Cᵒᵖ`.

## Source correspondence

- `content.tex`:
  - ``, ``: `SemiDiagram.restrict`,
    `IsInflationaryIterationUpTo`, `IsInflationaryIteration`.
  - ``, ``: `IsInflationaryIterationUpTo.unique`,
    `IsInflationaryIteration.unique`, `inflIterUpTo`, `inflIter`,
    `isInflationaryIteration_inflIter`.
  - ``, ``, ``:
    `inflIterIncl`, `inflIter_map_comp_incl`, `incl_comp_map`, `inflIter_hom_ext`.
  - ``, ``, ``:
    `inflIterColimit`, `inflIterAlgStr`, `inflIterAlgebra`, `IsUpToAlgHom`,
    `isInitial_inflIterAlgebra`.
  - ``: `freeAlgebraFunctor`, `freeAlgebraAdjunction`.
  - Section 5 (`content.tex:1076-1083`): `deflIter`, `deflIterLimit`, `deflIterCoalgebra`,
    `isTerminal_deflIterCoalgebra`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2105_03252

open CategoryTheory CategoryTheory.Limits

section InflationaryIteration

variable {C : Type v} [Category.{w} C]

/-- Restrict a `κ`-indexed semi-diagram `D` to the subsize `Subsize κ i = { j : κ // j < i }`
(``). -/
def SemiDiagram.restrict {κ : Size.{u}} (D : SemiDiagram κ C) (i : κ) :
    SemiDiagram (Subsize κ i) C where
  obj j := D.obj j.1
  map hkj := D.map hkj
  map_comp hlk hkj hlj := D.map_comp hlk hkj hlj

/-- Restrict a `(Subsize κ i)`-indexed semi-diagram to `Subsize κ j` for `j < i`. -/
def SemiDiagram.restrictSub {κ : Size.{u}} {i : κ} (D : SemiDiagram (Subsize κ i) C)
    {j : κ} (hji : j < i) : SemiDiagram (Subsize κ j) C where
  obj k := D.obj ⟨k.1, κ.lt_trans k.2 hji⟩
  map hlk := D.map hlk
  map_comp hlk hkm hlm := D.map_comp hlk hkm hlm

/-- Post-compose a semi-diagram `D` with a functor `F`. -/
def SemiDiagram.mapFunctor {ι : Type*} [LT ι] {D' : Type*} [Category D']
    (D : SemiDiagram ι C) (F : C ⥤ D') : SemiDiagram ι D' where
  obj i := F.obj (D.obj i)
  map hji := F.map (D.map hji)
  map_comp hkj hji hki := by rw [← F.map_comp, D.map_comp]

lemma restrictSub_mapFunctor_toFunctor {κ : Size.{u}} {i j : κ} (hji : j < i)
    (D : SemiDiagram (Subsize κ i) C) (F : C ⥤ C) :
    ((D.restrictSub hji).mapFunctor F).toFunctor =
      Subsize.transInclusionFunctor hji ⋙ (D.mapFunctor F).toFunctor := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun k₁ k₂ f ↦ ?_
  classical
  obtain ⟨⟨k₁, hk₁⟩⟩ := k₁; obtain ⟨⟨k₂, hk₂⟩⟩ := k₂
  by_cases h12 : k₁ = k₂
  · subst h12; have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf
    simp only [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, eqToHom_refl, Category.comp_id]
    rfl
  · have hlt : (⟨k₁, hk₁⟩ : Subsize κ j) < ⟨k₂, hk₂⟩ :=
      f.down.down.resolve_left fun heq ↦ h12 (congrArg Subtype.val heq)
    have hf : f = SizeCat.homOfLt hlt := Subsingleton.elim _ _
    have hmap : (Subsize.transInclusionFunctor hji).map (SizeCat.homOfLt hlt) =
        SizeCat.homOfLt (κ := Subsize κ i) (i := ⟨k₁, κ.lt_trans hk₁ hji⟩)
          (j := ⟨k₂, κ.lt_trans hk₂ hji⟩) hlt := Subsingleton.elim _ _
    subst hf
    erw [Functor.comp_map, hmap, SemiDiagram.toFunctor_map_homOfLt,
      SemiDiagram.toFunctor_map_homOfLt, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl

lemma restrict_mapFunctor_toFunctor {κ : Size.{u}} {i j : κ} (hji : j < i)
    (D : SemiDiagram κ C) (F : C ⥤ C) :
    ((D.restrict j).mapFunctor F).toFunctor =
      Subsize.transInclusionFunctor hji ⋙ ((D.restrict i).mapFunctor F).toFunctor :=
  restrictSub_mapFunctor_toFunctor hji (D.restrict i) F

section DefAndUniqueness

variable [HasColimitsOfSize.{u, u} C]

/-- Specification of an inflationary iteration of `F` up to `i : κ` (``). -/
structure IsInflationaryIterationUpTo {κ : Size.{u}} (F : C ⥤ C) (i : κ)
    (D : SemiDiagram (Subsize κ i) C) : Prop where
  /-- Each object `D_j` (`j < i`) is the colimit of `F ∘ D|_j`. -/
  obj_eq : ∀ j : Subsize κ i, D.obj j = colimit ((D.restrictSub j.2).mapFunctor F).toFunctor
  /-- Each transition morphism `D_{k,j}` (`k < j < i`) is the canonical colimit map. -/
  map_eq : ∀ {k j : Subsize κ i} (hkj : k < j),
    D.map hkj =
      eqToHom (obj_eq k) ≫
        eqToHom (congrArg (fun G : SizeCat (Subsize κ k.1) ⥤ C ↦ colimit G)
          (restrictSub_mapFunctor_toFunctor hkj (D.restrictSub j.2) F)) ≫
        subcolimMap ((D.restrictSub j.2).mapFunctor F).toFunctor hkj ≫
        eqToHom (obj_eq j).symm

/-- Specification of an inflationary iteration of `F` over a size `κ`
(``, ``). -/
structure IsInflationaryIteration {κ : Size.{u}} (F : C ⥤ C) (D : SemiDiagram κ C) : Prop where
  /-- Each object `D_i` is the colimit of `F ∘ D|_i`. -/
  obj_eq : ∀ i : κ, D.obj i = colimit ((D.restrict i).mapFunctor F).toFunctor
  /-- Each transition morphism `D_{j,i}` (`j < i`) is the canonical colimit map. -/
  map_eq : ∀ {j i : κ} (hji : j < i),
    D.map hji =
      eqToHom (obj_eq j) ≫
        eqToHom (congrArg (fun G : SizeCat (Subsize κ j) ⥤ C ↦ colimit G)
          (restrict_mapFunctor_toFunctor hji D F)) ≫
        subcolimMap ((D.restrict i).mapFunctor F).toFunctor hji ≫
        eqToHom (obj_eq i).symm

/-- Restricting an up-to-`i` inflationary iteration to `j < i` gives an up-to-`j` inflationary
iteration. -/
theorem IsInflationaryIterationUpTo.restrictSub {κ : Size.{u}} {F : C ⥤ C} {i : κ}
    {D : SemiDiagram (Subsize κ i) C} (h : IsInflationaryIterationUpTo F i D)
    {j : κ} (hji : j < i) :
    IsInflationaryIterationUpTo F j (D.restrictSub hji) where
  obj_eq k := h.obj_eq ⟨k.1, κ.lt_trans k.2 hji⟩
  map_eq hlk := h.map_eq (k := ⟨_, _⟩) (j := ⟨_, _⟩) hlk

/-- Restricting an inflationary iteration on `κ` to `i : κ` gives an up-to-`i` inflationary
iteration. -/
theorem IsInflationaryIteration.restrict {κ : Size.{u}} {F : C ⥤ C} {D : SemiDiagram κ C}
    (h : IsInflationaryIteration F D) (i : κ) :
    IsInflationaryIterationUpTo F i (D.restrict i) where
  obj_eq j := h.obj_eq j.1
  map_eq hkj := h.map_eq hkj

omit [HasColimitsOfSize.{u, u} C] in
lemma semiDiagram_ext {J : Type u} [LT J] {D₁ D₂ : SemiDiagram J C}
    (hobj : ∀ j, D₁.obj j = D₂.obj j)
    (hmap : ∀ {j i : J} (hji : j < i),
      D₁.map hji ≫ eqToHom (hobj i) = eqToHom (hobj j) ≫ D₂.map hji) :
    D₁ = D₂ := by
  rcases D₁ with ⟨obj₁, map₁, comp₁⟩
  rcases D₂ with ⟨obj₂, map₂, comp₂⟩
  obtain rfl : obj₁ = obj₂ := funext hobj
  congr 1
  funext j i hji
  have hm := hmap hji
  dsimp at hm
  simpa using hm

lemma inflIter_map_congr {κ : Size.{u}} {F : C ⥤ C} {i : κ}
    {E₁ E₂ : SemiDiagram (Subsize κ i) C} (hE : E₁ = E₂) {j : κ} (hji : j < i)
    {a b : C}
    (p₁ : a = colimit (Subsize.transInclusionFunctor hji ⋙ (E₁.mapFunctor F).toFunctor))
    (q₁ : colimit (E₁.mapFunctor F).toFunctor = b)
    (p₂ : a = colimit (Subsize.transInclusionFunctor hji ⋙ (E₂.mapFunctor F).toFunctor))
    (q₂ : colimit (E₂.mapFunctor F).toFunctor = b) :
    eqToHom p₁ ≫ subcolimMap (E₁.mapFunctor F).toFunctor hji ≫ eqToHom q₁ =
    eqToHom p₂ ≫ subcolimMap (E₂.mapFunctor F).toFunctor hji ≫ eqToHom q₂ := by
  subst hE; rfl

lemma inflIter_map_congr₂ {κ : Size.{u}} {F : C ⥤ C} {i : κ}
    {E₁ E₂ : SemiDiagram (Subsize κ i) C} (hE : E₁ = E₂) {j : κ} (hji : j < i)
    {a b c : C}
    (p₁ : a = colimit (Subsize.transInclusionFunctor hji ⋙ (E₁.mapFunctor F).toFunctor))
    (q₁ : colimit (E₁.mapFunctor F).toFunctor = c)
    (p₂ : a = b)
    (p₃ : b = colimit (Subsize.transInclusionFunctor hji ⋙ (E₂.mapFunctor F).toFunctor))
    (q₂ : colimit (E₂.mapFunctor F).toFunctor = c) :
    eqToHom p₁ ≫ subcolimMap (E₁.mapFunctor F).toFunctor hji ≫ eqToHom q₁ =
    eqToHom p₂ ≫ eqToHom p₃ ≫ subcolimMap (E₂.mapFunctor F).toFunctor hji ≫ eqToHom q₂ := by
  subst hE; subst p₂; simp

lemma eqToHom_comp_subcolimMap_congr {κ : Size.{u}} {j : κ}
    {F : C ⥤ C} {E₁ E₂ : SemiDiagram (Subsize κ j) C} (hE : E₁ = E₂) {k : κ} (hkj : k < j)
    {a b : C}
    (h₁ : a = colimit (Subsize.transInclusionFunctor hkj ⋙ (E₁.mapFunctor F).toFunctor))
    (p : a = b)
    (h₂ : b = colimit (Subsize.transInclusionFunctor hkj ⋙ (E₂.mapFunctor F).toFunctor))
    (q : colimit (E₂.mapFunctor F).toFunctor = colimit (E₁.mapFunctor F).toFunctor) :
    eqToHom h₁ ≫ subcolimMap (E₁.mapFunctor F).toFunctor hkj =
      eqToHom p ≫ eqToHom h₂ ≫ subcolimMap (E₂.mapFunctor F).toFunctor hkj ≫ eqToHom q := by
  subst hE; subst p; simp

lemma subcolimMap_comp_eqToHom {κ : Size.{u}} {k : κ}
    {F₁ F₂ : SizeCat (Subsize κ k) ⥤ C} (hF : F₁ = F₂) {l : κ} (hlk : l < k) :
    subcolimMap F₁ hlk ≫ eqToHom (congrArg (fun G : SizeCat (Subsize κ k) ⥤ C ↦ colimit G) hF) =
      eqToHom (congrArg (fun G : SizeCat (Subsize κ k) ⥤ C ↦
        colimit (Subsize.transInclusionFunctor hlk ⋙ G)) hF) ≫ subcolimMap F₂ hlk := by
  subst hF; simp

private lemma subcolimMap_comp_congr {κ : Size.{u}} {i : κ}
    (G : SizeCat (Subsize κ i) ⥤ C) {k j : κ} (hkj : k < j) (hji : j < i)
    {a : C} (h1 : a = colimit (Subsize.transInclusionFunctor hkj ⋙
      Subsize.transInclusionFunctor hji ⋙ G))
    (h2 : a = colimit (Subsize.transInclusionFunctor (κ.lt_trans hkj hji) ⋙ G)) :
    eqToHom h1 ≫ subcolimMap (Subsize.transInclusionFunctor hji ⋙ G) hkj ≫
      subcolimMap G hji =
    eqToHom h2 ≫ subcolimMap G (κ.lt_trans hkj hji) := by
  rw [subcolimMap_comp G hkj hji]; rfl

/-- Any two inflationary iterations of `F` up to `i : κ` are equal (``). -/
theorem IsInflationaryIterationUpTo.unique {κ : Size.{u}} {F : C ⥤ C} {i : κ}
    {D₁ D₂ : SemiDiagram (Subsize κ i) C}
    (h₁ : IsInflationaryIterationUpTo F i D₁) (h₂ : IsInflationaryIterationUpTo F i D₂) :
    D₁ = D₂ := by
  induction i using κ.wellFounded.induction with
  | h i ih =>
    have hsub : ∀ j : Subsize κ i, D₁.restrictSub j.2 = D₂.restrictSub j.2 := fun j ↦
      ih j.1 j.2 (h₁.restrictSub j.2) (h₂.restrictSub j.2)
    refine semiDiagram_ext (fun j ↦ by rw [h₁.obj_eq j, h₂.obj_eq j, hsub j]) fun {k j} hkj ↦ ?_
    rw [h₁.map_eq hkj, h₂.map_eq hkj]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    exact inflIter_map_congr (hsub j) hkj _ _ _ _

/-- Any two inflationary iterations of `F` over `κ` are equal (``). -/
theorem IsInflationaryIteration.unique {κ : Size.{u}} {F : C ⥤ C}
    {D₁ D₂ : SemiDiagram κ C}
    (h₁ : IsInflationaryIteration F D₁) (h₂ : IsInflationaryIteration F D₂) :
    D₁ = D₂ := by
  have hres : ∀ i : κ, D₁.restrict i = D₂.restrict i := fun i ↦
    (h₁.restrict i).unique (h₂.restrict i)
  refine semiDiagram_ext (fun i ↦ by rw [h₁.obj_eq i, h₂.obj_eq i, hres i]) fun {j i} hji ↦ ?_
  rw [h₁.map_eq hji, h₂.map_eq hji]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact inflIter_map_congr (hres i) hji _ _ _ _

/-- Dependent pair pairing each up-to-`i` inflationary iteration with its specification. -/
noncomputable def inflIterUpToPair (κ : Size.{u}) (F : C ⥤ C) :
    ∀ i : κ, { D : SemiDiagram (Subsize κ i) C // IsInflationaryIterationUpTo F i D } :=
  κ.wfRec (fun i ↦ { D : SemiDiagram (Subsize κ i) C // IsInflationaryIterationUpTo F i D })
    fun i prev ↦ by
      have hcoh : ∀ {k j : Subsize κ i} (hkj : k < j),
          (prev k.1 k.2).1 = (prev j.1 j.2).1.restrictSub hkj := fun {k j} hkj ↦
        (prev k.1 k.2).2.unique ((prev j.1 j.2).2.restrictSub hkj)
      have hF : ∀ {k j : Subsize κ i} (hkj : k < j),
          ((prev k.1 k.2).1.mapFunctor F).toFunctor =
            Subsize.transInclusionFunctor hkj ⋙ ((prev j.1 j.2).1.mapFunctor F).toFunctor :=
        fun {k j} hkj ↦ by
          rw [hcoh hkj]; exact restrictSub_mapFunctor_toFunctor hkj (prev j.1 j.2).1 F
      let D : SemiDiagram (Subsize κ i) C :=
        { obj := fun j ↦ colimit ((prev j.1 j.2).1.mapFunctor F).toFunctor
          map := fun {k j} hkj ↦
            eqToHom (congrArg (fun G : SizeCat (Subsize κ k.1) ⥤ C ↦ colimit G) (hF hkj)) ≫
              subcolimMap ((prev j.1 j.2).1.mapFunctor F).toFunctor hkj
          map_comp := fun {l k j} hlk hkj hlj ↦ by
            rw [Category.assoc, ← Category.assoc (subcolimMap _ hlk),
              subcolimMap_comp_eqToHom (hF hkj) hlk, ← Category.assoc (eqToHom _),
              eqToHom_trans_assoc, Category.assoc]
            exact subcolimMap_comp_congr ((prev j.1 j.2).1.mapFunctor F).toFunctor hlk hkj _ _ }
      have hres : ∀ j : Subsize κ i, D.restrictSub j.2 = (prev j.1 j.2).1 := by
        intro j
        refine semiDiagram_ext (fun k ↦ ?_) fun {l k} hlk ↦ ?_
        · dsimp only [D, SemiDiagram.restrictSub]
          rw [(prev j.1 j.2).2.obj_eq k]
          exact congrArg
            (fun E : SemiDiagram (Subsize κ k.1) C ↦ colimit (E.mapFunctor F).toFunctor)
            (hcoh (k := ⟨k.1, κ.lt_trans k.2 j.2⟩) (j := j) k.2)
        · dsimp only [D, SemiDiagram.restrictSub]
          rw [(prev j.1 j.2).2.map_eq hlk]
          simp only [Category.assoc, eqToHom_trans_assoc]
          exact inflIter_map_congr₂ (F := F)
            (hcoh (k := ⟨k.1, κ.lt_trans k.2 j.2⟩) (j := j) k.2) hlk _ _ _ _ _
      refine ⟨D, ⟨fun j ↦ ?_, fun {k j} hkj ↦ ?_⟩⟩
      · exact congrArg (fun E : SemiDiagram (Subsize κ j.1) C ↦
          colimit (E.mapFunctor F).toFunctor) (hres j).symm
      · change eqToHom _ ≫ subcolimMap ((prev j.1 j.2).1.mapFunctor F).toFunctor hkj = _
        exact eqToHom_comp_subcolimMap_congr (F := F) (hres j).symm hkj _ _ _ _

/-- The canonical up-to-`i` inflationary iteration of `F` constructed by well-founded recursion
over `κ` (``). -/
noncomputable def inflIterUpTo (κ : Size.{u}) (F : C ⥤ C) (i : κ) :
    SemiDiagram (Subsize κ i) C :=
  (inflIterUpToPair κ F i).1

/-- Proof that `inflIterUpTo κ F i` is an inflationary iteration up to `i`. -/
theorem isInflationaryIterationUpTo_inflIterUpTo (κ : Size.{u}) (F : C ⥤ C) (i : κ) :
    IsInflationaryIterationUpTo F i (inflIterUpTo κ F i) :=
  (inflIterUpToPair κ F i).2

/-- Restriction compatibility of `inflIterUpTo` for `j < i`. -/
theorem inflIterUpTo_restrictSub (κ : Size.{u}) (F : C ⥤ C) {j i : κ} (hji : j < i) :
    inflIterUpTo κ F j = (inflIterUpTo κ F i).restrictSub hji :=
  (isInflationaryIterationUpTo_inflIterUpTo κ F j).unique
    ((isInflationaryIterationUpTo_inflIterUpTo κ F i).restrictSub hji)

lemma inflIterUpTo_mapFunctor_eq (κ : Size.{u}) (F : C ⥤ C) {j i : κ} (hji : j < i) :
    ((inflIterUpTo κ F j).mapFunctor F).toFunctor =
      Subsize.transInclusionFunctor hji ⋙ ((inflIterUpTo κ F i).mapFunctor F).toFunctor := by
  rw [inflIterUpTo_restrictSub κ F hji]
  exact restrictSub_mapFunctor_toFunctor hji (inflIterUpTo κ F i) F

/-- The canonical inflationary iteration `D : κ ⥤ C` of `F` over a size `κ`
(``). -/
noncomputable def inflIter (κ : Size.{u}) (F : C ⥤ C) : SemiDiagram κ C where
  obj i := colimit ((inflIterUpTo κ F i).mapFunctor F).toFunctor
  map {j i} hji :=
    eqToHom (congrArg (fun G : SizeCat (Subsize κ j) ⥤ C ↦ colimit G)
      (inflIterUpTo_mapFunctor_eq κ F hji)) ≫
      subcolimMap ((inflIterUpTo κ F i).mapFunctor F).toFunctor hji
  map_comp {k j i} hkj hji hki := by
    rw [Category.assoc, ← Category.assoc (subcolimMap _ hkj),
      subcolimMap_comp_eqToHom (inflIterUpTo_mapFunctor_eq κ F hji) hkj,
      ← Category.assoc (eqToHom _), eqToHom_trans_assoc, Category.assoc]
    exact subcolimMap_comp_congr ((inflIterUpTo κ F i).mapFunctor F).toFunctor hkj hji _ _

/-- `inflIter κ F` satisfies the defining equations `IsInflationaryIteration F (inflIter κ F)`
(``). -/
theorem isInflationaryIteration_inflIter (κ : Size.{u}) (F : C ⥤ C) :
    IsInflationaryIteration F (inflIter κ F) := by
  have hres : ∀ i : κ, (inflIter κ F).restrict i = inflIterUpTo κ F i := by
    intro i
    refine semiDiagram_ext (fun j ↦ ?_) fun {k j} hkj ↦ ?_
    · dsimp only [inflIter, SemiDiagram.restrict]
      rw [(isInflationaryIterationUpTo_inflIterUpTo κ F i).obj_eq j]
      exact congrArg (fun E : SemiDiagram (Subsize κ j.1) C ↦ colimit (E.mapFunctor F).toFunctor)
        (inflIterUpTo_restrictSub κ F j.2)
    · dsimp only [inflIter, SemiDiagram.restrict]
      rw [(isInflationaryIterationUpTo_inflIterUpTo κ F i).map_eq hkj]
      simp only [Category.assoc, eqToHom_trans_assoc]
      exact inflIter_map_congr₂ (F := F) (inflIterUpTo_restrictSub κ F j.2) hkj _ _ _ _ _
  refine ⟨fun i ↦ ?_, fun {j i} hji ↦ ?_⟩
  · change colimit ((inflIterUpTo κ F i).mapFunctor F).toFunctor = _
    exact congrArg (fun E : SemiDiagram (Subsize κ i) C ↦ colimit (E.mapFunctor F).toFunctor)
      (hres i).symm
  · change eqToHom _ ≫ subcolimMap ((inflIterUpTo κ F i).mapFunctor F).toFunctor hji = _
    exact eqToHom_comp_subcolimMap_congr (F := F) (hres i).symm hji _ _ _ _

end DefAndUniqueness

section ColimitProperties

variable [HasColimitsOfSize.{u, u} C]

/-- The `j`-th colimit cocone injection `ι_{j,i} : F(D_j) ⟶ D_i` for `j < i`
(``). -/
noncomputable def inflIterIncl (κ : Size.{u}) (F : C ⥤ C) {j i : κ} (hji : j < i) :
    F.obj ((inflIter κ F).obj j) ⟶ (inflIter κ F).obj i :=
  colimit.ι (((inflIter κ F).restrict i).mapFunctor F).toFunctor (SizeCat.of ⟨j, hji⟩) ≫
    eqToHom ((isInflationaryIteration_inflIter κ F).obj_eq i).symm

private lemma colimit_ι_comp_eqToHom_subcolimMap {κ : Size.{u}} {k j i : κ}
    (hkj : k < j) (hji : j < i)
    {G₁ : SizeCat (Subsize κ j) ⥤ C} {G₂ : SizeCat (Subsize κ i) ⥤ C}
    (h : G₁ = Subsize.transInclusionFunctor hji ⋙ G₂)
    {a b : C} (p₁ : colimit G₁ = a) (p₂ : a = colimit G₁)
    (p₃ : colimit G₁ = colimit (Subsize.transInclusionFunctor hji ⋙ G₂))
    (q : colimit G₂ = b) :
    (colimit.ι G₁ (SizeCat.of ⟨k, hkj⟩) ≫ eqToHom p₁) ≫
        eqToHom p₂ ≫ eqToHom p₃ ≫ subcolimMap G₂ hji ≫ eqToHom q =
      eqToHom (congrArg (fun G : SizeCat (Subsize κ j) ⥤ C ↦ G.obj (SizeCat.of ⟨k, hkj⟩)) h) ≫
        colimit.ι G₂ (SizeCat.of ⟨k, κ.lt_trans hkj hji⟩) ≫ eqToHom q := by
  subst h; subst p₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, ι_subcolimMap_assoc]
  rfl

/-- First compatibility equation `D_{j,i} ∘ ι_{k,j} = ι_{k,i}` for `k < j < i`
(``). -/
@[reassoc]
theorem inflIter_map_comp_incl (κ : Size.{u}) (F : C ⥤ C) {k j i : κ}
    (hkj : k < j) (hji : j < i) :
    inflIterIncl κ F hkj ≫ (inflIter κ F).map hji = inflIterIncl κ F (κ.lt_trans hkj hji) := by
  dsimp only [inflIterIncl]
  rw [(isInflationaryIteration_inflIter κ F).map_eq hji]
  have haux := colimit_ι_comp_eqToHom_subcolimMap hkj hji
    (restrict_mapFunctor_toFunctor hji (inflIter κ F) F)
    ((isInflationaryIteration_inflIter κ F).obj_eq j).symm
    ((isInflationaryIteration_inflIter κ F).obj_eq j)
    (congrArg (fun G : SizeCat (Subsize κ j) ⥤ C ↦ colimit G)
      (restrict_mapFunctor_toFunctor hji (inflIter κ F) F))
    ((isInflationaryIteration_inflIter κ F).obj_eq i).symm
  erw [eqToHom_refl, Category.id_comp] at haux
  exact haux

/-- Second compatibility equation `ι_{j,i} ∘ F(D_{k,j}) = ι_{k,i}` for `k < j < i`
(``). -/
@[reassoc]
theorem incl_comp_map (κ : Size.{u}) (F : C ⥤ C) {k j i : κ}
    (hkj : k < j) (hji : j < i) :
    F.map ((inflIter κ F).map hkj) ≫ inflIterIncl κ F hji =
      inflIterIncl κ F (κ.lt_trans hkj hji) := by
  dsimp only [inflIterIncl]
  erw [← Category.assoc]
  congr 1
  have hw := colimit.w (((inflIter κ F).restrict i).mapFunctor F).toFunctor
    (SizeCat.homOfLt (κ := Subsize κ i) (i := ⟨k, κ.lt_trans hkj hji⟩) (j := ⟨j, hji⟩) hkj)
  simpa [SemiDiagram.restrict, SemiDiagram.mapFunctor] using hw

/-- Joint epimorphicity (colimit extensionality) of `(ι_{j,i})_{j < i}` (``). -/
theorem inflIter_hom_ext (κ : Size.{u}) (F : C ⥤ C) {i : κ} {X : C}
    {f g : (inflIter κ F).obj i ⟶ X}
    (h : ∀ {j : κ} (hji : j < i), inflIterIncl κ F hji ≫ f = inflIterIncl κ F hji ≫ g) :
    f = g := by
  rw [← Iso.cancel_iso_hom_left
    (eqToIso ((isInflationaryIteration_inflIter κ F).obj_eq i)).symm]
  simp only [Iso.symm_hom]
  apply colimit.hom_ext
  intro ⟨⟨j, hji⟩⟩
  have hj := h hji
  dsimp only [inflIterIncl] at hj
  erw [Category.assoc, Category.assoc] at hj
  exact hj

/-- Cocone commutativity for `inflIter` along `j < i`. -/
@[reassoc]
theorem map_comp_ι_inflIter (κ : Size.{u}) (F : C ⥤ C) {j i : κ} (hji : j < i) :
    (inflIter κ F).map hji ≫ colimit.ι (inflIter κ F).toFunctor (SizeCat.of i) =
      colimit.ι (inflIter κ F).toFunctor (SizeCat.of j) := by
  have hw := colimit.w (inflIter κ F).toFunctor (SizeCat.homOfLt hji)
  rwa [SemiDiagram.toFunctor_map_homOfLt] at hw

end ColimitProperties

section InitialAlgebraTheorem

variable [HasColimitsOfSize.{u, u} C]

/-- The colimit object `μ F = colim_{i ∈ κ} D_i` of the inflationary iteration
(``). -/
noncomputable def inflIterColimit (κ : Size.{u}) (F : C ⥤ C) : C :=
  colimit (inflIter κ F).toFunctor

/-- Cocone `(ι_i : F(D_i) ⟶ μ F)_{i ∈ κ}` under `(inflIter κ F).toFunctor ⋙ F`. -/
noncomputable def inflIterCocone (κ : Size.{u}) (F : C ⥤ C) :
    Cocone ((inflIter κ F).toFunctor ⋙ F) where
  pt := inflIterColimit κ F
  ι :=
    { app := fun i ↦
        inflIterIncl κ F (κ.lt_succ i.toVal) ≫
          colimit.ι (inflIter κ F).toFunctor (SizeCat.of (κ.succ i.toVal))
      naturality := fun {j i} f ↦ by
        classical
        obtain ⟨j⟩ := j; obtain ⟨i⟩ := i
        by_cases hji : j = i
        · subst hji; have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
        · have hlt : j < i := f.down.down.resolve_left hji
          have hf : f = SizeCat.homOfLt hlt := Subsingleton.elim _ _
          subst hf
          dsimp only [inflIterColimit]
          let u := κ.sup (κ.succ j) (κ.succ i)
          have hju : κ.succ j < u := κ.left_lt_sup _ _
          have hiu : κ.succ i < u := κ.right_lt_sup _ _
          simp only [Functor.comp_map, SemiDiagram.toFunctor_map_homOfLt, Functor.const_obj_map]
          erw [Category.comp_id, ← Category.assoc (F.map _), incl_comp_map,
            ← map_comp_ι_inflIter κ F hiu, inflIter_map_comp_incl_assoc,
            ← map_comp_ι_inflIter κ F hju, inflIter_map_comp_incl_assoc] }

/-- The `F`-algebra structure map `ι : F(μ F) ⟶ μ F` induced by `F` preserving `SizeCat κ`-colimits
(``). -/
noncomputable def inflIterAlgStr (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] :
    F.obj (inflIterColimit κ F) ⟶ inflIterColimit κ F :=
  (isColimitOfPreserves F (colimit.isColimit (inflIter κ F).toFunctor)).desc
    (inflIterCocone κ F)

@[reassoc (attr := simp)]
theorem map_ι_comp_inflIterAlgStr (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] (i : κ) :
    F.map (colimit.ι (inflIter κ F).toFunctor (SizeCat.of i)) ≫ inflIterAlgStr κ F =
      inflIterIncl κ F (κ.lt_succ i) ≫
        colimit.ι (inflIter κ F).toFunctor (SizeCat.of (κ.succ i)) :=
  (isColimitOfPreserves F (colimit.isColimit (inflIter κ F).toFunctor)).fac
    (inflIterCocone κ F) (SizeCat.of i)

/-- The canonical `F`-algebra `(μ F, ι)` built from the inflationary iteration over `κ`
(``). -/
noncomputable def inflIterAlgebra (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] :
    Endofunctor.Algebra F where
  a := inflIterColimit κ F
  str := inflIterAlgStr κ F

/-- An up-to-`i` `F`-algebra morphism `h' : D_i ⟶ A` (``). -/
def IsUpToAlgHom (κ : Size.{u}) (F : C ⥤ C) (A : Endofunctor.Algebra F) (i : κ)
    (h : (inflIter κ F).obj i ⟶ A.a) : Prop :=
  ∀ {j : κ} (hji : j < i),
    inflIterIncl κ F hji ≫ h = F.map ((inflIter κ F).map hji ≫ h) ≫ A.str

/-- Precomposing an up-to-`i` algebra morphism with `D_{j,i}` gives an up-to-`j` algebra
morphism. -/
theorem IsUpToAlgHom.comp_map {κ : Size.{u}} {F : C ⥤ C} {A : Endofunctor.Algebra F}
    {i : κ} {h : (inflIter κ F).obj i ⟶ A.a} (hh : IsUpToAlgHom κ F A i h)
    {j : κ} (hji : j < i) :
    IsUpToAlgHom κ F A j ((inflIter κ F).map hji ≫ h) := by
  intro k hkj
  rw [← Category.assoc, inflIter_map_comp_incl, hh (κ.lt_trans hkj hji), ← Category.assoc,
    (inflIter κ F).map_comp hkj hji (κ.lt_trans hkj hji)]

/-- Uniqueness of up-to-`i` algebra morphisms (``). -/
theorem IsUpToAlgHom.unique {κ : Size.{u}} {F : C ⥤ C} {A : Endofunctor.Algebra F}
    {i : κ} {h₁ h₂ : (inflIter κ F).obj i ⟶ A.a}
    (hh₁ : IsUpToAlgHom κ F A i h₁) (hh₂ : IsUpToAlgHom κ F A i h₂) :
    h₁ = h₂ := by
  induction i using κ.wellFounded.induction with
  | h i ih =>
    apply inflIter_hom_ext κ F
    intro j hji
    rw [hh₁ hji, hh₂ hji, ih j hji (hh₁.comp_map hji) (hh₂.comp_map hji)]

/-- Dependent pair pairing each up-to-`i` algebra morphism with its proof. -/
noncomputable def upToAlgHomPair (κ : Size.{u}) (F : C ⥤ C) (A : Endofunctor.Algebra F) :
    ∀ i : κ, { h : (inflIter κ F).obj i ⟶ A.a // IsUpToAlgHom κ F A i h } :=
  κ.wfRec (fun i ↦ { h : (inflIter κ F).obj i ⟶ A.a // IsUpToAlgHom κ F A i h })
    fun i prev ↦ by
      have hcoh : ∀ {k j : κ} (hkj : k < j) (hji : j < i),
          (inflIter κ F).map hkj ≫ (prev j hji).1 = (prev k (κ.lt_trans hkj hji)).1 :=
        fun {k j} hkj hji ↦
          IsUpToAlgHom.unique (IsUpToAlgHom.comp_map (prev j hji).2 hkj)
            (prev k (κ.lt_trans hkj hji)).2
      let hi : (inflIter κ F).obj i ⟶ A.a :=
        eqToHom ((isInflationaryIteration_inflIter κ F).obj_eq i) ≫
          colimit.desc (((inflIter κ F).restrict i).mapFunctor F).toFunctor
            { pt := A.a
              ι :=
                { app := fun j ↦ F.map (prev j.toVal.1 j.toVal.2).1 ≫ A.str
                  naturality := fun {k j} f ↦ by
                    classical
                    obtain ⟨⟨k, hk⟩⟩ := k; obtain ⟨⟨j, hj⟩⟩ := j
                    by_cases hkj : k = j
                    · subst hkj; have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
                    · have hlt : (⟨k, hk⟩ : Subsize κ i) < ⟨j, hj⟩ :=
                        f.down.down.resolve_left fun heq ↦ hkj (congrArg Subtype.val heq)
                      have hf : f = SizeCat.homOfLt hlt := Subsingleton.elim _ _
                      subst hf
                      dsimp [SemiDiagram.restrict, SemiDiagram.mapFunctor]
                      rw [Category.comp_id, SemiDiagram.toFunctor_map_homOfLt,
                        ← Category.assoc, ← F.map_comp, hcoh hlt hj] } }
      have hincl : ∀ {j : κ} (hji : j < i),
          inflIterIncl κ F hji ≫ hi = F.map (prev j hji).1 ≫ A.str := by
        intro j hji
        dsimp only [inflIterIncl, hi]
        erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, colimit.ι_desc]
        rfl
      have hmap : ∀ {j : κ} (hji : j < i), (inflIter κ F).map hji ≫ hi = (prev j hji).1 := by
        intro j hji
        apply inflIter_hom_ext κ F
        intro k hkj
        rw [← Category.assoc, inflIter_map_comp_incl, hincl (κ.lt_trans hkj hji),
          (prev j hji).2 hkj, hcoh hkj hji]
      refine ⟨hi, fun {j} hji ↦ ?_⟩
      rw [hincl hji, hmap hji]

/-- Initiality of the inflationary-iteration algebra `(μ F, ι)` (``). -/
noncomputable def isInitial_inflIterAlgebra (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] :
    IsInitial (inflIterAlgebra κ F) := by
  refine IsInitial.ofUniqueHom (fun A ↦ ?_) (fun A g ↦ ?_)
  · let h := fun i ↦ (upToAlgHomPair κ F A i).1
    have hh : ∀ i : κ, IsUpToAlgHom κ F A i (h i) := fun i ↦ (upToAlgHomPair κ F A i).2
    let c : Cocone (inflIter κ F).toFunctor :=
      { pt := A.a
        ι :=
          { app := fun i ↦ h i.toVal
            naturality := fun {j i} m ↦ by
              classical
              obtain ⟨j⟩ := j; obtain ⟨i⟩ := i
              by_cases hji : j = i
              · subst hji; have hm : m = 𝟙 _ := Subsingleton.elim _ _; subst hm; simp
              · have hlt : j < i := m.down.down.resolve_left hji
                have hm : m = SizeCat.homOfLt hlt := Subsingleton.elim _ _
                subst hm; dsimp
                rw [Category.comp_id, SemiDiagram.toFunctor_map_homOfLt]
                exact IsUpToAlgHom.unique (IsUpToAlgHom.comp_map (hh i) hlt) (hh j) } }
    refine ⟨colimit.desc (inflIter κ F).toFunctor c, ?_⟩
    apply (isColimitOfPreserves F (colimit.isColimit (inflIter κ F).toFunctor)).hom_ext
    intro ⟨i⟩
    dsimp only [inflIterAlgebra]
    rw [Functor.mapCocone_ι_app]
    erw [← Category.assoc (F.map _), ← F.map_comp, colimit.ι_desc]
    dsimp only [c]
    erw [← Category.assoc (F.map _), map_ι_comp_inflIterAlgStr, Category.assoc, colimit.ι_desc]
    dsimp only [c]
    erw [hh (κ.succ i) (κ.lt_succ i),
      IsUpToAlgHom.unique (IsUpToAlgHom.comp_map (hh (κ.succ i)) (κ.lt_succ i)) (hh i)]
    rfl
  · ext
    dsimp only [inflIterAlgebra] at g
    apply colimit.hom_ext
    intro ⟨i⟩
    have hcomp : ∀ k : κ, IsUpToAlgHom κ F A k
        (colimit.ι (inflIter κ F).toFunctor (SizeCat.of k) ≫ g.f) := by
      intro k j hjk
      let u := κ.sup k (κ.succ j)
      have hku : k < u := κ.left_lt_sup _ _
      have hju : κ.succ j < u := κ.right_lt_sup _ _
      have hg_alg : inflIterAlgStr κ F ≫ g.f = F.map g.f ≫ A.str := g.h.symm
      have h1 : inflIterIncl κ F hjk ≫ colimit.ι (inflIter κ F).toFunctor (SizeCat.of k) =
          inflIterIncl κ F (κ.lt_succ j) ≫
            colimit.ι (inflIter κ F).toFunctor (SizeCat.of (κ.succ j)) := by
        erw [← map_comp_ι_inflIter κ F hku, inflIter_map_comp_incl_assoc,
          ← map_comp_ι_inflIter κ F hju, inflIter_map_comp_incl_assoc]
      have hιstr : (F.map (colimit.ι (inflIter κ F).toFunctor (SizeCat.of j)) ≫
          inflIterAlgStr κ F) ≫ g.f =
          (inflIterIncl κ F (κ.lt_succ j) ≫
            colimit.ι (inflIter κ F).toFunctor (SizeCat.of (κ.succ j))) ≫ g.f := by
        rw [map_ι_comp_inflIterAlgStr κ F j]
        rfl
      have h2 : F.map (colimit.ι (inflIter κ F).toFunctor (SizeCat.of j)) ≫
          (inflIterAlgStr κ F ≫ g.f) =
          F.map ((inflIter κ F).map hjk ≫
            colimit.ι (inflIter κ F).toFunctor (SizeCat.of k) ≫ g.f) ≫ A.str := by
        erw [hg_alg, ← Category.assoc, ← F.map_comp, ← Category.assoc,
          map_comp_ι_inflIter κ F hjk]
        rfl
      erw [← Category.assoc, h1, ← hιstr, Category.assoc]
      exact h2
    have huniq := IsUpToAlgHom.unique (hcomp i) (upToAlgHomPair κ F A i).2
    rw [colimit.ι_desc]
    exact huniq

end InitialAlgebraTheorem

section FreeAlgebras

section FreeStep

variable [HasBinaryCoproducts C]

/-- The endofunctor `Y ↦ F(Y) ⨿ X` whose initial algebra is the free `F`-algebra on `X`
(``). -/
@[reducible, simps]
noncomputable def freeStepFunctor (F : C ⥤ C) (X : C) : C ⥤ C where
  obj Y := F.obj Y ⨿ X
  map f := coprod.map (F.map f) (𝟙 X)

/-- `freeStepFunctor F X` preserves `SizeCat κ`-colimits because `F` does and `SizeCat κ` is
connected. -/
instance instPreservesColimitsFreeStep (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] (X : C) :
    PreservesColimitsOfShape (SizeCat κ) (freeStepFunctor F X) where
  preservesColimit {D} :=
    { preserves := fun {c} hc ↦
        let c₁ (s : Cocone (D ⋙ freeStepFunctor F X)) : Cocone (D ⋙ F) :=
          { pt := s.pt
            ι :=
              { app := fun j ↦ coprod.inl ≫ s.ι.app j
                naturality := fun {j₁ j₂} f ↦ by
                  have hw := s.w f
                  simp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
                    Functor.const_obj_map, Category.comp_id] at hw ⊢
                  rw [← Category.assoc, ← coprod.inl_map, Category.assoc, hw] } }
        let c₂ (s : Cocone (D ⋙ freeStepFunctor F X)) :
            Cocone ((Functor.const (SizeCat κ)).obj X) :=
          { pt := s.pt
            ι :=
              { app := fun j ↦ coprod.inr ≫ s.ι.app j
                naturality := fun {j₁ j₂} f ↦ by
                  have hw := s.w f
                  simp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
                    Functor.const_obj_map, Category.comp_id] at hw ⊢
                  rw [← Category.assoc, ← coprod.inr_map, Category.assoc, hw] } }
        ⟨{ desc := fun s ↦
            coprod.desc ((isColimitOfPreserves F hc).desc (c₁ s))
              ((isColimitConstCocone (SizeCat κ) X).desc (c₂ s))
           fac := fun s j ↦ by
            apply coprod.hom_ext
            · dsimp [Functor.mapCocone]
              rw [← Category.assoc, coprod.inl_map, Category.assoc, coprod.inl_desc]
              exact (isColimitOfPreserves F hc).fac (c₁ s) j
            · dsimp [Functor.mapCocone]
              rw [← Category.assoc, coprod.inr_map, Category.id_comp, coprod.inr_desc]
              simpa [c₂] using (isColimitConstCocone (SizeCat κ) X).fac (c₂ s) j
           uniq := fun s m hm ↦ by
            apply coprod.hom_ext
            · rw [coprod.inl_desc]
              apply (isColimitOfPreserves F hc).hom_ext
              intro j
              have hmj := congrArg (fun k ↦ coprod.inl ≫ k) (hm j)
              dsimp [Functor.mapCocone] at hmj ⊢
              rw [← Category.assoc, coprod.inl_map, Category.assoc] at hmj
              rw [hmj]
              exact ((isColimitOfPreserves F hc).fac (c₁ s) j).symm
            · rw [coprod.inr_desc]
              apply (isColimitConstCocone (SizeCat κ) X).hom_ext
              intro j
              have hmj := congrArg (fun k ↦ coprod.inr ≫ k) (hm j)
              dsimp [Functor.mapCocone] at hmj ⊢
              rw [← Category.assoc, coprod.inr_map, Category.id_comp] at hmj
              rw [hmj]
              have hfac := ((isColimitConstCocone (SizeCat κ) X).fac (c₂ s) j).symm
              simpa [c₂] using hfac }⟩ }

end FreeStep

variable [HasColimitsOfSize.{u, u} C]

/-- Carrier and `F`-algebra structure on the free `F`-algebra generated by `X`. -/
@[reducible]
noncomputable def freeAlgebraObj (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] (X : C) : Endofunctor.Algebra F :=
  have := hasColimitsOfSizeShrink.{0, 0, u, u} C
  { a := (inflIterAlgebra κ (freeStepFunctor F X)).a
    str := coprod.inl ≫ (inflIterAlgebra κ (freeStepFunctor F X)).str }

/-- Unit morphism `X ⟶ freeAlgebraObj κ F X` into the free `F`-algebra. -/
@[reducible]
noncomputable def freeAlgebraUnit (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] (X : C) :
    X ⟶ (freeAlgebraObj κ F X).a :=
  have := hasColimitsOfSizeShrink.{0, 0, u, u} C
  coprod.inr ≫ (inflIterAlgebra κ (freeStepFunctor F X)).str

/-- Universal bijection `(freeAlgebraObj κ F X ⟶ A) ≃ (X ⟶ A.a)` characterizing free
`F`-algebras. -/
noncomputable def freeAlgebraHomEquiv (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] (X : C) (A : Endofunctor.Algebra F) :
    (freeAlgebraObj κ F X ⟶ A) ≃ (X ⟶ A.a) :=
  have := hasColimitsOfSizeShrink.{0, 0, u, u} C
  { toFun := fun f ↦ freeAlgebraUnit κ F X ≫ f.f
    invFun := fun g ↦
      let h := ((isInitial_inflIterAlgebra κ (freeStepFunctor F X)).to
        ⟨A.a, coprod.desc A.str g⟩).f
      { f := h
        h := by
          have hh := ((isInitial_inflIterAlgebra κ (freeStepFunctor F X)).to
            ⟨A.a, coprod.desc A.str g⟩).h
          have hinl := congrArg (fun m ↦ coprod.inl ≫ m) hh
          rw [← Category.assoc, coprod.inl_map, Category.assoc, coprod.inl_desc] at hinl
          dsimp only [freeAlgebraObj]
          rw [Category.assoc]
          exact hinl }
    left_inv := fun f ↦ by
      ext
      let B : Endofunctor.Algebra (freeStepFunctor F X) :=
        ⟨A.a, coprod.desc A.str (freeAlgebraUnit κ F X ≫ f.f)⟩
      let f' : inflIterAlgebra κ (freeStepFunctor F X) ⟶ B :=
        { f := f.f
          h := by
            apply coprod.hom_ext
            · dsimp only [B]
              rw [← Category.assoc, coprod.inl_map, Category.assoc, coprod.inl_desc]
              have hfh := f.h
              dsimp only [freeAlgebraObj] at hfh
              rw [Category.assoc] at hfh
              exact hfh
            · dsimp only [freeAlgebraUnit, B]
              rw [← Category.assoc, coprod.inr_map, Category.id_comp, coprod.inr_desc,
                Category.assoc] }
      exact (congrArg Endofunctor.Algebra.Hom.f
        ((isInitial_inflIterAlgebra κ (freeStepFunctor F X)).hom_ext f'
          ((isInitial_inflIterAlgebra κ (freeStepFunctor F X)).to B))).symm
    right_inv := fun g ↦ by
      have hh := ((isInitial_inflIterAlgebra κ (freeStepFunctor F X)).to
        ⟨A.a, coprod.desc A.str g⟩).h
      have hinr := congrArg (fun m ↦ coprod.inr ≫ m) hh
      rw [← Category.assoc, coprod.inr_map, Category.id_comp, coprod.inr_desc] at hinr
      dsimp only [freeAlgebraUnit]
      rw [Category.assoc]
      exact hinr.symm }

/-- The free `F`-algebra functor left adjoint to `Endofunctor.Algebra.forget F`
(``). -/
noncomputable def freeAlgebraFunctor (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] :
    C ⥤ Endofunctor.Algebra F :=
  Adjunction.leftAdjointOfEquiv (G := Endofunctor.Algebra.forget F)
    (freeAlgebraHomEquiv κ F) fun _ _ _ g h ↦ by
      change freeAlgebraUnit κ F _ ≫ (h ≫ g).f = (freeAlgebraUnit κ F _ ≫ h.f) ≫ g.f
      dsimp only [freeAlgebraUnit]
      simp only [Endofunctor.Algebra.comp_f, Category.assoc]

/-- The adjunction `freeAlgebraFunctor κ F ⊣ Endofunctor.Algebra.forget F` witnessing that
free `F`-algebras exist (``). -/
noncomputable def freeAlgebraAdjunction (κ : Size.{u}) (F : C ⥤ C)
    [PreservesColimitsOfShape (SizeCat κ) F] :
    freeAlgebraFunctor κ F ⊣ Endofunctor.Algebra.forget F :=
  Adjunction.adjunctionOfEquivLeft (G := Endofunctor.Algebra.forget F)
    (freeAlgebraHomEquiv κ F) fun _ _ _ g h ↦ by
      change freeAlgebraUnit κ F _ ≫ (h ≫ g).f = (freeAlgebraUnit κ F _ ≫ h.f) ≫ g.f
      dsimp only [freeAlgebraUnit]
      simp only [Endofunctor.Algebra.comp_f, Category.assoc]

end FreeAlgebras

end InflationaryIteration

section DeflationaryIteration

variable {C : Type v} [Category.{w} C]

/-- The deflationary iteration `(ν_i F = lim_{j < i} F(ν_j F))_{i ∈ κ}` obtained by dualizing
`inflIter` to `Cᵒᵖ`. -/
noncomputable def deflIter (κ : Size.{u}) (F : C ⥤ C) [HasLimitsOfSize.{u, u} C] :
    (SizeCat κ)ᵒᵖ ⥤ C :=
  (inflIter κ F.op).toFunctor.leftOp

/-- The limit object `ν F = lim_{i ∈ κ} ν_i F` of the deflationary iteration. -/
noncomputable def deflIterLimit (κ : Size.{u}) (F : C ⥤ C) [HasLimitsOfSize.{u, u} C] : C :=
  limit (deflIter κ F)

/-- Canonical isomorphism `deflIterLimit κ F ≅ (inflIterColimit κ F.op).unop`. -/
noncomputable def deflIterLimitIso (κ : Size.{u}) (F : C ⥤ C) [HasLimitsOfSize.{u, u} C] :
    deflIterLimit κ F ≅ (inflIterColimit κ F.op).unop :=
  limitLeftOpIsoUnopColimit (inflIter κ F.op).toFunctor

/-- The canonical `F`-coalgebra structure on `deflIterLimit κ F` obtained by dualizing
`inflIterAlgebra κ F.op` along `Cᵒᵖ`. -/
noncomputable def deflIterCoalgebra (κ : Size.{u}) (F : C ⥤ C) [HasLimitsOfSize.{u, u} C]
    [PreservesLimitsOfShape (SizeCat κ)ᵒᵖ F] :
    Endofunctor.Coalgebra F :=
  have : PreservesColimitsOfShape (SizeCat κ) F.op := preservesColimitsOfShape_op (SizeCat κ) F
  let iso := deflIterLimitIso κ F
  { V := deflIterLimit κ F
    str := iso.hom ≫ (inflIterAlgStr κ F.op).unop ≫ F.map iso.inv }

/-- Dual final-coalgebra theorem: if `C` is complete and `F` preserves limits of shape
`(SizeCat κ)ᵒᵖ`, then `deflIterCoalgebra κ F` is a terminal `F`-coalgebra. -/
noncomputable def isTerminal_deflIterCoalgebra (κ : Size.{u}) (F : C ⥤ C)
    [HasLimitsOfSize.{u, u} C] [PreservesLimitsOfShape (SizeCat κ)ᵒᵖ F] :
    IsTerminal (deflIterCoalgebra κ F) := by
  have : PreservesColimitsOfShape (SizeCat κ) F.op := preservesColimitsOfShape_op (SizeCat κ) F
  let iso := deflIterLimitIso κ F
  let toOpAlg (W : Endofunctor.Coalgebra F) : Endofunctor.Algebra F.op :=
    ⟨Opposite.op W.V, W.str.op⟩
  let homEquiv (W : Endofunctor.Coalgebra F) :
      (W ⟶ deflIterCoalgebra κ F) ≃ (inflIterAlgebra κ F.op ⟶ toOpAlg W) :=
    { toFun := fun f ↦
        let ff : W.V ⟶ deflIterLimit κ F := f.f
        { f := (ff ≫ iso.hom).op
          h := by
            apply Quiver.Hom.unop_inj
            have hf : W.str ≫ F.map ff =
                ff ≫ iso.hom ≫ (inflIterAlgStr κ F.op).unop ≫ F.map iso.inv := f.h
            simp only [toOpAlg, Opposite.unop_op, unop_comp, Functor.op_obj, Quiver.Hom.unop_op]
            change W.str ≫ F.map (ff ≫ iso.hom) = (ff ≫ iso.hom) ≫ (inflIterAlgStr κ F.op).unop
            rw [F.map_comp, ← Category.assoc W.str, hf, Category.assoc, Category.assoc,
              Category.assoc, ← F.map_comp, iso.inv_hom_id, F.map_id]
            erw [Category.comp_id, Category.assoc] }
      invFun := fun g ↦
        let gf : W.V ⟶ (inflIterColimit κ F.op).unop := g.f.unop
        { f := gf ≫ iso.inv
          h := by
            have hg : W.str ≫ F.map gf = gf ≫ (inflIterAlgStr κ F.op).unop :=
              congrArg Quiver.Hom.unop g.h
            change W.str ≫ F.map (gf ≫ iso.inv) =
              (gf ≫ iso.inv) ≫ iso.hom ≫ (inflIterAlgStr κ F.op).unop ≫ F.map iso.inv
            rw [F.map_comp, ← Category.assoc W.str, hg, Category.assoc, Category.assoc]
            congr 1
            rw [← Category.assoc, iso.inv_hom_id, Category.id_comp] }
      left_inv := fun f ↦
        Endofunctor.Coalgebra.Hom.ext (by
          dsimp [iso]
          erw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Quiver.Hom.unop_op])
      right_inv := fun g ↦
        Endofunctor.Algebra.Hom.ext (Quiver.Hom.unop_inj (by
          dsimp [iso]
          erw [unop_comp, Quiver.Hom.unop_op, Category.assoc, Iso.inv_hom_id, Category.comp_id])) }
  exact IsTerminal.ofUniqueHom
    (fun W ↦ (homEquiv W).symm ((isInitial_inflIterAlgebra κ F.op).to (toOpAlg W)))
    (fun W f ↦ by
      rw [← (homEquiv W).symm_apply_apply f]
      congr 1
      exact (isInitial_inflIterAlgebra κ F.op).hom_ext _ _)

end DeflationaryIteration

end Papers.arxiv_2105_03252

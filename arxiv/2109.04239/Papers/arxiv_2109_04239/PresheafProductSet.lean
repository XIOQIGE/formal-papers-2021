module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "From the Sigma-type to the
   Grothendieck construction", arXiv:2109.04239, https://arxiv.org/abs/2109.04239. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Products.Basic

/-!
# The Category of Elements and Product Set of a Type-Valued Presheaf

This module formalizes Section 2 of Iosif Petrakis, *From the Sigma-type to the Grothendieck
construction* (`arXiv:2109.04239v1`), developing the contravariant Yoneda–Mac Lane category of
elements $\Sigma(\mathcal{C}, P)$ of a type-valued presheaf $P : \mathcal{C}^{\mathrm{op}} \to
\mathbf{Set}$, its functoriality in $P$, the graph-pullback presheaf $R^F$, the dependent product
set $\prod_{a \in \mathrm{Ob}_{\mathcal{C}}} P_0(a)$ of compatible families, the functor-category
presheaf $\Pi R : \mathrm{Fun}(\mathcal{C}, \mathcal{D})^{\mathrm{op}} \to \mathbf{Set}$, and the
pullback presheaf $P^\Sigma$ together with its canonical second-projection section
$\mathtt{pr}_2^P$, under standard Lean axioms at full universe polymorphism.

## Main declarations

- `Papers.arxiv_2109_04239.PresheafElements`: the contravariant Yoneda–Mac Lane category of
  elements $\Sigma(\mathcal{C}, P)$ of a presheaf `P : Cᵒᵖ ⥤ Type w`, with first projection functor
  `PresheafElements.fst : PresheafElements P ⥤ C`, discrete fibration instance
  `PresheafElements.instIsDiscreteFibrationFst`, strict `Cat` isomorphism
  `PresheafElements.isoElementsOp` with `P.Elementsᵒᵖ`, strict slice category isomorphism
  `PresheafElements.yonedaIsoOver` between `PresheafElements (yoneda.obj a)` and `Over a`, and
  presheaf slice equivalence `PresheafElements.overPresheafEquiv`.
- `Papers.arxiv_2109_04239.PresheafElements.map`,
  `Papers.arxiv_2109_04239.presheafElementsFunctor`: functorial action of natural transformations
  on `PresheafElements` and the functor `(Cᵒᵖ ⥤ Type w) ⥤ Cat.{v₁, max u₁ w}`.
- `Papers.arxiv_2109_04239.graphPresheaf`: the graph-pullback presheaf `R^F : Cᵒᵖ ⥤ Type w`
  associated to `R : (C × D)ᵒᵖ ⥤ Type w` and `F : C ⥤ D`.
- `Papers.arxiv_2109_04239.presheafProductSet`: the product set of compatible families
  `Φ : ∀ a : C, P.obj (op a)` satisfying `P.map f.op (Φ b) = Φ a`, with canonical equivalence
  `presheafProductSetEquivSections : presheafProductSet P ≃ P.sections` and section equivalence
  `presheafProductSetEquivFstSections`.
- `Papers.arxiv_2109_04239.piPresheaf`: the presheaf
  `Π R : (C ⥤ D)ᵒᵖ ⥤ Type (max u₁ w)` sending `F` to `presheafProductSet (graphPresheaf R F)`.
- `Papers.arxiv_2109_04239.PresheafElements.pullbackPresheaf`,
  `Papers.arxiv_2109_04239.PresheafElements.sndFamily`,
  `Papers.arxiv_2109_04239.PresheafElements.sndSection`: the pullback presheaf
  `P^Σ : (PresheafElements P)ᵒᵖ ⥤ Type w` and its canonical second-projection section `pr₂ᴾ`.

## Source correspondence

- Definition 2.1 and inline Section 2 properties (`main.tex`, lines 951–987):
  `Papers.arxiv_2109_04239.PresheafElements`, `Papers.arxiv_2109_04239.PresheafElements.Hom`,
  `Papers.arxiv_2109_04239.PresheafElements.instCategory`,
  `Papers.arxiv_2109_04239.PresheafElements.equivSigma`,
  `Papers.arxiv_2109_04239.PresheafElements.fst`,
  `Papers.arxiv_2109_04239.PresheafElements.isDiscreteFibration_fst`,
  `Papers.arxiv_2109_04239.PresheafElements.instIsDiscreteFibrationFst`,
  `Papers.arxiv_2109_04239.PresheafElements.isoElementsOp`,
  `Papers.arxiv_2109_04239.PresheafElements.equivElementsOp`,
  `Papers.arxiv_2109_04239.PresheafElements.yonedaIsoOver`,
  `Papers.arxiv_2109_04239.PresheafElements.yonedaEquivOver`,
  `Papers.arxiv_2109_04239.PresheafElements.overPresheafEquiv`.
- Proposition 2.2 (`main.tex`, lines 1010–1027):
  `Papers.arxiv_2109_04239.PresheafElements.map`,
  `Papers.arxiv_2109_04239.PresheafElements.map_id_eq`,
  `Papers.arxiv_2109_04239.PresheafElements.map_comp_eq`,
  `Papers.arxiv_2109_04239.PresheafElements.map_comp_fst`,
  `Papers.arxiv_2109_04239.presheafElementsFunctor`.
- Proposition 2.3 (`main.tex`, lines 1040–1046):
  `Papers.arxiv_2109_04239.graphPresheaf`, `Papers.arxiv_2109_04239.graphPresheaf_obj_op`,
  `Papers.arxiv_2109_04239.graphPresheaf_map_op`, `Papers.arxiv_2109_04239.graphPresheafMap`.
- Definition 2.4 (`main.tex`, lines 1050–1055):
  `Papers.arxiv_2109_04239.presheafProductSet`,
  `Papers.arxiv_2109_04239.presheafProductSetEquivSections`,
  `Papers.arxiv_2109_04239.presheafProductSetMap`,
  `Papers.arxiv_2109_04239.presheafProductSetEquivFstSections`.
- Proposition 2.5 (`main.tex`, lines 1060–1098):
  `Papers.arxiv_2109_04239.piPresheaf`, `Papers.arxiv_2109_04239.piPresheaf_map_mem`,
  `Papers.arxiv_2109_04239.piPresheaf_map_op_val`.
- Proposition 2.6 (`main.tex`, lines 1107–1129):
  `Papers.arxiv_2109_04239.PresheafElements.pullbackPresheaf`,
  `Papers.arxiv_2109_04239.PresheafElements.pullbackPresheaf_eq_fst_op_comp`,
  `Papers.arxiv_2109_04239.PresheafElements.sndFamily`,
  `Papers.arxiv_2109_04239.PresheafElements.sndFamily_mem_presheafProductSet`,
  `Papers.arxiv_2109_04239.PresheafElements.sndSection`.
-/

@[expose] public section

namespace Papers.arxiv_2109_04239

open CategoryTheory Opposite CategoryTheory.Prod

universe w v₁ u₁ v₂ u₂

section CategoryOfElements

/-- Object of the contravariant Yoneda–Mac Lane category of elements $\Sigma(\mathcal{C}, P)$ of a
presheaf `P : Cᵒᵖ ⥤ Type w`, consisting of an object `base : C` and an element
`val : P.obj (op base)`. -/
structure PresheafElements {C : Type u₁} [Category.{v₁} C] (P : Cᵒᵖ ⥤ Type w) :
    Type (max u₁ w) where
  /-- Underlying base object in `C`. -/
  base : C
  /-- Fiber element in `P.obj (op base)`. -/
  val : P.obj (op base)

namespace PresheafElements

section Basic

variable {C : Type u₁} [Category.{v₁} C]

/-- Extensionality for objects of `PresheafElements P` via `eqToHom` transport along equality of
base objects. -/
theorem ext {P : Cᵒᵖ ⥤ Type w} {x y : PresheafElements P} (h₁ : x.base = y.base)
    (h₂ : P.map (eqToHom (congrArg op h₁)) x.val = y.val) : x = y := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  dsimp only at h₁ h₂
  subst h₁
  simp only [eqToHom_refl, Functor.map_id, types_id_apply] at h₂
  subst h₂
  rfl

/-- Heterogeneous-equality extensionality for objects of `PresheafElements P`. -/
theorem ext_heq {P : Cᵒᵖ ⥤ Type w} {x y : PresheafElements P} (h₁ : x.base = y.base)
    (h₂ : HEq x.val y.val) : x = y := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  dsimp only at h₁ h₂
  subst h₁
  rw [heq_eq_eq] at h₂
  subst h₂
  rfl

/-- Canonical bijection between the object type `PresheafElements P` and the dependent sum
`Σ a : C, P.obj (op a)`. -/
@[simps]
def equivSigma (P : Cᵒᵖ ⥤ Type w) : PresheafElements P ≃ Σ a : C, P.obj (op a) where
  toFun x := ⟨x.base, x.val⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `PresheafElements.equivSigma`. -/
lemma equivSigma_def (P : Cᵒᵖ ⥤ Type w) :
    equivSigma P =
      { toFun := fun x ↦ ⟨x.base, x.val⟩
        invFun := fun s ↦ ⟨s.1, s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- Morphism `x ⟶ y` in `PresheafElements P`: a morphism `hom : x.base ⟶ y.base` in `C` satisfying
the contravariant compatibility `P.map hom.op y.val = x.val`. -/
@[ext]
structure Hom {P : Cᵒᵖ ⥤ Type w} (x y : PresheafElements P) : Type v₁ where
  /-- Underlying base morphism in `C`. -/
  hom : x.base ⟶ y.base
  /-- Contravariant action compatibility `[P₁(hom)](y.val) = x.val`. -/
  map_val : P.map hom.op y.val = x.val := by cat_disch

attribute [simp, grind =] Hom.map_val

/-- Category structure on `PresheafElements P` with identities and composition inherited from `C`.
When `[SmallCategory C]` and `P : Cᵒᵖ ⥤ Type u₁`, this specializes definitionally to a
`SmallCategory` instance on `PresheafElements P`. -/
instance instCategory (P : Cᵒᵖ ⥤ Type w) : Category.{v₁} (PresheafElements P) where
  Hom := Hom
  id x :=
    { hom := 𝟙 x.base
      map_val := by simp }
  comp {x y z} f g :=
    { hom := f.hom ≫ g.hom
      map_val := by simp [op_comp, f.map_val, g.map_val] }
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

@[simp, grind =]
lemma id_hom {P : Cᵒᵖ ⥤ Type w} (x : PresheafElements P) :
    (𝟙 x : x ⟶ x).hom = 𝟙 x.base := rfl

@[simp, grind =]
lemma comp_hom {P : Cᵒᵖ ⥤ Type w} {x y z : PresheafElements P} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Constructor for morphisms in `PresheafElements P`. -/
abbrev homMk {P : Cᵒᵖ ⥤ Type w} {x y : PresheafElements P} (f : x.base ⟶ y.base)
    (hf : P.map f.op y.val = x.val := by cat_disch) : x ⟶ y :=
  ⟨f, hf⟩

/-- Extensionality for morphisms in `PresheafElements P` via their underlying base morphisms. -/
@[ext]
lemma hom_ext {P : Cᵒᵖ ⥤ Type w} {x y : PresheafElements P} {f g : x ⟶ y}
    (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp, grind =]
lemma eqToHom_hom {P : Cᵒᵖ ⥤ Type w} {x y : PresheafElements P} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg base h) := by
  subst h
  rfl

/-- Construct an isomorphism in `PresheafElements P` from a base isomorphism `e : x.base ≅ y.base`
satisfying `P.map e.hom.op y.val = x.val`. -/
@[simps]
def isoMk {P : Cᵒᵖ ⥤ Type w} {x y : PresheafElements P} (e : x.base ≅ y.base)
    (he : P.map e.hom.op y.val = x.val := by cat_disch) : x ≅ y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by
    rw [← he, ← types_comp_apply (P.map e.hom.op) (P.map e.inv.op), ← P.map_comp, ← op_comp,
      e.inv_hom_id, op_id, P.map_id, types_id_apply]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- First projection functor $\mathtt{pr}_1^P : \Sigma(\mathcal{C}, P) \to \mathcal{C}$ forgetting
the fiber element. -/
@[implicit_reducible, simps]
def fst (P : Cᵒᵖ ⥤ Type w) : PresheafElements P ⥤ C where
  obj x := x.base
  map f := f.hom

attribute [local grind =] fst_obj fst_map

/-- Definitional expansion of `PresheafElements.fst`. -/
lemma fst_def (P : Cᵒᵖ ⥤ Type w) :
    fst P = { obj := fun x ↦ x.base, map := fun f ↦ f.hom } := rfl

/-- The first projection functor `PresheafElements.fst P` is a discrete fibration. -/
theorem isDiscreteFibration_fst (P : Cᵒᵖ ⥤ Type w) : (fst P).IsDiscreteFibration := by
  refine Functor.IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro x R f
    let y : PresheafElements P := ⟨R, P.map f.op x.val⟩
    let φ : y ⟶ x := ⟨f, rfl⟩
    exact ⟨y, φ, IsHomLift.of_fac (fst P) f φ rfl rfl (by simp [φ])⟩
  · intro x ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ R f φ₁ φ₂ _ _
    have hb₁ : b₁ = R := IsHomLift.domain_eq (fst P) f φ₁
    have hb₂ : b₂ = R := IsHomLift.domain_eq (fst P) f φ₂
    subst hb₁ hb₂
    have hf₁ : φ₁.hom = f := by
      simpa using IsHomLift.fac' (fst P) f φ₁
    have hf₂ : φ₂.hom = f := by
      simpa using IsHomLift.fac' (fst P) f φ₂
    have hv : v₁ = v₂ :=
      φ₁.map_val.symm.trans
        ((congrArg (fun g : _ ⟶ x.base ↦ P.map g.op x.val) (hf₁.trans hf₂.symm)).trans φ₂.map_val)
    subst hv
    exact ⟨rfl, hom_ext (by simpa using hf₁.trans hf₂.symm)⟩

/-- Discrete fibration instance on `PresheafElements.fst P`. -/
instance instIsDiscreteFibrationFst (P : Cᵒᵖ ⥤ Type w) : (fst P).IsDiscreteFibration :=
  isDiscreteFibration_fst P

/-- Characterization of isomorphisms in `PresheafElements P` via their underlying base morphisms. -/
theorem isIso_iff_isIso_hom {P : Cᵒᵖ ⥤ Type w} {x y : PresheafElements P} (f : x ⟶ y) :
    IsIso f ↔ IsIso f.hom :=
  ⟨fun ⟨⟨g, hfg, hgf⟩⟩ ↦ ⟨⟨g.hom, congrArg Hom.hom hfg, congrArg Hom.hom hgf⟩⟩,
    fun h ↦ by
      have : IsIso ((fst P).map f) := h
      exact Functor.IsDiscreteFibration.isIso_of_map_isIso (fst P) f⟩

/-! ### Identification with `P.Elementsᵒᵖ`, slice categories, and presheaf slices -/

/-- Canonical functor from `PresheafElements P` to the opposite of `P.Elements`. -/
@[implicit_reducible, simps]
def toElementsOp (P : Cᵒᵖ ⥤ Type w) : PresheafElements P ⥤ P.Elementsᵒᵖ where
  obj x := op (P.elementsMk (op x.base) x.val)
  map f := (Functor.Elements.homMk f.hom.op f.map_val).op

/-- Definitional expansion of `PresheafElements.toElementsOp`. -/
lemma toElementsOp_def (P : Cᵒᵖ ⥤ Type w) :
    toElementsOp P =
      { obj := fun x ↦ op (P.elementsMk (op x.base) x.val)
        map := fun f ↦ (Functor.Elements.homMk f.hom.op f.map_val).op } := rfl

/-- Canonical inverse functor from `P.Elementsᵒᵖ` to `PresheafElements P`. -/
@[implicit_reducible, simps]
def fromElementsOp (P : Cᵒᵖ ⥤ Type w) : P.Elementsᵒᵖ ⥤ PresheafElements P where
  obj X := ⟨X.unop.obj.unop, X.unop.val⟩
  map f := ⟨f.unop.hom.unop, f.unop.map_val⟩

/-- Definitional expansion of `PresheafElements.fromElementsOp`. -/
lemma fromElementsOp_def (P : Cᵒᵖ ⥤ Type w) :
    fromElementsOp P =
      { obj := fun X ↦ ⟨X.unop.obj.unop, X.unop.val⟩
        map := fun f ↦ ⟨f.unop.hom.unop, f.unop.map_val⟩ } := rfl

@[grind =]
lemma toElementsOp_comp_fromElementsOp (P : Cᵒᵖ ⥤ Type w) :
    toElementsOp P ⋙ fromElementsOp P = 𝟭 (PresheafElements P) := rfl

@[grind =]
lemma fromElementsOp_comp_toElementsOp (P : Cᵒᵖ ⥤ Type w) :
    fromElementsOp P ⋙ toElementsOp P = 𝟭 P.Elementsᵒᵖ := rfl

@[grind =]
lemma toElementsOp_comp_π_leftOp (P : Cᵒᵖ ⥤ Type w) :
    toElementsOp P ⋙ (Functor.Elements.π P).leftOp = fst P := rfl

/-- Strict isomorphism in `Cat` between `PresheafElements P` and `P.Elementsᵒᵖ`. -/
@[simps]
def isoElementsOp (P : Cᵒᵖ ⥤ Type w) :
    Cat.of (PresheafElements P) ≅ Cat.of P.Elementsᵒᵖ where
  hom := (toElementsOp P).toCatHom
  inv := (fromElementsOp P).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Equivalence of categories between `PresheafElements P` and `P.Elementsᵒᵖ`. -/
@[implicit_reducible, simps functor inverse]
def equivElementsOp (P : Cᵒᵖ ⥤ Type w) : PresheafElements P ≌ P.Elementsᵒᵖ where
  functor := toElementsOp P
  inverse := fromElementsOp P
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp x := by
    change (toElementsOp P).map (𝟙 x) ≫ 𝟙 ((toElementsOp P).obj x) = 𝟙 ((toElementsOp P).obj x)
    rw [(toElementsOp P).map_id, Category.id_comp]

/-- Canonical functor from `PresheafElements (yoneda.obj a)` to the slice category `Over a`. -/
@[implicit_reducible, simps]
def yonedaToOver (a : C) : PresheafElements (yoneda.obj a) ⥤ Over a where
  obj x := Over.mk x.val
  map f := Over.homMk f.hom f.map_val

/-- Definitional expansion of `PresheafElements.yonedaToOver`. -/
lemma yonedaToOver_def (a : C) :
    yonedaToOver a = { obj := fun x ↦ Over.mk x.val, map := fun f ↦ Over.homMk f.hom f.map_val } :=
  rfl

/-- Canonical functor from the slice category `Over a` to `PresheafElements (yoneda.obj a)`. -/
@[implicit_reducible, simps]
def overToYoneda (a : C) : Over a ⥤ PresheafElements (yoneda.obj a) where
  obj U := ⟨U.left, U.hom⟩
  map φ := ⟨φ.left, Over.w φ⟩

/-- Definitional expansion of `PresheafElements.overToYoneda`. -/
lemma overToYoneda_def (a : C) :
    overToYoneda a = { obj := fun U ↦ ⟨U.left, U.hom⟩, map := fun φ ↦ ⟨φ.left, Over.w φ⟩ } := rfl

@[grind =]
lemma yonedaToOver_comp_overToYoneda (a : C) :
    yonedaToOver a ⋙ overToYoneda a = 𝟭 (PresheafElements (yoneda.obj a)) := rfl

@[grind =]
lemma overToYoneda_comp_yonedaToOver (a : C) :
    overToYoneda a ⋙ yonedaToOver a = 𝟭 (Over a) := by
  have hobj : ∀ U : Over a, (overToYoneda a ⋙ yonedaToOver a).obj U = U := by
    rintro ⟨l, ⟨⟨⟩⟩, h⟩; rfl
  refine Functor.ext hobj (fun U V φ ↦ ?_)
  ext
  change φ.left = (eqToHom (hobj U)).left ≫ φ.left ≫ (eqToHom (hobj V).symm).left
  rw [Over.eqToHom_left, Over.eqToHom_left]
  simp

@[grind =]
lemma yonedaToOver_comp_forget (a : C) :
    yonedaToOver a ⋙ Over.forget a = fst (yoneda.obj a) := rfl

@[grind =]
lemma overToYoneda_comp_fst (a : C) :
    overToYoneda a ⋙ fst (yoneda.obj a) = Over.forget a := rfl

/-- Strict isomorphism in `Cat` identifying $\Sigma(\mathcal{C}, \mathcal{Y}^a)$ with the slice
category `Over a`. -/
@[simps]
def yonedaIsoOver (a : C) :
    Cat.of (PresheafElements (yoneda.obj a)) ≅ Cat.of (Over a) where
  hom := (yonedaToOver a).toCatHom
  inv := (overToYoneda a).toCatHom
  hom_inv_id := rfl
  inv_hom_id := congrArg Functor.toCatHom (overToYoneda_comp_yonedaToOver a)

/-- Equivalence of categories identifying `PresheafElements (yoneda.obj a)` with `Over a`. -/
@[implicit_reducible, simps! functor inverse]
def yonedaEquivOver (a : C) : PresheafElements (yoneda.obj a) ≌ Over a :=
  Cat.equivOfIso (yonedaIsoOver a)

/-- Equivalence between the slice category `Over P` of presheaves over `P : Cᵒᵖ ⥤ Type v₁` and the
category of presheaves `(PresheafElements P)ᵒᵖ ⥤ Type v₁` on `PresheafElements P`. -/
@[implicit_reducible]
noncomputable def overPresheafEquiv (P : Cᵒᵖ ⥤ Type v₁) :
    Over P ≌ ((PresheafElements P)ᵒᵖ ⥤ Type v₁) :=
  (overEquivPresheafCostructuredArrow P).trans
    (((equivElementsOp P).trans
      (Functor.Elements.costructuredArrowYonedaEquivalence P)).symm.op.congrLeft)

/-! ### Functoriality of $\Sigma(\mathcal{C}, -)$ -/

/-- Functorial action $\Sigma(\mathcal{C}, -)_1(\eta) : \Sigma(\mathcal{C}, P) \to
\Sigma(\mathcal{C}, Q)$ of a natural transformation `η : P ⟶ Q`, mapping `(a, u)` to `(a, η_a(u))`
and preserving underlying base morphisms. -/
@[implicit_reducible, simps]
def map {P Q : Cᵒᵖ ⥤ Type w} (η : P ⟶ Q) : PresheafElements P ⥤ PresheafElements Q where
  obj x := ⟨x.base, η.app (op x.base) x.val⟩
  map {x y} f :=
    { hom := f.hom
      map_val := by simpa [f.map_val] using (NatTrans.naturality_apply η f.hom.op y.val).symm }

/-- Definitional expansion of `PresheafElements.map`. -/
lemma map_def {P Q : Cᵒᵖ ⥤ Type w} (η : P ⟶ Q) :
    map η =
      { obj := fun x ↦ ⟨x.base, η.app (op x.base) x.val⟩
        map := fun {_ y} f ↦
          { hom := f.hom
            map_val := by
              simpa [f.map_val] using (NatTrans.naturality_apply η f.hom.op y.val).symm } } := rfl

/-- `PresheafElements.map` sends the identity natural transformation to the identity functor. -/
@[simp, grind =]
theorem map_id_eq (P : Cᵒᵖ ⥤ Type w) : map (𝟙 P) = 𝟭 (PresheafElements P) := rfl

/-- `PresheafElements.map` preserves composition of natural transformations strictly. -/
@[simp, grind =]
theorem map_comp_eq {P Q S : Cᵒᵖ ⥤ Type w} (η : P ⟶ Q) (θ : Q ⟶ S) :
    map (η ≫ θ) = map η ⋙ map θ := rfl

/-- `PresheafElements.map η` commutes strictly with the base projections `PresheafElements.fst`. -/
@[simp, grind =]
theorem map_comp_fst {P Q : Cᵒᵖ ⥤ Type w} (η : P ⟶ Q) :
    map η ⋙ fst Q = fst P := rfl

/-- Compatibility of `PresheafElements.map` with `NatTrans.mapElements` under `toElementsOp`. -/
theorem map_comp_toElementsOp {P Q : Cᵒᵖ ⥤ Type w} (η : P ⟶ Q) :
    map η ⋙ toElementsOp Q = toElementsOp P ⋙ (NatTrans.mapElements η).op := rfl

/-- Isomorphism of categories of elements induced by a natural isomorphism of presheaves. -/
@[simps]
def mapIso {P Q : Cᵒᵖ ⥤ Type w} (e : P ≅ Q) :
    Cat.of (PresheafElements P) ≅ Cat.of (PresheafElements Q) where
  hom := (map e.hom).toCatHom
  inv := (map e.inv).toCatHom
  hom_inv_id := Cat.ext (by
    change map e.hom ⋙ map e.inv = 𝟭 (PresheafElements P)
    rw [← map_comp_eq, e.hom_inv_id, map_id_eq])
  inv_hom_id := Cat.ext (by
    change map e.inv ⋙ map e.hom = 𝟭 (PresheafElements Q)
    rw [← map_comp_eq, e.inv_hom_id, map_id_eq])

end Basic

end PresheafElements

/-- The functor $\Sigma(\mathcal{C}, -) : \mathrm{PSh}(\mathcal{C}) \to \mathbf{Cat}$ sending a
presheaf `P : Cᵒᵖ ⥤ Type w` to `Cat.of (PresheafElements P)` and a natural transformation
`η : P ⟶ Q` to `(PresheafElements.map η).toCatHom`. -/
@[implicit_reducible, simps]
def presheafElementsFunctor (C : Type u₁) [Category.{v₁} C] :
    (Cᵒᵖ ⥤ Type w) ⥤ Cat.{v₁, max u₁ w} where
  obj P := Cat.of (PresheafElements P)
  map η := (PresheafElements.map η).toCatHom
  map_id P := congrArg Functor.toCatHom (PresheafElements.map_id_eq P)
  map_comp η θ := congrArg Functor.toCatHom (PresheafElements.map_comp_eq η θ)

/-- Definitional expansion of `presheafElementsFunctor`. -/
lemma presheafElementsFunctor_def (C : Type u₁) [Category.{v₁} C] :
    presheafElementsFunctor.{w} C =
      { obj := fun P ↦ Cat.of (PresheafElements P)
        map := fun η ↦ (PresheafElements.map η).toCatHom
        map_id := fun P ↦ congrArg Functor.toCatHom (PresheafElements.map_id_eq P)
        map_comp := fun η θ ↦ congrArg Functor.toCatHom (PresheafElements.map_comp_eq η θ) } := rfl

end CategoryOfElements

/-! ### Graph-pullback presheaf $R^F$, product set, and functor-category presheaf $\Pi R$ -/

section GraphAndProductSet

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The graph-pullback presheaf $R^F : \mathcal{C}^{\mathrm{op}} \to \mathbf{Set}$ associated to a
presheaf `R : (C × D)ᵒᵖ ⥤ Type w` and a functor `F : C ⥤ D`, sending `op a` to
`R.obj (op (a, F.obj a))` and `f.op` to `R.map (f ×ₘ F.map f).op`. -/
@[implicit_reducible, simps -isSimp]
def graphPresheaf (R : (C × D)ᵒᵖ ⥤ Type w) (F : C ⥤ D) : Cᵒᵖ ⥤ Type w where
  obj a := R.obj (op (unop a, F.obj (unop a)))
  map f := R.map (f.unop ×ₘ F.map f.unop).op
  map_id a := by
    have h : (𝟙 a).unop ×ₘ F.map (𝟙 a).unop = 𝟙 (unop a, F.obj (unop a)) := by
      rw [unop_id, F.map_id]
      rfl
    rw [h, op_id, R.map_id]
  map_comp f g := by
    have h : (f ≫ g).unop ×ₘ F.map (f ≫ g).unop =
        (g.unop ×ₘ F.map g.unop) ≫ (f.unop ×ₘ F.map f.unop) := by
      rw [unop_comp, F.map_comp]
      rfl
    rw [h, op_comp, R.map_comp]

/-- Definitional expansion of `graphPresheaf`. -/
lemma graphPresheaf_def (R : (C × D)ᵒᵖ ⥤ Type w) (F : C ⥤ D) :
    graphPresheaf R F =
      { obj := fun a ↦ R.obj (op (unop a, F.obj (unop a)))
        map := fun f ↦ R.map (f.unop ×ₘ F.map f.unop).op
        map_id := (graphPresheaf R F).map_id
        map_comp := (graphPresheaf R F).map_comp } := rfl

/-- Object evaluation of `graphPresheaf R F` on `op a`. -/
@[simp, grind =]
lemma graphPresheaf_obj_op (R : (C × D)ᵒᵖ ⥤ Type w) (F : C ⥤ D) (a : C) :
    (graphPresheaf R F).obj (op a) = R.obj (op (a, F.obj a)) := rfl

/-- Morphism action of `graphPresheaf R F` on `f.op`. -/
@[simp, grind =]
lemma graphPresheaf_map_op (R : (C × D)ᵒᵖ ⥤ Type w) (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    (graphPresheaf R F).map f.op = R.map (f ×ₘ F.map f).op := rfl

/-- Contravariant natural transformation `graphPresheaf R G ⟶ graphPresheaf R F` induced by a
natural transformation `η : F ⟶ G`, acting at `op a` via `R.map (𝟙 a ×ₘ η.app a).op`. -/
@[simps]
def graphPresheafMap (R : (C × D)ᵒᵖ ⥤ Type w) {F G : C ⥤ D} (η : F ⟶ G) :
    graphPresheaf R G ⟶ graphPresheaf R F where
  app a := R.map (𝟙 (unop a) ×ₘ η.app (unop a)).op
  naturality {_ _} f := by
    change R.map (f.unop ×ₘ G.map f.unop).op ≫ R.map (𝟙 _ ×ₘ η.app _).op =
      R.map (𝟙 _ ×ₘ η.app _).op ≫ R.map (f.unop ×ₘ F.map f.unop).op
    rw [← R.map_comp, ← R.map_comp, ← op_comp, ← op_comp]
    congr 2
    ext <;> simp [η.naturality f.unop]

/-- Definitional expansion of `graphPresheafMap`. -/
lemma graphPresheafMap_def (R : (C × D)ᵒᵖ ⥤ Type w) {F G : C ⥤ D} (η : F ⟶ G) :
    graphPresheafMap R η =
      { app := fun a ↦ R.map (𝟙 (unop a) ×ₘ η.app (unop a)).op
        naturality := (graphPresheafMap R η).naturality } := rfl

@[simp, grind =]
lemma graphPresheafMap_id (R : (C × D)ᵒᵖ ⥤ Type w) (F : C ⥤ D) :
    graphPresheafMap R (𝟙 F) = 𝟙 (graphPresheaf R F) := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  change R.map (𝟙 (unop a) ×ₘ 𝟙 (F.obj (unop a))).op = 𝟙 (R.obj (op (unop a, F.obj (unop a))))
  have h : 𝟙 (unop a) ×ₘ 𝟙 (F.obj (unop a)) = 𝟙 (unop a, F.obj (unop a)) := rfl
  rw [h, op_id, R.map_id]

@[simp, grind =]
lemma graphPresheafMap_comp (R : (C × D)ᵒᵖ ⥤ Type w) {F G H : C ⥤ D} (η : F ⟶ G) (θ : G ⟶ H) :
    graphPresheafMap R (η ≫ θ) = graphPresheafMap R θ ≫ graphPresheafMap R η := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  change R.map (𝟙 (unop a) ×ₘ (η.app (unop a) ≫ θ.app (unop a))).op =
    R.map (𝟙 (unop a) ×ₘ θ.app (unop a)).op ≫ R.map (𝟙 (unop a) ×ₘ η.app (unop a)).op
  have h : 𝟙 (unop a) ×ₘ (η.app (unop a) ≫ θ.app (unop a)) =
      (𝟙 (unop a) ×ₘ η.app (unop a)) ≫ (𝟙 (unop a) ×ₘ θ.app (unop a)) := by
    ext <;> simp
  rw [h, op_comp, R.map_comp]

/-- The product set $\prod_{a \in \mathrm{Ob}_{\mathcal{C}}} P_0(a)$ of a presheaf
`P : Cᵒᵖ ⥤ Type w`, consisting of families `Φ : ∀ a : C, P.obj (op a)` compatible with every
base morphism `f : a ⟶ b` via `P.map f.op (Φ b) = Φ a`. -/
@[implicit_reducible]
def presheafProductSet (P : Cᵒᵖ ⥤ Type w) : Set (∀ a : C, P.obj (op a)) :=
  { Φ | ∀ ⦃a b : C⦄ (f : a ⟶ b), P.map f.op (Φ b) = Φ a }

/-- Definitional expansion of `presheafProductSet`. -/
lemma presheafProductSet_def (P : Cᵒᵖ ⥤ Type w) :
    presheafProductSet P = { Φ | ∀ ⦃a b : C⦄ (f : a ⟶ b), P.map f.op (Φ b) = Φ a } := rfl

@[simp, grind =]
lemma mem_presheafProductSet_iff {P : Cᵒᵖ ⥤ Type w} {Φ : ∀ a : C, P.obj (op a)} :
    Φ ∈ presheafProductSet P ↔ ∀ ⦃a b : C⦄ (f : a ⟶ b), P.map f.op (Φ b) = Φ a := Iff.rfl

@[simp, grind =]
lemma presheafProductSet_map_val {P : Cᵒᵖ ⥤ Type w} (Φ : presheafProductSet P) {a b : C}
    (f : a ⟶ b) : P.map f.op (Φ.1 b) = Φ.1 a :=
  Φ.2 f

/-- Pointwise extensionality for elements of `presheafProductSet P`. -/
@[ext]
lemma presheafProductSet_ext {P : Cᵒᵖ ⥤ Type w} {Φ Ψ : presheafProductSet P}
    (h : ∀ a : C, Φ.1 a = Ψ.1 a) : Φ = Ψ :=
  Subtype.ext (funext h)

/-- Canonical bijection between `presheafProductSet P` and Mathlib's `P.sections`. -/
def presheafProductSetEquivSections (P : Cᵒᵖ ⥤ Type w) :
    presheafProductSet P ≃ P.sections where
  toFun Φ := ⟨fun X ↦ Φ.1 X.unop, fun {_ _} g ↦ Φ.2 g.unop⟩
  invFun s := ⟨fun a ↦ s.1 (op a), fun {_ _} f ↦ s.2 f.op⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `presheafProductSetEquivSections`. -/
lemma presheafProductSetEquivSections_def (P : Cᵒᵖ ⥤ Type w) :
    presheafProductSetEquivSections P =
      { toFun := fun Φ ↦ ⟨fun X ↦ Φ.1 X.unop, fun {_ _} g ↦ Φ.2 g.unop⟩
        invFun := fun s ↦ ⟨fun a ↦ s.1 (op a), fun {_ _} f ↦ s.2 f.op⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
lemma presheafProductSetEquivSections_apply (P : Cᵒᵖ ⥤ Type w) (Φ : presheafProductSet P) :
    presheafProductSetEquivSections P Φ = ⟨fun X ↦ Φ.1 X.unop, fun {_ _} g ↦ Φ.2 g.unop⟩ := rfl

@[simp, grind =]
lemma presheafProductSetEquivSections_symm_apply (P : Cᵒᵖ ⥤ Type w) (s : P.sections) :
    (presheafProductSetEquivSections P).symm s =
      ⟨fun a ↦ s.1 (op a), fun {_ _} f ↦ s.2 f.op⟩ := rfl

/-- Pushforward of `presheafProductSet` along a natural transformation `η : P ⟶ Q`. -/
@[simps coe]
def presheafProductSetMap {P Q : Cᵒᵖ ⥤ Type w} (η : P ⟶ Q)
    (Φ : presheafProductSet P) : presheafProductSet Q :=
  ⟨fun a ↦ η.app (op a) (Φ.1 a), fun {_ _} f ↦ by rw [← NatTrans.naturality_apply, Φ.2 f]⟩

/-- Definitional expansion of `presheafProductSetMap`. -/
lemma presheafProductSetMap_def {P Q : Cᵒᵖ ⥤ Type w} (η : P ⟶ Q) (Φ : presheafProductSet P) :
    (presheafProductSetMap η Φ).1 = fun a ↦ η.app (op a) (Φ.1 a) := rfl

/-- Canonical bijection between elements of `presheafProductSet P` and strict functorial sections
`s : C ⥤ PresheafElements P` of `PresheafElements.fst P`. -/
@[simps! apply_coe]
def presheafProductSetEquivFstSections (P : Cᵒᵖ ⥤ Type w) :
    presheafProductSet P ≃ { s : C ⥤ PresheafElements P // s ⋙ PresheafElements.fst P = 𝟭 C } where
  toFun Φ := ⟨{ obj := fun a ↦ ⟨a, Φ.1 a⟩, map := fun f ↦ ⟨f, Φ.2 f⟩ }, rfl⟩
  invFun s :=
    ⟨fun a ↦ P.map (eqToHom (congrArg op (Functor.congr_obj s.2 a))) (s.1.obj a).val,
      fun {a b} f ↦ by
        have ha : (s.1.obj a).base = a := Functor.congr_obj s.2 a
        have hb : (s.1.obj b).base = b := Functor.congr_obj s.2 b
        have hf : (s.1.map f).hom = eqToHom ha ≫ f ≫ eqToHom hb.symm := Functor.congr_hom s.2 f
        have hval := congrArg (P.map (eqToHom (congrArg op ha))) (s.1.map f).map_val
        rw [hf, op_comp, op_comp, eqToHom_op, eqToHom_op, P.map_comp, P.map_comp] at hval
        dsimp only [types_comp_apply] at hval
        rw [← types_comp_apply (P.map _) (P.map _), ← P.map_comp, eqToHom_trans, eqToHom_refl,
          P.map_id, types_id_apply] at hval
        exact hval⟩
  left_inv Φ := by ext a; simp
  right_inv := by
    rintro ⟨s, hs⟩
    refine Subtype.ext ?_
    have hobj : ∀ a : C, (⟨a, P.map (eqToHom (congrArg op (Functor.congr_obj hs a)))
        (s.obj a).val⟩ : PresheafElements P) = s.obj a := by
      intro a
      have ha : (s.obj a).base = a := Functor.congr_obj hs a
      refine PresheafElements.ext ha.symm ?_
      rw [← types_comp_apply (P.map _) (P.map _), ← P.map_comp, eqToHom_trans, eqToHom_refl,
        P.map_id, types_id_apply]
    refine Functor.ext hobj (fun a b f ↦ ?_)
    ext
    have ha : (s.obj a).base = a := Functor.congr_obj hs a
    have hb : (s.obj b).base = b := Functor.congr_obj hs b
    have hf : (s.map f).hom = eqToHom ha ≫ f ≫ eqToHom hb.symm := Functor.congr_hom hs f
    simp [PresheafElements.eqToHom_hom, hf]

/-- Well-definedness of the contravariant action of `Π R` on morphisms: for any natural
transformation `η : F ⟶ G` and `Φ : presheafProductSet (graphPresheaf R G)`, the family
`fun a ↦ R.map (𝟙 a ×ₘ η.app a).op (Φ.1 a)` belongs to
`presheafProductSet (graphPresheaf R F)`. -/
theorem piPresheaf_map_mem (R : (C × D)ᵒᵖ ⥤ Type w) {F G : C ⥤ D} (η : F ⟶ G)
    (Φ : presheafProductSet (graphPresheaf R G)) :
    (fun a : C ↦ R.map (𝟙 a ×ₘ η.app a).op (Φ.1 a)) ∈ presheafProductSet (graphPresheaf R F) :=
  (presheafProductSetMap (graphPresheafMap R η) Φ).2

/-- The functor-category presheaf $\Pi R : \mathrm{Fun}(\mathcal{C}, \mathcal{D})^{\mathrm{op}} \to
\mathbf{Set}$ sending `op F` to `presheafProductSet (graphPresheaf R F)` and `η.op` (for
`η : F ⟶ G`) to componentwise action by `R.map (𝟙 a ×ₘ η.app a).op`. -/
@[implicit_reducible, simps -isSimp]
def piPresheaf (R : (C × D)ᵒᵖ ⥤ Type w) : (C ⥤ D)ᵒᵖ ⥤ Type (max u₁ w) where
  obj F := presheafProductSet (graphPresheaf R (unop F))
  map f := TypeCat.ofHom fun Φ ↦
    ⟨fun a ↦ R.map (𝟙 a ×ₘ f.unop.app a).op (Φ.1 a), piPresheaf_map_mem R f.unop Φ⟩
  map_id F := by
    ext Φ a
    change R.map (𝟙 a ×ₘ 𝟙 ((unop F).obj a)).op (Φ.1 a) = Φ.1 a
    have h : 𝟙 a ×ₘ 𝟙 ((unop F).obj a) = 𝟙 (a, (unop F).obj a) := rfl
    rw [h, op_id, R.map_id, types_id_apply]
  map_comp f g := by
    ext Φ a
    change R.map (𝟙 a ×ₘ (g.unop.app a ≫ f.unop.app a)).op (Φ.1 a) =
      R.map (𝟙 a ×ₘ g.unop.app a).op (R.map (𝟙 a ×ₘ f.unop.app a).op (Φ.1 a))
    have h : 𝟙 a ×ₘ (g.unop.app a ≫ f.unop.app a) =
        (𝟙 a ×ₘ g.unop.app a) ≫ (𝟙 a ×ₘ f.unop.app a) := by
      ext <;> simp
    rw [h, op_comp, R.map_comp, types_comp_apply]

/-- Definitional expansion of `piPresheaf`. -/
lemma piPresheaf_def (R : (C × D)ᵒᵖ ⥤ Type w) :
    piPresheaf R =
      { obj := fun F ↦ presheafProductSet (graphPresheaf R (unop F))
        map := fun f ↦ TypeCat.ofHom fun Φ ↦
          ⟨fun a ↦ R.map (𝟙 a ×ₘ f.unop.app a).op (Φ.1 a), piPresheaf_map_mem R f.unop Φ⟩
        map_id := (piPresheaf R).map_id
        map_comp := (piPresheaf R).map_comp } := rfl

@[simp, grind =]
lemma piPresheaf_obj_op (R : (C × D)ᵒᵖ ⥤ Type w) (F : C ⥤ D) :
    (piPresheaf R).obj (op F) = presheafProductSet (graphPresheaf R F) := rfl

@[simp, grind =]
lemma piPresheaf_map_val (R : (C × D)ᵒᵖ ⥤ Type w) {X Y : (C ⥤ D)ᵒᵖ} (f : X ⟶ Y)
    (Φ : (piPresheaf R).obj X) (a : C) :
    (((piPresheaf R).map f) Φ).1 a = R.map (𝟙 a ×ₘ f.unop.app a).op (Φ.1 a) := rfl

/-- Componentwise action of `(piPresheaf R).map η.op` for a natural transformation `η : F ⟶ G`. -/
@[grind =]
lemma piPresheaf_map_op_val (R : (C × D)ᵒᵖ ⥤ Type w) {F G : C ⥤ D} (η : F ⟶ G)
    (Φ : presheafProductSet (graphPresheaf R G)) (a : C) :
    (((piPresheaf R).map η.op) Φ).1 a = R.map (𝟙 a ×ₘ η.app a).op (Φ.1 a) := rfl

end GraphAndProductSet

/-! ### Pullback presheaf $P^\Sigma$ and second projection $\mathtt{pr}_2^P$ -/

namespace PresheafElements

section SecondProjection

variable {C : Type u₁} [Category.{v₁} C]

/-- The pullback presheaf $P^\Sigma : \Sigma(\mathcal{C}, P)^{\mathrm{op}} \to \mathbf{Set}$
sending `(a, u)` to `P.obj (op a)` and `f* : (a, u) ⟶ (b, v)` to `P.map f.op`. -/
@[implicit_reducible, simps -isSimp]
def pullbackPresheaf (P : Cᵒᵖ ⥤ Type w) : (PresheafElements P)ᵒᵖ ⥤ Type w where
  obj x := P.obj (op (unop x).base)
  map f := P.map f.unop.hom.op
  map_id x := P.map_id (op (unop x).base)
  map_comp f g := P.map_comp f.unop.hom.op g.unop.hom.op

/-- Definitional expansion of `PresheafElements.pullbackPresheaf`. -/
lemma pullbackPresheaf_def (P : Cᵒᵖ ⥤ Type w) :
    pullbackPresheaf P =
      { obj := fun x ↦ P.obj (op (unop x).base)
        map := fun f ↦ P.map f.unop.hom.op
        map_id := fun x ↦ P.map_id (op (unop x).base)
        map_comp := fun f g ↦ P.map_comp f.unop.hom.op g.unop.hom.op } := rfl

@[simp, grind =]
lemma pullbackPresheaf_obj_op (P : Cᵒᵖ ⥤ Type w) (x : PresheafElements P) :
    (pullbackPresheaf P).obj (op x) = P.obj (op x.base) := rfl

@[simp, grind =]
lemma pullbackPresheaf_map_op (P : Cᵒᵖ ⥤ Type w) {x y : PresheafElements P} (f : x ⟶ y) :
    (pullbackPresheaf P).map f.op = P.map f.hom.op := rfl

/-- Strict equality identifying `PresheafElements.pullbackPresheaf P` with `(fst P).op ⋙ P`. -/
theorem pullbackPresheaf_eq_fst_op_comp (P : Cᵒᵖ ⥤ Type w) :
    pullbackPresheaf P = (fst P).op ⋙ P := rfl

/-- Dependent second-projection family $\mathtt{pr}_2^P$ assigning `x.val : P.obj (op x.base)` to
each object `x : PresheafElements P`. -/
def sndFamily (P : Cᵒᵖ ⥤ Type w) :
    ∀ x : PresheafElements P, (pullbackPresheaf P).obj (op x) :=
  fun x ↦ x.val

/-- Definitional expansion of `PresheafElements.sndFamily`. -/
lemma sndFamily_def (P : Cᵒᵖ ⥤ Type w) : sndFamily P = fun x ↦ x.val := rfl

@[simp, grind =]
lemma sndFamily_apply (P : Cᵒᵖ ⥤ Type w) (x : PresheafElements P) :
    sndFamily P x = x.val := rfl

/-- The second-projection family `PresheafElements.sndFamily P` belongs to the product set
`presheafProductSet (PresheafElements.pullbackPresheaf P)`. -/
theorem sndFamily_mem_presheafProductSet (P : Cᵒᵖ ⥤ Type w) :
    sndFamily P ∈ presheafProductSet (pullbackPresheaf P) :=
  fun _ _ f ↦ f.map_val

/-- Bundled canonical second-projection element $\mathtt{pr}_2^P$ in
`presheafProductSet (PresheafElements.pullbackPresheaf P)`. -/
def sndSection (P : Cᵒᵖ ⥤ Type w) : presheafProductSet (pullbackPresheaf P) :=
  ⟨sndFamily P, sndFamily_mem_presheafProductSet P⟩

/-- Definitional expansion of `PresheafElements.sndSection`. -/
lemma sndSection_def (P : Cᵒᵖ ⥤ Type w) :
    sndSection P = ⟨sndFamily P, sndFamily_mem_presheafProductSet P⟩ := rfl

@[simp, grind =]
lemma sndSection_val_apply (P : Cᵒᵖ ⥤ Type w) (x : PresheafElements P) :
    (sndSection P).1 x = x.val := rfl

end SecondProjection

end PresheafElements

/-! ### Concrete non-vacuity and sharpness witnesses on `WalkingParallelPair` -/

section NonVacuity

open Limits WalkingParallelPair WalkingParallelPairHom

/-- `PresheafElements (yoneda.obj WalkingParallelPair.one)` has distinct objects, witnessing
nontriviality of the category of elements on a non-discrete base category. -/
theorem nontrivial_presheafElements_yoneda_walkingParallelPair :
    Nontrivial (PresheafElements (yoneda.obj WalkingParallelPair.one)) := by
  refine ⟨⟨zero, left⟩, ⟨zero, right⟩, ?_⟩
  intro h
  have hval : HEq left right := (PresheafElements.mk.inj h).2
  rw [heq_eq_eq] at hval
  nomatch hval

/-- `PresheafElements (yoneda.obj WalkingParallelPair.one)` admits non-identity morphisms that are
not isomorphisms. -/
theorem exists_nonIso_hom_presheafElements_yoneda_walkingParallelPair :
    ∃ (x y : PresheafElements (yoneda.obj WalkingParallelPair.one)) (f : x ⟶ y),
      x ≠ y ∧ ¬ IsIso f := by
  let x : PresheafElements (yoneda.obj one) := ⟨zero, left⟩
  let y : PresheafElements (yoneda.obj one) := ⟨one, 𝟙 one⟩
  let f : x ⟶ y := PresheafElements.homMk (left : zero ⟶ one)
  refine ⟨x, y, f, ?_, ?_⟩
  · intro hxy
    have hb : zero = one := congrArg PresheafElements.base hxy
    nomatch hb
  · intro hf
    rw [PresheafElements.isIso_iff_isIso_hom] at hf
    have hinv : one ⟶ zero := inv (left : zero ⟶ one)
    nomatch hinv

/-- `presheafProductSet (yoneda.obj WalkingParallelPair.one)` is empty because `left ≠ right`
obstructs global sections, whereas pulling back to `PresheafElements` produces a nonempty product
set via `PresheafElements.sndSection`. -/
theorem isEmpty_and_nonempty_pullback_presheafProductSet_walkingParallelPair :
    IsEmpty (presheafProductSet (yoneda.obj WalkingParallelPair.one)) ∧
      Nonempty (presheafProductSet
        (PresheafElements.pullbackPresheaf (yoneda.obj WalkingParallelPair.one))) := by
  refine ⟨⟨fun Φ ↦ ?_⟩, ⟨PresheafElements.sndSection _⟩⟩
  have h1 : Φ.1 one = 𝟙 one := by
    rcases Φ.1 one with _ | _ | _
    rfl
  have hleft : (left : zero ⟶ one) = Φ.1 zero := by
    simpa [h1] using Φ.2 (left : zero ⟶ one)
  have hright : (right : zero ⟶ one) = Φ.1 zero := by
    simpa [h1] using Φ.2 (right : zero ⟶ one)
  have hlr : (left : zero ⟶ one) = right := hleft.trans hright.symm
  nomatch hlr

/-- Concrete presheaf on `WalkingParallelPair` sending `op one` to `Bool × Bool`, `op zero` to
`Bool`, `left.op` to `Prod.fst`, and `right.op` to `Prod.snd`. -/
@[implicit_reducible]
def parallelPairBoolPresheaf : WalkingParallelPairᵒᵖ ⥤ Type where
  obj X :=
    match unop X with
    | zero => Bool
    | one => Bool × Bool
  map {X Y} f :=
    match X, Y, f.unop with
    | op one, op zero, left => TypeCat.ofHom _root_.Prod.fst
    | op one, op zero, right => TypeCat.ofHom _root_.Prod.snd
    | op zero, op zero, WalkingParallelPairHom.id zero => 𝟙 Bool
    | op one, op one, WalkingParallelPairHom.id one => 𝟙 (Bool × Bool)
  map_id X := by
    rcases X with ⟨_ | _⟩ <;> rfl
  map_comp {X Y Z} f g := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> rcases Z with ⟨_ | _⟩ <;>
      rcases f with ⟨_ | _ | _⟩ <;> rcases g with ⟨_ | _ | _⟩ <;> rfl

/-- The product set `presheafProductSet parallelPairBoolPresheaf` has distinct compatible families
while the two parallel restriction maps `left.op` and `right.op` act distinctly. -/
theorem nontrivial_presheafProductSet_parallelPairBoolPresheaf :
    Nontrivial (presheafProductSet parallelPairBoolPresheaf) ∧
      parallelPairBoolPresheaf.map (Quiver.Hom.op left) ≠
        parallelPairBoolPresheaf.map (Quiver.Hom.op right) := by
  let mkElem : Bool → presheafProductSet parallelPairBoolPresheaf := fun b ↦
    ⟨fun a ↦
      match a with
      | zero => b
      | one => (b, b),
      fun {x y} f ↦ by
        rcases x with _ | _ <;> rcases y with _ | _ <;> rcases f with _ | _ | _ <;> rfl⟩
  refine ⟨⟨mkElem false, mkElem true, ?_⟩, ?_⟩
  · intro h
    have h0 : (mkElem false).1 zero = (mkElem true).1 zero := congrArg (fun Φ ↦ Φ.1 zero) h
    nomatch h0
  · intro h
    have hval :
        parallelPairBoolPresheaf.map (Quiver.Hom.op left) ((true, false) : Bool × Bool) =
          parallelPairBoolPresheaf.map (Quiver.Hom.op right) ((true, false) : Bool × Bool) :=
      congr($h (true, false))
    nomatch hval

/-- Nontriviality of `(piPresheaf R).obj (op (𝟭 WalkingParallelPair))` for a genuine two-variable
presheaf `R` on `WalkingParallelPair × WalkingParallelPair`. -/
theorem nontrivial_piPresheaf_walkingParallelPair :
    Nontrivial ((piPresheaf
      ((CategoryTheory.Prod.fst WalkingParallelPair WalkingParallelPair).op ⋙
        parallelPairBoolPresheaf)).obj
      (op (𝟭 WalkingParallelPair))) := by
  obtain ⟨⟨Φ₁, Φ₂, hne⟩, _⟩ := nontrivial_presheafProductSet_parallelPairBoolPresheaf
  refine ⟨⟨Φ₁.1, fun {a b} f ↦ Φ₁.2 f⟩, ⟨Φ₂.1, fun {a b} f ↦ Φ₂.2 f⟩, ?_⟩
  intro h
  apply hne
  ext a
  exact congrArg (fun Ψ ↦ Ψ.1 a) h

end NonVacuity

end Papers.arxiv_2109_04239

module
/- Source paper attribution (adapted work):
   Authors: Chase Ford, Stefan Milius, and Lutz Schröder.
   Title: "Monads on Categories of Relational Structures", arXiv:2107.03880 (v1),
   https://arxiv.org/abs/2107.03880.
   Copyright © Matthew C. Ford and Stefan Milius and Lutz Schröder (2021),
   retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 disclaimer of warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors or licensor. -/

public import PaperLib.CategoryTheory.Presentable.Reflection
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Papers.arxiv_2107_03880.HornExamples

import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Symmetric Monoidal Closed Structure and Manhattan Tensor on Horn Models

Paper-level reflection theorem bridges, pointwise internal hom and symmetric monoidal closed
structure on `RelStr sig`, closed monoidal reflection on full reflective subcategories, and the
induced symmetric monoidal closed structure (Manhattan product) on `HornModel H`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `reflectiveOfClosedUnderLimitsAndPure`, `reflection_theorem_of_isClosedUnderCardinalPure`,
  `reflection_theorem_of_isClosedUnderSubobjects`, `reflectiveOfWeakVopenka`,
  `reflection_theorem_of_weakVopenkaPrinciple`: unconditional ZFC and Weak-Vopěnka bridges for the
  reflection theorem on locally `λ`-presentable categories.
- `relInternalHom`, `relEvalProj`, `relInternalHomFunctor`, `relTensorObj`, `relTensorUnit`,
  `instMonoidalCategoryRelStr`, `instSymmetricCategoryRelStr`, `relUniversalArrow`,
  `existsUnique_relUncurryRight`, `relTensorRightAdjunction`, `relTensorLeftAdjunction`,
  `instMonoidalClosedRelStr`: internal hom and symmetric monoidal closed structure on `RelStr sig`.
- `isModel_relInternalHom`, `hornInternalHomObj`, `hornInternalHom`,
  `reflectiveMonoidalCategory`, `reflectiveSymmetricCategory`, `reflectiveMonoidalClosed`,
  `instMonoidalCategoryHornModel`, `instSymmetricCategoryHornModel`,
  `instMonoidalClosedHornModel`, `instMonoidalHornReflector`, `hornTensorRightAdjunction`,
  `hornTensorLeftAdjunction`: reflective closed symmetric monoidal structure and Manhattan tensor
  on `HornModel H`.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 2, Section 3 (`sec:relationalstructures`), and Appendix A:
- `reflection_theorem_of_isClosedUnderCardinalPure`,
  `reflection_theorem_of_weakVopenkaPrinciple` ↔ `T:reflection`.
- `relInternalHom`, `relInternalHomFunctor` ↔ `D:internalhom`.
- `relUniversalArrow`, `existsUnique_relUncurryRight`, `relTensorRightAdjunction`,
  `instMonoidalClosedRelStr` ↔ `P:closedmonoidal` and its proof in Appendix A.
- `isModel_relInternalHom` ↔ `L:internalhom`.
- `reflectiveMonoidalCategory`, `reflectiveMonoidalClosed` ↔ `P:closed` (repaired under
  `[SymmetricCategory C]`; see `ReflectiveMonoidalCounterexample.lean` for finite non-symmetric
  biclosed counterexamples).
- `instMonoidalCategoryHornModel`, `instMonoidalClosedHornModel`,
  `hornTensorRightAdjunction` ↔ `c:tensor-refl`.

## Formalization Notes

In `monad-presentations.tex:2265–2271`, Proposition `P:closed` omits the assumption that `C` is
symmetric (or braided / closed under both internal homs), stating only that `C` is closed monoidal
with `[C, D] ∈ C'` for `C, D ∈ C'`. As literal non-symmetric statement, `P:closed` fails even on
finite biclosed monoidal posets (`Fin4Biclosed` loses any two-sided unit for `R(X ⊗ Y)`;
`Fin5Biclosed` retains the unit yet loses associativity). See
`ReflectiveMonoidalCounterexample.lean` for the machine-checked counterexamples and
`README.md#formalization-notes`
(Discrepancy 5); the formalization below repairs `P:closed` by adding `[SymmetricCategory C]`,
which suffices for the paper's symmetric application `c:tensor-refl` (`RelStr sig`).
-/

universe u v w u₁ v₁ u₂ v₂

@[expose] public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

/-! ### 1. Reflection Theorem Bridges -/

section ReflectionBridges
variable {C : Type u₁} [Category.{v₁} C] (P : ObjectProperty C) (lam : Cardinal.{w})
  [Fact lam.IsRegular] [IsCardinalLocallyPresentable C lam]
  [P.IsClosedUnderLimitsOfSize.{w, w}] [P.IsClosedUnderCardinalFilteredColimits lam]

/-- Unconditional ZFC reflector for a full subcategory of a locally `lam`-presentable category
closed under `{w, w}`-limits, `lam`-filtered colimits, and `μ`-pure subobjects. -/
@[instance_reducible]
noncomputable def reflectiveOfClosedUnderLimitsAndPure
    (μ : Cardinal.{w}) [Fact μ.IsRegular] [P.IsClosedUnderCardinalPure μ] : Reflective P.ι :=
  ObjectProperty.reflectiveOfIsClosedUnderLimitsOfIsClosedUnderCardinalPure P lam μ

/-- Unconditional ZFC reflection and local `lam`-presentability theorem for full subcategories
closed under `{w, w}`-limits, `lam`-filtered colimits, and `μ`-pure subobjects. -/
theorem reflection_theorem_of_isClosedUnderCardinalPure
    (μ : Cardinal.{w}) [Fact μ.IsRegular] [P.IsClosedUnderCardinalPure μ] :
    Nonempty (Reflective P.ι) ∧ IsCardinalLocallyPresentable P.FullSubcategory lam :=
  ⟨⟨ObjectProperty.reflectiveOfIsClosedUnderLimitsOfIsClosedUnderCardinalPure P lam μ⟩,
    ObjectProperty.isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderCardinalPure
      P lam μ⟩

/-- Unconditional ZFC reflection and local `lam`-presentability theorem for subobject-closed full
subcategories closed under `{w, w}`-limits and `lam`-filtered colimits. -/
theorem reflection_theorem_of_isClosedUnderSubobjects [P.IsClosedUnderSubobjects] :
    Nonempty (Reflective P.ι) ∧ IsCardinalLocallyPresentable P.FullSubcategory lam :=
  ⟨⟨ObjectProperty.reflectiveOfIsClosedUnderLimitsOfIsClosedUnderSubobjects P lam⟩,
    ObjectProperty.isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderSubobjects
      P lam⟩

/-- Reflector for an arbitrary `{w, w}`-limit-closed full subcategory of a locally
`lam`-presentable category assuming `WeakVopenkaPrinciple.{w}`. -/
@[instance_reducible]
noncomputable def reflectiveOfWeakVopenka
    (hWVP : WeakVopenkaPrinciple.{w}) : Reflective P.ι :=
  ObjectProperty.reflectiveOfWeakVopenkaPrinciple P lam hWVP

/-- Full reflection and local `lam`-presentability theorem for arbitrary limit- and
`lam`-filtered-colimit-closed full subcategories assuming `WeakVopenkaPrinciple.{w}`. -/
theorem reflection_theorem_of_weakVopenkaPrinciple (hWVP : WeakVopenkaPrinciple.{w}) :
    Nonempty (Reflective P.ι) ∧ IsCardinalLocallyPresentable P.FullSubcategory lam :=
  ⟨⟨ObjectProperty.reflectiveOfWeakVopenkaPrinciple P lam hWVP⟩,
    ObjectProperty.isCardinalLocallyPresentable_of_weakVopenkaPrinciple P lam hWVP⟩

end ReflectionBridges

/-! ### 2. Internal Hom and Symmetric Monoidal Closed Structure on `RelStr sig` -/

section RelStrMonoidalClosed
variable {sig : RelSignature.{u}}

/-- Pointwise internal hom `[X, Y]` of relational structures `X, Y : RelStr sig`, carried by
`X ⟶ Y` with edges `e` whose pointwise evaluations `g ↦ g x` lie in `Y.edges` for all `x : X`. -/
def relInternalHom (X Y : RelStr sig) : RelStr sig where
  carrier := X ⟶ Y
  edges := {e | ∀ x : X, e.map (fun g : X ⟶ Y ↦ g x) ∈ Y.edges}

/-- Elements of `relInternalHom X Y` coerce to functions `X → Y` as morphisms in `RelStr sig`. -/
instance instFunLikeRelInternalHom (X Y : RelStr sig) : FunLike (relInternalHom X Y) X Y :=
  RelStr.instFunLikeHom

lemma relInternalHom_def (X Y : RelStr sig) :
    relInternalHom X Y = ⟨X ⟶ Y, {e | ∀ x : X, e.map (fun g : X ⟶ Y ↦ g x) ∈ Y.edges}⟩ := rfl

@[grind =]
lemma relInternalHom_carrier (X Y : RelStr sig) :
    (relInternalHom X Y).carrier = (X ⟶ Y) := rfl

@[simp, grind =]
theorem mem_relInternalHom_edges_iff (X Y : RelStr sig) (e : RelEdge sig (relInternalHom X Y)) :
    e ∈ (relInternalHom X Y).edges ↔
      ∀ x : X, e.map (fun g : relInternalHom X Y ↦ g x) ∈ Y.edges := Iff.rfl

/-- Pointwise evaluation projection `π_x : [X, Y] ⟶ Y` sending `g ↦ g x`. -/
def relEvalProj (X Y : RelStr sig) (x : X) : relInternalHom X Y ⟶ Y :=
  ⟨fun g ↦ g x, fun _ he ↦ he x⟩

@[simp, grind =]
lemma relEvalProj_apply (X Y : RelStr sig) (x : X) (g : relInternalHom X Y) :
    relEvalProj X Y x g = g x := rfl

/-- Covariant internal hom functor `[X, -] : RelStr sig ⥤ RelStr sig` acting by post-composition. -/
def relInternalHomFunctor (X : RelStr sig) : RelStr sig ⥤ RelStr sig where
  obj Y := relInternalHom X Y
  map {Y Z} m :=
    ⟨fun g ↦ (g : X ⟶ Y) ≫ m, fun e he x ↦ by
      rcases e with ⟨α, args⟩
      exact m.map_edges (he x)⟩
  map_id _ := RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl
  map_comp _ _ := RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl

@[grind =]
lemma relInternalHomFunctor_obj (X Y : RelStr sig) :
    (relInternalHomFunctor X).obj Y = relInternalHom X Y := rfl

@[simp, grind =]
lemma relInternalHomFunctor_map_apply {X Y Z : RelStr sig} (m : Y ⟶ Z) (g : relInternalHom X Y) :
    (relInternalHomFunctor X).map m g = (g : X ⟶ Y) ≫ m := rfl

/-- Tensor product `X ⊗ Y` of relational structures `X, Y : RelStr sig` on `X × Y`, containing
edges that are constant in one coordinate and valid in the other coordinate. -/
def relTensorObj (X Y : RelStr sig) : RelStr sig where
  carrier := X × Y
  edges := {e | ((e.map Prod.fst).IsConstant ∧ e.map Prod.snd ∈ Y.edges) ∨
    ((e.map Prod.snd).IsConstant ∧ e.map Prod.fst ∈ X.edges)}

lemma relTensorObj_def (X Y : RelStr sig) :
    relTensorObj X Y = ⟨X × Y, {e | ((e.map Prod.fst).IsConstant ∧ e.map Prod.snd ∈ Y.edges) ∨
      ((e.map Prod.snd).IsConstant ∧ e.map Prod.fst ∈ X.edges)}⟩ := rfl

@[grind =]
lemma relTensorObj_carrier (X Y : RelStr sig) :
    (relTensorObj X Y).carrier = (X × Y) := rfl

@[simp, grind =]
theorem mem_relTensorObj_edges_iff (X Y : RelStr sig) (e : RelEdge sig (relTensorObj X Y)) :
    e ∈ (relTensorObj X Y).edges ↔
      ((e.map Prod.fst).IsConstant ∧ e.map Prod.snd ∈ Y.edges) ∨
        ((e.map Prod.snd).IsConstant ∧ e.map Prod.fst ∈ X.edges) := Iff.rfl

/-- Tensor product of morphisms `f ⊗ₘ g` in `RelStr sig`, carried by `Prod.map f g`. -/
def relTensorHom {X₁ Y₁ X₂ Y₂ : RelStr sig} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    relTensorObj X₁ X₂ ⟶ relTensorObj Y₁ Y₂ :=
  ⟨Prod.map f g, fun e he ↦ by
    rcases e with ⟨α, args⟩
    rcases he with ⟨⟨x, hx⟩, he₂⟩ | ⟨⟨y, hy⟩, he₁⟩
    · exact Or.inl ⟨⟨f x, fun i ↦ congrArg f (hx i)⟩, g.map_edges he₂⟩
    · exact Or.inr ⟨⟨g y, fun i ↦ congrArg g (hy i)⟩, f.map_edges he₁⟩⟩

@[simp, grind =]
lemma relTensorHom_apply {X₁ Y₁ X₂ Y₂ : RelStr sig} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : relTensorObj X₁ X₂) :
    relTensorHom f g p = (f p.1, g p.2) := rfl

/-- Monoidal unit `⟨PUnit, ∅⟩` of `RelStr sig` (free relational structure on one generator). -/
def relTensorUnit (sig : RelSignature.{u}) : RelStr sig := ⟨PUnit.{u + 1}, ∅⟩

@[grind =]
lemma relTensorUnit_carrier (sig : RelSignature.{u}) :
    (relTensorUnit sig).carrier = PUnit.{u + 1} := rfl

@[simp, grind =]
lemma relTensorUnit_edges (sig : RelSignature.{u}) :
    (relTensorUnit sig).edges = ∅ := rfl

private lemma isConstant_prod_iff {A B : Type*} (e : RelEdge sig (A × B)) :
    e.IsConstant ↔ (e.map Prod.fst).IsConstant ∧ (e.map Prod.snd).IsConstant :=
  ⟨fun h ↦ ⟨h.map Prod.fst, h.map Prod.snd⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), fun i ↦ Prod.ext (ha i) (hb i)⟩⟩

/-- Associator isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` in `RelStr sig`. -/
def relAssociator (X Y Z : RelStr sig) :
    relTensorObj (relTensorObj X Y) Z ≅ relTensorObj X (relTensorObj Y Z) :=
  RelStr.isoMk (Equiv.prodAssoc X Y Z) fun a ↦ by
    rcases a with ⟨α, args⟩
    let a₀ : RelEdge sig ((X × Y) × Z) := ⟨α, args⟩
    let b₀ : RelEdge sig (X × (Y × Z)) := a₀.map (Equiv.prodAssoc X Y Z)
    change b₀ ∈ (relTensorObj X (relTensorObj Y Z)).edges ↔
      a₀ ∈ (relTensorObj (relTensorObj X Y) Z).edges
    have h12 : (a₀.map Prod.fst).IsConstant ↔
        (a₀.map (Prod.fst ∘ Prod.fst)).IsConstant ∧ (a₀.map (Prod.snd ∘ Prod.fst)).IsConstant := by
      rw [isConstant_prod_iff, RelEdge.map_comp, RelEdge.map_comp]
    have h23 : (b₀.map Prod.snd).IsConstant ↔
        (a₀.map (Prod.snd ∘ Prod.fst)).IsConstant ∧ (a₀.map Prod.snd).IsConstant := by
      dsimp only [b₀]
      rw [isConstant_prod_iff, RelEdge.map_comp, RelEdge.map_comp, RelEdge.map_comp]
      rfl
    change ((b₀.map Prod.fst).IsConstant ∧
        (((b₀.map Prod.snd).map Prod.fst).IsConstant ∧ (b₀.map Prod.snd).map Prod.snd ∈ Z.edges ∨
         ((b₀.map Prod.snd).map Prod.snd).IsConstant ∧ (b₀.map Prod.snd).map Prod.fst ∈ Y.edges)) ∨
        ((b₀.map Prod.snd).IsConstant ∧ b₀.map Prod.fst ∈ X.edges) ↔
      ((a₀.map Prod.fst).IsConstant ∧ a₀.map Prod.snd ∈ Z.edges) ∨
        ((a₀.map Prod.snd).IsConstant ∧
          (((a₀.map Prod.fst).map Prod.fst).IsConstant ∧ (a₀.map Prod.fst).map Prod.snd ∈ Y.edges ∨
           ((a₀.map Prod.fst).map Prod.snd).IsConstant ∧ (a₀.map Prod.fst).map Prod.fst ∈ X.edges))
    rw [h12, h23]
    dsimp only [b₀]
    simp only [RelEdge.map_comp]
    have hf1 : Prod.fst ∘ (Equiv.prodAssoc X Y Z : (X × Y) × Z → X × (Y × Z)) =
        Prod.fst ∘ Prod.fst := rfl
    have hf2 : Prod.fst ∘ (Prod.snd ∘ (Equiv.prodAssoc X Y Z : (X × Y) × Z → X × (Y × Z))) =
        Prod.snd ∘ Prod.fst := rfl
    have hf3 : Prod.snd ∘ (Prod.snd ∘ (Equiv.prodAssoc X Y Z : (X × Y) × Z → X × (Y × Z))) =
        Prod.snd := rfl
    rw [hf1, hf2, hf3]
    tauto

/-- Left unitor isomorphism `I ⊗ X ≅ X` in `RelStr sig`. -/
def relLeftUnitor (X : RelStr sig) : relTensorObj (relTensorUnit sig) X ≅ X :=
  RelStr.isoMk (Equiv.punitProd X) fun a ↦ by
    rcases a with ⟨α, args⟩
    let a₀ : RelEdge sig (PUnit × X) := ⟨α, args⟩
    have hc : (a₀.map Prod.fst).IsConstant := ⟨PUnit.unit, fun _ ↦ PUnit.ext _ _⟩
    change a₀.map Prod.snd ∈ X.edges ↔
      ((a₀.map Prod.fst).IsConstant ∧ a₀.map Prod.snd ∈ X.edges) ∨
        ((a₀.map Prod.snd).IsConstant ∧ a₀.map Prod.fst ∈ (∅ : Set _))
    exact ⟨fun h ↦ Or.inl ⟨hc, h⟩, fun h ↦ h.elim And.right fun ⟨_, h'⟩ ↦ h'.elim⟩

/-- Right unitor isomorphism `X ⊗ I ≅ X` in `RelStr sig`. -/
def relRightUnitor (X : RelStr sig) : relTensorObj X (relTensorUnit sig) ≅ X :=
  RelStr.isoMk (Equiv.prodPUnit X) fun a ↦ by
    rcases a with ⟨α, args⟩
    let a₀ : RelEdge sig (X × PUnit) := ⟨α, args⟩
    have hc : (a₀.map Prod.snd).IsConstant := ⟨PUnit.unit, fun _ ↦ PUnit.ext _ _⟩
    change a₀.map Prod.fst ∈ X.edges ↔
      ((a₀.map Prod.fst).IsConstant ∧ a₀.map Prod.snd ∈ (∅ : Set _)) ∨
        ((a₀.map Prod.snd).IsConstant ∧ a₀.map Prod.fst ∈ X.edges)
    exact ⟨fun h ↦ Or.inr ⟨hc, h⟩, fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ h'.elim) And.right⟩

/-- Symmetry braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` in `RelStr sig`. -/
def relBraiding (X Y : RelStr sig) : relTensorObj X Y ≅ relTensorObj Y X :=
  RelStr.isoMk (Equiv.prodComm X Y) fun a ↦ by
    rcases a with ⟨α, args⟩
    let a₀ : RelEdge sig (X × Y) := ⟨α, args⟩
    change ((a₀.map Prod.snd).IsConstant ∧ a₀.map Prod.fst ∈ X.edges) ∨
        ((a₀.map Prod.fst).IsConstant ∧ a₀.map Prod.snd ∈ Y.edges) ↔
      ((a₀.map Prod.fst).IsConstant ∧ a₀.map Prod.snd ∈ Y.edges) ∨
        ((a₀.map Prod.snd).IsConstant ∧ a₀.map Prod.fst ∈ X.edges)
    exact Or.comm

/-- Monoidal category structure on `RelStr sig` given by `relTensorObj` and `relTensorUnit`. -/
instance instMonoidalCategoryRelStr (sig : RelSignature.{u}) : MonoidalCategory (RelStr sig) where
  tensorObj := relTensorObj
  whiskerLeft X _ _ g := relTensorHom (𝟙 X) g
  whiskerRight f Y := relTensorHom f (𝟙 Y)
  tensorHom := relTensorHom
  tensorUnit := relTensorUnit sig
  associator := relAssociator
  leftUnitor := relLeftUnitor
  rightUnitor := relRightUnitor
  tensorHom_def _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
  id_tensorHom_id _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
  tensorHom_comp_tensorHom _ _ _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
  whiskerLeft_id _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
  id_whiskerRight _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
  associator_naturality _ _ _ := RelStr.hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  leftUnitor_naturality _ := RelStr.hom_ext fun ⟨⟨⟩, _⟩ ↦ rfl
  rightUnitor_naturality _ := RelStr.hom_ext fun ⟨_, ⟨⟩⟩ ↦ rfl
  pentagon _ _ _ _ := RelStr.hom_ext fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  triangle _ _ := RelStr.hom_ext fun ⟨⟨_, ⟨⟩⟩, _⟩ ↦ rfl

@[grind =]
lemma relStr_tensorObj_carrier (X Y : RelStr sig) : (X ⊗ Y).carrier = (X × Y) := rfl

@[simp, grind =]
lemma relStr_tensorHom_apply {X₁ Y₁ X₂ Y₂ : RelStr sig} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (p : X₁ × X₂) :
    (f ⊗ₘ g) p = (f p.1, g p.2) := rfl

@[simp, grind =]
lemma relStr_whiskerLeft_apply (X : RelStr sig) {Y₁ Y₂ : RelStr sig} (g : Y₁ ⟶ Y₂) (p : X × Y₁) :
    (X ◁ g) p = (p.1, g p.2) := rfl

@[simp, grind =]
lemma relStr_whiskerRight_apply {X₁ X₂ : RelStr sig} (f : X₁ ⟶ X₂) (Y : RelStr sig) (p : X₁ × Y) :
    (f ▷ Y) p = (f p.1, p.2) := rfl

/-- Symmetric monoidal structure on `RelStr sig` carried by `Equiv.prodComm`. -/
instance instSymmetricCategoryRelStr (sig : RelSignature.{u}) : SymmetricCategory (RelStr sig) where
  braiding := relBraiding
  braiding_naturality_right _ {_ _} _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
  braiding_naturality_left {_ _} _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
  hexagon_forward _ _ _ := RelStr.hom_ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  hexagon_reverse _ _ _ := RelStr.hom_ext fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  symmetry _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl

/-- Slice morphism `u_Y(y) : X ⟶ Y ⊗ X` sending `x ↦ (y, x)`. -/
def relUniversalArrowSlice (X Y : RelStr sig) (y : Y) : X ⟶ Y ⊗ X :=
  ⟨fun x ↦ (y, x), fun e he ↦ by
    rcases e with ⟨α, args⟩
    exact Or.inl ⟨⟨y, fun _ ↦ rfl⟩, he⟩⟩

@[simp, grind =]
lemma relUniversalArrowSlice_apply (X Y : RelStr sig) (y : Y) (x : X) :
    relUniversalArrowSlice X Y y x = (y, x) := rfl

/-- Universal arrow `u_Y : Y ⟶ [X, Y ⊗ X]` sending `y ↦ (x ↦ (y, x))`. -/
def relUniversalArrow (X Y : RelStr sig) : Y ⟶ relInternalHom X (Y ⊗ X) :=
  ⟨relUniversalArrowSlice X Y, fun e he x ↦ by
    rcases e with ⟨α, args⟩
    exact Or.inr ⟨⟨x, fun _ ↦ rfl⟩, he⟩⟩

@[simp, grind =]
lemma relUniversalArrow_apply (X Y : RelStr sig) (y : Y) (x : X) :
    relUniversalArrow X Y y x = (y, x) := rfl

/-- Uncurried transpose `g♯ : Y ⊗ X ⟶ Z` sending `(y, x) ↦ g y x` for `g : Y ⟶ [X, Z]`. -/
def relUncurryRight {X Y Z : RelStr sig} (g : Y ⟶ relInternalHom X Z) : Y ⊗ X ⟶ Z :=
  ⟨fun p ↦ g p.1 p.2, fun e he ↦ by
    rcases e with ⟨α, args⟩
    rcases he with ⟨⟨y, hy⟩, he₂⟩ | ⟨⟨x, hx⟩, he₁⟩
    · change ({ rel := α, args := fun i ↦ g (args i).1 (args i).2 } : RelEdge sig Z) ∈ Z.edges
      have hmap : ({ rel := α, args := fun i ↦ g (args i).1 (args i).2 } : RelEdge sig Z) =
          (⟨α, fun i ↦ (args i).2⟩ : RelEdge sig X).map (g y) :=
        RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ congrArg (fun a ↦ g a (args i).2) (hy i))
      rw [hmap]; exact (g y : X ⟶ Z).map_edges he₂
    · change ({ rel := α, args := fun i ↦ g (args i).1 (args i).2 } : RelEdge sig Z) ∈ Z.edges
      have hmap : ({ rel := α, args := fun i ↦ g (args i).1 (args i).2 } : RelEdge sig Z) =
          ((⟨α, fun i ↦ (args i).1⟩ : RelEdge sig Y).map g).map
            (fun h : relInternalHom X Z ↦ h x) :=
        RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ congrArg (g (args i).1) (hx i))
      rw [hmap]; exact g.map_edges he₁ x⟩

@[simp, grind =]
lemma relUncurryRight_apply {X Y Z : RelStr sig} (g : Y ⟶ relInternalHom X Z) (p : Y ⊗ X) :
    relUncurryRight g p = g p.1 p.2 := rfl

/-- Universal property of `relUniversalArrow X Y`: every `g : Y ⟶ [X, Z]` factors uniquely as
`relUniversalArrow X Y ≫ [X, g♯]` for `g♯ : Y ⊗ X ⟶ Z`. -/
theorem existsUnique_relUncurryRight {X Y Z : RelStr sig} (g : Y ⟶ relInternalHom X Z) :
    ∃! h : Y ⊗ X ⟶ Z, relUniversalArrow X Y ≫ (relInternalHomFunctor X).map h = g := by
  refine ⟨relUncurryRight g, RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl, fun h hh ↦ ?_⟩
  exact RelStr.hom_ext fun ⟨y, x⟩ ↦
    let hy : (show X ⟶ Z from (relUniversalArrow X Y ≫ (relInternalHomFunctor X).map h) y) =
        (show X ⟶ Z from g y) := DFunLike.congr_fun hh y
    DFunLike.congr_fun hy x

/-- Right-tensor adjunction `(-) ⊗ X ⊣ [X, -]` in `RelStr sig`. -/
def relTensorRightAdjunction (X : RelStr sig) :
    MonoidalCategory.tensorRight X ⊣ relInternalHomFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv Y _ :=
        { toFun f := relUniversalArrow X Y ≫ (relInternalHomFunctor X).map f
          invFun g := relUncurryRight g
          left_inv _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
          right_inv _ := RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
      homEquiv_naturality_right _ _ := RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl }

@[simp, grind =]
lemma relTensorRightAdjunction_unit_app (X Y : RelStr sig) :
    (relTensorRightAdjunction X).unit.app Y = relUniversalArrow X Y :=
  RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl

/-- Left-tensor adjunction `X ⊗ (-) ⊣ [X, -]` in `RelStr sig`. -/
def relTensorLeftAdjunction (X : RelStr sig) :
    MonoidalCategory.tensorLeft X ⊣ relInternalHomFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv Y _ :=
        { toFun f := relUniversalArrow X Y ≫ (relInternalHomFunctor X).map ((β_ X Y).inv ≫ f)
          invFun g := (β_ X Y).hom ≫ relUncurryRight g
          left_inv _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
          right_inv _ := RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm _ _ := RelStr.hom_ext fun ⟨_, _⟩ ↦ rfl
      homEquiv_naturality_right _ _ := RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl }

/-- Every object `X : RelStr sig` is closed with `ihom X = relInternalHomFunctor X`. -/
instance instClosedRelStr (X : RelStr sig) : Closed X where
  rightAdj := relInternalHomFunctor X
  adj := relTensorLeftAdjunction X

/-- `RelStr sig` is a symmetric monoidal closed category. -/
instance instMonoidalClosedRelStr (sig : RelSignature.{u}) : MonoidalClosed (RelStr sig) where
  closed := instClosedRelStr

@[simp, grind =]
lemma relStr_ihom_obj (X Y : RelStr sig) : (ihom X).obj Y = relInternalHom X Y := rfl

lemma relStr_curry_apply {X Y Z : RelStr sig} (f : X ⊗ Y ⟶ Z) (y : Y) (x : X) :
    (show X ⟶ Z from MonoidalClosed.curry f y) x = f (x, y) := rfl

lemma relStr_uncurry_apply {X Y Z : RelStr sig} (g : Y ⟶ relInternalHom X Z) (p : X × Y) :
    MonoidalClosed.uncurry g p = (g p.2 : X ⟶ Z) p.1 := rfl

end RelStrMonoidalClosed

end Papers.arxiv_2107_03880
end

/-! ### 3. Reflective Closed Monoidal Categories and the Manhattan Product on `HornModel H` -/

public section
namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

private noncomputable def reflectiveCounitIso
    {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful] (A : C') :
    R.obj (ι.obj A) ≅ A :=
  have _ : IsIso (adj.counit.app A) := by
    let _ : Reflective ι := { L := R, adj := adj }
    change IsIso ((reflectorAdjunction ι).counit.app A)
    infer_instance
  @asIso _ _ _ _ (adj.counit.app A) ‹_›

@[simp]
private lemma reflectiveCounitIso_hom
    {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful] (A : C') :
    (reflectiveCounitIso adj A).hom = adj.counit.app A := rfl

section GeneralReflectiveClosedAux
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [SymmetricCategory C] [MonoidalClosed C]
  {C' : Type u₂} [Category.{v₂} C']

private def expClosedProp (ι : C' ⥤ C) : ObjectProperty C :=
  fun W ↦ ∀ U : C', ι.essImage ((ihom W).obj (ι.obj U))

private instance instIsMonoidalExpClosedProp (ι : C' ⥤ C) : (expClosedProp ι).IsMonoidal where
  prop_unit U := ⟨U, ⟨(MonoidalClosed.unitIsoSelf (ι.obj U)).symm⟩⟩
  prop_tensor W₁ W₂ h₁ h₂ U := by
    let adj₁₂ : MonoidalCategory.tensorLeft (W₁ ⊗ W₂) ⊣ ihom W₁ ⋙ ihom W₂ :=
      ((ihom.adjunction W₂).comp (ihom.adjunction W₁)).ofNatIsoLeft
        (MonoidalCategory.tensorLeftTensor W₁ W₂).symm
    let eIso : ihom W₁ ⋙ ihom W₂ ≅ ihom (W₁ ⊗ W₂) :=
      (conjugateIsoEquiv adj₁₂ (ihom.adjunction (W₁ ⊗ W₂))) (Iso.refl _)
    obtain ⟨U₁, ⟨e₁⟩⟩ := h₁ U
    obtain ⟨U₂, ⟨e₂⟩⟩ := h₂ U₁
    have heIso : (ihom W₂).obj ((ihom W₁).obj (ι.obj U)) ≅ (ihom (W₁ ⊗ W₂)).obj (ι.obj U) :=
      eIso.app (ι.obj U)
    exact ⟨U₂, ⟨e₂ ≪≫ (ihom W₂).mapIso e₁ ≪≫ heIso⟩⟩

@[reducible]
private def restrictLiftFunctor {ι : C' ⥤ C}
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    C' ⥤ (expClosedProp ι).FullSubcategory :=
  (expClosedProp ι).lift ι fun X U ↦ hClosed X U

@[reducible]
private def restrictReflector (R : C ⥤ C') (ι : C' ⥤ C) :
    (expClosedProp ι).FullSubcategory ⥤ C' :=
  (expClosedProp ι).ι ⋙ R

private instance instFullRestrictLift {ι : C' ⥤ C} [ι.Full]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    (restrictLiftFunctor hClosed).Full where
  map_surjective f := ⟨ι.preimage f.hom, by ext1; exact ι.map_preimage f.hom⟩

private instance instFaithfulRestrictLift {ι : C' ⥤ C} [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    (restrictLiftFunctor hClosed).Faithful where
  map_injective h := ι.map_injective (congrArg (fun k ↦ k.hom) h)

private def restrictAdjunction {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι)
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    restrictReflector R ι ⊣ restrictLiftFunctor hClosed :=
  Adjunction.mkOfHomEquiv
    { homEquiv W Y :=
        (adj.homEquiv W.obj Y).trans
          { toFun h := ObjectProperty.homMk h
            invFun h := h.hom
            left_inv _ := rfl
            right_inv _ := rfl }
      homEquiv_naturality_left_symm f g := adj.homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right f g := by ext1; exact adj.homEquiv_naturality_right f g }

private lemma isMonoidal_inverseImage_restrictReflector
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) :
    ((MorphismProperty.isomorphisms C').inverseImage (restrictReflector R ι)).IsMonoidal := by
  let W₀ := (MorphismProperty.isomorphisms C').inverseImage (restrictReflector R ι)
  have hWL : ∀ (X : (expClosedProp ι).FullSubcategory) {Y₁ Y₂ : (expClosedProp ι).FullSubcategory}
      (g : Y₁ ⟶ Y₂), W₀ g → W₀ (X ◁ g) := by
    intro X Y₁ Y₂ g hg
    change IsIso (R.map (X.obj ◁ g.hom))
    rw [isIso_iff_isIso_coyoneda_map]
    intro U
    obtain ⟨U', ⟨eU⟩⟩ := X.property U
    have _ : IsIso (R.map g.hom) := hg
    let eqv (Y : (expClosedProp ι).FullSubcategory) :
        (R.obj (X.obj ⊗ Y.obj) ⟶ U) ≃ (R.obj Y.obj ⟶ U') :=
      ((adj.homEquiv (X.obj ⊗ Y.obj) U).trans
        ((ihom.adjunction X.obj).homEquiv Y.obj (ι.obj U))).trans
        ((Iso.homToEquiv eU.symm).trans (adj.homEquiv Y.obj U').symm)
    have hcomm : ((coyoneda.map (R.map (X.obj ◁ g.hom)).op).app U : _ → _) =
        (eqv Y₁).symm ∘ ((coyoneda.map (R.map g.hom).op).app U' : _ → _) ∘ eqv Y₂ := by
      funext k
      apply (eqv Y₁).injective
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      dsimp [eqv, Iso.homToEquiv]
      rw [adj.homEquiv_naturality_left, MonoidalClosed.homEquiv_apply_eq,
        MonoidalClosed.homEquiv_apply_eq, MonoidalClosed.curry_natural_left, Category.assoc,
        adj.homEquiv_naturality_left_symm]
    rw [isIso_iff_bijective, hcomm]
    refine (eqv Y₁).symm.bijective.comp (Function.Bijective.comp ?_ (eqv Y₂).bijective)
    exact (isIso_iff_bijective ((coyoneda.map (R.map g.hom).op).app U')).1 inferInstance
  exact
    { whiskerLeft X _ _ g hg := hWL X g hg
      whiskerRight {X₁ X₂} f hf Y :=
        (W₀.arrow_mk_iso_iff
          (Arrow.isoMk (β_ X₁ Y) (β_ X₂ Y) (by
            ext1; exact (BraidedCategory.braiding_naturality_left f.hom Y.obj).symm))).2
          (hWL Y f hf) }

private abbrev locW (R : C ⥤ C') (ι : C' ⥤ C) :
    MorphismProperty (expClosedProp ι).FullSubcategory :=
  (MorphismProperty.isomorphisms C').inverseImage (restrictReflector R ι)

private abbrev LocCat {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) : Type u₂ :=
  @LocalizedMonoidal _ _ _ _ _ (restrictReflector R ι) (locW R ι)
    (isMonoidal_inverseImage_restrictReflector adj)
    (CategoryTheory.Adjunction.isLocalization (restrictAdjunction adj hClosed))
    (R.obj (𝟙_ C))
    (Iso.refl ((restrictReflector R ι).obj (𝟙_ (expClosedProp ι).FullSubcategory)))

private noncomputable instance instCategoryLocCat
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    Category.{v₂} (LocCat adj hClosed) :=
  let _ : (locW R ι).IsMonoidal := isMonoidal_inverseImage_restrictReflector adj
  let _ : (restrictReflector R ι).IsLocalization (locW R ι) :=
    CategoryTheory.Adjunction.isLocalization (restrictAdjunction adj hClosed)
  inferInstanceAs (Category (LocalizedMonoidal (restrictReflector R ι) (locW R ι)
    (Iso.refl ((restrictReflector R ι).obj (𝟙_ (expClosedProp ι).FullSubcategory)))))

private noncomputable instance instMonoidalCategoryLocCat
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    MonoidalCategory.{v₂} (LocCat adj hClosed) :=
  let _ : (locW R ι).IsMonoidal := isMonoidal_inverseImage_restrictReflector adj
  let _ : (restrictReflector R ι).IsLocalization (locW R ι) :=
    CategoryTheory.Adjunction.isLocalization (restrictAdjunction adj hClosed)
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (restrictReflector R ι) (locW R ι)
    (Iso.refl ((restrictReflector R ι).obj (𝟙_ (expClosedProp ι).FullSubcategory)))))

private noncomputable instance instSymmetricCategoryLocCat
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    SymmetricCategory (LocCat adj hClosed) :=
  let _ : (locW R ι).IsMonoidal := isMonoidal_inverseImage_restrictReflector adj
  let _ : (restrictReflector R ι).IsLocalization (locW R ι) :=
    CategoryTheory.Adjunction.isLocalization (restrictAdjunction adj hClosed)
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (restrictReflector R ι) (locW R ι)
    (Iso.refl ((restrictReflector R ι).obj (𝟙_ (expClosedProp ι).FullSubcategory)))))

private noncomputable def locToMonoidal
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    (expClosedProp ι).FullSubcategory ⥤ LocCat adj hClosed :=
  let _ : (locW R ι).IsMonoidal := isMonoidal_inverseImage_restrictReflector adj
  let _ : (restrictReflector R ι).IsLocalization (locW R ι) :=
    CategoryTheory.Adjunction.isLocalization (restrictAdjunction adj hClosed)
  Localization.Monoidal.toMonoidalCategory (restrictReflector R ι) (locW R ι)
    (Iso.refl ((restrictReflector R ι).obj (𝟙_ (expClosedProp ι).FullSubcategory)))

private noncomputable instance instMonoidalLocToMonoidal
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    (locToMonoidal adj hClosed).Monoidal :=
  let _ : (locW R ι).IsMonoidal := isMonoidal_inverseImage_restrictReflector adj
  let _ : (restrictReflector R ι).IsLocalization (locW R ι) :=
    CategoryTheory.Adjunction.isLocalization (restrictAdjunction adj hClosed)
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory (restrictReflector R ι) (locW R ι)
    (Iso.refl ((restrictReflector R ι).obj (𝟙_ (expClosedProp ι).FullSubcategory)))).Monoidal)

private noncomputable def locEquiv
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    C' ≌ LocCat adj hClosed where
  functor := { obj X := X, map f := f }
  inverse := { obj X := X, map f := f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

private instance instFaithfulLocEquivFunctor
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    (locEquiv adj hClosed).functor.Faithful where
  map_injective h := h

private noncomputable def locBridge
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    (W : (expClosedProp ι).FullSubcategory) :
    (locToMonoidal adj hClosed).obj W ≅ (locEquiv adj hClosed).functor.obj (R.obj W.obj) where
  hom := 𝟙 (R.obj W.obj)
  inv := 𝟙 (R.obj W.obj)
  hom_inv_id := Category.id_comp (𝟙 (R.obj W.obj))
  inv_hom_id := Category.id_comp (𝟙 (R.obj W.obj))

private noncomputable def locCounit
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X : C') :
    (locToMonoidal adj hClosed).obj ((restrictLiftFunctor hClosed).obj X) ≅
      (locEquiv adj hClosed).functor.obj X :=
  locBridge adj hClosed ((restrictLiftFunctor hClosed).obj X) ≪≫
    (locEquiv adj hClosed).functor.mapIso (reflectiveCounitIso adj X)

private noncomputable def locMuIso
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X Y : C') :
    (locEquiv adj hClosed).functor.obj X ⊗ (locEquiv adj hClosed).functor.obj Y ≅
      (locEquiv adj hClosed).functor.obj (R.obj (ι.obj X ⊗ ι.obj Y)) :=
  ((locCounit adj hClosed X).symm ⊗ᵢ (locCounit adj hClosed Y).symm) ≪≫
    Functor.Monoidal.μIso (locToMonoidal adj hClosed)
      ((restrictLiftFunctor hClosed).obj X) ((restrictLiftFunctor hClosed).obj Y) ≪≫
    locBridge adj hClosed
      ((restrictLiftFunctor hClosed).obj X ⊗ (restrictLiftFunctor hClosed).obj Y)

private noncomputable def locUnitIso
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    𝟙_ (LocCat adj hClosed) ≅ (locEquiv adj hClosed).functor.obj (R.obj (𝟙_ C)) where
  hom := 𝟙 (R.obj (𝟙_ C))
  inv := 𝟙 (R.obj (𝟙_ C))
  hom_inv_id := Category.id_comp (𝟙 (R.obj (𝟙_ C)))
  inv_hom_id := Category.id_comp (𝟙 (R.obj (𝟙_ C)))

/-- Associator isomorphism for `R.obj (ι.obj X ⊗ ι.obj Y)` on a reflective subcategory `C'`. -/
noncomputable def reflectiveAssociator
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X Y Z : C') :
    R.obj (ι.obj (R.obj (ι.obj X ⊗ ι.obj Y)) ⊗ ι.obj Z) ≅
      R.obj (ι.obj X ⊗ ι.obj (R.obj (ι.obj Y ⊗ ι.obj Z))) :=
  let F := (locEquiv adj hClosed).functor
  let G := (locEquiv adj hClosed).inverse
  let μ := locMuIso adj hClosed
  G.mapIso
    (((μ _ _).symm ≪≫ ((μ X Y).symm ⊗ᵢ .refl _)) ≪≫
      α_ (F.obj X) (F.obj Y) (F.obj Z) ≪≫
      ((.refl _ ⊗ᵢ μ Y Z) ≪≫ μ _ _))

/-- Left unitor isomorphism for `R.obj (ι.obj X ⊗ ι.obj Y)` on a reflective subcategory `C'`. -/
noncomputable def reflectiveLeftUnitor
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X : C') :
    R.obj (ι.obj (R.obj (𝟙_ C)) ⊗ ι.obj X) ≅ X :=
  (locEquiv adj hClosed).inverse.mapIso
    (((locMuIso adj hClosed _ _).symm ≪≫ ((locUnitIso adj hClosed).symm ⊗ᵢ .refl _)) ≪≫
      λ_ ((locEquiv adj hClosed).functor.obj X))

/-- Right unitor isomorphism for `R.obj (ι.obj X ⊗ ι.obj Y)` on a reflective subcategory `C'`. -/
noncomputable def reflectiveRightUnitor
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X : C') :
    R.obj (ι.obj X ⊗ ι.obj (R.obj (𝟙_ C))) ≅ X :=
  (locEquiv adj hClosed).inverse.mapIso
    (((locMuIso adj hClosed _ _).symm ≪≫ (.refl _ ⊗ᵢ (locUnitIso adj hClosed).symm)) ≪≫
      ρ_ ((locEquiv adj hClosed).functor.obj X))

end GeneralReflectiveClosedAux
end Papers.arxiv_2107_03880
end

@[expose] public section
namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

/-- Underlying `MonoidalCategoryStruct` on a reflective subcategory `C'` with `X ⊗ Y = R(ι X ⊗ ι Y)`
and `𝟙_ C' = R(𝟙_ C)`. -/
@[instance_reducible]
noncomputable def reflectiveMonoidalCategoryStruct
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [SymmetricCategory C] [MonoidalClosed C]
    {C' : Type u₂} [Category.{v₂} C']
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    MonoidalCategoryStruct C' where
  tensorObj X Y := R.obj (ι.obj X ⊗ ι.obj Y)
  whiskerLeft X _ _ g := R.map (ι.obj X ◁ ι.map g)
  whiskerRight f Y := R.map (ι.map f ▷ ι.obj Y)
  tensorHom f g := R.map (ι.map f ⊗ₘ ι.map g)
  tensorUnit := R.obj (𝟙_ C)
  associator := reflectiveAssociator adj hClosed
  leftUnitor := reflectiveLeftUnitor adj hClosed
  rightUnitor := reflectiveRightUnitor adj hClosed

end Papers.arxiv_2107_03880
end

public section
namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

section GeneralReflectiveClosedMain
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [SymmetricCategory C] [MonoidalClosed C]
  {C' : Type u₂} [Category.{v₂} C']

private lemma locBridge_natural
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    {W₁ W₂ : (expClosedProp ι).FullSubcategory} (f : W₁ ⟶ W₂) :
    (locBridge adj hClosed W₁).inv ≫ (locToMonoidal adj hClosed).map f ≫
      (locBridge adj hClosed W₂).hom = (locEquiv adj hClosed).functor.map (R.map f.hom) := by
  change 𝟙 (R.obj W₁.obj) ≫ R.map f.hom ≫ 𝟙 (R.obj W₂.obj) = R.map f.hom
  rw [Category.comp_id, Category.id_comp]

private lemma locCounit_natural
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    {A B : C'} (u : A ⟶ B) :
    (locCounit adj hClosed A).hom ≫ (locEquiv adj hClosed).functor.map u ≫
      (locCounit adj hClosed B).inv =
      (locToMonoidal adj hClosed).map ((restrictLiftFunctor hClosed).map u) := by
  have hcounit : adj.counit.app A ≫ u ≫ (reflectiveCounitIso adj B).inv = R.map (ι.map u) := by
    rw [← Category.assoc, Iso.comp_inv_eq, reflectiveCounitIso_hom]
    exact (adj.counit.naturality u).symm
  change (𝟙 (R.obj (ι.obj A)) ≫ adj.counit.app A) ≫ u ≫
      ((reflectiveCounitIso adj B).inv ≫ 𝟙 (R.obj (ι.obj B))) = R.map (ι.map u)
  rw [Category.id_comp, Category.comp_id]
  exact hcounit

private noncomputable def locInducingData
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    let _ : MonoidalCategoryStruct C' := reflectiveMonoidalCategoryStruct adj hClosed
    CategoryTheory.Monoidal.InducingFunctorData (locEquiv adj hClosed).functor := by
  let _ : MonoidalCategoryStruct C' := reflectiveMonoidalCategoryStruct adj hClosed
  let F := (locEquiv adj hClosed).functor
  let L' := locToMonoidal adj hClosed
  let ι₀ := restrictLiftFunctor hClosed
  have hTensor {X₁ Y₁ X₂ Y₂ : C'} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      F.map (R.map (ι.map f ⊗ₘ ι.map g)) =
        (locMuIso adj hClosed X₁ X₂).inv ≫ (F.map f ⊗ₘ F.map g) ≫
          (locMuIso adj hClosed Y₁ Y₂).hom := by
    dsimp only [locMuIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      tensorIso_inv, tensorIso_hom]
    simp only [Category.assoc]
    have hmid :
        ((locCounit adj hClosed X₁).hom ⊗ₘ (locCounit adj hClosed X₂).hom) ≫
          ((F.map f ⊗ₘ F.map g) ≫
            (((locCounit adj hClosed Y₁).inv ⊗ₘ (locCounit adj hClosed Y₂).inv) ≫
              ((Functor.Monoidal.μIso L' (ι₀.obj Y₁) (ι₀.obj Y₂)).hom ≫
                (locBridge adj hClosed (ι₀.obj Y₁ ⊗ ι₀.obj Y₂)).hom))) =
        (L'.map (ι₀.map f) ⊗ₘ L'.map (ι₀.map g)) ≫
          (Functor.Monoidal.μIso L' (ι₀.obj Y₁) (ι₀.obj Y₂)).hom ≫
            (locBridge adj hClosed (ι₀.obj Y₁ ⊗ ι₀.obj Y₂)).hom := by
      rw [← Category.assoc ((F.map f ⊗ₘ F.map g)), tensorHom_comp_tensorHom,
        ← Category.assoc ((locCounit adj hClosed X₁).hom ⊗ₘ _), tensorHom_comp_tensorHom,
        locCounit_natural adj hClosed f, locCounit_natural adj hClosed g]
    rw [hmid]
    have hδ : (Functor.Monoidal.μIso L' (ι₀.obj X₁) (ι₀.obj X₂)).inv =
        Functor.OplaxMonoidal.δ L' (ι₀.obj X₁) (ι₀.obj X₂) := rfl
    have hμ : (Functor.Monoidal.μIso L' (ι₀.obj Y₁) (ι₀.obj Y₂)).hom =
        Functor.LaxMonoidal.μ L' (ι₀.obj Y₁) (ι₀.obj Y₂) := rfl
    rw [hδ, hμ, ← Category.assoc (L'.map (ι₀.map f) ⊗ₘ _),
      Functor.LaxMonoidal.μ_natural L' (ι₀.map f) (ι₀.map g),
      Category.assoc (Functor.LaxMonoidal.μ L' (ι₀.obj X₁) (ι₀.obj X₂)),
      Functor.Monoidal.δ_μ_assoc]
    exact (locBridge_natural adj hClosed (ι₀.map f ⊗ₘ ι₀.map g)).symm
  exact
    { μIso := locMuIso adj hClosed
      εIso := locUnitIso adj hClosed
      tensorHom_eq f g := hTensor f g
      whiskerLeft_eq X {_ _} f := by
        change F.map (R.map (ι.obj X ◁ ι.map f)) =
          (locMuIso adj hClosed X _).inv ≫ (F.obj X ◁ F.map f) ≫ (locMuIso adj hClosed X _).hom
        have h := hTensor (𝟙 X) f
        rwa [ι.map_id, id_tensorHom, F.map_id, id_tensorHom] at h
      whiskerRight_eq {_ _} f Y := by
        change F.map (R.map (ι.map f ▷ ι.obj Y)) =
          (locMuIso adj hClosed _ Y).inv ≫ (F.map f ▷ F.obj Y) ≫ (locMuIso adj hClosed _ Y).hom
        have h := hTensor f (𝟙 Y)
        rwa [ι.map_id, tensorHom_id, F.map_id, tensorHom_id] at h
      associator_eq _ _ _ := rfl
      leftUnitor_eq _ := rfl
      rightUnitor_eq _ := rfl }

@[instance_reducible]
private noncomputable def reflectiveInducingLawfulness
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    let _ : MonoidalCategoryStruct C' := reflectiveMonoidalCategoryStruct adj hClosed
    MonoidalCategory C' :=
  let _ : MonoidalCategoryStruct C' := reflectiveMonoidalCategoryStruct adj hClosed
  CategoryTheory.Monoidal.induced (locEquiv adj hClosed).functor (locInducingData adj hClosed)

theorem reflectiveMonoidal_tensorHom_def
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    {X₁ Y₁ X₂ Y₂ : C'} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).tensorHom_def f g

theorem reflectiveMonoidal_id_tensorHom_id
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X₁ X₂ : C') :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    𝟙 X₁ ⊗ₘ 𝟙 X₂ = 𝟙 (X₁ ⊗ X₂) := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).id_tensorHom_id X₁ X₂

theorem reflectiveMonoidal_tensorHom_comp
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C'} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).tensorHom_comp_tensorHom f₁ f₂ g₁ g₂

theorem reflectiveMonoidal_whiskerLeft_id
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X Y : C') :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).whiskerLeft_id X Y

theorem reflectiveMonoidal_id_whiskerRight
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X Y : C') :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).id_whiskerRight X Y

theorem reflectiveMonoidal_associator_naturality
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C'} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).associator_naturality f₁ f₂ f₃

theorem reflectiveMonoidal_leftUnitor_naturality
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    {X Y : C'} (f : X ⟶ Y) :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    𝟙_ C' ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).leftUnitor_naturality f

theorem reflectiveMonoidal_rightUnitor_naturality
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    {X Y : C'} (f : X ⟶ Y) :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    f ▷ 𝟙_ C' ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).rightUnitor_naturality f

theorem reflectiveMonoidal_pentagon
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (W X Y Z : C') :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).pentagon W X Y Z

theorem reflectiveMonoidal_triangle
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) (X Y : C') :
    let _ := reflectiveMonoidalCategoryStruct adj hClosed
    (α_ X (𝟙_ C') Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  intro; exact (reflectiveInducingLawfulness adj hClosed).triangle X Y

end GeneralReflectiveClosedMain
end Papers.arxiv_2107_03880
end

@[expose] public section
namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

/-- Monoidal category structure on a full reflective subcategory `C'` of a symmetric monoidal closed
category `C` closed under internal homs on `C'`, with `X ⊗ Y = R.obj (ι.obj X ⊗ ι.obj Y)` and
`𝟙_ C' = R.obj (𝟙_ C)` definitionally. -/
@[instance_reducible]
noncomputable def reflectiveMonoidalCategory
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    [SymmetricCategory C] [MonoidalClosed C]
    {C' : Type u₂} [Category.{v₂} C']
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    MonoidalCategory C' :=
  let _ : MonoidalCategoryStruct C' := reflectiveMonoidalCategoryStruct adj hClosed
  { tensorHom_def := reflectiveMonoidal_tensorHom_def adj hClosed
    id_tensorHom_id := reflectiveMonoidal_id_tensorHom_id adj hClosed
    tensorHom_comp_tensorHom := reflectiveMonoidal_tensorHom_comp adj hClosed
    whiskerLeft_id := reflectiveMonoidal_whiskerLeft_id adj hClosed
    id_whiskerRight := reflectiveMonoidal_id_whiskerRight adj hClosed
    associator_naturality := reflectiveMonoidal_associator_naturality adj hClosed
    leftUnitor_naturality := reflectiveMonoidal_leftUnitor_naturality adj hClosed
    rightUnitor_naturality := reflectiveMonoidal_rightUnitor_naturality adj hClosed
    pentagon := reflectiveMonoidal_pentagon adj hClosed
    triangle := reflectiveMonoidal_triangle adj hClosed }

end Papers.arxiv_2107_03880
end

public section
namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

section GeneralReflectiveSymmetricAndMonoidal
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [SymmetricCategory C] [MonoidalClosed C]
  {C' : Type u₂} [Category.{v₂} C']

/-- Symmetric monoidal category structure on `C'` extending `reflectiveMonoidalCategory`. -/
@[instance_reducible]
noncomputable def reflectiveSymmetricCategory
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    let _ := reflectiveMonoidalCategory adj hClosed
    SymmetricCategory C' := by
  let _ : MonoidalCategory C' := reflectiveMonoidalCategory adj hClosed
  let F := (locEquiv adj hClosed).functor
  let G := (locEquiv adj hClosed).inverse
  let μIso := locMuIso adj hClosed
  let _ : F.Monoidal :=
    (CategoryTheory.Monoidal.fromInducedCoreMonoidal F (locInducingData adj hClosed)).toMonoidal
  have hw (X Y : C') :
      Functor.LaxMonoidal.μ F X Y ≫
        F.map (G.mapIso ((μIso X Y).symm ≪≫ β_ (F.obj X) (F.obj Y) ≪≫ μIso Y X)).hom =
        (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X := by
    change (μIso X Y).hom ≫
        ((μIso X Y).inv ≫ ((β_ (F.obj X) (F.obj Y)).hom ≫ (μIso Y X).hom)) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ (μIso Y X).hom
    exact Iso.hom_inv_id_assoc (μIso X Y) _
  let _ : BraidedCategory C' := BraidedCategory.ofFaithful F
    (fun X Y ↦ G.mapIso ((μIso X Y).symm ≪≫ β_ (F.obj X) (F.obj Y) ≪≫ μIso Y X)) hw
  let _ : F.Braided := { braided := hw }
  exact SymmetricCategory.ofFaithful F

/-- When `(ihom W).obj (ι.obj U)` lies in `ι.essImage` for all ambient `W : C` and `U : C'`, the
reflector `R : C ⥤ C'` upgrades to a strong monoidal functor with respect to
`reflectiveMonoidalCategory`. -/
@[instance_reducible]
noncomputable def reflectiveReflectorMonoidal
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    (hAll : ∀ (W : C) (U : C'), ι.essImage ((ihom W).obj (ι.obj U))) :
    let _ := reflectiveMonoidalCategory adj hClosed
    R.Monoidal := by
  let _ : MonoidalCategory C' := reflectiveMonoidalCategory adj hClosed
  let F := (locEquiv adj hClosed).functor
  let G := (locEquiv adj hClosed).inverse
  let _ : F.Monoidal :=
    (CategoryTheory.Monoidal.fromInducedCoreMonoidal F (locInducingData adj hClosed)).toMonoidal
  let _ : G.Monoidal := (locEquiv adj hClosed).inverseMonoidal
  let liftAll : C ⥤ (expClosedProp ι).FullSubcategory := (expClosedProp ι).lift (𝟭 C) hAll
  let _ : liftAll.Monoidal :=
    Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ ↦ Iso.refl _ }
  let R' : C ⥤ C' := liftAll ⋙ locToMonoidal adj hClosed ⋙ G
  exact Functor.Monoidal.transport (F := R') (G := R)
    { hom := { app X := 𝟙 (R.obj X),
               naturality _ _ f := (Category.comp_id (R.map f)).trans
                 (Category.id_comp (R.map f)).symm }
      inv := { app X := 𝟙 (R.obj X),
               naturality _ _ f := (Category.comp_id (R.map f)).trans
                 (Category.id_comp (R.map f)).symm }
      hom_inv_id := by ext X; exact Category.id_comp (𝟙 (R.obj X))
      inv_hom_id := by ext X; exact Category.id_comp (𝟙 (R.obj X)) }

/-- Left-tensor adjunction `X ⊗ (-) ⊣ ihomSub X` on `C'` constructed via the 4-step hom-bijection
`C'(R(ι X ⊗ ι Y), Z) ≃ C(ι X ⊗ ι Y, ι Z) ≃ C(ι Y, [ι X, ι Z]) ≃ C(ι Y, ι([X, Z])) ≃ C'(Y, [X, Z])`
given explicit internal-hom functors `ihomSub` compatible with `ι`. -/
noncomputable def reflectiveTensorLeftAdjunctionOfIhom
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    (ihomSub : C' → C' ⥤ C')
    (ihomSubIso : ∀ X : C', ihomSub X ⋙ ι ≅ ι ⋙ ihom (ι.obj X)) (X : C') :
    let _ := reflectiveMonoidalCategory adj hClosed
    MonoidalCategory.tensorLeft X ⊣ ihomSub X := by
  let _ := reflectiveMonoidalCategory adj hClosed
  let ff := Functor.FullyFaithful.ofFullyFaithful ι
  let eHom (Y Z : C') : (X ⊗ Y ⟶ Z) ≃ (Y ⟶ (ihomSub X).obj Z) :=
    ((adj.homEquiv (ι.obj X ⊗ ι.obj Y) Z).trans
      ((ihom.adjunction (ι.obj X)).homEquiv (ι.obj Y) (ι.obj Z))).trans
      ((Iso.homToEquiv ((ihomSubIso X).app Z).symm).trans ff.homEquiv.symm)
  exact Adjunction.mkOfHomEquiv
    { homEquiv := eHom
      homEquiv_naturality_left_symm {Y' Y Z} f g := by
        apply (eHom Y' Z).injective
        rw [Equiv.apply_symm_apply]
        have hstep : (adj.homEquiv (ι.obj X ⊗ ι.obj Y') Z) ((tensorLeft X).map f ≫
            (eHom Y Z).symm g) =
            (ι.obj X ◁ ι.map f) ≫ (adj.homEquiv (ι.obj X ⊗ ι.obj Y) Z) ((eHom Y Z).symm g) :=
          adj.homEquiv_naturality_left (ι.obj X ◁ ι.map f) ((eHom Y Z).symm g)
        change f ≫ g = ff.homEquiv.symm (((ihomSubIso X).app Z).symm.homToEquiv
          (((ihom.adjunction (ι.obj X)).homEquiv (ι.obj Y') (ι.obj Z))
            ((adj.homEquiv (ι.obj X ⊗ ι.obj Y') Z) ((tensorLeft X).map f ≫ (eHom Y Z).symm g))))
        rw [hstep, MonoidalClosed.homEquiv_apply_eq, MonoidalClosed.curry_natural_left,
          ← MonoidalClosed.homEquiv_apply_eq]
        dsimp [eHom, Iso.homToEquiv]
        simp only [Equiv.apply_symm_apply, Category.assoc,
          Functor.FullyFaithful.homEquiv_symm_apply]
        rw [(ihomSubIso X).hom_inv_id_app Z]
        simp only [Functor.comp_obj, Category.comp_id]
        change f ≫ g = ff.preimage (ι.map f ≫ ι.map g)
        rw [← ι.map_comp, ff.preimage_map]
      homEquiv_naturality_right {Y Z Z'} f g := by
        apply ff.homEquiv.injective
        dsimp [eHom, Iso.homToEquiv]
        simp only [Functor.map_comp, Functor.FullyFaithful.homEquiv_apply,
          Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
        have hnat : (ihom (ι.obj X)).map (ι.map g) ≫ (ihomSubIso X).inv.app Z' =
            (ihomSubIso X).inv.app Z ≫ ι.map ((ihomSub X).map g) :=
          (ihomSubIso X).inv.naturality g
        rw [adj.homEquiv_naturality_right, (ihom.adjunction (ι.obj X)).homEquiv_naturality_right,
          Category.assoc, hnat, Category.assoc] }

/-- Right-tensor adjunction `(-) ⊗ X ⊣ ihomSub X` on `C'` deduced from
`reflectiveTensorLeftAdjunctionOfIhom` and the symmetry braiding `X ⊗ Y ≅ Y ⊗ X` on `C'`. -/
noncomputable def reflectiveTensorRightAdjunctionOfIhom
    {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    (ihomSub : C' → C' ⥤ C')
    (ihomSubIso : ∀ X : C', ihomSub X ⋙ ι ≅ ι ⋙ ihom (ι.obj X)) (X : C') :
    let _ := reflectiveMonoidalCategory adj hClosed
    MonoidalCategory.tensorRight X ⊣ ihomSub X := by
  let _ := reflectiveMonoidalCategory adj hClosed
  let _ := reflectiveSymmetricCategory adj hClosed
  exact (reflectiveTensorLeftAdjunctionOfIhom adj hClosed ihomSub ihomSubIso X).ofNatIsoLeft
    (NatIso.ofComponents (fun Y ↦ β_ X Y) fun f ↦
      BraidedCategory.braiding_naturality_right X f)

end GeneralReflectiveSymmetricAndMonoidal
end Papers.arxiv_2107_03880
end

@[expose] public section
namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

section GeneralReflectiveClosedInst
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
  [SymmetricCategory C] [MonoidalClosed C]
  {C' : Type u₂} [Category.{v₂} C']
  {R : C ⥤ C'} {ι : C' ⥤ C} (adj : R ⊣ ι) [ι.Full] [ι.Faithful]

/-- `MonoidalClosed` structure on `C'` with prescribed internal-hom functors `ihomSub`. -/
@[instance_reducible]
noncomputable def reflectiveMonoidalClosedOfIhom
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y)))
    (ihomSub : C' → C' ⥤ C')
    (ihomSubIso : ∀ X : C', ihomSub X ⋙ ι ≅ ι ⋙ ihom (ι.obj X)) :
    let _ := reflectiveMonoidalCategory adj hClosed
    MonoidalClosed C' :=
  let _ := reflectiveMonoidalCategory adj hClosed
  { closed X :=
      { rightAdj := ihomSub X
        adj := reflectiveTensorLeftAdjunctionOfIhom adj hClosed ihomSub ihomSubIso X } }

/-- General closed monoidal reflection theorem: if `ι : C' ⥤ C` is a full reflective subcategory of
a symmetric monoidal closed category `C` with reflector `R : C ⥤ C'` such that `[ι X, ι Y]` lies in
`ι.essImage` for all `X, Y : C'`, then `C'` is symmetric monoidal closed with tensor product
`R.obj (ι.obj X ⊗ ι.obj Y)`. -/
@[instance_reducible]
noncomputable def reflectiveMonoidalClosed
    (hClosed : ∀ X Y : C', ι.essImage ((ihom (ι.obj X)).obj (ι.obj Y))) :
    let _ := reflectiveMonoidalCategory adj hClosed
    MonoidalClosed C' := by
  let _ : Reflective ι := { L := R, adj := adj }
  have hUnitIso (X Z : C') : IsIso (adj.unit.app ((ihom (ι.obj X)).obj (ι.obj Z))) :=
    (hClosed X Z).unit_isIso
  exact reflectiveMonoidalClosedOfIhom adj hClosed
    (fun X ↦ ι ⋙ ihom (ι.obj X) ⋙ R)
    (fun X ↦ NatIso.ofComponents
      (fun Z ↦ (@asIso _ _ _ _ (adj.unit.app ((ihom (ι.obj X)).obj (ι.obj Z)))
        (hUnitIso X Z)).symm)
      (fun {Z Z'} g ↦ by
        let _ : IsIso (adj.unit.app ((ihom (ι.obj X)).obj (ι.obj Z))) := hUnitIso X Z
        let _ : IsIso (adj.unit.app ((ihom (ι.obj X)).obj (ι.obj Z'))) := hUnitIso X Z'
        dsimp
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact (adj.unit.naturality ((ihom (ι.obj X)).map (ι.map g))).symm))

end GeneralReflectiveClosedInst

section HornManhattan
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}}

/-- For any `X : RelStr sig` and any `H`-model `Y : HornModel H`, the internal hom
`relInternalHom X Y.obj` is again a model of `H`. -/
theorem isModel_relInternalHom {H : HornTheory sig lam} (X : RelStr sig) (Y : HornModel H) :
    H.IsModel (relInternalHom X Y.obj) := by
  rw [HornTheory.isModel_def]
  intro φ hφ κ hprem
  have hpt (x : X) : Y.obj.SatisfiesConcl (φ.concl.map (fun v ↦ (κ v : X ⟶ Y.obj) x)) := by
    have hYx := Y.property φ hφ (fun v ↦ (κ v : X ⟶ Y.obj) x)
    refine hYx fun e he ↦ ?_
    have hex := (mem_relInternalHom_edges_iff X Y.obj (e.map κ)).1
      ((RelStr.models_iff (relInternalHom X Y.obj) (e.map κ)).1 (hprem e he)) x
    rw [RelEdge.map_comp] at hex
    exact (RelStr.models_iff Y.obj _).2 hex
  rcases φ with ⟨prem, hlt, c | ⟨u, v⟩⟩
  · refine (RelStr.models_iff (relInternalHom X Y.obj) (c.map κ)).2
      ((mem_relInternalHom_edges_iff X Y.obj (c.map κ)).2 fun x ↦ ?_)
    rw [RelEdge.map_comp]
    exact (RelStr.models_iff Y.obj _).1 (hpt x)
  · exact RelStr.hom_ext fun x ↦ hpt x

/-- Internal hom object `[X, Y] : HornModel H` for `X : RelStr sig` and `Y : HornModel H`. -/
@[instance_reducible]
def hornInternalHomObj (H : HornTheory sig lam) (X : RelStr sig) (Y : HornModel H) : HornModel H :=
  ⟨relInternalHom X Y.obj, isModel_relInternalHom X Y⟩

@[grind =]
lemma hornInternalHomObj_obj (H : HornTheory sig lam) (X : RelStr sig) (Y : HornModel H) :
    (hornInternalHomObj H X Y).obj = relInternalHom X Y.obj := rfl

/-- Internal hom functor `[X, -] : HornModel H ⥤ HornModel H` on models of `H`. -/
@[instance_reducible]
def hornInternalHom (H : HornTheory sig lam) (X : HornModel H) : HornModel H ⥤ HornModel H where
  obj Y := hornInternalHomObj H X.obj Y
  map {_ _} m := ObjectProperty.homMk ((relInternalHomFunctor X.obj).map m.hom)
  map_id _ := by ext1; exact RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl
  map_comp _ _ := by ext1; exact RelStr.hom_ext fun _ ↦ RelStr.hom_ext fun _ ↦ rfl

@[grind =]
lemma hornInternalHom_obj (H : HornTheory sig lam) (X Y : HornModel H) :
    (hornInternalHom H X).obj Y = hornInternalHomObj H X.obj Y := rfl

@[simp, grind =]
lemma hornInternalHom_map_hom_apply {H : HornTheory sig lam} {X Y Z : HornModel H}
    (m : Y ⟶ Z) (g : X.obj ⟶ Y.obj) :
    ((hornInternalHom H X).map m).hom g = g ≫ m.hom := rfl

lemma hornModel_ihom_mem_essImage (H : HornTheory sig lam) (W : RelStr sig) (Y : HornModel H) :
    (HornModel.incl H).essImage ((ihom W).obj ((HornModel.incl H).obj Y)) :=
  ⟨hornInternalHomObj H W Y, ⟨Iso.refl (relInternalHom W Y.obj)⟩⟩

/-- Canonical natural isomorphism intertwining `hornInternalHom H X` with `ihom X.obj` along
`HornModel.incl H`. -/
def hornInternalHomInclIso (H : HornTheory sig lam) (X : HornModel H) :
    hornInternalHom H X ⋙ HornModel.incl H ≅ HornModel.incl H ⋙ ihom ((HornModel.incl H).obj X) :=
  NatIso.ofComponents (fun Y ↦ Iso.refl (relInternalHom X.obj Y.obj)) fun f ↦
    (Category.comp_id ((relInternalHomFunctor X.obj).map f.hom)).trans
      (Category.id_comp ((relInternalHomFunctor X.obj).map f.hom)).symm

/-- Manhattan monoidal category structure on `HornModel H`, with tensor product
`X ⊗ Y = (hornReflector H).obj (X.obj ⊗ Y.obj)` and unit `(hornReflector H).obj (𝟙_ (RelStr sig))`
definitionally. -/
noncomputable instance instMonoidalCategoryHornModel (H : HornTheory sig lam) :
    MonoidalCategory (HornModel H) :=
  reflectiveMonoidalCategory (hornReflectAdjunction H) fun X Y ↦
    hornModel_ihom_mem_essImage H X.obj Y

@[simp]
lemma hornModel_tensorObj_def (H : HornTheory sig lam) (X Y : HornModel H) :
    X ⊗ Y = (hornReflector H).obj (X.obj ⊗ Y.obj) := rfl

lemma hornModel_tensorUnit_def (H : HornTheory sig lam) :
    𝟙_ (HornModel H) = (hornReflector H).obj (𝟙_ (RelStr sig)) := rfl

@[simp]
lemma hornModel_tensorHom_def (H : HornTheory sig lam) {X₁ Y₁ X₂ Y₂ : HornModel H}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = (hornReflector H).map (f.hom ⊗ₘ g.hom) := rfl

/-- Symmetric monoidal category structure on `HornModel H` for the Manhattan product. -/
noncomputable instance instSymmetricCategoryHornModel (H : HornTheory sig lam) :
    SymmetricCategory (HornModel H) :=
  reflectiveSymmetricCategory (hornReflectAdjunction H) fun X Y ↦
    hornModel_ihom_mem_essImage H X.obj Y

/-- `hornReflector H : RelStr sig ⥤ HornModel H` is strong monoidal with respect to the Manhattan
tensor product on `HornModel H`. -/
noncomputable instance instMonoidalHornReflector (H : HornTheory sig lam) :
    (hornReflector H).Monoidal :=
  reflectiveReflectorMonoidal (hornReflectAdjunction H)
    (fun X Y ↦ hornModel_ihom_mem_essImage H X.obj Y)
    (hornModel_ihom_mem_essImage H)

/-- Right-tensor adjunction `Refl((-) ⊗ X) ⊣ [X, -]` in `HornModel H`. -/
noncomputable def hornTensorRightAdjunction (H : HornTheory sig lam) (X : HornModel H) :
    MonoidalCategory.tensorRight X ⊣ hornInternalHom H X :=
  reflectiveTensorRightAdjunctionOfIhom (hornReflectAdjunction H)
    (fun A B ↦ hornModel_ihom_mem_essImage H A.obj B)
    (hornInternalHom H) (hornInternalHomInclIso H) X

/-- Left-tensor adjunction `Refl(X ⊗ (-)) ⊣ [X, -]` in `HornModel H`. -/
noncomputable def hornTensorLeftAdjunction (H : HornTheory sig lam) (X : HornModel H) :
    MonoidalCategory.tensorLeft X ⊣ hornInternalHom H X :=
  reflectiveTensorLeftAdjunctionOfIhom (hornReflectAdjunction H)
    (fun A B ↦ hornModel_ihom_mem_essImage H A.obj B)
    (hornInternalHom H) (hornInternalHomInclIso H) X

/-- Symmetric monoidal closed structure on `HornModel H` with `(ihom X).obj Y` definitionally equal
to `hornInternalHomObj H X.obj Y` (`(hornInternalHom H X).obj Y`). -/
noncomputable instance instMonoidalClosedHornModel (H : HornTheory sig lam) :
    MonoidalClosed (HornModel H) :=
  reflectiveMonoidalClosedOfIhom (hornReflectAdjunction H)
    (fun A B ↦ hornModel_ihom_mem_essImage H A.obj B)
    (hornInternalHom H) (hornInternalHomInclIso H)

lemma hornModel_ihom_eq (H : HornTheory sig lam) (X : HornModel H) :
    ihom X = hornInternalHom H X := rfl

@[simp]
lemma hornModel_ihom_obj (H : HornTheory sig lam) (X Y : HornModel H) :
    (ihom X).obj Y = hornInternalHomObj H X.obj Y := rfl

end HornManhattan

end Papers.arxiv_2107_03880
end

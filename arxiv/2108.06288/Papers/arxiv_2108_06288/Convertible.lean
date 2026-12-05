module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Legatiuk, "Mathematical modelling by
   help of category theory: models and relations between them", arXiv:2108.06288 (v1),
   https://arxiv.org/abs/2108.06288. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2108_06288.ModelCategory
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Convertible Mathematical Models and Universal Arrows

This module formalizes Section 4 (Definition 4 and Corollary 2) and Section 6 (universal arrow
characterization of formalization functors) of Dmitrii Legatiuk,
*"Mathematical modelling by help of category theory: models and relations between them"*
(`arXiv:2108.06288` v1).

Two model formulations `B₁, B₂` in a target category `M` are *convertible* over an assumption set
`A` of a model category `C` when they arise via two formalization functors `F, G : C.Obj ⥤ M`
connected by a natural transformation `ϑ : F ⟶ G` (or a natural isomorphism `F ≅ G` for mutually
convertible formulations). Because both formulations correspond to the same set of assumptions,
convertible models have equal complexity. In addition, Mac Lane's universal arrow from an object
`m : M` to a formalization functor `S : C.Obj ⥤ M` is formalized via `StructuredArrow m S` and
proved to determine a unique assumption set `r : C.Obj` (not merely up to isomorphism, because
`C.Obj` is skeletal and thin).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_06288`:

- `ModelCategory.ConvertibleFormulations`: two model formulations `B₁, B₂ : M`
  associated to the same assumption set `A : C.Obj` via formalization functors `F, G : C.Obj ⥤ M`
  connected by a natural transformation `ϑ : F ⟶ G` (Section 4, Definition 4).
- `ModelCategory.MutuallyConvertibleFormulations`: two-way convertible model
  formulations connected by a natural isomorphism `F ≅ G`.
- `ModelCategory.IsConvertible`: convertibility of two model-formulation pairs
  `(A₁, B₁)` and `(A₂, B₂)`.
- `ModelCategory.equalComplexity_of_isConvertible`: convertible models have the
  same complexity (Section 4, Corollary 2).
- `ModelCategory.convertibleFormulations_of_whiskerLeft`: two-step reformulation
  via `S : C.Obj ⥤ M`, `F, G : M ⥤ N`, and `ϑ : F ⟶ G` yields convertible model formulations
  (Section 4, elasticity diagram).
- `ModelCategory.IsUniversalArrow`: universal arrow `⟨r, u⟩` from `m : M` to a
  formalization functor `S : C.Obj ⥤ M` (Section 6, line 617).
- `ModelCategory.isUniversalArrow_iff_nonempty_isInitial_structuredArrow`:
  equivalence between `IsUniversalArrow S m r u` and initiality of `StructuredArrow.mk u` in
  `StructuredArrow m S`.
- `ModelCategory.IsUniversalArrow.unique_obj`: uniqueness of the assumption set `r`
  underlying any universal arrow from `m` to `S`.

## Source correspondence

Compiled source: `Mathematics_Legatiuk.tex` (`arXiv:2108.06288` v1).

- Definition 4 (Section 4, lines 302–319):
  `ModelCategory.ConvertibleFormulations`,
  `ModelCategory.MutuallyConvertibleFormulations`,
  `ModelCategory.IsConvertible`.
- Corollary 2 (Section 4, lines 321–323):
  `ModelCategory.equalComplexity_of_isConvertible`,
  `ModelCategory.not_moreComplex_of_isConvertible`.
- Section 4, two-step reformulation diagram (lines 376–392):
  `ModelCategory.convertibleFormulations_of_whiskerLeft`.
- Section 6, universal arrow (line 617):
  `ModelCategory.IsUniversalArrow`,
  `ModelCategory.isUniversalArrow_iff_nonempty_isInitial_structuredArrow`,
  `ModelCategory.IsUniversalArrow.unique_obj`,
  `ModelCategory.IsUniversalArrow.le_of_hom`.

## Formalization notes

See `README.md#formalization-notes` for minor notation typos in the informal text at line 617
(`r : m → Sr` for `u : m → Sr`, and `f : c → Sd` for `f : m → Sd`), which do not affect the
standard categorical definition of a universal arrow.
-/

@[expose] public section

universe u v w w' v₁ v₂

open CategoryTheory

namespace Papers.arxiv_2108_06288

namespace ModelCategory

variable {α : Type u} {Mod : Type v}

/-! ### 1. Convertible Model Formulations -/

/-- Two model formulations `B₁, B₂` in a category `M` are convertible over an assumption set
`A : C.Obj` via formalization functors `F, G : C.Obj ⥤ M` if `F.obj A = B₁`, `G.obj A = B₂`, and
there exists a natural transformation `ϑ : F ⟶ G` (`\label{Definition:convertible_models}`). -/
def ConvertibleFormulations {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (F G : C.Obj ⥤ M) (A : C.Obj) (B₁ B₂ : M) : Prop :=
  F.obj A = B₁ ∧ G.obj A = B₂ ∧ Nonempty (F ⟶ G)

/-- Definitional formula for `ModelCategory.ConvertibleFormulations`. -/
theorem convertibleFormulations_def {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (F G : C.Obj ⥤ M) (A : C.Obj) (B₁ B₂ : M) :
    ConvertibleFormulations F G A B₁ B₂ = (F.obj A = B₁ ∧ G.obj A = B₂ ∧ Nonempty (F ⟶ G)) := rfl

/-- Two model formulations `B₁, B₂` in `M` are mutually convertible over `A : C.Obj` via
formalization functors `F, G : C.Obj ⥤ M` if `F.obj A = B₁`, `G.obj A = B₂`, and `F` and `G` are
naturally isomorphic (`ϑ : F ≅ G`). -/
def MutuallyConvertibleFormulations {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (F G : C.Obj ⥤ M) (A : C.Obj) (B₁ B₂ : M) : Prop :=
  F.obj A = B₁ ∧ G.obj A = B₂ ∧ Nonempty (F ≅ G)

/-- Definitional formula for `ModelCategory.MutuallyConvertibleFormulations`. -/
theorem mutuallyConvertibleFormulations_def {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (F G : C.Obj ⥤ M) (A : C.Obj) (B₁ B₂ : M) :
    MutuallyConvertibleFormulations F G A B₁ B₂ =
      (F.obj A = B₁ ∧ G.obj A = B₂ ∧ Nonempty (F ≅ G)) := rfl

/-- Mutually convertible model formulations are convertible in both directions. -/
theorem MutuallyConvertibleFormulations.toConvertible {C : ModelCategory α Mod} {M : Type w}
    [Category.{v₁} M] {F G : C.Obj ⥤ M} {A : C.Obj} {B₁ B₂ : M}
    (h : MutuallyConvertibleFormulations F G A B₁ B₂) :
    ConvertibleFormulations F G A B₁ B₂ ∧ ConvertibleFormulations G F A B₂ B₁ := by
  obtain ⟨h₁, h₂, ⟨e⟩⟩ := h
  exact ⟨⟨h₁, h₂, ⟨e.hom⟩⟩, ⟨h₂, h₁, ⟨e.inv⟩⟩⟩

/-- Reflexivity of `ConvertibleFormulations` via the identity natural transformation. -/
theorem convertibleFormulations_refl {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (F : C.Obj ⥤ M) (A : C.Obj) :
    ConvertibleFormulations F F A (F.obj A) (F.obj A) :=
  ⟨rfl, rfl, ⟨𝟙 F⟩⟩

/-- Transitivity of `ConvertibleFormulations` via vertical composition of natural
transformations. -/
theorem convertibleFormulations_trans {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    {F G H : C.Obj ⥤ M} {A : C.Obj} {B₁ B₂ B₃ : M}
    (h₁ : ConvertibleFormulations F G A B₁ B₂) (h₂ : ConvertibleFormulations G H A B₂ B₃) :
    ConvertibleFormulations F H A B₁ B₃ := by
  obtain ⟨hFA, _, ⟨ϑ₁⟩⟩ := h₁
  obtain ⟨_, hHA, ⟨ϑ₂⟩⟩ := h₂
  exact ⟨hFA, hHA, ⟨ϑ₁ ≫ ϑ₂⟩⟩

/-- Symmetry of `MutuallyConvertibleFormulations`. -/
theorem MutuallyConvertibleFormulations.symm {C : ModelCategory α Mod} {M : Type w}
    [Category.{v₁} M] {F G : C.Obj ⥤ M} {A : C.Obj} {B₁ B₂ : M}
    (h : MutuallyConvertibleFormulations F G A B₁ B₂) :
    MutuallyConvertibleFormulations G F A B₂ B₁ := by
  obtain ⟨h₁, h₂, ⟨e⟩⟩ := h
  exact ⟨h₂, h₁, ⟨e.symm⟩⟩

/-- Any natural transformation `ϑ : F ⟶ G` between formalization functors induces a morphism
`B₁ ⟶ B₂` in `M` between the convertible formulations `B₁ = F.obj A` and `B₂ = G.obj A`,
and commutes with every complexity arrow `A ⟶ A'`. -/
theorem ConvertibleFormulations.nonempty_hom {C : ModelCategory α Mod} {M : Type w}
    [Category.{v₁} M] {F G : C.Obj ⥤ M} {A : C.Obj} {B₁ B₂ : M}
    (h : ConvertibleFormulations F G A B₁ B₂) : Nonempty (B₁ ⟶ B₂) := by
  obtain ⟨rfl, rfl, ⟨ϑ⟩⟩ := h
  exact ⟨ϑ.app A⟩

/-- Two-step reformulation diagram (Section 4, lines 376–392): given a formalization functor
`S : C.Obj ⥤ M` and two reformulation functors `F, G : M ⥤ N` connected by a natural
transformation `ϑ : F ⟶ G`, whiskering yields convertible model formulations `F.obj (S.obj A)`
and `G.obj (S.obj A)` over `A`. -/
theorem convertibleFormulations_of_whiskerLeft {C : ModelCategory α Mod}
    {M : Type w} [Category.{v₁} M] {N : Type w'} [Category.{v₂} N]
    (S : C.Obj ⥤ M) (F G : M ⥤ N) (ϑ : F ⟶ G) (A : C.Obj) :
    ConvertibleFormulations (S ⋙ F) (S ⋙ G) A (F.obj (S.obj A)) (G.obj (S.obj A)) :=
  ⟨rfl, rfl, ⟨Functor.whiskerLeft S ϑ⟩⟩

/-- Two model instantiations `(A₁, B₁)` and `(A₂, B₂)` associated with a category of mathematical
models `C` are *convertible* if they are instantiated from the same set of assumptions (`A₁ = A₂`)
via formalization functors `F, G : C.Obj ⥤ M` connected by a natural transformation `F ⟶ G`. -/
def IsConvertible {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (A₁ A₂ : C.Obj) (B₁ B₂ : M) : Prop :=
  A₁ = A₂ ∧ ∃ F G : C.Obj ⥤ M, ConvertibleFormulations F G A₁ B₁ B₂

/-- Definitional formula for `ModelCategory.IsConvertible`. -/
theorem isConvertible_def {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (A₁ A₂ : C.Obj) (B₁ B₂ : M) :
    IsConvertible A₁ A₂ B₁ B₂ =
      (A₁ = A₂ ∧ ∃ F G : C.Obj ⥤ M, ConvertibleFormulations F G A₁ B₁ B₂) := rfl

/-- **Corollary 2** (Section 4, lines 321–323): convertible models have equal complexity. -/
theorem equalComplexity_of_isConvertible {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    {A₁ A₂ : C.Obj} {B₁ B₂ : M} (h : IsConvertible A₁ A₂ B₁ B₂) :
    AssumptionSet.EqualComplexity A₁.1 A₂.1 :=
  AssumptionSet.equalComplexity_iff_eq.mpr (congrArg Subtype.val h.1)

/-- Neither of two convertible models has strictly higher complexity than the other. -/
theorem not_moreComplex_of_isConvertible {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    {A₁ A₂ : C.Obj} {B₁ B₂ : M} (h : IsConvertible A₁ A₂ B₁ B₂) :
    ¬ AssumptionSet.MoreComplex A₁.1 A₂.1 ∧ ¬ AssumptionSet.MoreComplex A₂.1 A₁.1 := by
  have heq : A₁.1 = A₂.1 := congrArg Subtype.val h.1
  rw [heq]
  exact ⟨AssumptionSet.moreComplex_irrefl _, AssumptionSet.moreComplex_irrefl _⟩

/-! ### 2. Universal Arrows for Formalization Functors (Section 6) -/

/-- A universal arrow from an object `m : M` to a formalization functor `S : C.Obj ⥤ M` is a pair
`⟨r, u⟩` with `r : C.Obj` and `u : m ⟶ S.obj r` such that every arrow `f : m ⟶ S.obj d` factors
uniquely as `u ≫ S.map f'` for a morphism `f' : r ⟶ d` in `C.Obj` (Section 6, line 617). -/
def IsUniversalArrow {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (S : C.Obj ⥤ M) (m : M) (r : C.Obj) (u : m ⟶ S.obj r) : Prop :=
  ∀ (d : C.Obj) (f : m ⟶ S.obj d), ∃! f' : r ⟶ d, u ≫ S.map f' = f

/-- Definitional formula for `ModelCategory.IsUniversalArrow`. -/
theorem isUniversalArrow_def {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (S : C.Obj ⥤ M) (m : M) (r : C.Obj) (u : m ⟶ S.obj r) :
    IsUniversalArrow S m r u =
      ∀ (d : C.Obj) (f : m ⟶ S.obj d), ∃! f' : r ⟶ d, u ≫ S.map f' = f := rfl

/-- Categorical characterization of a universal arrow: `⟨r, u⟩` is a universal arrow from `m` to
`S` iff `StructuredArrow.mk u` is an initial object in the comma category `StructuredArrow m S`.
-/
theorem isUniversalArrow_iff_nonempty_isInitial_structuredArrow
    {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    (S : C.Obj ⥤ M) (m : M) (r : C.Obj) (u : m ⟶ S.obj r) :
    IsUniversalArrow S m r u ↔ Nonempty (Limits.IsInitial (StructuredArrow.mk (T := S) u)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hInit⟩ d f ↦ ?_⟩
  · refine ⟨Limits.IsInitial.ofUniqueHom (fun X ↦ ?_) (fun X g ↦ ?_)⟩
    · exact StructuredArrow.homMk (h X.right X.hom).choose (h X.right X.hom).choose_spec.1
    · ext
      exact (h X.right X.hom).choose_spec.2 g.right (StructuredArrow.w g)
  · let X : StructuredArrow m S := StructuredArrow.mk (T := S) f
    refine ⟨(hInit.to X).right, StructuredArrow.w (hInit.to X), fun f' hf' ↦ ?_⟩
    have hg : StructuredArrow.homMk f' hf' = hInit.to X := hInit.hom_ext _ _
    exact congrArg StructuredArrow.Hom.right hg

/-- If `⟨r, u⟩` is a universal arrow from `m` to `S`, then `r` is bounded above by every object `d`
admitting an arrow `m ⟶ S.obj d` (i.e. `r` is the most complex such assumption set). -/
theorem IsUniversalArrow.le_of_hom {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    {S : C.Obj ⥤ M} {m : M} {r : C.Obj} {u : m ⟶ S.obj r}
    (h : IsUniversalArrow S m r u) {d : C.Obj} (f : m ⟶ S.obj d) :
    r ≤ d := by
  obtain ⟨f', -, -⟩ := h d f
  exact leOfHom f'

/-- Because `C.Obj` is a thin skeletal (poset) category, any two universal arrows `⟨r₁, u₁⟩` and
`⟨r₂, u₂⟩` from `m` to `S` select the *exact same* assumption set `r₁ = r₂`. -/
theorem IsUniversalArrow.unique_obj {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    {S : C.Obj ⥤ M} {m : M} {r₁ r₂ : C.Obj} {u₁ : m ⟶ S.obj r₁} {u₂ : m ⟶ S.obj r₂}
    (h₁ : IsUniversalArrow S m r₁ u₁) (h₂ : IsUniversalArrow S m r₂ u₂) :
    r₁ = r₂ :=
  le_antisymm (h₁.le_of_hom u₂) (h₂.le_of_hom u₁)

/-- For a fixed assumption set `r`, if `⟨r, u₁⟩` and `⟨r, u₂⟩` are both universal arrows from `m` to
`S`, then `u₁ = u₂` (the universal arrow into a thin skeletal model category is strictly unique).
-/
theorem IsUniversalArrow.unique_hom {C : ModelCategory α Mod} {M : Type w} [Category.{v₁} M]
    {S : C.Obj ⥤ M} {m : M} {r : C.Obj} {u₁ u₂ : m ⟶ S.obj r}
    (h₁ : IsUniversalArrow S m r u₁) :
    u₁ = u₂ := by
  obtain ⟨f', hf', -⟩ := h₁ r u₂
  have hf_id : f' = 𝟙 r := Subsingleton.elim f' (𝟙 r)
  rw [hf_id, S.map_id, Category.comp_id] at hf'
  exact hf'

end ModelCategory

end Papers.arxiv_2108_06288

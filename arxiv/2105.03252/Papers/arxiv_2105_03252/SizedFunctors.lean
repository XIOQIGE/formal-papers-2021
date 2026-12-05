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

public import Papers.arxiv_2105_03252.Size
public import PaperLib.Data.W.PlumpOrder
public import PaperLib.SetTheory.Cardinal.Wisc
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.PUnit

/-!
# Plump Sizes, Sized Functors, and WISC Colimit Closure

This module formalizes Section 4 (``, except `thm:sized-endof` and
`cor:mu`, which depend on inflationary iteration) of Andrew M. Pitts and S. C. Steenkamp,
*"Constructing Initial Algebras Using Inflationary Iteration"* (`arXiv:2105.03252`):

- signatures (containers) `Signature.{u}` and `S`-filtered sizes `IsSigFiltered`
  (``);
- canonical `S`-filtered plump size `plumpSize S` built from `WType (PlumpArity S)` and
  Taylor and Shulman's plump order `WType.PlumpLt` (``);
- `S`-sized (`IsSigmaSized`) and sized (`IsSized`) functors (``), empty,
  indexed, and binary signature sums (``, ``), and closure
  under cocontinuity, identities, composition, terminal/product functors, and constant functors
  (``);
- under `Set.WiscAxiom.{u, u + 1}` (``): uniform bounding signatures for small
  families of sized functors (``), closure under small colimits
  (``), and uniform WISCs for small families of sets (``).

## Main declarations

- `Signature`, `IsSigFiltered`, `isSigFiltered_def`: signatures and `S`-filtered sizes.
- `PlumpOp`, `PlumpArity`, `plumpSize`, `isSigFiltered_plumpSize`: `S`-filtered size of
  plump-ordered well-founded trees.
- `IsSigmaSized`, `IsSigmaSized.preservesColimitsOfShape`, `IsSigmaSized.preservesColimit`,
  `IsSized`: `S`-sized and sized functors.
- `Signature.empty`, `Signature.sigma`, `Signature.sum`, `isSigFiltered_empty`,
  `isSigFiltered_sigma_iff`, `isSigFiltered_sum_iff`, `isSigFiltered_sigma_const_iff`:
  signature sums and filtering characterizations.
- `IsSized.of_preservesColimits`, `IsSized.id`, `IsSized.comp`, `IsSized.terminal`,
  `IsSized.fst`, `IsSized.snd`, `IsSized.prod'`, `IsSized.const`: closure properties.
- `isSigmaSized_family_of_wisc`, `isSigmaSized_colimit`, `isSized_colimit`,
  `isSigmaSized_colimit_uncurry`, `isSized_colimit_uncurry`, `exists_uniform_isWiscFor`:
  WISC-based uniform bounding, colimit closure, and uniform WISC families.

## Source correspondence

- `content.tex`:
  - ``: `Signature`, `IsSigFiltered`, `isSigFiltered_def`.
  - ``: `PlumpOp`, `PlumpArity`, `plumpSize`, `isSigFiltered_plumpSize`.
  - ``: `IsSigmaSized`, `IsSigmaSized.preservesColimitsOfShape`,
    `IsSigmaSized.preservesColimit`, `IsSized`.
  - ``: `Signature.empty`, `Signature.sigma`, `Signature.sum`.
  - ``: `isSigFiltered_empty`, `isSigFiltered_sigma_iff`,
    `isSigFiltered_sum_iff`, `isSigFiltered_sigma_const_iff`, `IsSigFiltered.sigma_const`.
  - ``: `IsSigmaSized.of_preservesColimits`,
    `IsSized.of_preservesColimits`, `IsSigmaSized.id`, `IsSized.id`, `IsSigmaSized.comp`,
    `IsSized.comp`, `IsSigmaSized.terminal`, `IsSized.terminal`, `IsSigmaSized.fst`,
    `IsSized.fst`, `IsSigmaSized.snd`, `IsSized.snd`, `IsSigmaSized.prod'`, `IsSized.prod'`,
    `IsSigmaSized.const`, `IsSized.const`.
  - `` & ``: `isSigmaSized_family_of_wisc`.
  - ``: `isSigmaSized_colimit`, `isSized_colimit`,
    `isSigmaSized_colimit_uncurry`, `isSized_colimit_uncurry`.
  - ``: `exists_uniform_isWiscFor`.

## Formalization Notes

None.
-/

@[expose] public section

universe u u₁ v₁ u₂ v₂ u₃ v₃ w₃

namespace Papers.arxiv_2105_03252

open CategoryTheory CategoryTheory.Limits

section SignaturesAndFilteredSizes

/-- A *signature* (or container, ``) consists of a small type `Op` of
operation symbols together with an `Op`-indexed family `Arity` of small arity types. -/
@[ext]
structure Signature : Type (u + 1) where
  /-- Type of operation symbols. -/
  Op : Type u
  /-- Arity type associated to each operation symbol. -/
  Arity : Op → Type u

/-- A size `κ` is `S`-filtered (``) if for every operation symbol `a : S.Op`
and every `S.Arity a`-indexed family `f : S.Arity a → κ`, there is a strict upper bound
`i : κ` with `f x < i` for all `x : S.Arity a`. -/
def IsSigFiltered (S : Signature.{u}) (κ : Size.{u}) : Prop :=
  ∀ (a : S.Op) (f : S.Arity a → κ), ∃ i : κ, ∀ x : S.Arity a, f x < i

/-- Definitional characterization of `IsSigFiltered`. -/
theorem isSigFiltered_def (S : Signature.{u}) (κ : Size.{u}) :
    IsSigFiltered S κ ↔
      ∀ (a : S.Op) (f : S.Arity a → κ), ∃ i : κ, ∀ x : S.Arity a, f x < i :=
  Iff.rfl

/-- Extended operation symbols `S.Op ⊕ ULift.{u} Bool` (``), adjoining a
fresh nullary symbol `Sum.inr ⟨false⟩` and a fresh binary symbol `Sum.inr ⟨true⟩` to `S.Op`. -/
abbrev PlumpOp (S : Signature.{u}) : Type u :=
  S.Op ⊕ ULift.{u} Bool

/-- Arity family for `PlumpOp S` (``): `S.Arity a` on `Sum.inl a`,
`PEmpty.{u + 1}` on `Sum.inr ⟨false⟩`, and `ULift.{u} Bool` on `Sum.inr ⟨true⟩`. -/
def PlumpArity (S : Signature.{u}) : PlumpOp S → Type u
  | Sum.inl a => S.Arity a
  | Sum.inr ⟨false⟩ => PEmpty.{u + 1}
  | Sum.inr ⟨true⟩ => ULift.{u} Bool

@[simp]
lemma plumpArity_inl (S : Signature.{u}) (a : S.Op) :
    PlumpArity S (Sum.inl a) = S.Arity a := rfl

@[simp]
lemma plumpArity_inr_false (S : Signature.{u}) :
    PlumpArity S (Sum.inr ⟨false⟩) = PEmpty.{u + 1} := rfl

@[simp]
lemma plumpArity_inr_true (S : Signature.{u}) :
    PlumpArity S (Sum.inr ⟨true⟩) = ULift.{u} Bool := rfl

/-- The plump size `κ_S` (``) associated to a signature `S : Signature.{u}`,
whose carrier is `WType (PlumpArity S)` ordered by `WType.PlumpLt`. -/
def plumpSize (S : Signature.{u}) : Size.{u} where
  Carrier := WType (PlumpArity S)
  lt := WType.PlumpLt
  lt_trans := WType.plumpLt_trans
  zero := ⟨Sum.inr ⟨false⟩, PEmpty.elim⟩
  sup t₁ t₂ := ⟨Sum.inr ⟨true⟩, fun b ↦ if b.down then t₁ else t₂⟩
  left_lt_sup t₁ t₂ :=
    WType.child_plumpLt_mk (β := PlumpArity S) (Sum.inr ⟨true⟩)
      (fun b : ULift.{u} Bool ↦ if b.down then t₁ else t₂) ⟨true⟩
  right_lt_sup t₁ t₂ :=
    WType.child_plumpLt_mk (β := PlumpArity S) (Sum.inr ⟨true⟩)
      (fun b : ULift.{u} Bool ↦ if b.down then t₁ else t₂) ⟨false⟩
  wellFounded := WType.wellFounded_plumpLt

/-- For every signature `S`, the plump size `plumpSize S` is `S`-filtered
(``). -/
theorem isSigFiltered_plumpSize (S : Signature.{u}) :
    IsSigFiltered S (plumpSize S) :=
  fun a f ↦
    ⟨⟨Sum.inl a, f⟩, fun x ↦ WType.child_plumpLt_mk (β := PlumpArity S) (Sum.inl a) f x⟩

end SignaturesAndFilteredSizes

section SizedFunctors

/-- A functor `F : C ⥤ D` is `S`-sized (``) if for every `S`-filtered size
`κ : Size.{u}`, `F` preserves all colimits of shape `SizeCat κ`. -/
def IsSigmaSized {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (S : Signature.{u}) (F : C ⥤ D) : Prop :=
  ∀ κ : Size.{u}, IsSigFiltered S κ → PreservesColimitsOfShape (SizeCat κ) F

/-- Definitional characterization of `IsSigmaSized`. -/
theorem isSigmaSized_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (S : Signature.{u}) (F : C ⥤ D) :
    IsSigmaSized S F ↔
      ∀ κ : Size.{u}, IsSigFiltered S κ → PreservesColimitsOfShape (SizeCat κ) F :=
  Iff.rfl

/-- An `S`-sized functor preserves colimits of shape `SizeCat κ` whenever `κ` is `S`-filtered. -/
theorem IsSigmaSized.preservesColimitsOfShape {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {S : Signature.{u}} {F : C ⥤ D}
    (hF : IsSigmaSized S F) {κ : Size.{u}} (hκ : IsSigFiltered S κ) :
    PreservesColimitsOfShape (SizeCat κ) F :=
  hF κ hκ

/-- An `S`-sized functor preserves the colimit of any diagram `J : SizeCat κ ⥤ C` over an
`S`-filtered size `κ`. -/
theorem IsSigmaSized.preservesColimit_functor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {S : Signature.{u}} {F : C ⥤ D}
    (hF : IsSigmaSized S F) {κ : Size.{u}} (hκ : IsSigFiltered S κ) (J : SizeCat κ ⥤ C) :
    PreservesColimit J F :=
  (hF κ hκ).preservesColimit

/-- An `S`-sized functor preserves the colimit of `J.toFunctor` for any semi-diagram
`J : SemiDiagram κ C` over an `S`-filtered size `κ`. -/
theorem IsSigmaSized.preservesColimit {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {S : Signature.{u}} {F : C ⥤ D}
    (hF : IsSigmaSized S F) {κ : Size.{u}}
    (hκ : IsSigFiltered S κ) (J : SemiDiagram κ C) :
    PreservesColimit J.toFunctor F :=
  (hF κ hκ).preservesColimit

/-- Invariance of `IsSigmaSized` under natural isomorphism of functors. -/
theorem IsSigmaSized.of_natIso {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {S : Signature.{u}} {F G : C ⥤ D} (hF : IsSigmaSized S F) (e : F ≅ G) :
    IsSigmaSized S G := fun κ hκ ↦ by
  have := hF κ hκ
  exact preservesColimitsOfShape_of_natIso e

/-- A functor `F : C ⥤ D` is *sized* (``) if there exists a signature
`S : Signature.{u}` for which `F` is `S`-sized. -/
def IsSized {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop :=
  ∃ S : Signature.{u}, IsSigmaSized S F

/-- Invariance of `IsSized` under natural isomorphism of functors. -/
theorem IsSized.of_natIso {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (hF : IsSized.{u} F) (e : F ≅ G) :
    IsSized.{u} G :=
  let ⟨S, hS⟩ := hF
  ⟨S, hS.of_natIso e⟩

end SizedFunctors

section SignatureSums

/-- The empty signature `(PEmpty, PEmpty.elim)` (``). -/
def Signature.empty : Signature.{u} where
  Op := PEmpty.{u + 1}
  Arity := PEmpty.elim

/-- The indexed signature sum `⨁ c : C, sigs c` (``) of a small family of
signatures. -/
def Signature.sigma {C : Type u} (sigs : C → Signature.{u}) : Signature.{u} where
  Op := (c : C) × (sigs c).Op
  Arity ca := (sigs ca.1).Arity ca.2

/-- The binary signature sum `S₁ ⊕ S₂` (``). -/
def Signature.sum (S₁ S₂ : Signature.{u}) : Signature.{u} where
  Op := S₁.Op ⊕ S₂.Op
  Arity
    | Sum.inl a => S₁.Arity a
    | Sum.inr b => S₂.Arity b

@[simp] lemma Signature.empty_op : Signature.empty.{u}.Op = PEmpty.{u + 1} := rfl
@[simp] lemma Signature.sigma_op {C : Type u} (sigs : C → Signature.{u}) :
    (Signature.sigma sigs).Op = ((c : C) × (sigs c).Op) := rfl
@[simp] lemma Signature.sigma_arity {C : Type u} (sigs : C → Signature.{u})
    (ca : (c : C) × (sigs c).Op) :
    (Signature.sigma sigs).Arity ca = (sigs ca.1).Arity ca.2 := rfl
@[simp] lemma Signature.sum_op (S₁ S₂ : Signature.{u}) :
    (S₁.sum S₂).Op = (S₁.Op ⊕ S₂.Op) := rfl
@[simp] lemma Signature.sum_arity_inl (S₁ S₂ : Signature.{u}) (a : S₁.Op) :
    (S₁.sum S₂).Arity (Sum.inl a) = S₁.Arity a := rfl
@[simp] lemma Signature.sum_arity_inr (S₁ S₂ : Signature.{u}) (b : S₂.Op) :
    (S₁.sum S₂).Arity (Sum.inr b) = S₂.Arity b := rfl

/-- Every size `κ` is filtered with respect to the empty signature `Signature.empty`. -/
theorem isSigFiltered_empty (κ : Size.{u}) : IsSigFiltered Signature.empty.{u} κ :=
  fun a _ ↦ PEmpty.elim a

/-- A size `κ` is `(Signature.sigma sigs)`-filtered iff it is `sigs c`-filtered for every
`c : C` (``). -/
theorem isSigFiltered_sigma_iff {C : Type u} (sigs : C → Signature.{u}) (κ : Size.{u}) :
    IsSigFiltered (Signature.sigma sigs) κ ↔ ∀ c : C, IsSigFiltered (sigs c) κ :=
  ⟨fun h c a f ↦ h ⟨c, a⟩ f, fun h ⟨c, a⟩ f ↦ h c a f⟩

/-- A size `κ` is `(S₁.sum S₂)`-filtered iff it is both `S₁`-filtered and `S₂`-filtered
(``). -/
theorem isSigFiltered_sum_iff (S₁ S₂ : Signature.{u}) (κ : Size.{u}) :
    IsSigFiltered (S₁.sum S₂) κ ↔ IsSigFiltered S₁ κ ∧ IsSigFiltered S₂ κ :=
  ⟨fun h ↦ ⟨fun a f ↦ h (Sum.inl a) f, fun b f ↦ h (Sum.inr b) f⟩,
   fun ⟨h₁, h₂⟩ ab f ↦ match ab with
     | Sum.inl a => h₁ a f
     | Sum.inr b => h₂ b f⟩

/-- Characterization of `(Signature.sigma (fun _ : C ↦ S))`-filtered sizes (``):
`κ` is filtered for the constant `C`-indexed family `S` iff `Nonempty C → IsSigFiltered S κ`. -/
theorem isSigFiltered_sigma_const_iff {C : Type u} (S : Signature.{u}) (κ : Size.{u}) :
    IsSigFiltered (Signature.sigma (fun _ : C ↦ S)) κ ↔ (Nonempty C → IsSigFiltered S κ) := by
  rw [isSigFiltered_sigma_iff]
  exact ⟨fun h ⟨c⟩ ↦ h c, fun h c ↦ h ⟨c⟩⟩

/-- If `κ` is `S`-filtered, then `κ` is `(Signature.sigma (fun _ : C ↦ S))`-filtered for any
index type `C : Type u` (``). -/
theorem IsSigFiltered.sigma_const {C : Type u} {S : Signature.{u}} {κ : Size.{u}}
    (hκ : IsSigFiltered S κ) :
    IsSigFiltered (Signature.sigma (fun _ : C ↦ S)) κ :=
  (isSigFiltered_sigma_const_iff S κ).mpr fun _ ↦ hκ

end SignatureSums

section ClosureProperties

private def liftProdFstCocone {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {K : J ⥤ C × D} (c : Cocone K) (s₁ : Cocone (K ⋙ CategoryTheory.Prod.fst C D)) :
    Cocone K where
  pt := (s₁.pt, c.pt.2)
  ι :=
    { app j := (s₁.ι.app j, (c.ι.app j).2)
      naturality {j₁ j₂} f := by
        have h2 := congrArg Prod.snd (c.ι.naturality f)
        dsimp at h2
        apply CategoryTheory.Prod.hom_ext
        · simpa using s₁.ι.naturality f
        · simpa using h2 }

private def isColimitProdFstMapCocone {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {K : J ⥤ C × D} {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((CategoryTheory.Prod.fst C D).mapCocone c) where
  desc s₁ := (hc.desc (liftProdFstCocone c s₁)).1
  fac s₁ j := congrArg Prod.fst (hc.fac (liftProdFstCocone c s₁) j)
  uniq s₁ m hm := by
    have hm' : (m, 𝟙 c.pt.2) = hc.desc (liftProdFstCocone c s₁) := by
      refine hc.uniq (liftProdFstCocone c s₁) (m, 𝟙 c.pt.2) fun j ↦ ?_
      apply CategoryTheory.Prod.hom_ext
      · exact hm j
      · dsimp [liftProdFstCocone]
        rw [Category.comp_id]
    exact congrArg Prod.fst hm'

private def liftProdSndCocone {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {K : J ⥤ C × D} (c : Cocone K) (s₂ : Cocone (K ⋙ CategoryTheory.Prod.snd C D)) :
    Cocone K where
  pt := (c.pt.1, s₂.pt)
  ι :=
    { app j := ((c.ι.app j).1, s₂.ι.app j)
      naturality {j₁ j₂} f := by
        have h1 := congrArg Prod.fst (c.ι.naturality f)
        dsimp at h1
        apply CategoryTheory.Prod.hom_ext
        · simpa using h1
        · simpa using s₂.ι.naturality f }

private def isColimitProdSndMapCocone {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {K : J ⥤ C × D} {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((CategoryTheory.Prod.snd C D).mapCocone c) where
  desc s₂ := (hc.desc (liftProdSndCocone c s₂)).2
  fac s₂ j := congrArg Prod.snd (hc.fac (liftProdSndCocone c s₂) j)
  uniq s₂ m hm := by
    have hm' : (𝟙 c.pt.1, m) = hc.desc (liftProdSndCocone c s₂) := by
      refine hc.uniq (liftProdSndCocone c s₂) (𝟙 c.pt.1, m) fun j ↦ ?_
      apply CategoryTheory.Prod.hom_ext
      · dsimp [liftProdSndCocone]
        rw [Category.comp_id]
      · exact hm j
    exact congrArg Prod.snd hm'

private def isColimitOfProdMapCocones {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {K : J ⥤ C × D} {c : Cocone K}
    (hc₁ : IsColimit ((CategoryTheory.Prod.fst C D).mapCocone c))
    (hc₂ : IsColimit ((CategoryTheory.Prod.snd C D).mapCocone c)) :
    IsColimit c where
  desc s :=
    (hc₁.desc ((CategoryTheory.Prod.fst C D).mapCocone s),
     hc₂.desc ((CategoryTheory.Prod.snd C D).mapCocone s))
  fac s j :=
    CategoryTheory.Prod.hom_ext
      (hc₁.fac ((CategoryTheory.Prod.fst C D).mapCocone s) j)
      (hc₂.fac ((CategoryTheory.Prod.snd C D).mapCocone s) j)
  uniq s m hm :=
    CategoryTheory.Prod.hom_ext
      (hc₁.uniq ((CategoryTheory.Prod.fst C D).mapCocone s) m.1
        fun j ↦ congrArg Prod.fst (hm j))
      (hc₂.uniq ((CategoryTheory.Prod.snd C D).mapCocone s) m.2
        fun j ↦ congrArg Prod.snd (hm j))

/-- Any cocontinuous functor `F : C ⥤ D` is `Signature.empty`-sized
(``, part 1). -/
theorem IsSigmaSized.of_preservesColimits {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [PreservesColimitsOfSize.{u, u} F] :
    IsSigmaSized Signature.empty.{u} F :=
  fun _ _ ↦ PreservesColimitsOfSize.preservesColimitsOfShape

/-- Any cocontinuous functor `F : C ⥤ D` is sized (``, part 1). -/
theorem IsSized.of_preservesColimits {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [PreservesColimitsOfSize.{u, u} F] :
    IsSized.{u} F :=
  ⟨Signature.empty, IsSigmaSized.of_preservesColimits F⟩

/-- The identity functor `𝟭 C` is `Signature.empty`-sized (``,
part 2). -/
theorem IsSigmaSized.id (C : Type u₁) [Category.{v₁} C] :
    IsSigmaSized Signature.empty.{u} (𝟭 C) :=
  IsSigmaSized.of_preservesColimits (𝟭 C)

/-- The identity functor `𝟭 C` is sized (``, part 2). -/
theorem IsSized.id (C : Type u₁) [Category.{v₁} C] : IsSized.{u} (𝟭 C) :=
  ⟨Signature.empty, IsSigmaSized.id C⟩

/-- If `F : C ⥤ D` is `S₁`-sized and `G : D ⥤ E` is `S₂`-sized, then `F ⋙ G` is
`(S₁.sum S₂)`-sized (``, part 2). -/
theorem IsSigmaSized.comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ E}
    {S₁ S₂ : Signature.{u}} (hF : IsSigmaSized S₁ F) (hG : IsSigmaSized S₂ G) :
    IsSigmaSized (S₁.sum S₂) (F ⋙ G) := by
  intro κ hκ
  obtain ⟨hκ₁, hκ₂⟩ := (isSigFiltered_sum_iff S₁ S₂ κ).mp hκ
  have := hF κ hκ₁
  have := hG κ hκ₂
  exact Limits.comp_preservesColimitsOfShape F G

/-- The composition `F ⋙ G` of two sized functors is sized (``,
part 2). -/
theorem IsSized.comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : IsSized.{u} F) (hG : IsSized.{u} G) :
    IsSized.{u} (F ⋙ G) :=
  let ⟨S₁, h₁⟩ := hF
  let ⟨S₂, h₂⟩ := hG
  ⟨S₁.sum S₂, h₁.comp h₂⟩

/-- The terminal functor `Functor.star.{w₃} C : C ⥤ Discrete PUnit.{w₃ + 1}` is
`Signature.empty`-sized (``, part 3). -/
theorem IsSigmaSized.terminal (C : Type u₁) [Category.{v₁} C] :
    IsSigmaSized Signature.empty.{u} (Functor.star.{w₃} C) :=
  fun _ _ ↦ ⟨⟨fun _ ↦ ⟨{ desc := fun _ ↦ eqToHom (Subsingleton.elim _ _) }⟩⟩⟩

/-- The terminal functor `Functor.star.{w₃} C : C ⥤ Discrete PUnit.{w₃ + 1}` is sized
(``, part 3). -/
theorem IsSized.terminal (C : Type u₁) [Category.{v₁} C] :
    IsSized.{u} (Functor.star.{w₃} C) :=
  ⟨Signature.empty, IsSigmaSized.terminal.{u, u₁, v₁, w₃} C⟩

/-- The first projection `CategoryTheory.Prod.fst C D : C × D ⥤ C` is `Signature.empty`-sized
(``, part 3). -/
theorem IsSigmaSized.fst (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    IsSigmaSized Signature.empty.{u} (CategoryTheory.Prod.fst C D) :=
  fun _ _ ↦ ⟨⟨fun hc ↦ ⟨isColimitProdFstMapCocone hc⟩⟩⟩

/-- The first projection `CategoryTheory.Prod.fst C D : C × D ⥤ C` is sized
(``, part 3). -/
theorem IsSized.fst (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    IsSized.{u} (CategoryTheory.Prod.fst C D) :=
  ⟨Signature.empty, IsSigmaSized.fst C D⟩

/-- The second projection `CategoryTheory.Prod.snd C D : C × D ⥤ D` is `Signature.empty`-sized
(``, part 3). -/
theorem IsSigmaSized.snd (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    IsSigmaSized Signature.empty.{u} (CategoryTheory.Prod.snd C D) :=
  fun _ _ ↦ ⟨⟨fun hc ↦ ⟨isColimitProdSndMapCocone hc⟩⟩⟩

/-- The second projection `CategoryTheory.Prod.snd C D : C × D ⥤ D` is sized
(``, part 3). -/
theorem IsSized.snd (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    IsSized.{u} (CategoryTheory.Prod.snd C D) :=
  ⟨Signature.empty, IsSigmaSized.snd C D⟩

/-- If `F : C ⥤ D` is `S₁`-sized and `G : C ⥤ E` is `S₂`-sized, then `F.prod' G : C ⥤ D × E` is
`(S₁.sum S₂)`-sized (``, part 3). -/
theorem IsSigmaSized.prod' {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : C ⥤ E}
    {S₁ S₂ : Signature.{u}} (hF : IsSigmaSized S₁ F) (hG : IsSigmaSized S₂ G) :
    IsSigmaSized (S₁.sum S₂) (F.prod' G) := by
  intro κ hκ
  obtain ⟨hκ₁, hκ₂⟩ := (isSigFiltered_sum_iff S₁ S₂ κ).mp hκ
  have := hF κ hκ₁
  have := hG κ hκ₂
  refine ⟨⟨fun hc ↦ ⟨?_⟩⟩⟩
  exact isColimitOfProdMapCocones (isColimitOfPreserves F hc) (isColimitOfPreserves G hc)

/-- If `F : C ⥤ D` and `G : C ⥤ E` are sized, then `F.prod' G : C ⥤ D × E` is sized
(``, part 3). -/
theorem IsSized.prod' {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : C ⥤ E}
    (hF : IsSized.{u} F) (hG : IsSized.{u} G) :
    IsSized.{u} (F.prod' G) :=
  let ⟨S₁, h₁⟩ := hF
  let ⟨S₂, h₂⟩ := hG
  ⟨S₁.sum S₂, h₁.prod' h₂⟩

/-- For any `X : C`, the constant functor `Functor.fromPUnit.{w₃} X :
Discrete PUnit.{w₃ + 1} ⥤ C` is `Signature.empty`-sized (``, part 4),
because `SizeCat κ` is connected for every size `κ`. -/
theorem IsSigmaSized.const {C : Type u₁} [Category.{v₁} C] (X : C) :
    IsSigmaSized Signature.empty.{u} (Functor.fromPUnit.{w₃} X) :=
  fun κ _ ↦ ⟨⟨fun _ ↦ ⟨isColimitConstCocone (SizeCat κ) X⟩⟩⟩

/-- For any `X : C`, the constant functor `Functor.fromPUnit.{w₃} X :
Discrete PUnit.{w₃ + 1} ⥤ C` is sized (``, part 4). -/
theorem IsSized.const {C : Type u₁} [Category.{v₁} C] (X : C) :
    IsSized.{u} (Functor.fromPUnit.{w₃} X) :=
  ⟨Signature.empty, IsSigmaSized.const.{u, u₁, v₁, w₃} X⟩

end ClosureProperties

section WiscAndColimits

/-- Under the Weakly Initial Set of Covers axiom `Set.WiscAxiom.{u, u + 1}` (``),
every small family `(F x)_{x : X}` (`X : Type u`) of sized functors `C ⥤ D` admits a single
uniform signature `S : Signature.{u}` such that `F x` is `S`-sized for all `x : X`
(``). -/
theorem isSigmaSized_family_of_wisc (hwisc : Set.WiscAxiom.{u, u + 1})
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {X : Type u} (F : X → C ⥤ D) (hF : ∀ x : X, IsSized.{u} (F x)) :
    ∃ S : Signature.{u}, ∀ x : X, IsSigmaSized S (F x) := by
  let Cov : Type (u + 1) := (x : X) × { S' : Signature.{u} // IsSigmaSized S' (F x) }
  have hπ₁ : Function.Surjective (fun s : Cov ↦ s.1) := by
    intro x
    obtain ⟨S', hS'⟩ := hF x
    exact ⟨⟨x, ⟨S', hS'⟩⟩, rfl⟩
  obtain ⟨X', E, hE⟩ := hwisc X
  obtain ⟨c, g, hg⟩ := hE Cov (fun s : Cov ↦ s.1) hπ₁
  let sigs : E c → Signature.{u} := fun i' ↦ (g i').2.1
  refine ⟨Signature.sigma sigs, fun x ↦ ?_⟩
  obtain ⟨i', hi'⟩ := hg x
  intro κ hκ
  have hκi' : IsSigFiltered (sigs i') κ := (isSigFiltered_sigma_iff sigs κ).mp hκ i'
  have hsized : IsSigmaSized (sigs i') (F (g i').1) := (g i').2.2
  rw [← hi']
  exact hsized κ hκi'

private noncomputable def colimitDiagramNatIsoFlipCompColim {J : Type u} [Category.{u} J]
    {K : Type u} [Category.{u} K] {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (F : J ⥤ C ⥤ D) (D_diag : K ⥤ C) :
    D_diag ⋙ colimit F ≅
      (F ⋙ (Functor.whiskeringLeft K C D).obj D_diag).flip ⋙ colim :=
  NatIso.ofComponents
    (fun k ↦ colimitObjIsoColimitCompEvaluation F (D_diag.obj k))
    (fun {k₁ k₂} f ↦ by
      dsimp
      ext j
      simp only [colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc, ι_colimMap]
      rw [← Category.assoc, ← (colimit.ι F j).naturality (D_diag.map f), Category.assoc,
        colimitObjIsoColimitCompEvaluation_ι_app_hom]
      rfl)

private noncomputable def colimitCompWhiskerLeftNatIsoEval {J : Type u} [Category.{u} J]
    {K : Type u} [Category.{u} K] {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (F : J ⥤ C ⥤ D) (D_diag : K ⥤ C) [HasColimit D_diag]
    (hpres : ∀ j : J, PreservesColimit D_diag (F.obj j)) :
    (F ⋙ (Functor.whiskeringLeft K C D).obj D_diag) ⋙ colim ≅
      F ⋙ (evaluation C D).obj (colimit D_diag) :=
  NatIso.ofComponents
    (fun j ↦
      have := hpres j
      (preservesColimitIso (F.obj j) D_diag).symm)
    (fun {j₁ j₂} f ↦ by
      have := hpres j₁
      have := hpres j₂
      dsimp
      ext k
      simp only [ι_colimMap_assoc, Functor.whiskerLeft_app,
        ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc]
      exact ((F.map f).naturality (colimit.ι D_diag k)).symm)

private noncomputable def colimitPreserveIso {J : Type u} [Category.{u} J]
    {K : Type u} [Category.{u} K] {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (F : J ⥤ C ⥤ D) (D_diag : K ⥤ C) [HasColimit D_diag]
    (hpres : ∀ j : J, PreservesColimit D_diag (F.obj j)) :
    colimit (D_diag ⋙ colimit F) ≅ (colimit F).obj (colimit D_diag) :=
  let H : J ⥤ K ⥤ D := F ⋙ (Functor.whiskeringLeft K C D).obj D_diag
  HasColimit.isoOfNatIso (colimitDiagramNatIsoFlipCompColim F D_diag) ≪≫
    colimitFlipCompColimIsoColimitCompColim H ≪≫
    HasColimit.isoOfNatIso (colimitCompWhiskerLeftNatIsoEval F D_diag hpres) ≪≫
    (colimitObjIsoColimitCompEvaluation F (colimit D_diag)).symm

private theorem colimitPreserveIso_hom_eq_post {J : Type u} [Category.{u} J]
    {K : Type u} [Category.{u} K] {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (F : J ⥤ C ⥤ D) (D_diag : K ⥤ C) [HasColimit D_diag]
    (hpres : ∀ j : J, PreservesColimit D_diag (F.obj j)) :
    (colimitPreserveIso F D_diag hpres).hom = colimit.post D_diag (colimit F) := by
  let H : J ⥤ K ⥤ D := F ⋙ (Functor.whiskeringLeft K C D).obj D_diag
  apply colimit.hom_ext
  intro k
  rw [colimit.ι_post]
  apply colimit_obj_ext
  intro j
  have := hpres j
  have h1 :
      (colimit.ι F j).app (D_diag.obj k) ≫ colimit.ι (D_diag ⋙ colimit F) k ≫
        (HasColimit.isoOfNatIso (colimitDiagramNatIsoFlipCompColim F D_diag)).hom =
      colimit.ι (H.flip.obj k) j ≫ colimit.ι (H.flip ⋙ colim) k := by
    rw [HasColimit.ι_isoOfNatIso_hom]
    simp only [colimitDiagramNatIsoFlipCompColim, NatIso.ofComponents_hom_app,
      colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc]
    rfl
  have h3 :
      colimit.ι (H.obj j) k ≫ colimit.ι (H ⋙ colim) j ≫
        (HasColimit.isoOfNatIso (colimitCompWhiskerLeftNatIsoEval F D_diag hpres)).hom =
      (F.obj j).map (colimit.ι D_diag k) ≫
        colimit.ι (F ⋙ (evaluation C D).obj (colimit D_diag)) j := by
    rw [HasColimit.ι_isoOfNatIso_hom]
    simp only [H, colimitCompWhiskerLeftNatIsoEval, NatIso.ofComponents_hom_app, Iso.symm_hom,
      Functor.comp_obj, Functor.whiskeringLeft_obj_obj, ι_preservesColimitIso_inv_assoc]
  calc
    (colimit.ι F j).app (D_diag.obj k) ≫ colimit.ι (D_diag ⋙ colimit F) k ≫
        (colimitPreserveIso F D_diag hpres).hom
      = ((colimit.ι F j).app (D_diag.obj k) ≫ colimit.ι (D_diag ⋙ colimit F) k ≫
          (HasColimit.isoOfNatIso (colimitDiagramNatIsoFlipCompColim F D_diag)).hom) ≫
          (colimitFlipCompColimIsoColimitCompColim H).hom ≫
          (HasColimit.isoOfNatIso (colimitCompWhiskerLeftNatIsoEval F D_diag hpres)).hom ≫
          (colimitObjIsoColimitCompEvaluation F (colimit D_diag)).inv := by
        simp [colimitPreserveIso, H, Category.assoc]
    _ = (colimit.ι (H.flip.obj k) j ≫ colimit.ι (H.flip ⋙ colim) k ≫
          (colimitFlipCompColimIsoColimitCompColim H).hom) ≫
          (HasColimit.isoOfNatIso (colimitCompWhiskerLeftNatIsoEval F D_diag hpres)).hom ≫
          (colimitObjIsoColimitCompEvaluation F (colimit D_diag)).inv := by
        rw [h1]; simp only [Category.assoc]
    _ = (colimit.ι (H.obj j) k ≫ colimit.ι (H ⋙ colim) j ≫
          (HasColimit.isoOfNatIso (colimitCompWhiskerLeftNatIsoEval F D_diag hpres)).hom) ≫
          (colimitObjIsoColimitCompEvaluation F (colimit D_diag)).inv := by
        rw [colimitFlipCompColimIsoColimitCompColim_ι_ι_hom]; simp only [Category.assoc]
    _ = (F.obj j).map (colimit.ι D_diag k) ≫
          colimit.ι (F ⋙ (evaluation C D).obj (colimit D_diag)) j ≫
          (colimitObjIsoColimitCompEvaluation F (colimit D_diag)).inv := by
        rw [h3, Category.assoc]
    _ = (F.obj j).map (colimit.ι D_diag k) ≫ (colimit.ι F j).app (colimit D_diag) := by
        rw [colimitObjIsoColimitCompEvaluation_ι_inv]
    _ = (colimit.ι F j).app (D_diag.obj k) ≫ (colimit F).map (colimit.ι D_diag k) :=
        (colimit.ι F j).naturality (colimit.ι D_diag k)

/-- If `F : J ⥤ C ⥤ D` is a small diagram of `S`-sized functors into a cocomplete category `D`,
then `colimit F : C ⥤ D` is also `S`-sized (``, first part). -/
theorem isSigmaSized_colimit {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasColimitsOfSize.{u, u} D] (F : J ⥤ C ⥤ D) {S : Signature.{u}}
    (hF : ∀ j : J, IsSigmaSized S (F.obj j)) :
    IsSigmaSized S (colimit F) := by
  intro κ hκ
  refine ⟨fun {D_diag} ↦ PreservesColimit.mk' fun hcol ↦ ?_⟩
  have : HasColimit D_diag := hcol
  have hpres : ∀ j : J, PreservesColimit D_diag (F.obj j) :=
    fun j ↦ (hF j κ hκ).preservesColimit
  have hiso : IsIso (colimit.post D_diag (colimit F)) := by
    rw [← colimitPreserveIso_hom_eq_post F D_diag hpres]
    infer_instance
  exact preservesColimit_of_isIso_post (F := D_diag) (G := colimit F)

/-- Under WISC (``), if `F : J ⥤ C ⥤ D` is a small diagram of sized functors into
a cocomplete category `D`, then `colimit F : C ⥤ D` is sized (``, second
part). -/
theorem isSized_colimit (hwisc : Set.WiscAxiom.{u, u + 1}) {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasColimitsOfSize.{u, u} D] (F : J ⥤ C ⥤ D)
    (hF : ∀ j : J, IsSized.{u} (F.obj j)) :
    IsSized.{u} (colimit F) := by
  obtain ⟨S, hS⟩ := isSigmaSized_family_of_wisc hwisc (fun j : J ↦ F.obj j) hF
  exact ⟨S, isSigmaSized_colimit F hS⟩

/-- Uncurried form of `isSigmaSized_colimit` (``, first part): for a bifunctor
`F : J × C ⥤ D` whose slices `(Functor.curry.obj F).obj j` are `S`-sized,
`colimit (Functor.curry.obj F)` is `S`-sized. -/
theorem isSigmaSized_colimit_uncurry {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasColimitsOfSize.{u, u} D] (F : J × C ⥤ D) {S : Signature.{u}}
    (hF : ∀ j : J, IsSigmaSized S ((Functor.curry.obj F).obj j)) :
    IsSigmaSized S (colimit (Functor.curry.obj F)) :=
  isSigmaSized_colimit (Functor.curry.obj F) hF

/-- Uncurried form of `isSized_colimit` (``, second part): under WISC, for a
bifunctor `F : J × C ⥤ D` whose slices `(Functor.curry.obj F).obj j` are sized,
`colimit (Functor.curry.obj F)` is sized. -/
theorem isSized_colimit_uncurry (hwisc : Set.WiscAxiom.{u, u + 1}) {J : Type u} [Category.{u} J]
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasColimitsOfSize.{u, u} D] (F : J × C ⥤ D)
    (hF : ∀ j : J, IsSized.{u} ((Functor.curry.obj F).obj j)) :
    IsSized.{u} (colimit (Functor.curry.obj F)) :=
  isSized_colimit hwisc (Functor.curry.obj F) hF

/-- Uniform WISC lemma (``): under `Set.WiscAxiom.{u, u + 1}`, every small
family of sets `(X i)_{i : I}` (`I : Type u`, `X : I → Type u`) admits a single small family
`(E c)_{c : C}` (`C : Type u`, `E : C → Type u`) that is a WISC for `X i` simultaneously for
all `i : I`. -/
theorem exists_uniform_isWiscFor (hwisc : Set.WiscAxiom.{u, u + 1})
    {I : Type u} (X : I → Type u) :
    ∃ (C : Type u) (E : C → Type u), ∀ i : I, Set.IsWiscFor.{u, u + 1} (X i) E := by
  let Cov : Type (u + 1) :=
    (i : I) × (C' : Type u) × { E' : C' → Type u // Set.IsWiscFor.{u, u + 1} (X i) E' }
  have hπ₁ : Function.Surjective (fun s : Cov ↦ s.1) := by
    intro i
    obtain ⟨C', E', hE'⟩ := hwisc (X i)
    exact ⟨⟨i, C', ⟨E', hE'⟩⟩, rfl⟩
  obtain ⟨I', D, hD⟩ := hwisc I
  obtain ⟨c₀, g, hg⟩ := hD Cov (fun s : Cov ↦ s.1) hπ₁
  let C' : D c₀ → Type u := fun j ↦ (g j).2.1
  let E' : ∀ j : D c₀, C' j → Type u := fun j ↦ (g j).2.2.1
  refine ⟨(j : D c₀) × C' j, fun jc ↦ E' jc.1 jc.2, ?_⟩
  exact Set.IsWiscFor.sigma_of_surjective X E' hg (fun j ↦ (g j).2.2.2)

end WiscAndColimits

end Papers.arxiv_2105_03252

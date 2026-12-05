module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Goubault, Jérémy Ledent, Sergio
   Rajsbaum, "A Simplicial Model for $KB4_n$: Epistemic Logic with Agents that May Die",
   arXiv:2108.10293 (v3), https://arxiv.org/abs/2108.10293. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.Minimal
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Chromatic Simplicial Complexes, Facets, and Morphisms

Chromatic simplicial complexes coloured by a type of agents `A`, built on Mathlib's
`AbstractSimplicialComplex`, together with facets, pure chromatic simplicial complexes of full
dimension via TauCeti's `PreAbstractSimplicialComplex.IsPure`, chromatic simplicial maps
bridging to TauCeti's `PreAbstractSimplicialComplex.SimplicialMap`, and the categories
`SimCpx` and `PureSimCpx`.

## Main declarations

- `Papers.arxiv_2108_10293.ChromaticSimplicialComplex`: chromatic simplicial complex coloured by
  `A`.
- `Papers.arxiv_2108_10293.ChromaticSimplicialComplex.Facet`: maximal simplices (facets) of a
  chromatic simplicial complex.
- `Papers.arxiv_2108_10293.ChromaticSimplicialComplex.exists_facet_superset`: every simplex in a
  chromatic simplicial complex over a finite agent type extends to a facet.
- `Papers.arxiv_2108_10293.ChromaticSimplicialMap`: colour-preserving simplicial maps and their
  bridge to `PreAbstractSimplicialComplex.SimplicialMap`.
- `Papers.arxiv_2108_10293.PureSimCpx`: full subcategory of pure chromatic simplicial complexes
  where every facet uses every colour in `A`.

## Source correspondence

- `stacs22-arxiv.tex` (`\label{def:simplicial-complex}`,
  `\label{def:puresimp}`, `\label{def:puresimpmor}`, `arXiv:2108.10293v3`): simplicial complexes,
  chromatic simplicial complexes, facets, pure complexes, chromatic simplicial maps, and the
  categories $\mathsf{SimCpx}_A$ and $\mathsf{PureSimCpx}_A$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_10293

open CategoryTheory Finset

universe u v w

/-- A chromatic simplicial complex coloured by an agent type `A` consists of an abstract
simplicial complex `complex` on a vertex type `Vertex` together with a colouring
`color : Vertex → A` that is injective on every simplex. -/
structure ChromaticSimplicialComplex (A : Type u) : Type (max u (v + 1)) where
  /-- The type of vertices of the simplicial complex. -/
  Vertex : Type v
  /-- The underlying abstract simplicial complex (nonempty downward-closed simplices containing
  all singletons). -/
  complex : AbstractSimplicialComplex Vertex
  /-- The agent-colouring assignment on vertices. -/
  color : Vertex → A
  /-- All vertices in any simplex have distinct colours. -/
  color_injOn : ∀ ⦃σ : Finset Vertex⦄, σ ∈ complex → Set.InjOn color (σ : Set Vertex)

namespace ChromaticSimplicialComplex

variable {A : Type u}

/-- Every simplex of a chromatic simplicial complex is nonempty. -/
theorem nonempty_of_mem {C : ChromaticSimplicialComplex.{u, v} A} {σ : Finset C.Vertex}
    (hσ : σ ∈ C.complex) : σ.Nonempty :=
  (C.complex.isRelLowerSet_faces hσ).1

/-- Any nonempty subset of a simplex in `C` is again a simplex in `C`. -/
theorem subset_mem {C : ChromaticSimplicialComplex.{u, v} A} {σ τ : Finset C.Vertex}
    (hσ : σ ∈ C.complex) (hτσ : τ ⊆ σ) (hne : τ.Nonempty) : τ ∈ C.complex :=
  (C.complex.isRelLowerSet_faces hσ).2 hτσ hne

/-- Two vertices in the same simplex with the same colour are equal. -/
theorem eq_of_mem_of_color_eq {C : ChromaticSimplicialComplex.{u, v} A} {σ : Finset C.Vertex}
    (hσ : σ ∈ C.complex) {u₁ u₂ : C.Vertex} (hu₁ : u₁ ∈ σ) (hu₂ : u₂ ∈ σ)
    (hcol : C.color u₁ = C.color u₂) : u₁ = u₂ :=
  C.color_injOn hσ hu₁ hu₂ hcol

/-- The cardinality of any simplex is bounded by `Fintype.card A` when `A` is finite. -/
theorem card_le_card [Fintype A] {C : ChromaticSimplicialComplex.{u, v} A} {σ : Finset C.Vertex}
    (hσ : σ ∈ C.complex) : σ.card ≤ Fintype.card A := by
  classical
  have hinj : Function.Injective (fun x : σ ↦ C.color x.1) := by
    intro x y hxy
    exact Subtype.ext (C.eq_of_mem_of_color_eq hσ x.2 y.2 hxy)
  simpa using Fintype.card_le_of_injective _ hinj

/-- A facet of a chromatic simplicial complex `C` is a simplex maximal with respect to set
inclusion. -/
@[expose] def Facet (C : ChromaticSimplicialComplex.{u, v} A) : Type v :=
  { X : Finset C.Vertex // Maximal (· ∈ C.complex) X }

lemma facet_def (C : ChromaticSimplicialComplex.{u, v} A) :
    Facet C = { X : Finset C.Vertex // Maximal (· ∈ C.complex) X } := (rfl)

namespace Facet

/-- Extensionality for facets by underlying vertex `Finset`. -/
@[ext]
theorem ext {C : ChromaticSimplicialComplex.{u, v} A} {X Y : Facet C} (h : X.1 = Y.1) :
    X = Y :=
  Subtype.ext h

/-- The underlying vertex set of a facet is a simplex of `C`. -/
theorem mem {C : ChromaticSimplicialComplex.{u, v} A} (X : Facet C) : X.1 ∈ C.complex :=
  X.2.prop

/-- Every facet of `C` is nonempty. -/
theorem nonempty {C : ChromaticSimplicialComplex.{u, v} A} (X : Facet C) : X.1.Nonempty :=
  nonempty_of_mem X.mem

/-- Maximality of a facet: any simplex containing `X.1` equals `X.1`. -/
theorem eq_of_subset {C : ChromaticSimplicialComplex.{u, v} A} (X : Facet C) {Y : Finset C.Vertex}
    (hY : Y ∈ C.complex) (hXY : X.1 ⊆ Y) : Y = X.1 :=
  le_antisymm (X.2.2 hY hXY) hXY

/-- Two distinct facets cannot have one contained in the other. -/
theorem not_subset_of_ne {C : ChromaticSimplicialComplex.{u, v} A} {X Y : Facet C} (hne : X ≠ Y) :
    ¬ (X.1 ⊆ Y.1) := by
  intro hsub
  exact hne (ext (X.eq_of_subset Y.mem hsub).symm)

/-- The set of agent colours appearing on a facet `X`. -/
def colors [DecidableEq A] {C : ChromaticSimplicialComplex.{u, v} A} (X : Facet C) : Finset A :=
  X.1.image C.color

lemma colors_def [DecidableEq A] {C : ChromaticSimplicialComplex.{u, v} A} (X : Facet C) :
    X.colors = X.1.image C.color := (rfl)

@[simp]
theorem mem_colors_iff [DecidableEq A] {C : ChromaticSimplicialComplex.{u, v} A} {X : Facet C}
    {a : A} : a ∈ X.colors ↔ ∃ v ∈ X.1, C.color v = a := by
  rw [colors_def]
  exact Finset.mem_image

end Facet

/-- Every simplex of a chromatic simplicial complex over a finite agent type is contained in some
facet. -/
theorem exists_facet_superset [Finite A] {C : ChromaticSimplicialComplex.{u, v} A}
    {σ : Finset C.Vertex} (hσ : σ ∈ C.complex) :
    ∃ X : Facet C, σ ⊆ X.1 := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let S : Set ℕ := { n : ℕ | ∃ τ ∈ C.complex, σ ⊆ τ ∧ τ.card = n }
  have hS_ne : S.Nonempty := ⟨σ.card, σ, hσ, Finset.Subset.rfl, rfl⟩
  have hS_bdd : BddAbove S := ⟨Fintype.card A, by
    rintro n ⟨τ, hτ, -, rfl⟩
    exact card_le_card hτ⟩
  obtain ⟨X, hX_mem, hσX, hX_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨⟨X, hX_mem, fun Y hY hXY ↦ ?_⟩, hσX⟩
  have hY_le : Y.card ≤ sSup S := le_csSup hS_bdd ⟨Y, hY, hσX.trans hXY, rfl⟩
  rw [← hX_card] at hY_le
  exact (Finset.eq_of_subset_of_card_le hXY hY_le).symm.le

/-- Every vertex of a chromatic simplicial complex over a finite agent type belongs to at least one
facet. -/
theorem exists_facet_mem [Finite A] {C : ChromaticSimplicialComplex.{u, v} A} (v : C.Vertex) :
    ∃ X : Facet C, v ∈ X.1 := by
  obtain ⟨X, hsub⟩ := exists_facet_superset (C.complex.singleton_mem v)
  exact ⟨X, hsub (Finset.mem_singleton_self v)⟩

/-- Given a simplex `σ`, a colour `a`, and a proof that some vertex of `σ` has colour `a`,
extract the unique vertex of `σ` of colour `a` (via `Classical.choose`). -/
noncomputable def vertexOfColor {C : ChromaticSimplicialComplex.{u, v} A} {σ : Finset C.Vertex}
    (_hσ : σ ∈ C.complex) (a : A) (ha : ∃ v ∈ σ, C.color v = a) : C.Vertex :=
  Classical.choose ha

/-- Specification of `vertexOfColor`: it belongs to `σ` and has colour `a`. -/
theorem vertexOfColor_spec {C : ChromaticSimplicialComplex.{u, v} A} {σ : Finset C.Vertex}
    (hσ : σ ∈ C.complex) (a : A) (ha : ∃ v ∈ σ, C.color v = a) :
    vertexOfColor hσ a ha ∈ σ ∧ C.color (vertexOfColor hσ a ha) = a :=
  Classical.choose_spec ha

/-- Uniqueness of `vertexOfColor`: any vertex in `σ` of colour `a` equals `vertexOfColor`. -/
theorem vertexOfColor_eq {C : ChromaticSimplicialComplex.{u, v} A} {σ : Finset C.Vertex}
    (hσ : σ ∈ C.complex) (a : A) (ha : ∃ v ∈ σ, C.color v = a) {v : C.Vertex}
    (hv : v ∈ σ) (hcol : C.color v = a) : v = vertexOfColor hσ a ha := by
  have hspec := vertexOfColor_spec hσ a ha
  exact C.eq_of_mem_of_color_eq hσ hv hspec.1 (hcol.trans hspec.2.symm)

end ChromaticSimplicialComplex

/-- A chromatic simplicial map `f : C ⟶ D` between chromatic simplicial complexes over `A` is a
vertex map sending every simplex to a simplex and preserving agent colours. -/
@[ext]
structure ChromaticSimplicialMap {A : Type u}
    (C D : ChromaticSimplicialComplex.{u, v} A) : Type v where
  /-- Underlying map on vertices. -/
  toFun : C.Vertex → D.Vertex
  /-- Preservation of simplices (stated independently of `DecidableEq D.Vertex`). -/
  map_simplex' : ∀ ⦃σ : Finset C.Vertex⦄, σ ∈ C.complex →
    ∃ τ ∈ D.complex, (τ : Set D.Vertex) = toFun '' (σ : Set C.Vertex)
  /-- Preservation of vertex colours. -/
  color_comp' : ∀ v : C.Vertex, D.color (toFun v) = C.color v

namespace ChromaticSimplicialMap

variable {A : Type u} {C D E : ChromaticSimplicialComplex.{u, v} A}

instance : CoeFun (ChromaticSimplicialMap C D) (fun _ ↦ C.Vertex → D.Vertex) where
  coe := toFun

@[simp]
theorem coe_mk (f : C.Vertex → D.Vertex) (hf hc) :
    ⇑(ChromaticSimplicialMap.mk f hf hc : ChromaticSimplicialMap C D) = f := (rfl)

/-- Colour preservation of a chromatic simplicial map. -/
@[simp]
theorem color_apply (f : ChromaticSimplicialMap C D) (v : C.Vertex) :
    D.color (f v) = C.color v :=
  f.color_comp' v

/-- Image of a simplex under a chromatic simplicial map is a simplex of the codomain. -/
theorem image_mem (f : ChromaticSimplicialMap C D) [DecidableEq D.Vertex]
    {σ : Finset C.Vertex} (hσ : σ ∈ C.complex) : σ.image f ∈ D.complex := by
  obtain ⟨τ, hτ, hcoe⟩ := f.map_simplex' hσ
  have heq : σ.image f = τ := by
    apply Finset.coe_injective
    simpa [Finset.coe_image] using hcoe.symm
  rwa [heq]

/-- Convert a `ChromaticSimplicialMap` to TauCeti's `PreAbstractSimplicialComplex.SimplicialMap`. -/
def toSimplicialMap (f : ChromaticSimplicialMap C D) [DecidableEq D.Vertex] :
    PreAbstractSimplicialComplex.SimplicialMap
      C.complex.toPreAbstractSimplicialComplex
      D.complex.toPreAbstractSimplicialComplex where
  toFun := f.toFun
  map_face' := fun _ hσ ↦ f.image_mem hσ

@[simp]
theorem coe_toSimplicialMap (f : ChromaticSimplicialMap C D) [DecidableEq D.Vertex] :
    ⇑f.toSimplicialMap = f := (rfl)

/-- Construct a `ChromaticSimplicialMap` from a TauCeti `PreAbstractSimplicialComplex.SimplicialMap`
that preserves colours. -/
def ofSimplicialMap {decD : DecidableEq D.Vertex}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      C.complex.toPreAbstractSimplicialComplex
      D.complex.toPreAbstractSimplicialComplex)
    (hcol : ∀ v : C.Vertex, D.color (f v) = C.color v) :
    ChromaticSimplicialMap C D where
  toFun := f
  map_simplex' := fun σ hσ ↦ ⟨σ.image f, f.map_face hσ, by simp [Finset.coe_image]⟩
  color_comp' := hcol

@[simp]
theorem coe_ofSimplicialMap {decD : DecidableEq D.Vertex}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      C.complex.toPreAbstractSimplicialComplex
      D.complex.toPreAbstractSimplicialComplex)
    (hcol : ∀ v : C.Vertex, D.color (f v) = C.color v) :
    ⇑(ofSimplicialMap f hcol) = f := (rfl)

/-- The identity chromatic simplicial map. -/
def id (C : ChromaticSimplicialComplex.{u, v} A) : ChromaticSimplicialMap C C where
  toFun := _root_.id
  map_simplex' := fun σ hσ ↦ ⟨σ, hσ, by simp⟩
  color_comp' := fun _ ↦ rfl

@[simp]
theorem id_apply (C : ChromaticSimplicialComplex.{u, v} A) (v : C.Vertex) :
    id C v = v := (rfl)

/-- Composition of chromatic simplicial maps. -/
def comp (g : ChromaticSimplicialMap D E) (f : ChromaticSimplicialMap C D) :
    ChromaticSimplicialMap C E where
  toFun := g ∘ f
  map_simplex' := fun σ hσ ↦ by
    obtain ⟨τ, hτ, hcoe₁⟩ := f.map_simplex' hσ
    obtain ⟨ρ, hρ, hcoe₂⟩ := g.map_simplex' hτ
    refine ⟨ρ, hρ, ?_⟩
    rw [hcoe₂, hcoe₁, Set.image_image]
    rfl
  color_comp' := fun v ↦ by simp

@[simp]
theorem comp_apply (g : ChromaticSimplicialMap D E) (f : ChromaticSimplicialMap C D)
    (v : C.Vertex) : comp g f v = g (f v) := (rfl)

/-- The category $\mathsf{SimCpx}_A$ of chromatic simplicial complexes coloured by `A`. -/
instance instCategoryChromaticSimplicialComplex :
    Category.{v, max u (v + 1)} (ChromaticSimplicialComplex.{u, v} A) where
  Hom C D := ChromaticSimplicialMap C D
  id C := ChromaticSimplicialMap.id C
  comp f g := ChromaticSimplicialMap.comp g f
  id_comp f := by ext v; rfl
  comp_id f := by ext v; rfl
  assoc f g h := by ext v; rfl

/-- Extensionality for morphisms in `ChromaticSimplicialComplex A`. -/
theorem hom_ext {f g : C ⟶ D} (h : f.toFun = g.toFun) : f = g :=
  ChromaticSimplicialMap.ext h

@[simp]
theorem hom_id_toFun (C : ChromaticSimplicialComplex.{u, v} A) (v : C.Vertex) :
    (𝟙 C : C ⟶ C).toFun v = v := (rfl)

@[simp]
theorem hom_comp_toFun {C D E : ChromaticSimplicialComplex.{u, v} A}
    (f : C ⟶ D) (g : D ⟶ E) (v : C.Vertex) :
    (f ≫ g).toFun v = g.toFun (f.toFun v) := (rfl)

/-- Colour preservation of a categorical morphism `f : C ⟶ D`. -/
theorem hom_color_apply {C D : ChromaticSimplicialComplex.{u, v} A}
    (f : C ⟶ D) (v : C.Vertex) :
    D.color (f.toFun v) = C.color v :=
  f.color_comp' v

/-- On a simplex `σ`, a chromatic simplicial map `f : C ⟶ D` maps `σ` injectively onto its
image. -/
theorem injOn_of_mem (f : C ⟶ D) {σ : Finset C.Vertex} (hσ : σ ∈ C.complex) :
    Set.InjOn f.toFun (σ : Set C.Vertex) := by
  intro u₁ hu₁ u₂ hu₂ heq
  apply C.eq_of_mem_of_color_eq hσ hu₁ hu₂
  rw [← hom_color_apply f u₁, ← hom_color_apply f u₂, heq]

/-- An isomorphism in `ChromaticSimplicialComplex A` restricts to a bijection on every facet
whose image is also a facet. -/
theorem image_facet_eq_of_isIso (f : C ⟶ D) [IsIso f] [DecidableEq D.Vertex]
    (X : ChromaticSimplicialComplex.Facet C) :
    ∃ Y : ChromaticSimplicialComplex.Facet D, X.1.image f.toFun = Y.1 := by
  classical
  refine ⟨⟨X.1.image f.toFun, f.image_mem X.mem, fun Z hZ hsub ↦ ?_⟩, rfl⟩
  let g : D ⟶ C := inv f
  have hgf : ∀ v : C.Vertex, g.toFun (f.toFun v) = v := fun v ↦ by
    have := congrArg (fun k : C ⟶ C ↦ k.toFun v) (IsIso.hom_inv_id f)
    simpa only [hom_comp_toFun, hom_id_toFun] using this
  have hfg : ∀ u : D.Vertex, f.toFun (g.toFun u) = u := fun u ↦ by
    have := congrArg (fun k : D ⟶ D ↦ k.toFun u) (IsIso.inv_hom_id f)
    simpa only [hom_comp_toFun, hom_id_toFun] using this
  have hgZ : Z.image g.toFun ∈ C.complex := g.image_mem hZ
  have hX_sub : X.1 ⊆ Z.image g.toFun := by
    intro v hv
    refine Finset.mem_image.mpr ⟨f.toFun v, hsub (Finset.mem_image_of_mem f.toFun hv), hgf v⟩
  have heq : Z.image g.toFun = X.1 := X.eq_of_subset hgZ hX_sub
  intro u hu
  have hgu : g.toFun u ∈ X.1 := heq ▸ Finset.mem_image_of_mem g.toFun hu
  simpa [hfg u] using Finset.mem_image_of_mem f.toFun hgu

end ChromaticSimplicialMap

/-! ### Pure Chromatic Simplicial Complexes -/

section Pure

variable (A : Type u)

/-- A chromatic simplicial complex `C` over `[Fintype A]` is *pure* (full-dimensional over `A`)
when its underlying complex is pure of dimension `Fintype.card A - 1`, equivalently (for
nonempty `A`) every facet uses all colours in `A`. -/
def IsPureChromatic [Fintype A] (C : ChromaticSimplicialComplex.{u, v} A) : Prop :=
  C.complex.toPreAbstractSimplicialComplex.IsPure (Fintype.card A - 1)

lemma isPureChromatic_def [Fintype A]
    (C : ChromaticSimplicialComplex.{u, v} A) :
    IsPureChromatic A C =
      C.complex.toPreAbstractSimplicialComplex.IsPure (Fintype.card A - 1) := (rfl)

/-- Characterization of `IsPureChromatic` in terms of facets containing every colour in `A`. -/
theorem isPureChromatic_iff_forall_facet_color [Fintype A] [Nonempty A]
    {C : ChromaticSimplicialComplex.{u, v} A} :
    IsPureChromatic A C ↔
      ∀ X : ChromaticSimplicialComplex.Facet C, ∀ a : A, ∃ v ∈ X.1, C.color v = a := by
  classical
  have hcard : Fintype.card A - 1 + 1 = Fintype.card A :=
    Nat.sub_add_cancel Fintype.card_pos
  constructor
  · intro hpure X a
    rw [isPureChromatic_def] at hpure
    have hXcard : X.1.card = Fintype.card A := by
      have := hpure.card_eq_of_maximal X.2
      rwa [hcard] at this
    have himg : (X.1.image C.color).card = Fintype.card A := by
      rw [Finset.card_image_of_injOn (C.color_injOn X.mem), hXcard]
    have huniv : X.1.image C.color = Finset.univ :=
      Finset.eq_univ_of_card _ himg
    have ha : a ∈ X.1.image C.color := huniv ▸ Finset.mem_univ a
    exact Finset.mem_image.mp ha
  · intro hall
    rw [isPureChromatic_def, PreAbstractSimplicialComplex.isPure_iff]
    intro σ hσ
    obtain ⟨X, hσX⟩ := ChromaticSimplicialComplex.exists_facet_superset hσ
    refine ⟨X.1, X.mem, hσX, ?_⟩
    rw [hcard]
    refine le_antisymm (ChromaticSimplicialComplex.card_le_card X.mem) ?_
    have huniv : Finset.univ ⊆ X.1.image C.color := by
      intro a _
      exact Finset.mem_image.mpr (hall X a)
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ, Finset.card_image_of_injOn (C.color_injOn X.mem)] at hle
    exact hle

/-- Object property picking out pure chromatic simplicial complexes of full dimension over `A`. -/
@[expose] def pureChromaticProperty [Fintype A] :
    ObjectProperty (ChromaticSimplicialComplex.{u, v} A) :=
  fun C ↦ IsPureChromatic A C

/-- The full subcategory $\mathsf{PureSimCpx}_A$ of pure chromatic simplicial complexes on `A`. -/
abbrev PureSimCpx [Fintype A] : Type (max u (v + 1)) :=
  (pureChromaticProperty.{u, v} A).FullSubcategory

end Pure

end Papers.arxiv_2108_10293

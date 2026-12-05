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

public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.Data.List.TFAE

import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.TFAE

/-!
# Categories of Relational Structures and Infinitary Horn Theories

Finitary relational signatures, relational structures, morphisms, embeddings, `λ`-ary Horn theories,
syntactic Horn entailment, equality-expressing Horn theories, the explicit quotient reflector into
Horn models, and local presentability of `RelStr` and `HornModel`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `RelSignature`, `RelEdge`, `RelStr`, `RelHom`, `RelHom.IsEmbedding`, `isIso_relStr_iff`,
  `RelStr.forget`: signatures, structures, morphisms, embeddings, and (co)limits.
- `HornConcl`, `HornFormula`, `HornTheory`, `HornTheory.IsModel`, `HornModel`, `HornEntails`:
  `λ`-ary Horn theories, model semantics, and syntactic entailment with `λ`-compactness.
- `substPair`, `HornTheory.ExpressesEquality`, `HornEntails.eq_of_eqEdges`,
  `HornTheory.models_eqEdges_iff_eq`: equality-expressing Horn theories and syntactic/semantic
  equality characterizations.
- `hornSetoid`, `hornReflectStr`, `hornReflectObj`, `hornReflection`, `hornReflector`,
  `hornReflectAdjunction`, `epi_hornReflectAdjunction_unit_app`: explicit quotient reflector and
  epi-reflectivity of `HornModel H`.
- `isCardinalPresentable_relStr_iff`, `isLocallyFinitelyPresentable_relStr`,
  `isClosedUnderCardinalFilteredColimits_isModel`, `isCardinalLocallyPresentable_hornModel`,
  `IsCardinalGenerated`, `isCardinalPresentable_hornModel_tfae`: local presentability of
  `RelStr sig` and `HornModel H` and presentable-object characterizations.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 3 (`sec:relationalstructures`) and Appendix A (`sec:app-relationalstructures`):
- `RelSignature`, `RelEdge`, `RelStr`, `RelHom`, `RelHom.IsEmbedding` ↔ Definition 3.1.
- `HornConcl`, `HornFormula`, `HornTheory`, `HornModel`, `HornEntails` ↔ Definition 3.3.
- `HornTheory.ExpressesEquality`, `HornTheory.models_eqEdges_iff_eq` ↔ `assn:equality`.
- `hornReflector`, `hornReflectAdjunction`, `epi_hornReflectAdjunction_unit_app` ↔ `prop:refl`.
- `isCardinalPresentable_relStr_iff`, `isLocallyFinitelyPresentable_relStr` ↔ `prop:fp-rels`.
- `isClosedUnderCardinalFilteredColimits_isModel`, `isCardinalLocallyPresentable_hornModel` ↔
  `P:presentable`.
- `IsCardinalGenerated`, `isCardinalPresentable_hornModel_tfae` ↔ `prop:pres-object`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits Opposite ConcreteCategory

universe u v w

/-! ### 1. Relational Signatures, Edges, Structures, Morphisms, and (Co)limits -/

/-- A finitary relational signature, consisting of relation symbols with positive finite arities. -/
structure RelSignature.{u'} where
  /-- Type of relation symbols in the signature. -/
  Symbol : Type u'
  /-- Finite arity assigned to each relation symbol. -/
  arity : Symbol → ℕ
  /-- Every relation symbol has positive arity. -/
  arity_pos : ∀ α, 0 < arity α

/-- Every relation symbol in `sig` has nonzero arity. -/
instance RelSignature.instNeZeroArity (sig : RelSignature.{u}) (α : sig.Symbol) :
    NeZero (sig.arity α) := ⟨(sig.arity_pos α).ne'⟩

/-- The argument index type `Fin (sig.arity α)` of any relation symbol `α` is nonempty. -/
instance RelSignature.instNonemptyFinArity (sig : RelSignature.{u}) (α : sig.Symbol) :
    Nonempty (Fin (sig.arity α)) := Fin.pos_iff_nonempty.mp (sig.arity_pos α)

/-- An edge of signature `sig` in a carrier `S`, pairing `rel : sig.Symbol` with `args`. -/
@[ext]
structure RelEdge (sig : RelSignature.{u}) (S : Type v) : Type (max u v) where
  /-- Relation symbol of the edge. -/
  rel : sig.Symbol
  /-- Tuple of arguments in `S` indexed by `Fin (sig.arity rel)`. -/
  args : Fin (sig.arity rel) → S

namespace RelEdge
variable {sig : RelSignature.{u}} {S : Type v} {Y : Type w}

@[grind =] lemma mk_eq_mk_iff {α : sig.Symbol} {f g : Fin (sig.arity α) → S} :
    (⟨α, f⟩ : RelEdge sig S) = ⟨α, g⟩ ↔ f = g := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ rfl⟩

/-- Pushforward `g · e` of an edge `e` along a map `g : S → Y`. -/
def map (g : S → Y) (e : RelEdge sig S) : RelEdge sig Y := ⟨e.rel, g ∘ e.args⟩
lemma map_def (g : S → Y) (e : RelEdge sig S) : e.map g = ⟨e.rel, g ∘ e.args⟩ := rfl
@[simp, grind =] lemma map_rel (g : S → Y) (e : RelEdge sig S) : (e.map g).rel = e.rel := rfl
@[simp, grind =] lemma map_args (g : S → Y) (e : RelEdge sig S) : (e.map g).args = g ∘ e.args := rfl
@[simp, grind =] lemma map_args_apply (g : S → Y) (e : RelEdge sig S) (i : Fin (sig.arity e.rel)) :
    (e.map g).args i = g (e.args i) := rfl
@[simp, grind =] lemma map_id (e : RelEdge sig S) : e.map id = e := by cases e; rfl
@[simp, grind =] lemma map_comp {Z : Type*} (h : Y → Z) (g : S → Y) (e : RelEdge sig S) :
    (e.map g).map h = e.map (h ∘ g) := by cases e; rfl

lemma map_congr {g₁ g₂ : S → Y} {e : RelEdge sig S} (h : ∀ i, g₁ (e.args i) = g₂ (e.args i)) :
    e.map g₁ = e.map g₂ := by
  rcases e with ⟨α, f⟩; simp only [map_def, mk_eq_mk_iff]; exact funext h

lemma map_eq_self {g : S → S} {e : RelEdge sig S} (h : ∀ i, g (e.args i) = e.args i) :
    e.map g = e := (map_congr (g₂ := id) h).trans (map_id e)

lemma map_injective {g : S → Y} (hg : Function.Injective g) :
    Function.Injective (RelEdge.map (sig := sig) g) := by
  rintro ⟨α₁, f₁⟩ ⟨α₂, f₂⟩ h; have hrel : α₁ = α₂ := congrArg RelEdge.rel h; subst hrel
  simp only [map_def, mk_eq_mk_iff] at h ⊢; exact funext fun i ↦ hg (congrFun h i)

/-- An edge `e` is constant if all of its arguments take a single common value in `S`. -/
def IsConstant (e : RelEdge sig S) : Prop := ∃ s : S, ∀ i, e.args i = s
lemma isConstant_def (e : RelEdge sig S) : e.IsConstant ↔ ∃ s : S, ∀ i, e.args i = s := Iff.rfl
@[simp, grind =] lemma isConstant_iff (e : RelEdge sig S) :
    e.IsConstant ↔ ∃ s : S, ∀ i, e.args i = s := Iff.rfl
lemma IsConstant.map {e : RelEdge sig S} (he : e.IsConstant) (g : S → Y) :
    (e.map g).IsConstant := let ⟨s, hs⟩ := he; ⟨g s, fun i ↦ congrArg g (hs i)⟩
end RelEdge

/-- A relational structure over `sig`, consisting of `carrier : Type u` and `edges`. -/
structure RelStr (sig : RelSignature.{u}) : Type (u + 1) where
  /-- Underlying carrier type of the relational structure. -/
  carrier : Type u
  /-- Distinguished set of `sig`-edges holding in the structure. -/
  edges : Set (RelEdge sig carrier)

/-- Coercion from a relational structure to its underlying carrier type. -/
instance instCoeSortRelStr (sig : RelSignature.{u}) : CoeSort (RelStr sig) (Type u) :=
  ⟨RelStr.carrier⟩

/-- Morphisms (relation-preserving maps) between relational structures `X` and `Y`. -/
@[ext]
structure RelHom {sig : RelSignature.{u}} (X Y : RelStr sig) : Type u where
  /-- Underlying function between carriers. -/
  toFun : X → Y
  /-- Relation preservation along `toFun`. -/
  map_edges' : ∀ ⦃e : RelEdge sig X⦄, e ∈ X.edges → e.map toFun ∈ Y.edges

namespace RelStr
variable {sig : RelSignature.{u}}

/-- Semantic satisfaction `X ⊨ e` of an edge `e` in `X`. -/
def Models (X : RelStr sig) (e : RelEdge sig X) : Prop := e ∈ X.edges
lemma models_def (X : RelStr sig) (e : RelEdge sig X) : X.Models e ↔ e ∈ X.edges := Iff.rfl
@[simp, grind =] lemma models_iff (X : RelStr sig) (e : RelEdge sig X) :
    X.Models e ↔ e ∈ X.edges := Iff.rfl

/-- Substructure of `X` induced along `i : S → X`, with edges `{e | e.map i ∈ X.edges}`. -/
def induced (X : RelStr sig) (S : Type u) (i : S → X) : RelStr sig := ⟨S, {e | e.map i ∈ X.edges}⟩
lemma induced_def (X : RelStr sig) (S : Type u) (i : S → X) :
    X.induced S i = ⟨S, {e | e.map i ∈ X.edges}⟩ := rfl
@[grind =] lemma induced_carrier (X : RelStr sig) (S : Type u) (i : S → X) :
    (X.induced S i).carrier = S := rfl
@[simp, grind =] lemma mem_induced_edges (X : RelStr sig) (S : Type u) (i : S → X)
    (e : RelEdge sig S) : e ∈ (X.induced S i).edges ↔ e.map i ∈ X.edges := Iff.rfl

/-- Canonical relation-preserving map `X.induced S i → X` carried by `i`. -/
def inducedHom (X : RelStr sig) (S : Type u) (i : S → X) : RelHom (X.induced S i) X :=
  ⟨i, fun _ he ↦ he⟩
end RelStr

namespace RelHom
variable {sig : RelSignature.{u}} {X Y : RelStr sig}

/-- `FunLike` instance coercing `RelHom X Y` to `X → Y`. -/
instance instFunLike : FunLike (RelHom X Y) X Y where
  coe := RelHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] lemma coe_mk (f : X → Y)
    (hf : ∀ ⦃e : RelEdge sig X⦄, e ∈ X.edges → e.map f ∈ Y.edges) :
    ((⟨f, hf⟩ : RelHom X Y) : X → Y) = f := rfl
@[simp, grind =] lemma mk_apply (f : X → Y)
    (hf : ∀ ⦃e : RelEdge sig X⦄, e ∈ X.edges → e.map f ∈ Y.edges) (x : X) :
    (⟨f, hf⟩ : RelHom X Y) x = f x := rfl
lemma map_edges (f : RelHom X Y) {e : RelEdge sig X} (he : e ∈ X.edges) : e.map f ∈ Y.edges :=
  f.map_edges' he

/-- A morphism `f : RelHom X Y` is an embedding if it is injective and reflects edges. -/
def IsEmbedding (f : RelHom X Y) : Prop :=
  Function.Injective f ∧ ∀ e : RelEdge sig X, e.map f ∈ Y.edges → e ∈ X.edges
lemma isEmbedding_def (f : RelHom X Y) :
    f.IsEmbedding ↔ Function.Injective f ∧ ∀ e : RelEdge sig X, e.map f ∈ Y.edges → e ∈ X.edges :=
  Iff.rfl
@[simp, grind =] lemma isEmbedding_iff (f : RelHom X Y) :
    f.IsEmbedding ↔ Function.Injective f ∧ ∀ e : RelEdge sig X, e.map f ∈ Y.edges → e ∈ X.edges :=
  Iff.rfl
lemma IsEmbedding.map_edges_iff {f : RelHom X Y} (hf : f.IsEmbedding) (e : RelEdge sig X) :
    e.map f ∈ Y.edges ↔ e ∈ X.edges := ⟨hf.2 e, f.map_edges⟩
lemma isEmbedding_inducedHom (X : RelStr sig) (S : Type u) {i : S → X}
    (hi : Function.Injective i) : (X.inducedHom S i).IsEmbedding := ⟨hi, fun _ he ↦ he⟩
end RelHom

/-- Category structure on `RelStr sig` with relation-preserving maps as morphisms. -/
instance instCategoryRelStr (sig : RelSignature.{u}) : Category.{u} (RelStr sig) where
  Hom X Y := RelHom X Y
  id _ := ⟨_root_.id, fun _ he ↦ by rwa [RelEdge.map_id]⟩
  comp f g := ⟨g ∘ f, fun _ he ↦ by rw [← RelEdge.map_comp]; exact g.map_edges (f.map_edges he)⟩

/-- `FunLike` instance on categorical morphisms `X ⟶ Y` in `RelStr sig`. -/
instance RelStr.instFunLikeHom {sig : RelSignature.{u}} {X Y : RelStr sig} :
    FunLike (X ⟶ Y) X Y := RelHom.instFunLike

namespace RelStr
variable {sig : RelSignature.{u}} {X Y Z : RelStr sig}

@[simp, grind =] lemma inducedHom_apply (X : RelStr sig) (S : Type u) (i : S → X) (s : S) :
    (X.inducedHom S i : X.induced S i ⟶ X) s = i s := rfl
@[simp, grind =] lemma id_apply (X : RelStr sig) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl
@[ext] lemma hom_ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Build an isomorphism in `RelStr sig` from a carrier equivalence preserving/reflecting edges. -/
@[simps]
def isoMk (e : X ≃ Y) (he : ∀ a : RelEdge sig X, a.map e ∈ Y.edges ↔ a ∈ X.edges) : X ≅ Y where
  hom := ⟨e, fun _ ha ↦ (he _).2 ha⟩
  inv := ⟨e.symm, fun b hb ↦ (he (b.map e.symm)).1 (by simpa [RelEdge.map_comp] using hb)⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
end RelStr

/-- A morphism in `RelStr sig` is an isomorphism if and only if it is a surjective embedding. -/
theorem isIso_relStr_iff {sig : RelSignature.{u}} {X Y : RelStr sig} (f : X ⟶ Y) :
    IsIso f ↔ Function.Surjective f ∧ f.IsEmbedding := by
  refine ⟨fun _ ↦ ?_, fun ⟨hsurj, hemb⟩ ↦ (RelStr.isoMk
    (Equiv.ofBijective f ⟨hemb.1, hsurj⟩) fun a ↦ hemb.map_edges_iff a).isIso_hom⟩
  let g : Y ⟶ X := inv f
  have hfg (x : X) : g (f x) = x := DFunLike.congr_fun (IsIso.hom_inv_id f) x
  refine ⟨fun y ↦ ⟨g y, DFunLike.congr_fun (IsIso.inv_hom_id f) y⟩,
    Function.LeftInverse.injective hfg, fun e he ↦ ?_⟩
  have hmap : (e.map f).map g = e :=
    (RelEdge.map_comp _ _ _).trans (RelEdge.map_eq_self fun i ↦ hfg (e.args i))
  exact hmap ▸ g.map_edges he

/-- A morphism in `RelStr sig` is monic if and only if its underlying function is injective. -/
theorem mono_relStr_iff_injective {sig : RelSignature.{u}} {X Y : RelStr sig} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, fun hf ↦ ⟨fun _ _ h ↦ by ext z; exact hf (DFunLike.congr_fun h z)⟩⟩
  let u (x : X) : (⟨PUnit.{u + 1}, ∅⟩ : RelStr sig) ⟶ X := RelHom.mk (fun _ ↦ x) (by rintro _ ⟨⟩)
  exact DFunLike.congr_fun ((cancel_mono f).1 (by ext ⟨⟩; exact hx : u x₁ ≫ f = u x₂ ≫ f)) ⟨⟩

/-- A morphism in `RelStr sig` is epic if and only if its underlying function is surjective. -/
theorem epi_relStr_iff_surjective {sig : RelSignature.{u}} {X Y : RelStr sig} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  refine ⟨fun _ y ↦ ?_, fun hf ↦ ⟨fun _ _ h ↦ ?_⟩⟩
  · classical
    by_contra hy
    let B : RelStr sig := ⟨ULift.{u} Bool, Set.univ⟩
    let g₁ : Y ⟶ B := RelHom.mk (fun _ ↦ ⟨false⟩) fun _ _ ↦ ⟨⟩
    let g₂ : Y ⟶ B := RelHom.mk (fun y' ↦ ⟨decide (y' = y)⟩) fun _ _ ↦ ⟨⟩
    have hg : f ≫ g₁ = f ≫ g₂ := by
      ext x; exact (decide_eq_false (fun hfx ↦ hy ⟨x, hfx⟩)).symm
    have hfalse : false = decide (y = y) :=
      congrArg ULift.down (DFunLike.congr_fun ((cancel_epi f).1 hg) y)
    simp at hfalse
  · ext y; obtain ⟨x, rfl⟩ := hf y; exact DFunLike.congr_fun h x

namespace RelStr
section ForgetAndLimits
variable (sig : RelSignature.{u})

/-- Underlying-set forgetful functor `RelStr sig ⥤ Type u`. -/
@[simps] def forget : RelStr sig ⥤ Type u := { obj X := X.carrier, map f := TypeCat.ofHom f }

/-- The forgetful functor `RelStr.forget sig` is faithful. -/
instance instFaithfulForget : (forget sig).Faithful where
  map_injective h := by ext x; exact ConcreteCategory.congr_hom h x

/-- `RelStr.forget sig` is a right adjoint (to discrete structures), preserving all limits. -/
instance instIsRightAdjointForget : (forget sig).IsRightAdjoint :=
  ⟨{ obj S := ⟨S, ∅⟩, map g := ⟨g, by rintro _ ⟨⟩⟩ },
   ⟨Adjunction.mkOfHomEquiv { homEquiv _ _ :=
     { toFun f := TypeCat.ofHom f, invFun g := ⟨g, by rintro _ ⟨⟩⟩,
       left_inv _ := by ext; rfl, right_inv _ := by ext; rfl } }⟩⟩

/-- `RelStr.forget sig` is a left adjoint (to indiscrete structures), preserving all colimits. -/
instance instIsLeftAdjointForget : (forget sig).IsLeftAdjoint :=
  ⟨{ obj S := ⟨S, Set.univ⟩, map g := ⟨g, fun _ _ ↦ trivial⟩ },
   ⟨Adjunction.mkOfHomEquiv { homEquiv _ _ :=
     { toFun g := ⟨g, fun _ _ ↦ trivial⟩, invFun f := TypeCat.ofHom f,
       left_inv _ := by ext; rfl, right_inv _ := by ext; rfl } }⟩⟩

variable {sig} {J : Type v} [Category.{w} J]

/-- `RelStr sig` has limits of any shape `J` for which `Type u` has `J`-limits. -/
instance instHasLimitsOfShape [HasLimitsOfShape J (Type u)] : HasLimitsOfShape J (RelStr sig) where
  has_limit D :=
    let c := limit.cone (D ⋙ forget sig); let hc := limit.isLimit (D ⋙ forget sig)
    ⟨{ pt := ⟨c.pt, {e | ∀ j : J, e.map (c.π.app j) ∈ (D.obj j).edges}⟩
       π := { app j := ⟨c.π.app j, fun _ he ↦ he j⟩
              naturality _ _ u := by ext x; exact (ConcreteCategory.congr_hom (c.w u) x).symm } },
     { lift s := ⟨hc.lift ((forget sig).mapCone s), fun e he j ↦
         ((RelEdge.map_comp _ _ _).trans (RelEdge.map_congr fun i ↦ ConcreteCategory.congr_hom
           (hc.fac ((forget sig).mapCone s) j) (e.args i)) :
           (e.map (hc.lift ((forget sig).mapCone s) : s.pt.carrier → c.pt)).map
             (c.π.app j : c.pt → (D.obj j).carrier) = e.map (s.π.app j)).symm ▸
           (s.π.app j).map_edges he⟩
       fac s j := by ext x; exact ConcreteCategory.congr_hom (hc.fac ((forget sig).mapCone s) j) x
       uniq s m hm := by
         ext x; refine ConcreteCategory.congr_hom
           (hc.uniq ((forget sig).mapCone s) (TypeCat.ofHom m) fun j ↦ ?_) x
         ext y; exact DFunLike.congr_fun (hm j) y }⟩

/-- `RelStr sig` is `{u, u}`-complete. -/
instance instHasLimitsOfSize (sig : RelSignature.{u}) : HasLimitsOfSize.{u, u} (RelStr sig) where
  has_limits_of_shape _ _ := inferInstance

/-- Joint relation-reflection characterization of edges in any limit cone in `RelStr sig`. -/
theorem mem_isLimit_edges_iff {D : J ⥤ RelStr sig} {c : Cone D} (hc : IsLimit c)
    (e : RelEdge sig c.pt) :
    e ∈ c.pt.edges ↔ ∀ j : J, e.map (c.π.app j) ∈ (D.obj j).edges := by
  refine ⟨fun he j ↦ (c.π.app j).map_edges he, fun h ↦ ?_⟩
  let s : Cone D :=
    { pt := ⟨c.pt, insert e c.pt.edges⟩
      π := { app j := ⟨c.π.app j, fun _ hm ↦
               hm.elim (fun hr ↦ hr ▸ h j) fun he' ↦ (c.π.app j).map_edges he'⟩
             naturality _ _ u := by ext x; exact (DFunLike.congr_fun (c.w u) x).symm } }
  have hid : (⟨_root_.id, fun _ ↦ Or.inr⟩ : c.pt ⟶ s.pt) ≫ hc.lift s = 𝟙 c.pt :=
    hc.hom_ext fun j ↦ by ext x; exact DFunLike.congr_fun (hc.fac s j) x
  exact (RelEdge.map_eq_self fun i ↦ DFunLike.congr_fun hid (e.args i)) ▸
    (hc.lift s).map_edges (Or.inl rfl : e ∈ s.pt.edges)

/-- Explicit edge characterization for `limit D` in `RelStr sig`. -/
@[simp, grind =]
theorem mem_limit_edges_iff (D : J ⥤ RelStr sig) [HasLimit D] (e : RelEdge sig (limit D).carrier) :
    e ∈ (limit D).edges ↔ ∀ j : J, e.map (limit.π D j) ∈ (D.obj j).edges :=
  mem_isLimit_edges_iff (limit.isLimit D) e

/-- `RelStr sig` has colimits of any shape `J` for which `Type u` has `J`-colimits. -/
instance instHasColimitsOfShape [HasColimitsOfShape J (Type u)] :
    HasColimitsOfShape J (RelStr sig) where
  has_colimit D :=
    let c := colimit.cocone (D ⋙ forget sig); let hc := colimit.isColimit (D ⋙ forget sig)
    ⟨{ pt := ⟨c.pt, {e | ∃ (j : J) (e₀ : RelEdge sig (D.obj j)),
         e₀ ∈ (D.obj j).edges ∧ e₀.map (c.ι.app j) = e}⟩
       ι := { app j := ⟨c.ι.app j, fun e₀ he₀ ↦ ⟨j, e₀, he₀, rfl⟩⟩
              naturality _ _ u := by ext x; exact ConcreteCategory.congr_hom (c.w u) x } },
     { desc s := ⟨hc.desc ((forget sig).mapCocone s), by
         rintro _ ⟨j, e₀, he₀, rfl⟩
         exact ((RelEdge.map_comp _ _ _).trans (RelEdge.map_congr fun i ↦ ConcreteCategory.congr_hom
           (hc.fac ((forget sig).mapCocone s) j) (e₀.args i)) :
           (e₀.map (c.ι.app j : (D.obj j).carrier → c.pt)).map
             (hc.desc ((forget sig).mapCocone s) : c.pt → s.pt.carrier) = e₀.map (s.ι.app j)).symm ▸
           (s.ι.app j).map_edges he₀⟩
       fac s j := by ext x; exact ConcreteCategory.congr_hom (hc.fac ((forget sig).mapCocone s) j) x
       uniq s m hm := by
         ext x; refine ConcreteCategory.congr_hom
           (hc.uniq ((forget sig).mapCocone s) (TypeCat.ofHom m) fun j ↦ ?_) x
         ext y; exact DFunLike.congr_fun (hm j) y }⟩

/-- `RelStr sig` is `{u, u}`-cocomplete. -/
instance instHasColimitsOfSize (sig : RelSignature.{u}) :
    HasColimitsOfSize.{u, u} (RelStr sig) where has_colimits_of_shape _ _ := inferInstance

/-- Explicit characterization of edges in any colimit cocone in `RelStr sig`. -/
theorem mem_isColimit_edges_iff {D : J ⥤ RelStr sig} {c : Cocone D} (hc : IsColimit c)
    (e : RelEdge sig c.pt) :
    e ∈ c.pt.edges ↔
      ∃ (j : J) (e₀ : RelEdge sig (D.obj j)), e₀ ∈ (D.obj j).edges ∧ e₀.map (c.ι.app j) = e := by
  refine ⟨fun he ↦ ?_, fun ⟨j, e₀, he₀, h⟩ ↦ h ▸ (c.ι.app j).map_edges he₀⟩
  let s : Cocone D :=
    { pt := ⟨c.pt, {e' | ∃ (j : J) (e₀ : RelEdge sig (D.obj j)),
        e₀ ∈ (D.obj j).edges ∧ e₀.map (c.ι.app j) = e'}⟩
      ι := { app j := ⟨c.ι.app j, fun e₀ he₀ ↦ ⟨j, e₀, he₀, rfl⟩⟩
             naturality _ _ u := by ext x; exact DFunLike.congr_fun (c.w u) x } }
  have hid : hc.desc s ≫ (⟨_root_.id, fun _ ⟨j, e₀, he₀, h⟩ ↦ h ▸ (c.ι.app j).map_edges he₀⟩ :
      s.pt ⟶ c.pt) = 𝟙 c.pt := hc.hom_ext fun j ↦ by ext x; exact DFunLike.congr_fun (hc.fac s j) x
  exact (RelEdge.map_eq_self fun i ↦ DFunLike.congr_fun hid (e.args i)) ▸ (hc.desc s).map_edges he

/-- Explicit edge characterization for `colimit D` in `RelStr sig`. -/
@[simp, grind =]
theorem mem_colimit_edges_iff (D : J ⥤ RelStr sig) [HasColimit D]
    (e : RelEdge sig (colimit D).carrier) :
    e ∈ (colimit D).edges ↔
      ∃ (j : J) (e₀ : RelEdge sig (D.obj j)),
        e₀ ∈ (D.obj j).edges ∧ e₀.map (colimit.ι D j) = e :=
  mem_isColimit_edges_iff (colimit.isColimit D) e
end ForgetAndLimits
end RelStr

/-! ### 2. Infinitary Horn Formulas, Horn Theories, Semantics, and Entailment -/

/-- Conclusion of a Horn formula or syntactic sequent over `V`: either a `sig`-edge or `.eq`. -/
inductive HornConcl (sig : RelSignature.{u}) (V : Type v) : Type (max u v)
  /-- Relational conclusion `e : RelEdge sig V`. -/
  | rel (e : RelEdge sig V) : HornConcl sig V
  /-- Formal equality conclusion `lhs = rhs` between elements of `V`. -/
  | eq (lhs rhs : V) : HornConcl sig V

namespace HornConcl
variable {sig : RelSignature.{u}} {V : Type v} {W : Type w}

/-- Functorial action on `HornConcl` along `f : V → W`. -/
def map (f : V → W) : HornConcl sig V → HornConcl sig W
  | .rel e => .rel (e.map f)
  | .eq lhs rhs => .eq (f lhs) (f rhs)

@[simp, grind =] lemma map_rel (f : V → W) (e : RelEdge sig V) :
    HornConcl.map f (.rel e : HornConcl sig V) = .rel (e.map f) := rfl
@[simp, grind =] lemma map_eq (f : V → W) (lhs rhs : V) :
    HornConcl.map f (.eq lhs rhs : HornConcl sig V) = .eq (f lhs) (f rhs) := rfl
@[simp, grind =] lemma map_id (c : HornConcl sig V) : c.map _root_.id = c := by cases c <;> simp
@[simp, grind =] lemma map_comp {Z : Type*} (g : W → Z) (f : V → W) (c : HornConcl sig V) :
    (c.map f).map g = c.map (g ∘ f) := by cases c <;> simp
end HornConcl

/-- A `lam`-ary Horn formula `Φ ⇒ ψ` over `sig` with `< lam` premise edges. -/
structure HornFormula (sig : RelSignature.{u}) (lam : Cardinal.{u}) : Type u where
  /-- Set of `sig`-edge premises over `lam.ord.ToType`. -/
  premises : Set (RelEdge sig lam.ord.ToType)
  /-- Strict `lam`-smallness bound on the premise set. -/
  card_premises_lt : Cardinal.mk premises < lam
  /-- Conclusion (`sig`-edge or equality) over `lam.ord.ToType`. -/
  concl : HornConcl sig lam.ord.ToType

/-- A `lam`-ary Horn theory `H` consisting of a set of `lam`-ary Horn axioms over `sig`. -/
structure HornTheory (sig : RelSignature.{u}) (lam : Cardinal.{u}) : Type u where
  /-- Axiom set of the `lam`-ary Horn theory. -/
  axioms : Set (HornFormula sig lam)

namespace RelStr
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}}

/-- Satisfaction of a `HornConcl sig X` in `X`, interpreting `.eq` as equality in `X`. -/
def SatisfiesConcl (X : RelStr sig) : HornConcl sig X → Prop
  | .rel e => X.Models e
  | .eq x y => x = y

@[simp, grind =] lemma satisfiesConcl_rel (X : RelStr sig) (e : RelEdge sig X) :
    X.SatisfiesConcl (.rel e) ↔ X.Models e := Iff.rfl
@[simp, grind =] lemma satisfiesConcl_eq (X : RelStr sig) (x y : X) :
    X.SatisfiesConcl (.eq x y) ↔ x = y := Iff.rfl

/-- Satisfaction of a `lam`-ary Horn formula `φ` in `X`. -/
def SatisfiesFormula (X : RelStr sig) (φ : HornFormula sig lam) : Prop :=
  ∀ κ : lam.ord.ToType → X,
    (∀ e ∈ φ.premises, X.Models (e.map κ)) → X.SatisfiesConcl (φ.concl.map κ)
lemma satisfiesFormula_def (X : RelStr sig) (φ : HornFormula sig lam) :
    X.SatisfiesFormula φ ↔ ∀ κ : lam.ord.ToType → X,
      (∀ e ∈ φ.premises, X.Models (e.map κ)) → X.SatisfiesConcl (φ.concl.map κ) := Iff.rfl
end RelStr

namespace HornTheory
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}}

/-- Object property on `RelStr sig` carving out models of `H`. -/
def IsModel (H : HornTheory sig lam) : ObjectProperty (RelStr sig) :=
  fun X ↦ ∀ φ ∈ H.axioms, X.SatisfiesFormula φ
lemma isModel_def (H : HornTheory sig lam) (X : RelStr sig) :
    H.IsModel X ↔ ∀ φ ∈ H.axioms, X.SatisfiesFormula φ := Iff.rfl

/-- Any substructure of a model `X` induced along an injective map `i : S → X` is again a model. -/
theorem IsModel.induced {H : HornTheory sig lam} {X : RelStr sig} (hX : H.IsModel X)
    {S : Type u} {i : S → X} (hi : Function.Injective i) : H.IsModel (X.induced S i) := by
  rintro ⟨prem, hlt, c | ⟨u, v⟩⟩ hφ (κ : lam.ord.ToType → S) hprem
  · change (c.map κ).map i ∈ X.edges; rw [RelEdge.map_comp]
    exact hX _ hφ (i ∘ κ) fun e he ↦ (RelEdge.map_comp i κ e) ▸ hprem e he
  · exact hi (hX _ hφ (i ∘ κ) fun e he ↦ (RelEdge.map_comp i κ e) ▸ hprem e he)

/-- `H.IsModel` is closed under isomorphisms in `RelStr sig`. -/
instance instIsClosedUnderIsomorphismsIsModel (H : HornTheory sig lam) :
    (H.IsModel).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have hemb : e.inv.IsEmbedding := ((isIso_relStr_iff e.inv).1 inferInstance).2
    have hEq : Y = X.induced Y.carrier e.inv := by
      cases Y; congr; exact Set.ext fun a ↦ (hemb.map_edges_iff a).symm
    exact hEq ▸ hX.induced hemb.1
end HornTheory

/-- Full subcategory of `RelStr sig` spanned by the models of `H`. -/
abbrev HornModel {sig : RelSignature.{u}} {lam : Cardinal.{u}} (H : HornTheory sig lam) :
    Type (u + 1) := ObjectProperty.FullSubcategory (HornTheory.IsModel H)

/-- Coercion from `M : HornModel H` to its underlying carrier type in `Type u`. -/
instance HornModel.instCoeSort {sig : RelSignature.{u}} {lam : Cardinal.{u}}
    (H : HornTheory sig lam) : CoeSort (HornModel H) (Type u) := ⟨fun M ↦ M.obj.carrier⟩

/-- Full subcategory inclusion functor `HornModel H ⥤ RelStr sig`. -/
abbrev HornModel.incl {sig : RelSignature.{u}} {lam : Cardinal.{u}} (H : HornTheory sig lam) :
    HornModel H ⥤ RelStr sig := (HornTheory.IsModel H).ι

/-- Syntactic derivation relation `HornEntails H E c` over an arbitrary carrier `Z`. -/
inductive HornEntails {sig : RelSignature.{u}} {lam : Cardinal.{u}}
    (H : HornTheory sig lam) {Z : Type v} (E : Set (RelEdge sig Z)) : HornConcl sig Z → Prop
  /-- Premise lookup for `e ∈ E`. -/
  | base {e : RelEdge sig Z} (he : e ∈ E) : HornEntails H E (.rel e)
  /-- Reflexivity of `.eq`. -/
  | refl (z : Z) : HornEntails H E (.eq z z)
  /-- Symmetry of `.eq`. -/
  | symm {x y : Z} (h : HornEntails H E (.eq x y)) : HornEntails H E (.eq y x)
  /-- Transitivity of `.eq`. -/
  | trans {x y z : Z} (h₁ : HornEntails H E (.eq x y)) (h₂ : HornEntails H E (.eq y z)) :
      HornEntails H E (.eq x z)
  /-- Congruence of `sig`-edges under componentwise `.eq`. -/
  | congr {α : sig.Symbol} {f g : Fin (sig.arity α) → Z}
      (hf : HornEntails H E (.rel ⟨α, f⟩)) (hfg : ∀ i, HornEntails H E (.eq (f i) (g i))) :
      HornEntails H E (.rel ⟨α, g⟩)
  /-- Instantiation of a Horn axiom `φ ∈ H.axioms` along `κ : lam.ord.ToType → Z`. -/
  | step {φ : HornFormula sig lam} (hφ : φ ∈ H.axioms) (κ : lam.ord.ToType → Z)
      (hprem : ∀ e ∈ φ.premises, HornEntails H E (.rel (e.map κ))) :
      HornEntails H E (φ.concl.map κ)

namespace HornEntails
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}

/-- Monotonicity of `HornEntails` in the premise set `E`. -/
theorem mono {Z : Type v} {E₁ E₂ : Set (RelEdge sig Z)} (hE : E₁ ⊆ E₂)
    {c : HornConcl sig Z} (hc : HornEntails H E₁ c) : HornEntails H E₂ c := by
  induction hc with
  | base he => exact .base (hE he) | refl z => exact .refl z | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂ | congr _ _ ihf ihfg => exact .congr ihf ihfg
  | step hφ κ _ ih => exact .step hφ κ ih

/-- Soundness of `HornEntails` in any `X : RelStr sig` satisfying `H.IsModel X`. -/
theorem sound {Z : Type v} {X : RelStr sig} (hX : H.IsModel X)
    {E : Set (RelEdge sig Z)} {c : HornConcl sig Z} (hc : HornEntails H E c)
    (v : Z → X) (hv : ∀ e ∈ E, X.Models (e.map v)) : X.SatisfiesConcl (c.map v) := by
  induction hc with
  | base he => exact hv _ he | refl _ => rfl | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @congr α f g _ _ ihf ihfg =>
    have hfun : v ∘ f = v ∘ g := funext ihfg; simpa [RelEdge.map_def, hfun] using ihf
  | step hφ κ _ ih =>
    simpa [HornConcl.map_comp] using hX _ hφ (v ∘ κ) fun e he ↦ by
      simpa [RelEdge.map_comp] using ih e he

/-- Functoriality of syntactic derivations along `g : Z → Z'`. -/
theorem map {Z : Type v} {Z' : Type w} (g : Z → Z')
    {E : Set (RelEdge sig Z)} {c : HornConcl sig Z} (hc : HornEntails H E c) :
    HornEntails H (RelEdge.map g '' E) (c.map g) := by
  induction hc with
  | base he => exact .base ⟨_, he, rfl⟩ | refl z => exact .refl (g z) | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂ | congr _ _ ihf ihfg => exact .congr ihf ihfg
  | step hφ κ _ ih =>
    simpa [HornConcl.map_comp] using HornEntails.step (H := H) (E := RelEdge.map g '' E)
      hφ (g ∘ κ) fun e he ↦ by simpa [RelEdge.map_comp] using ih e he

/-- Idempotence / transitivity (cut admissibility) of `HornEntails`. -/
theorem cut {Z : Type v} {E₁ E₂ : Set (RelEdge sig Z)}
    (hE : ∀ e ∈ E₂, HornEntails H E₁ (.rel e))
    {c : HornConcl sig Z} (hc : HornEntails H E₂ c) : HornEntails H E₁ c := by
  induction hc with
  | base he => exact hE _ he | refl z => exact .refl z | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂ | congr _ _ ihf ihfg => exact .congr ihf ihfg
  | step hφ κ _ ih => exact .step hφ κ ih

/-- `lam`-compactness of `HornEntails`: every derivation uses a `< lam`-sized subset of premises. -/
theorem compact [Fact lam.IsRegular] {Z : Type u} {E : Set (RelEdge sig Z)}
    {c : HornConcl sig Z} (hc : HornEntails H E c) :
    ∃ E' ⊆ E, Cardinal.mk E' < lam ∧ HornEntails H E' c := by
  have haleph : Cardinal.aleph0 ≤ lam := Cardinal.IsRegular.aleph0_le Fact.out
  have hfin (S : Set (RelEdge sig Z)) [Finite S] : Cardinal.mk S < lam :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).1 (hasCardinalLT_of_finite _ _ haleph)
  induction hc with
  | @base e he => exact ⟨{e}, Set.singleton_subset_iff.2 he, hfin _, .base (Set.mem_singleton e)⟩
  | refl z => exact ⟨∅, Set.empty_subset _, hfin _, .refl z⟩
  | symm _ ih => obtain ⟨E', hs, hlt, hd⟩ := ih; exact ⟨E', hs, hlt, .symm hd⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨E₁, hs₁, h₁, hd₁⟩ := ih₁; obtain ⟨E₂, hs₂, h₂, hd₂⟩ := ih₂
    refine ⟨E₁ ∪ E₂, Set.union_subset hs₁ hs₂, ?_,
      .trans (hd₁.mono Set.subset_union_left) (hd₂.mono Set.subset_union_right)⟩
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at h₁ h₂ ⊢; exact hasCardinalLT_union haleph h₁ h₂
  | @congr α f g _ _ ihf ihfg =>
    obtain ⟨E₀, hs₀, h₀, hd₀⟩ := ihf; choose Ei hsi hli hdi using ihfg
    refine ⟨E₀ ∪ ⋃ i, Ei i, Set.union_subset hs₀ (Set.iUnion_subset hsi), ?_,
      .congr (hd₀.mono Set.subset_union_left) fun i ↦
        (hdi i).mono ((Set.subset_iUnion Ei i).trans Set.subset_union_right)⟩
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at h₀ ⊢
    exact hasCardinalLT_union haleph h₀ (hasCardinalLT_iUnion Ei
      (hasCardinalLT_of_finite _ _ haleph) fun i ↦ (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (hli i))
  | @step φ hφ κ _ ih =>
    choose Ep hsp hlp hdp using fun p : φ.premises ↦ ih p.1 p.2
    refine ⟨⋃ p : φ.premises, Ep p, Set.iUnion_subset hsp, ?_,
      .step hφ κ fun e he ↦ (hdp ⟨e, he⟩).mono (Set.subset_iUnion Ep ⟨e, he⟩)⟩
    rw [← hasCardinalLT_iff_cardinal_mk_lt]
    exact hasCardinalLT_iUnion Ep ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 φ.card_premises_lt)
      fun p ↦ (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (hlp p)
end HornEntails

/-! ### 3. Assumption 3.4: Expressing Equality -/

/-- Two-variable substitution `Bool → Z` sending `false ↦ s` and `true ↦ t`. -/
def substPair {Z : Type*} (s t : Z) : Bool → Z := fun b ↦ bif b then t else s
lemma substPair_def {Z : Type*} (s t : Z) : substPair s t = fun b ↦ bif b then t else s := rfl
@[simp, grind =] lemma substPair_false {Z : Type*} (s t : Z) : substPair s t false = s := rfl
@[simp, grind =] lemma substPair_true {Z : Type*} (s t : Z) : substPair s t true = t := rfl
@[simp, grind =] lemma substPair_self {Z : Type*} (s : Z) : substPair s s = fun _ ↦ s := by
  ext (_ | _) <;> rfl
@[simp, grind =] lemma comp_substPair {Z Z' : Type*} (g : Z → Z') (s t : Z) :
    g ∘ substPair s t = substPair (g s) (g t) := by ext (_ | _) <;> rfl

/-- A `lam`-ary Horn theory `H` expresses equality if there is a nonempty `< lam`-sized set
`eqEdges` of binary-variable `sig`-edges axiomatizing reflexivity, entailment of formal equality,
and explicit congruence of all `sig`-relations. -/
class HornTheory.ExpressesEquality {sig : RelSignature.{u}} {lam : Cardinal.{u}}
    (H : HornTheory sig lam) : Type u where
  /-- Binary-variable `sig`-edges `Eq(x, y)` encoding equality. -/
  eqEdges : Set (RelEdge sig Bool)
  /-- Nonemptiness of `eqEdges`. -/
  eqEdges_nonempty : eqEdges.Nonempty
  /-- `lam`-smallness of `eqEdges`. -/
  card_eqEdges_lt : Cardinal.mk eqEdges < lam
  /-- Explicit reflexivity axioms `⇒ ψ(v, v)` in `H.axioms` for every `ψ ∈ eqEdges`. -/
  refl_axiom : ∀ ψ ∈ eqEdges,
    ∃ (v : lam.ord.ToType) (h0 : Cardinal.mk (∅ : Set (RelEdge sig lam.ord.ToType)) < lam),
      ⟨∅, h0, .rel (ψ.map (fun _ ↦ v))⟩ ∈ H.axioms
  /-- Syntactic entailment `Eq(x, y) ⊢ x = y` over `lam.ord.ToType`. -/
  entails_eq : ∀ x y : lam.ord.ToType,
    HornEntails H (eqEdges.image (fun ψ ↦ ψ.map (substPair x y))) (.eq x y)
  /-- Explicit relation-congruence axioms in `H.axioms` for every `α : sig.Symbol`. -/
  congr_axiom : ∀ (α : sig.Symbol),
    ∃ (x y : Fin (sig.arity α) → lam.ord.ToType)
      (hcard : Cardinal.mk
        ((⋃ i, eqEdges.image (fun ψ ↦ ψ.map (substPair (x i) (y i)))) ∪ {⟨α, x⟩} :
          Set (RelEdge sig lam.ord.ToType)) < lam),
      Function.Injective (Sum.elim x y) ∧
        ⟨(⋃ i, eqEdges.image (fun ψ ↦ ψ.map (substPair (x i) (y i)))) ∪ {⟨α, x⟩},
          hcard, .rel ⟨α, y⟩⟩ ∈ H.axioms

section ExpressesEqualityAPI
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} (H : HornTheory sig lam)
  [Fact lam.IsRegular] [H.ExpressesEquality]

/-- Over any carrier `Z`, `eqEdges` instantiated at `(s, t)` syntactically entails `.eq s t`. -/
theorem HornEntails.eq_of_eqEdges {Z : Type v} (s t : Z) :
    HornEntails H
      ((HornTheory.ExpressesEquality.eqEdges (H := H)).image (fun ψ ↦ ψ.map (substPair s t)))
      (.eq s t) := by
  classical
  have _ : Nontrivial lam.ord.ToType := by
    rw [← Cardinal.one_lt_iff_nontrivial, Cardinal.mk_toType, Cardinal.card_ord]
    exact lt_of_lt_of_le Cardinal.one_lt_aleph0 (Cardinal.IsRegular.aleph0_le Fact.out)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne lam.ord.ToType
  let g : lam.ord.ToType → Z := fun v ↦ if v = y then t else s
  have hgx : g x = s := by simp [g, hxy]
  have hgy : g y = t := by simp [g]
  have hder := (HornTheory.ExpressesEquality.entails_eq (H := H) x y).map g
  have himg : RelEdge.map g ''
      ((HornTheory.ExpressesEquality.eqEdges (H := H)).image (fun ψ ↦ ψ.map (substPair x y))) =
      (HornTheory.ExpressesEquality.eqEdges (H := H)).image (fun ψ ↦ ψ.map (substPair s t)) := by
    ext e; simp [Set.mem_image, RelEdge.map_comp, comp_substPair, hgx, hgy]
  rwa [himg, HornConcl.map_eq, hgx, hgy] at hder

/-- In any model `M : HornModel H` of an equality-expressing Horn theory, satisfaction of all edges
in `eqEdges(s, t)` is equivalent to `s = t`. -/
theorem HornTheory.models_eqEdges_iff_eq (M : HornModel H) (s t : M) :
    (∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H), M.1.Models (ψ.map (substPair s t))) ↔
      s = t := by
  refine ⟨fun h ↦ (HornEntails.eq_of_eqEdges H s t).sound M.2 id
    (by rintro _ ⟨ψ, hψ, rfl⟩; simpa using h ψ hψ), ?_⟩
  rintro rfl ψ hψ
  obtain ⟨v, _, hax⟩ := HornTheory.ExpressesEquality.refl_axiom (H := H) ψ hψ
  have hm := M.2 _ hax (fun _ ↦ s) (by simp)
  have hmap : (ψ.map (fun _ ↦ v)).map (fun _ ↦ s) = ψ.map (substPair s s) := by
    rw [RelEdge.map_comp, substPair_self]; rfl
  simpa [HornConcl.map_rel, hmap] using hm
end ExpressesEqualityAPI

/-! ### 4. Proposition 3.6: Explicit Quotient Reflector and Epi-Reflectivity -/

section Reflection
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} (H : HornTheory sig lam)

/-- Syntactic equality setoid on `X : RelStr sig`: `x ≈ y ↔ HornEntails H X.edges (.eq x y)`. -/
def hornSetoid (X : RelStr sig) : Setoid X where
  r x y := HornEntails H X.edges (.eq x y)
  iseqv := ⟨HornEntails.refl, HornEntails.symm, HornEntails.trans⟩
lemma hornSetoid_rel_iff (X : RelStr sig) (x y : X) :
    (hornSetoid H X).r x y ↔ HornEntails H X.edges (.eq x y) := Iff.rfl

/-- Underlying `sig`-structure of the Horn reflection `Refl X` on `Quotient (hornSetoid H X)`. -/
def hornReflectStr (X : RelStr sig) : RelStr sig where
  carrier := Quotient (hornSetoid H X)
  edges := {e | ∃ e₀ : RelEdge sig X,
    e₀.map (Quotient.mk (hornSetoid H X)) = e ∧ HornEntails H X.edges (.rel e₀)}
@[grind =] lemma hornReflectStr_carrier (X : RelStr sig) :
    (hornReflectStr H X).carrier = Quotient (hornSetoid H X) := rfl
@[grind =] lemma mem_hornReflectStr_edges_iff (X : RelStr sig)
    (e : RelEdge sig (Quotient (hornSetoid H X))) : e ∈ (hornReflectStr H X).edges ↔
      ∃ e₀ : RelEdge sig X,
        e₀.map (Quotient.mk (hornSetoid H X)) = e ∧ HornEntails H X.edges (.rel e₀) := Iff.rfl

/-- `e₀.map (Quotient.mk _) ∈ (hornReflectStr H X).edges` iff `X.edges` entails `e₀` under `H`. -/
@[simp, grind =]
theorem mem_hornReflectStr_edges_map_mk_iff (X : RelStr sig) (e₀ : RelEdge sig X) :
    e₀.map (Quotient.mk (hornSetoid H X)) ∈ (hornReflectStr H X).edges ↔
      HornEntails H X.edges (.rel e₀) := by
  refine ⟨?_, fun h ↦ ⟨e₀, rfl, h⟩⟩
  rintro ⟨⟨α₁, f₁⟩, heq, hder⟩; rcases e₀ with ⟨α₀, f₀⟩
  have hrel : α₁ = α₀ := congrArg RelEdge.rel heq; cases hrel
  exact HornEntails.congr hder fun i ↦ Quotient.exact (congrFun (RelEdge.mk_eq_mk_iff.1 heq) i)

/-- The quotient structure `hornReflectStr H X` is always a model of `H`. -/
theorem isModel_hornReflectStr (X : RelStr sig) : H.IsModel (hornReflectStr H X) := by
  intro φ hφ κ hprem
  let κ₀ : lam.ord.ToType → X := fun v ↦ Quotient.out (κ v)
  have hκ₀ : Quotient.mk (hornSetoid H X) ∘ κ₀ = κ := funext fun v ↦ Quotient.out_eq (κ v)
  have hstep := HornEntails.step hφ κ₀ fun e he ↦ by
    rw [← mem_hornReflectStr_edges_map_mk_iff, RelEdge.map_comp, hκ₀]; exact hprem e he
  rcases φ with ⟨prem, hlt, c | ⟨u, v⟩⟩
  · have hc_eq : (c.map κ₀).map (Quotient.mk (hornSetoid H X)) = c.map κ :=
      (RelEdge.map_comp _ _ c).trans (congrArg (fun f ↦ c.map f) hκ₀)
    change c.map κ ∈ (hornReflectStr H X).edges
    exact hc_eq ▸ (mem_hornReflectStr_edges_map_mk_iff H X (c.map κ₀)).2 hstep
  · simp only [HornConcl.map_eq, RelStr.satisfiesConcl_eq] at hstep ⊢
    rw [← Quotient.out_eq (κ u), ← Quotient.out_eq (κ v)]; exact Quotient.sound hstep

/-- Explicit reflection object `Refl X : HornModel H` for `X : RelStr sig`. -/
def hornReflectObj (X : RelStr sig) : HornModel H :=
  ⟨hornReflectStr H X, isModel_hornReflectStr H X⟩
@[grind =] lemma hornReflectObj_obj (X : RelStr sig) :
    (hornReflectObj H X).obj = hornReflectStr H X := rfl

/-- Surjective reflection morphism `r_X : X ⟶ (hornReflectObj H X).obj`. -/
def hornReflection (X : RelStr sig) : X ⟶ (hornReflectObj H X).obj :=
  ⟨Quotient.mk (hornSetoid H X), fun e he ↦ ⟨e, rfl, .base he⟩⟩
@[simp, grind =] lemma hornReflection_apply (X : RelStr sig) (x : X) :
    hornReflection H X x = Quotient.mk (hornSetoid H X) x := rfl

/-- Every reflection morphism `hornReflection H X` is surjective on underlying carriers. -/
theorem hornReflection_surjective (X : RelStr sig) : Function.Surjective (hornReflection H X) :=
  Quotient.mk_surjective

/-- Universal lift of `f : X ⟶ M.obj` (`M : HornModel H`) across `hornReflection H X`. -/
def hornReflectLift {X : RelStr sig} {M : HornModel H} (f : X ⟶ M.obj) :
    hornReflectObj H X ⟶ M :=
  ObjectProperty.homMk
    { toFun := Quotient.lift f fun x y (hxy : HornEntails H X.edges (.eq x y)) ↦
        HornEntails.sound (c := .eq x y) M.2 hxy f fun _ he ↦ f.map_edges he
      map_edges' := by
        rintro _ ⟨e₀, rfl, hder⟩
        exact (RelEdge.map_comp _ _ e₀).symm ▸
          HornEntails.sound (c := .rel e₀) M.2 hder f fun _ he ↦ f.map_edges he }

/-- Left adjoint reflector functor `Refl : RelStr sig ⥤ HornModel H`. -/
@[simps]
def hornReflector : RelStr sig ⥤ HornModel H where
  obj X := hornReflectObj H X
  map f := hornReflectLift H (f ≫ hornReflection H _)
  map_id _ := by ext1; ext q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
  map_comp _ _ := by ext1; ext q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
@[simp, grind =] lemma hornReflector_map_mk_apply {X Y : RelStr sig} (f : X ⟶ Y) (x : X) :
    ((hornReflector H).map f).hom (Quotient.mk (hornSetoid H X) x) =
      Quotient.mk (hornSetoid H Y) (f x) := rfl

/-- Reflection adjunction `hornReflector H ⊣ HornModel.incl H`. -/
def hornReflectAdjunction : hornReflector H ⊣ HornModel.incl H :=
  Adjunction.mkOfHomEquiv
    { homEquiv X _ :=
        { toFun g := hornReflection H X ≫ g.hom, invFun f := hornReflectLift H f,
          left_inv _ := by ext1; ext q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
          right_inv _ := by ext x; rfl }
      homEquiv_naturality_left_symm _ _ := by
        ext1; ext q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
      homEquiv_naturality_right _ _ := rfl }
@[simp, grind =] lemma hornReflectAdjunction_unit_app (X : RelStr sig) :
    (hornReflectAdjunction H).unit.app X = hornReflection H X := rfl
@[grind =] lemma hornReflectAdjunction_counit_app_apply (M : HornModel H) (x : M) :
    ((hornReflectAdjunction H).counit.app M).hom (Quotient.mk (hornSetoid H M.obj) x) = x := rfl

/-- `HornModel H` is a full reflective subcategory of `RelStr sig`. -/
noncomputable instance instReflectiveHornModelIncl : Reflective (HornModel.incl H) :=
  { L := hornReflector H, adj := hornReflectAdjunction H }

/-- Epi-reflectivity of `HornModel H` in `RelStr sig`: every reflection unit component is epic. -/
instance epi_hornReflectAdjunction_unit_app (X : RelStr sig) :
    Epi ((hornReflectAdjunction H).unit.app X) := by
  refine (epi_relStr_iff_surjective _).2 ?_
  rw [hornReflectAdjunction_unit_app]; exact hornReflection_surjective H X

/-- `HornModel.incl H` creates `{u, u}`-limits in `RelStr sig`. -/
noncomputable instance instCreatesLimitsOfSizeHornModelIncl :
    CreatesLimitsOfSize.{u, u} (HornModel.incl H) := monadicCreatesLimits (HornModel.incl H)

/-- `HornModel H` has limits of any shape `J` for which `RelStr sig` has `J`-limits. -/
instance instHasLimitsOfShapeHornModel {J : Type v} [Category.{w} J]
    [HasLimitsOfShape J (RelStr sig)] : HasLimitsOfShape J (HornModel H) :=
  hasLimitsOfShape_of_reflective (HornModel.incl H)

/-- `HornModel H` is `{u, u}`-complete. -/
instance instHasLimitsOfSizeHornModel : HasLimitsOfSize.{u, u} (HornModel H) :=
  hasLimits_of_reflective (HornModel.incl H)

/-- `HornModel H` has colimits of any shape `J` for which `RelStr sig` has `J`-colimits. -/
instance instHasColimitsOfShapeHornModel {J : Type v} [Category.{w} J]
    [HasColimitsOfShape J (RelStr sig)] : HasColimitsOfShape J (HornModel H) :=
  hasColimitsOfShape_of_reflective (HornModel.incl H)

/-- `HornModel H` is `{u, u}`-cocomplete. -/
instance instHasColimitsOfSizeHornModel : HasColimitsOfSize.{u, u} (HornModel H) :=
  hasColimits_of_reflective (HornModel.incl H)
end Reflection

/-! ### 5. Local Presentability of `RelStr sig` and `HornModel H` -/

section LocalPresentability
variable {sig : RelSignature.{u}}

private lemma hasCardinalLT_range_args {V : Type u} (e : RelEdge sig V) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) : HasCardinalLT (Set.range e.args) κ :=
  (hasCardinalLT_of_finite (Fin (sig.arity e.rel)) κ hκ).of_surjective
    (fun i ↦ ⟨e.args i, i, rfl⟩) fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩

private def edgeSubsetsDiagram (X : RelStr sig) (κ : Cardinal.{u}) :
    HasCardinalLT.Set X.edges κ ⥤ RelStr sig where
  obj S := ⟨X.carrier, Subtype.val '' S.1⟩
  map h := ⟨_root_.id, by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, leOfHom h hp, rfl⟩⟩

private def edgeSubsetsCocone (X : RelStr sig) (κ : Cardinal.{u}) :
    Cocone (edgeSubsetsDiagram X κ) :=
  { pt := X, ι := { app _ := ⟨_root_.id, by rintro _ ⟨p, _, rfl⟩; exact p.2⟩ } }

private def isColimitEdgeSubsetsCocone (X : RelStr sig) (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0 ≤ κ) : IsColimit (edgeSubsetsCocone X κ) := by
  let S₀ : HasCardinalLT.Set X.edges κ := ⟨∅, hasCardinalLT_of_finite _ _ hκ⟩
  have hS₀ (s : Cocone (edgeSubsetsDiagram X κ)) (S : HasCardinalLT.Set X.edges κ) (x : X) :
      s.ι.app S x = s.ι.app S₀ x :=
    DFunLike.congr_fun (s.w (homOfLE (show S₀ ≤ S from Set.empty_subset S.1))) x
  refine { desc s := ⟨fun x ↦ s.ι.app S₀ x, fun e he ↦ ?_⟩
           fac s S := by ext x; exact (hS₀ s S x).symm
           uniq s _ hm := by ext x; exact DFunLike.congr_fun (hm S₀) x }
  let Se : HasCardinalLT.Set X.edges κ := ⟨{⟨e, he⟩}, hasCardinalLT_of_finite _ _ hκ⟩
  exact (RelEdge.map_congr fun i ↦ hS₀ s Se (e.args i) :
      e.map (fun x : X ↦ (s.ι.app Se x : s.pt)) = e.map (fun x : X ↦ (s.ι.app S₀ x : s.pt))) ▸
    (s.ι.app Se).map_edges ⟨⟨e, he⟩, Set.mem_singleton _, rfl⟩

private def inducedSubsetsDiagram (X : RelStr sig) (κ : Cardinal.{u}) :
    HasCardinalLT.Set X κ ⥤ RelStr sig where
  obj A := X.induced A.1 Subtype.val
  map h := ⟨Set.inclusion (leOfHom h), fun _ he ↦ he⟩

private def inducedSubsetsCocone (X : RelStr sig) (κ : Cardinal.{u}) :
    Cocone (inducedSubsetsDiagram X κ) where
  pt := X
  ι := { app A := X.inducedHom A.1 Subtype.val }

private def isColimitInducedSubsetsCocone (X : RelStr sig) (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0 ≤ κ) : IsColimit (inducedSubsetsCocone X κ) := by
  let ptSet (x : X) : HasCardinalLT.Set X κ := ⟨{x}, hasCardinalLT_of_finite _ _ hκ⟩
  have hpt (s : Cocone (inducedSubsetsDiagram X κ)) (A : HasCardinalLT.Set X κ) (a : A.1) :
      s.ι.app A a = s.ι.app (ptSet a.1) ⟨a.1, Set.mem_singleton a.1⟩ :=
    DFunLike.congr_fun (s.w (homOfLE (show ptSet a.1 ≤ A from Set.singleton_subset_iff.2 a.2)))
      ⟨a.1, Set.mem_singleton a.1⟩
  refine { desc s := ⟨fun x ↦ s.ι.app (ptSet x) ⟨x, Set.mem_singleton x⟩, ?_⟩
           fac s A := by ext a; exact (hpt s A a).symm
           uniq s _ hm := by
             ext x; exact DFunLike.congr_fun (hm (ptSet x)) ⟨x, Set.mem_singleton x⟩ }
  rintro ⟨α, args⟩ he
  let Ae : HasCardinalLT.Set X κ := ⟨Set.range args, hasCardinalLT_range_args ⟨α, args⟩ hκ⟩
  let e₀ : RelEdge sig Ae.1 := ⟨α, fun i ↦ ⟨args i, i, rfl⟩⟩
  have hmap : (⟨α, args⟩ : RelEdge sig X).map
      (fun x : X ↦ (s.ι.app (ptSet x) ⟨x, Set.mem_singleton x⟩ : s.pt)) =
      e₀.map (fun a : Ae.1 ↦ (s.ι.app Ae a : s.pt)) := by
    dsimp [e₀]; simp only [RelEdge.map_def, RelEdge.mk_eq_mk_iff]
    exact funext fun i ↦ (hpt s Ae ⟨args i, i, rfl⟩).symm
  exact hmap.symm ▸ (s.ι.app Ae).map_edges he

private lemma exists_stage_models_of_isColimit {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ RelStr sig} {c : Cocone D} (hc : IsColimit c) (j₀ : J)
    (α : sig.Symbol) (g : Fin (sig.arity α) → D.obj j₀)
    (hg : (⟨α, fun i ↦ c.ι.app j₀ (g i)⟩ : RelEdge sig c.pt) ∈ c.pt.edges) :
    ∃ (k : J) (u : j₀ ⟶ k),
      (⟨α, fun i ↦ D.map u (g i)⟩ : RelEdge sig (D.obj k)) ∈ (D.obj k).edges := by
  obtain ⟨j₁, ⟨α₁, f₁⟩, he₁, hmap⟩ := (RelStr.mem_isColimit_edges_iff hc _).1 hg
  have hrel : α₁ = α := congrArg RelEdge.rel hmap; cases hrel
  let u₀ := IsFiltered.leftToMax j₀ j₁; let v₀ := IsFiltered.rightToMax j₀ j₁
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : IsCardinalFiltered J Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff J).2 inferInstance
  have _ : IsCardinalPresentable (ULift.{u} (Fin (sig.arity α))) Cardinal.aleph0.{u} :=
    (hasCardinalLT_of_finite _ _ le_rfl).isCardinalPresentable
  obtain ⟨k, b, hb⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u}
    (isColimitOfPreserves (RelStr.forget sig) hc)
    (TypeCat.ofHom fun i : ULift.{u} (Fin (sig.arity α)) ↦ D.map u₀ (g i.down))
    (TypeCat.ofHom fun i : ULift.{u} (Fin (sig.arity α)) ↦ D.map v₀ (f₁ i.down)) (by
      ext ⟨i⟩; exact (DFunLike.congr_fun (c.w u₀) (g i)).trans
        ((congrFun (RelEdge.mk_eq_mk_iff.1 hmap) i).symm.trans
          (DFunLike.congr_fun (c.w v₀) (f₁ i)).symm))
  refine ⟨k, u₀ ≫ b, ?_⟩
  have hmatch : (⟨α, fun i ↦ D.map (u₀ ≫ b) (g i)⟩ : RelEdge sig (D.obj k)) =
      (⟨α, f₁⟩ : RelEdge sig (D.obj j₁)).map (D.map (v₀ ≫ b)) := by
    simp only [RelEdge.map_def, RelEdge.mk_eq_mk_iff]; funext i
    have hbi : D.map b (D.map u₀ (g i)) = D.map b (D.map v₀ (f₁ i)) :=
      congrFun (congrArg (fun φ ↦ φ.hom'.toFun) hb) ⟨i⟩
    simpa [Functor.map_comp] using hbi
  rw [hmatch]; exact (D.map (v₀ ≫ b)).map_edges he₁

/-- For any regular cardinal `κ`, an object `X : RelStr sig` is `κ`-presentable if and only if
`Cardinal.mk X < κ` and `Cardinal.mk X.edges < κ`. -/
theorem isCardinalPresentable_relStr_iff (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : RelStr sig) :
    IsCardinalPresentable X κ ↔ Cardinal.mk X < κ ∧ Cardinal.mk X.edges < κ := by
  have haleph : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨hX, hE⟩ ↦ ?_⟩
  · obtain ⟨A, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
      (isColimitInducedSubsetsCocone X κ haleph) (𝟙 X)
    have hA : A.1 = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      have hx : (f x).1 = x := DFunLike.congr_fun hf x; exact hx ▸ (f x).2
    have hcard := A.2
    rwa [hA, hasCardinalLT_iff_of_equiv (Equiv.Set.univ X),
      hasCardinalLT_iff_cardinal_mk_lt] at hcard
  · obtain ⟨S, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
      (isColimitEdgeSubsetsCocone X κ haleph) (𝟙 X)
    have hS : S.1 = Set.univ := Set.eq_univ_of_forall fun p ↦ by
      obtain ⟨q, hq, hqp⟩ := f.map_edges p.2
      exact Subtype.ext (hqp.trans (RelEdge.map_eq_self fun i ↦
        DFunLike.congr_fun hf (p.1.args i))) ▸ hq
    have hcard := S.2
    rwa [hS, hasCardinalLT_iff_of_equiv (Equiv.Set.univ X.edges),
      hasCardinalLT_iff_cardinal_mk_lt] at hcard
  · have hX' := (hasCardinalLT_iff_cardinal_mk_lt X κ).2 hX
    have hE' := (hasCardinalLT_iff_cardinal_mk_lt X.edges κ).2 hE
    refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
    · have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
      obtain ⟨j₀, f₀, hf₀⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT
        κ (isColimitOfPreserves (RelStr.forget sig) hc) hX' g
      choose k u hu using fun p : X.edges ↦
        exists_stage_models_of_isColimit hc j₀ p.1.rel (fun i ↦ f₀ (p.1.args i)) (by
          have hmap : (⟨p.1.rel, fun i ↦ c.ι.app j₀ (f₀ (p.1.args i))⟩ : RelEdge sig c.pt) =
              p.1.map g := by
            rcases p with ⟨⟨α, args⟩, _⟩; simp only [RelEdge.map_def, RelEdge.mk_eq_mk_iff]
            exact funext fun i ↦ hf₀ (args i)
          rw [hmap]; exact g.map_edges p.2)
      obtain ⟨m, a, b, hb⟩ := IsCardinalFiltered.wideSpan u hE'
      refine ⟨m, ⟨fun x ↦ F.map b (f₀ x), ?_⟩,
        by ext x; exact (DFunLike.congr_fun (c.w b) (f₀ x)).trans (hf₀ x)⟩
      rintro ⟨α, args⟩ he; let p : X.edges := ⟨⟨α, args⟩, he⟩
      have hmap : (⟨α, args⟩ : RelEdge sig X).map (fun x ↦ F.map b (f₀ x)) =
          (⟨p.1.rel, fun i ↦ F.map (u p) (f₀ (p.1.args i))⟩ :
            RelEdge sig (F.obj (k p))).map (F.map (a p)) := by
        dsimp [p]; simp only [RelEdge.map_def, RelEdge.mk_eq_mk_iff]
        funext i; rw [← hb p, Functor.map_comp]; rfl
      rw [hmap]; exact (F.map (a p)).map_edges (hu p)
    · have _ : IsCardinalPresentable ((RelStr.forget sig).obj X) κ := hX'.isCardinalPresentable
      obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ
        (isColimitOfPreserves (RelStr.forget sig) hc)
        ((RelStr.forget sig).map f₁) ((RelStr.forget sig).map f₂)
        (show (RelStr.forget sig).map (f₁ ≫ c.ι.app j) =
          (RelStr.forget sig).map (f₂ ≫ c.ι.app j) by rw [hf])
      exact ⟨j', a, (RelStr.forget sig).map_injective
        (by rw [Functor.map_comp, Functor.map_comp]; exact ha)⟩

private def relStrGenObj (sig : RelSignature.{u}) : Option sig.Symbol → RelStr sig
  | none => ⟨ULift.{u} (Fin 1), ∅⟩
  | some α => ⟨ULift.{u} (Fin (sig.arity α)), {⟨α, ULift.up⟩}⟩

/-- For any signature `sig`, the category `RelStr sig` is locally finitely presentable. -/
instance isLocallyFinitelyPresentable_relStr (sig : RelSignature.{u}) :
    IsLocallyFinitelyPresentable.{u} (RelStr sig) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hfin (T : Type u) [Finite T] : Cardinal.mk T < Cardinal.aleph0.{u} :=
    (hasCardinalLT_iff_cardinal_mk_lt T _).1 (hasCardinalLT_of_finite T _ le_rfl)
  change IsCardinalLocallyPresentable (RelStr sig) Cardinal.aleph0.{u}
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.ofObj (relStrGenObj sig), inferInstance, ?_, ?_⟩
  · rw [ObjectProperty.isStrongGenerator_iff]
    refine ⟨fun X Y f₁ f₂ hf ↦ ?_, fun X Y i _ hi ↦ ?_⟩
    · ext x
      exact DFunLike.congr_fun (hf _ (ObjectProperty.ofObj_apply _ none)
        ⟨fun _ ↦ x, by rintro _ ⟨⟩⟩) (ULift.up 0)
    · have hinj : Function.Injective i := (mono_relStr_iff_injective i).1 inferInstance
      rw [isIso_relStr_iff]; refine ⟨fun y ↦ ?_, hinj, fun e he ↦ ?_⟩
      · obtain ⟨f, hf⟩ := hi _ (ObjectProperty.ofObj_apply _ none) ⟨fun _ ↦ y, by rintro _ ⟨⟩⟩
        exact ⟨f (ULift.up 0), DFunLike.congr_fun hf (ULift.up 0)⟩
      · rcases e with ⟨α, args⟩
        obtain ⟨f, hf⟩ := hi _ (ObjectProperty.ofObj_apply _ (some α))
          ⟨fun k ↦ i (args k.down), by rintro _ rfl; exact he⟩
        have he_eq : (⟨α, args⟩ : RelEdge sig X) =
            (⟨α, ULift.up⟩ : RelEdge sig (relStrGenObj sig (some α))).map f := by
          dsimp [relStrGenObj]; simp only [RelEdge.map_def, RelEdge.mk_eq_mk_iff]
          exact funext fun k ↦ (hinj (DFunLike.congr_fun hf (ULift.up k))).symm
        rw [he_eq]; exact f.map_edges (Set.mem_singleton _)
  · rintro _ ⟨none | α⟩ <;>
      rw [CategoryTheory.isCardinalPresentable_iff, isCardinalPresentable_relStr_iff] <;>
      dsimp [relStrGenObj] <;> exact ⟨hfin _, hfin _⟩

/-- `RelStr sig` is locally `κ`-presentable for every regular cardinal `κ : Cardinal.{u}`. -/
instance isCardinalLocallyPresentable_relStr (sig : RelSignature.{u})
    (κ : Cardinal.{u}) [Fact κ.IsRegular] : IsCardinalLocallyPresentable (RelStr sig) κ :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  IsCardinalLocallyPresentable.of_le (RelStr sig) (Cardinal.IsRegular.aleph0_le Fact.out)

/-- `RelStr sig` is locally presentable relative to universe `u`. -/
instance isLocallyPresentable_relStr (sig : RelSignature.{u}) :
    IsLocallyPresentable.{u} (RelStr sig) :=
  ⟨Cardinal.aleph0.{u}, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable_relStr sig⟩

section HornPresentable
variable {lam : Cardinal.{u}} (H : HornTheory sig lam)

private def conclVars {V : Type v} : HornConcl sig V → Set V
  | .rel c => Set.range c.args
  | .eq x y => {x, y}

/-- `HornTheory.IsModel H` is closed under `lam`-filtered colimits in `RelStr sig`. -/
instance isClosedUnderCardinalFilteredColimits_isModel [Fact lam.IsRegular] :
    ObjectProperty.IsClosedUnderCardinalFilteredColimits (HornTheory.IsModel H) lam where
  isCardinalClosedUnderColimitsOfShape' J _ _ :=
    { colimitsOfShape_le := fun Z ⟨p⟩ φ hφ κ hprem ↦ by
        classical
        have haleph : Cardinal.aleph0 ≤ lam := Cardinal.IsRegular.aleph0_le Fact.out
        let S : Set lam.ord.ToType :=
          (⋃ q : φ.premises, Set.range q.1.args) ∪ conclVars φ.concl
        have hS_lt : HasCardinalLT S lam :=
          hasCardinalLT_union haleph
            (hasCardinalLT_iUnion (fun q : φ.premises ↦ Set.range q.1.args)
              ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 φ.card_premises_lt)
              fun q ↦ hasCardinalLT_range_args q.1 haleph)
            (match φ.concl with
             | .rel e => hasCardinalLT_range_args e haleph
             | .eq x y =>
               let _ : Finite ({x, y} : Set _) := Set.Finite.insert x (Set.finite_singleton y)
               hasCardinalLT_of_finite ({x, y} : Set _) lam haleph)
        have hS_ne : S.Nonempty :=
          (match φ.concl with
           | .rel e => ⟨e.args ⟨0, sig.arity_pos e.rel⟩, ⟨0, sig.arity_pos e.rel⟩, rfl⟩
           | .eq x _ => ⟨x, Or.inl rfl⟩ : (conclVars φ.concl).Nonempty).mono Set.subset_union_right
        let W : RelStr sig := ⟨S, {e | e.map Subtype.val ∈ φ.premises}⟩
        have _ : IsCardinalPresentable W lam := (isCardinalPresentable_relStr_iff lam W).2
          ⟨(hasCardinalLT_iff_cardinal_mk_lt S lam).1 hS_lt,
           (hasCardinalLT_iff_cardinal_mk_lt W.edges lam).1 <|
             ((hasCardinalLT_iff_cardinal_mk_lt _ lam).2 φ.card_premises_lt).of_injective
               (fun q : W.edges ↦ ⟨q.1.map Subtype.val, q.2⟩) fun _ _ h ↦
               Subtype.ext (RelEdge.map_injective Subtype.val_injective (congrArg Subtype.val h))⟩
        obtain ⟨m, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit lam p.isColimit
          (⟨fun s ↦ κ s.1, fun e he ↦ (RelEdge.map_comp κ Subtype.val e).symm ▸ hprem _ he⟩ : W ⟶ Z)
        let κm : lam.ord.ToType → p.diag.obj m := fun v ↦
          if hv : v ∈ S then f ⟨v, hv⟩ else f ⟨hS_ne.some, hS_ne.some_mem⟩
        have hκm_mem {v : lam.ord.ToType} (hv : v ∈ S) : κm v = f ⟨v, hv⟩ := by simp [κm, hv]
        have hκm_colim {v : lam.ord.ToType} (hv : v ∈ S) : p.cocone.ι.app m (κm v) = κ v := by
          rw [hκm_mem hv]; exact DFunLike.congr_fun hf ⟨v, hv⟩
        have hconcl_m : (p.diag.obj m).SatisfiesConcl (φ.concl.map κm) := by
          refine p.prop_diag_obj m φ hφ κm fun e he ↦ ?_
          let eS : RelEdge sig S :=
            ⟨e.rel, fun i ↦ ⟨e.args i, Or.inl (Set.mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩)⟩⟩
          have heS : eS ∈ W.edges := by
            change eS.map Subtype.val ∈ φ.premises
            have hv : eS.map Subtype.val = e := by cases e; rfl
            rwa [hv]
          have hmap : e.map κm = eS.map f := by
            rcases e with ⟨α, args⟩; dsimp [eS]; simp only [RelEdge.map_def, RelEdge.mk_eq_mk_iff]
            exact funext fun i ↦ hκm_mem _
          rw [hmap]; exact f.map_edges heS
        rcases φ with ⟨prem, hlt, c | ⟨x, y⟩⟩
        · have hmap : (c.map κm).map (p.cocone.ι.app m) = c.map κ :=
            (RelEdge.map_comp _ _ _).trans (RelEdge.map_congr fun i ↦ hκm_colim (Or.inr ⟨i, rfl⟩))
          change c.map κ ∈ Z.edges; exact hmap ▸ (p.cocone.ι.app m).map_edges hconcl_m
        · simp only [HornConcl.map_eq, RelStr.satisfiesConcl_eq] at hconcl_m ⊢
          rw [← hκm_colim (Or.inr (Or.inl rfl)), ← hκm_colim (Or.inr (Or.inr rfl)), hconcl_m] }

/-- The inclusion functor `HornModel.incl H : HornModel H ⥤ RelStr sig` is `lam`-accessible. -/
theorem isCardinalAccessible_hornModel_incl [Fact lam.IsRegular] :
    (HornModel.incl H).IsCardinalAccessible lam := inferInstance

/-- The underlying-set forgetful functor `HornModel.incl H ⋙ RelStr.forget sig` is
`lam`-accessible. -/
theorem isCardinalAccessible_hornModel_forget [Fact lam.IsRegular] :
    (HornModel.incl H ⋙ RelStr.forget sig).IsCardinalAccessible lam := inferInstance

/-- For any `lam`-ary Horn theory `H` (`lam` regular), `HornModel H` is locally
`lam`-presentable. -/
instance isCardinalLocallyPresentable_hornModel [Fact lam.IsRegular] :
    IsCardinalLocallyPresentable (HornModel H) lam :=
  (hornReflectAdjunction H).isCardinalLocallyPresentable lam

/-- For any `lam`-ary Horn theory `H` (`lam` regular), `HornModel H` is locally presentable. -/
instance isLocallyPresentable_hornModel [Fact lam.IsRegular] :
    IsLocallyPresentable.{u} (HornModel H) := ⟨lam, inferInstance, inferInstance⟩

/-- A Horn model `X : HornModel H` is `κ`-generated if there exists a `< κ`-sized edge subset
`E ⊆ X.1.edges` that syntactically entails every edge of `X` under `H`. -/
def IsCardinalGenerated (κ : Cardinal.{u}) (X : HornModel H) : Prop :=
  ∃ E ⊆ X.1.edges, Cardinal.mk E < κ ∧ ∀ e ∈ X.1.edges, HornEntails H E (.rel e)
lemma isCardinalGenerated_def (κ : Cardinal.{u}) (X : HornModel H) :
    IsCardinalGenerated H κ X ↔
      ∃ E ⊆ X.1.edges, Cardinal.mk E < κ ∧ ∀ e ∈ X.1.edges, HornEntails H E (.rel e) := Iff.rfl

private lemma comp_counit_apply_sub {X : HornModel H} {E : Set (RelEdge sig X.1)}
    (hE : E ⊆ X.1.edges) (x : X.1) :
    ((hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1) ≫
      (hornReflectAdjunction H).counit.app X).hom (Quotient.mk (hornSetoid H ⟨X.1, E⟩) x) = x := by
  change ((hornReflectAdjunction H).counit.app X).hom
    (((hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1)).hom
      (Quotient.mk (hornSetoid H ⟨X.1, E⟩) x)) = x
  rw [hornReflector_map_mk_apply, hornReflectAdjunction_counit_app_apply]; rfl

private lemma injective_comp_counit_sub {X : HornModel H} {E : Set (RelEdge sig X.1)}
    (hE : E ⊆ X.1.edges) :
    Function.Injective ((hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1) ≫
      (hornReflectAdjunction H).counit.app X).hom := by
  intro q₁ q₂ hq; obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  exact congrArg _ ((comp_counit_apply_sub H hE x₁).symm.trans
    (hq.trans (comp_counit_apply_sub H hE x₂)))

/-- For `X : HornModel H` and `E ⊆ X.1.edges`, `(hornReflector H).map ⟨id, hE⟩` is an isomorphism
iff `E` syntactically entails every edge in `X.1.edges` under `H`. -/
theorem isIso_hornReflector_map_iff_forall_hornEntails {X : HornModel H}
    {E : Set (RelEdge sig X.1)} (hE : E ⊆ X.1.edges) :
    IsIso ((hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1)) ↔
      ∀ e ∈ X.1.edges, HornEntails H E (.rel e) := by
  let Y : RelStr sig := ⟨X.1, E⟩; let iHom : Y ⟶ X.1 := ⟨_root_.id, hE⟩
  let rY : Y → ((hornReflector H).obj Y).obj.carrier := Quotient.mk (hornSetoid H Y)
  let ε : (hornReflector H).obj X.1 ≅ X := asIso ((hornReflectAdjunction H).counit.app X)
  let m : (hornReflector H).obj Y ⟶ X := (hornReflector H).map iHom ≫ ε.hom
  have hm_apply : ∀ x : Y, m.hom (rY x) = x := comp_counit_apply_sub H hE
  have hiso_iff : IsIso ((hornReflector H).map iHom) ↔ IsIso m.hom := by
    refine Iff.trans ⟨fun (_ : IsIso ((hornReflector H).map iHom)) ↦ by dsimp [m]; infer_instance,
      fun (_ : IsIso m) ↦ ?_⟩ (ObjectProperty.isIso_hom_iff m).symm
    have hmi : (hornReflector H).map iHom = m ≫ ε.inv := (Iso.eq_comp_inv ε).2 rfl
    rw [hmi]; infer_instance
  rw [hiso_iff, isIso_relStr_iff]
  refine ⟨fun ⟨_, _, hrefl⟩ e he ↦ ?_,
    fun hent ↦ ⟨fun x ↦ ⟨rY x, hm_apply x⟩, injective_comp_counit_sub H hE, fun a ha ↦ ?_⟩⟩
  · rw [← mem_hornReflectStr_edges_map_mk_iff H Y e]; refine hrefl (e.map rY) ?_
    exact ((RelEdge.map_comp _ _ _).trans (RelEdge.map_eq_self fun k ↦ hm_apply (e.args k))).symm ▸
      he
  · have ha_eq : (a.map m.hom).map rY = a :=
      (RelEdge.map_comp _ _ _).trans (RelEdge.map_eq_self fun k ↦ by
        obtain ⟨x, hx⟩ := Quotient.exists_rep (a.args k)
        change rY (m.hom (a.args k)) = a.args k; rw [← hx, hm_apply])
    rw [← ha_eq]; exact (mem_hornReflectStr_edges_map_mk_iff H Y (a.map m.hom)).2 (hent _ ha)

/-- `IsCardinalGenerated` iff `(hornReflector H).map ⟨id, hE⟩` is an isomorphism for `< κ` edges. -/
theorem isCardinalGenerated_iff_exists_isIso (κ : Cardinal.{u}) (X : HornModel H) :
    IsCardinalGenerated H κ X ↔
      ∃ (E : Set (RelEdge sig X.1)) (hE : E ⊆ X.1.edges),
        Cardinal.mk E < κ ∧
          IsIso ((hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1)) :=
  ⟨fun ⟨E, hE, hlt, hent⟩ ↦
     ⟨E, hE, hlt, (isIso_hornReflector_map_iff_forall_hornEntails H hE).2 hent⟩,
   fun ⟨E, hE, hlt, hiso⟩ ↦
     ⟨E, hE, hlt, (isIso_hornReflector_map_iff_forall_hornEntails H hE).1 hiso⟩⟩

/-- Three-way `List.TFAE` characterization of `lam`-presentable objects in `HornModel H`:
1. `X` is `lam`-presentable in `HornModel H`;
2. `X ≅ (hornReflector H).obj Y` for some `lam`-presentable `Y : RelStr sig`;
3. `Cardinal.mk X < lam` and `IsCardinalGenerated H lam X`. -/
theorem isCardinalPresentable_hornModel_tfae [Fact lam.IsRegular] (X : HornModel H) :
    List.TFAE
      [IsCardinalPresentable X lam,
       ∃ Y : RelStr sig, IsCardinalPresentable Y lam ∧ Nonempty (X ≅ (hornReflector H).obj Y),
       Cardinal.mk X < lam ∧ IsCardinalGenerated H lam X] := by
  have haleph : Cardinal.aleph0 ≤ lam := Cardinal.IsRegular.aleph0_le Fact.out
  tfae_have 2 → 1 := by
    rintro ⟨Y, _, ⟨e⟩⟩
    have _ := (hornReflectAdjunction H).isCardinalPresentable_leftAdjoint_obj lam Y
    exact isCardinalPresentable_of_iso e.symm lam
  tfae_have 1 → 3 := by
    intro _; refine ⟨?_, ?_⟩
    · let cmod : Cocone ((HornTheory.IsModel H).lift (inducedSubsetsDiagram X.1 lam)
          fun _ ↦ X.2.induced Subtype.val_injective) :=
        { pt := X
          ι := { app A := ObjectProperty.homMk ((inducedSubsetsCocone X.1 lam).ι.app A)
                 naturality _ _ u := by ext1; exact (inducedSubsetsCocone X.1 lam).w u } }
      obtain ⟨A, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit lam
        (isColimitOfReflects (HornModel.incl H) (isColimitInducedSubsetsCocone X.1 lam haleph) :
          IsColimit cmod) (𝟙 X)
      have hA : A.1 = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        have hx : (f.hom x).1 = x := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hf) x
        exact hx ▸ (f.hom x).2
      have hcard := A.2
      rwa [hA, hasCardinalLT_iff_of_equiv (Equiv.Set.univ X.1),
        hasCardinalLT_iff_cardinal_mk_lt] at hcard
    · rw [isCardinalGenerated_iff_exists_isIso]
      have _ := (hornReflectAdjunction H).isLeftAdjoint
      let ε : (hornReflector H).obj X.1 ≅ X := asIso ((hornReflectAdjunction H).counit.app X)
      obtain ⟨S, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit lam
        (isColimitOfPreserves (hornReflector H) (isColimitEdgeSubsetsCocone X.1 lam haleph)) ε.inv
      let E : Set (RelEdge sig X.1) := Subtype.val '' S.1
      have hE : E ⊆ X.1.edges := by rintro _ ⟨p, _, rfl⟩; exact p.2
      have hcardE : Cardinal.mk E < lam := (hasCardinalLT_iff_cardinal_mk_lt E lam).1 <|
        S.2.of_surjective (fun p : S.1 ↦ ⟨p.1.1, p.1, p.2, rfl⟩)
          (by rintro ⟨_, p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩)
      have hsec : (ε.hom ≫ g) ≫ (hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1) =
          𝟙 ((hornReflector H).obj X.1) := by
        rw [Category.assoc]
        have hg' : g ≫ (hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1) = ε.inv := hg
        rw [hg', ε.hom_inv_id]
      have _ : IsSplitEpi ((hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1)) :=
        IsSplitEpi.mk' ⟨ε.hom ≫ g, hsec⟩
      let iMap := (hornReflector H).map (⟨_root_.id, hE⟩ : ⟨X.1, E⟩ ⟶ X.1)
      have _ : Mono (iMap ≫ (hornReflectAdjunction H).counit.app X).hom :=
        (mono_relStr_iff_injective _).2 (injective_comp_counit_sub H hE)
      have _ : Mono (iMap ≫ (hornReflectAdjunction H).counit.app X) :=
        (HornModel.incl H).mono_of_mono_map ‹_›
      have _ : Mono iMap := mono_of_mono iMap ((hornReflectAdjunction H).counit.app X)
      exact ⟨E, hE, hcardE, isIso_of_mono_of_isSplitEpi iMap⟩
  tfae_have 3 → 2 := by
    rintro ⟨hcardX, hgen⟩; rw [isCardinalGenerated_iff_exists_isIso] at hgen
    obtain ⟨E, hE, hcardE, hIso⟩ := hgen
    let Y : RelStr sig := ⟨X.1, E⟩
    let ε : (hornReflector H).obj X.1 ≅ X := asIso ((hornReflectAdjunction H).counit.app X)
    let eIso : (hornReflector H).obj Y ≅ (hornReflector H).obj X.1 :=
      @asIso _ _ _ _ ((hornReflector H).map (⟨_root_.id, hE⟩ : Y ⟶ X.1)) hIso
    exact ⟨Y, (isCardinalPresentable_relStr_iff lam Y).2 ⟨hcardX, hcardE⟩,
      ⟨ε.symm ≪≫ eIso.symm⟩⟩
  tfae_finish

/-- Pairwise equivalence `(1) ↔ (2)`: `X : HornModel H` is `lam`-presentable iff `X` is isomorphic
to `(hornReflector H).obj Y` for some `lam`-presentable `Y : RelStr sig`. -/
theorem isCardinalPresentable_hornModel_iff_exists_hornReflector [Fact lam.IsRegular]
    (X : HornModel H) :
    IsCardinalPresentable X lam ↔
      ∃ Y : RelStr sig, IsCardinalPresentable Y lam ∧ Nonempty (X ≅ (hornReflector H).obj Y) :=
  (isCardinalPresentable_hornModel_tfae H X).out 1 2

/-- Pairwise equivalence `(1) ↔ (3)`: `X : HornModel H` is `lam`-presentable iff
`Cardinal.mk X < lam` and `X` is `lam`-generated under `H`. -/
theorem isCardinalPresentable_hornModel_iff_card_lt_and_isCardinalGenerated [Fact lam.IsRegular]
    (X : HornModel H) :
    IsCardinalPresentable X lam ↔ Cardinal.mk X < lam ∧ IsCardinalGenerated H lam X :=
  (isCardinalPresentable_hornModel_tfae H X).out 1 3

/-- Pairwise equivalence `(2) ↔ (3)` for `X : HornModel H`. -/
theorem exists_hornReflector_iff_card_lt_and_isCardinalGenerated [Fact lam.IsRegular]
    (X : HornModel H) :
    (∃ Y : RelStr sig, IsCardinalPresentable Y lam ∧ Nonempty (X ≅ (hornReflector H).obj Y)) ↔
      Cardinal.mk X < lam ∧ IsCardinalGenerated H lam X :=
  (isCardinalPresentable_hornModel_tfae H X).out 2 3
end HornPresentable
end LocalPresentability
end Papers.arxiv_2107_03880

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

public import Papers.arxiv_2107_03880.InternalPresentability

import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.Fintype.Order
import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Compact Horn Models and Weak Presentability

Covers of Horn models, `κ`-compactness, `κ`-generatedness of `κ`-compact models, the
reflection-factorization lemmas of Appendix B, and the characterization of weakly `κ`-presentable
Horn models as `κ`-compact models of carrier cardinality `< κ`. Concrete examples and sharpness
counterexamples (`expl:internal-fp`, `rem:compact`) live in `CompactExamples.lean`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `HornCover`, `HornCover.struct`, `HornCover.coverHom`, `HornCover.subIncl`, `HornCover.id`,
  `IsCardinalCompact`, `IsCardinalCompact.isCardinalGenerated`: covers, `κ`-compactness, and
  `κ`-generatedness of every `κ`-compact Horn model.
- `exists_sub_relStr_factor_reflector_hom`, `isCardinalCompact_iff_forall_reflector_hom`,
  `isCardinalCompact_iff_forall_sub_reflector_hom`: factorization through `< κ`-edge and
  `< κ`-carrier substructures under `hornReflector`.
- `isWeaklyPresentable_iff_isCardinalCompact_and_card_lt`: characterization of weakly
  `κ`-presentable objects in `HornModel H` as `κ`-compact models with `Cardinal.mk X < κ`.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Subsection 3.1 (`S:presentableobjects`) and Appendix B (`sec:app-compact`):
- `HornCover`, `IsCardinalCompact` ↔ `diag:compact`.
- `IsCardinalCompact.isCardinalGenerated` ↔ `lem:compact-generated`.
- `isWeaklyPresentable_iff_isCardinalCompact_and_card_lt` ↔ `P:fpchar`.
- `isCardinalCompact_iff_forall_reflector_hom`,
  `isCardinalCompact_iff_forall_sub_reflector_hom` ↔ `lem:compact` (items 1 and 2).
- `exists_sub_relStr_factor_reflector_hom` ↔ `lem:edge-finite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

universe u v

/-! ### 1. Covers, `κ`-Compactness, and `κ`-Generatedness -/

section Compactness
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}}

/-- Precomposition of `hornReflection H ⟨Y, E⟩` with `i : X → Y` preserves edges of `X` iff
`E` syntactically entails `e.map i` for every `e ∈ X.edges`. -/
theorem maps_edges_hornReflection_comp_iff (H : HornTheory sig lam)
    (X : RelStr sig) (Y : Type u) (E : Set (RelEdge sig Y)) (i : X → Y) :
    (∀ ⦃e : RelEdge sig X⦄, e ∈ X.edges →
      e.map (hornReflection H ⟨Y, E⟩ ∘ i) ∈ ((hornReflector H).obj ⟨Y, E⟩).obj.edges) ↔
      ∀ ⦃e : RelEdge sig X⦄, e ∈ X.edges → HornEntails H E (.rel (e.map i)) := by
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · have hm := h he; rw [← RelEdge.map_comp] at hm
    exact (mem_hornReflectStr_edges_map_mk_iff H ⟨Y, E⟩ (e.map i)).1 hm
  · rw [← RelEdge.map_comp]
    exact (mem_hornReflectStr_edges_map_mk_iff H ⟨Y, E⟩ (e.map i)).2 (h he)

/-- A cover `(Y, E)` of a Horn model `X : HornModel H`: an injective embedding `inj : X → Y` and
an edge set `E` on `Y` entailing all pushed-forward edges of `X`. -/
structure HornCover (H : HornTheory sig lam) (X : HornModel H) : Type (u + 1) where
  /-- Ambient carrier type `Y` containing `X`. -/
  Y : Type u
  /-- Injective embedding `|X| ↪ Y`. -/
  inj : X → Y
  /-- Injectivity of `inj`. -/
  injective : Function.Injective inj
  /-- Set of `sig`-edges on `Y`. -/
  edges : Set (RelEdge sig Y)
  /-- Every pushed-forward edge of `X` is syntactically entailed by `edges`. -/
  entails_edges :
    ∀ ⦃e : RelEdge sig X⦄, e ∈ X.obj.edges → HornEntails H edges (.rel (e.map inj))

namespace HornCover
variable {H : HornTheory sig lam} {X : HornModel H}

/-- Underlying relational structure `⟨C.Y, C.edges⟩` of a cover `C`. -/
@[expose] def struct (C : HornCover H X) : RelStr sig := ⟨C.Y, C.edges⟩

@[simp, grind =] lemma struct_edges (C : HornCover H X) : C.struct.edges = C.edges := rfl

/-- Canonical cover morphism `r_{(Y, E)} ∘ inj : X ⟶ Refl(Y, E)` in `HornModel H`. -/
def coverHom (C : HornCover H X) : X ⟶ (hornReflector H).obj C.struct :=
  ObjectProperty.homMk
    ⟨hornReflection H C.struct ∘ C.inj,
      (maps_edges_hornReflection_comp_iff H X.obj C.Y C.edges C.inj).2 C.entails_edges⟩

@[simp, grind =] lemma coverHom_hom_apply (C : HornCover H X) (x : X) :
    C.coverHom.hom x = Quotient.mk (hornSetoid H C.struct) (C.inj x) := by rfl

/-- Inclusion `⟨C.Y, E'⟩ ⟶ C.struct` in `RelStr sig` carried by `id` for `E' ⊆ C.edges`. -/
def subIncl (C : HornCover H X) {E' : Set (RelEdge sig C.Y)} (hE' : E' ⊆ C.edges) :
    (⟨C.Y, E'⟩ : RelStr sig) ⟶ C.struct :=
  ⟨_root_.id, fun _ he ↦ hE' he⟩

@[simp, grind =] lemma subIncl_apply (C : HornCover H X) {E' : Set (RelEdge sig C.Y)}
    (hE' : E' ⊆ C.edges) (y : C.Y) : C.subIncl hE' y = y := by rfl

/-- Tautological self-cover `(X, X.edges)` of a Horn model `X`. -/
@[expose] def id (H : HornTheory sig lam) (X : HornModel H) : HornCover H X where
  Y := X; inj := _root_.id; injective := Function.injective_id; edges := X.obj.edges
  entails_edges _ he := by rw [RelEdge.map_id]; exact .base he

@[simp, grind =] lemma id_Y (H : HornTheory sig lam) (X : HornModel H) :
    (HornCover.id H X).Y = X := rfl
@[simp, grind =] lemma id_inj (H : HornTheory sig lam) (X : HornModel H) :
    (HornCover.id H X).inj = _root_.id := rfl
@[simp, grind =] lemma id_edges (H : HornTheory sig lam) (X : HornModel H) :
    (HornCover.id H X).edges = X.obj.edges := rfl
@[simp, grind =] lemma id_struct (H : HornTheory sig lam) (X : HornModel H) :
    (HornCover.id H X).struct = X.obj := rfl

end HornCover

/-- `X : HornModel H` is `κ`-compact if every cover `C` of `X` has a `< κ`-sized edge subset
`E' ⊆ C.edges` and a morphism `f : X ⟶ Refl(C.Y, E')` factoring `C.coverHom`. -/
def IsCardinalCompact (H : HornTheory sig lam) (κ : Cardinal.{u}) (X : HornModel H) : Prop :=
  ∀ C : HornCover H X, ∃ (E' : Set (RelEdge sig C.Y)) (hE' : E' ⊆ C.edges),
    Cardinal.mk E' < κ ∧ ∃ f : X ⟶ (hornReflector H).obj ⟨C.Y, E'⟩,
      f ≫ (hornReflector H).map (C.subIncl hE') = C.coverHom

lemma isCardinalCompact_def (H : HornTheory sig lam) (κ : Cardinal.{u}) (X : HornModel H) :
    IsCardinalCompact H κ X ↔
      ∀ C : HornCover H X, ∃ (E' : Set (RelEdge sig C.Y)) (hE' : E' ⊆ C.edges),
        Cardinal.mk E' < κ ∧ ∃ f : X ⟶ (hornReflector H).obj ⟨C.Y, E'⟩,
          f ≫ (hornReflector H).map (C.subIncl hE') = C.coverHom := by rfl

@[simp, grind =] theorem isCardinalCompact_iff (H : HornTheory sig lam) (κ : Cardinal.{u})
    (X : HornModel H) :
    IsCardinalCompact H κ X ↔
      ∀ C : HornCover H X, ∃ (E' : Set (RelEdge sig C.Y)) (hE' : E' ⊆ C.edges),
        Cardinal.mk E' < κ ∧ ∃ f : X ⟶ (hornReflector H).obj ⟨C.Y, E'⟩,
          f ≫ (hornReflector H).map (C.subIncl hE') = C.coverHom := by rfl

/-- **Lemma 3.16 (`lem:compact-generated`)**: every `κ`-compact Horn model is `κ`-generated. -/
theorem IsCardinalCompact.isCardinalGenerated {H : HornTheory sig lam} {κ : Cardinal.{u}}
    {X : HornModel H} (hX : IsCardinalCompact H κ X) : IsCardinalGenerated H κ X := by
  rw [isCardinalGenerated_iff_exists_isIso]
  obtain ⟨E', hE', hcard, f, hf⟩ := hX (HornCover.id H X)
  let iMap := (hornReflector H).map ((HornCover.id H X).subIncl hE')
  let ε₀ : (hornReflector H).obj X.obj ≅ X := asIso ((hornReflectAdjunction H).counit.app X)
  let ε : (hornReflector H).obj (HornCover.id H X).struct ≅ X := ε₀
  have hcov : (HornCover.id H X).coverHom = ε.inv := by
    apply (cancel_mono ε.hom).1; ext1; ext x
    change ε₀.hom.hom (hornReflection H X.obj x) = (ε.inv ≫ ε.hom).hom x
    rw [hornReflection_apply]
    exact (hornReflectAdjunction_counit_app_apply H X x).trans
      (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom ε.inv_hom_id) x).symm
  have _ : IsSplitEpi iMap := IsSplitEpi.mk' ⟨ε.hom ≫ f, by
    rw [Category.assoc, hf, hcov]; exact ε.hom_inv_id⟩
  have hinj : Function.Injective (iMap ≫ (hornReflectAdjunction H).counit.app X).hom := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
    exact congrArg _ ((hornReflectAdjunction_counit_app_apply H X x₁).symm.trans
      (hq.trans (hornReflectAdjunction_counit_app_apply H X x₂)))
  have _ : Mono (iMap ≫ (hornReflectAdjunction H).counit.app X).hom :=
    (mono_relStr_iff_injective _).2 hinj
  have _ : Mono (iMap ≫ (hornReflectAdjunction H).counit.app X) :=
    (HornModel.incl H).mono_of_mono_map ‹_›
  have _ : Mono iMap := mono_of_mono iMap ((hornReflectAdjunction H).counit.app X)
  exact ⟨E', hE', hcard, isIso_of_mono_of_isSplitEpi iMap⟩

end Compactness

/-! ### 2. Appendix B Factorization Lemmas (`lem:edge-finite`, `lem:compact`) -/

section AppendixBFactorization
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}}

/-- **Lemma B.2 (`lem:edge-finite`)**: any morphism `f : X ⟶ Refl W` where `X` and `W.edges` both
have cardinality `< κ` (`κ` regular) factors through `Refl ⟨Y', E'⟩` for a substructure
`⟨Y', E'⟩ ⟶ W` carried by `Subtype.val : Y' → W` with `Cardinal.mk Y' < κ` and
`RelEdge.map Subtype.val '' E' = W.edges`. -/
theorem exists_sub_relStr_factor_reflector_hom (H : HornTheory sig lam)
    (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (X : HornModel H) (W : RelStr sig) (f : X ⟶ (hornReflector H).obj W)
    (hX : Cardinal.mk X < κ) (hE : Cardinal.mk W.edges < κ) :
    ∃ (Y' : Set W) (E' : Set (RelEdge sig Y'))
      (hE' : ∀ ⦃e : RelEdge sig Y'⦄, e ∈ E' → e.map Subtype.val ∈ W.edges),
      Cardinal.mk Y' < κ ∧ RelEdge.map Subtype.val '' E' = W.edges ∧
        ∃ f' : X ⟶ (hornReflector H).obj ⟨Y', E'⟩,
          f' ≫ (hornReflector H).map
            (⟨Subtype.val, hE'⟩ : (⟨Y', E'⟩ : RelStr sig) ⟶ W) = f := by
  classical
  have haleph : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  by_cases hW : Nonempty W
  · obtain ⟨w₀⟩ := hW
    let s : ((hornReflector H).obj W).obj.carrier → W := Quotient.out
    let YE : Set W := ⋃ p : W.edges, Set.range p.1.args
    let Y' : Set W := {w₀} ∪ (Set.range (s ∘ f.hom) ∪ YE)
    have hYE_lt : HasCardinalLT YE κ :=
      hasCardinalLT_iUnion (fun p : W.edges ↦ Set.range p.1.args)
        ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hE) fun p ↦
          (hasCardinalLT_of_finite (Fin (sig.arity p.1.rel)) κ haleph).of_surjective
            (fun i ↦ ⟨p.1.args i, i, rfl⟩) fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩
    have hRng_lt : HasCardinalLT (Set.range (s ∘ f.hom)) κ :=
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hX).of_surjective
        (fun x ↦ ⟨s (f.hom x), x, rfl⟩) fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    have hY'_lt : Cardinal.mk Y' < κ := (hasCardinalLT_iff_cardinal_mk_lt _ _).1 <|
      hasCardinalLT_union haleph (hasCardinalLT_of_finite ({w₀} : Set W) κ haleph)
        (hasCardinalLT_union haleph hRng_lt hYE_lt)
    let E' : Set (RelEdge sig Y') := {e | e.map Subtype.val ∈ W.edges}
    have hE' : ∀ ⦃e : RelEdge sig Y'⦄, e ∈ E' → e.map Subtype.val ∈ W.edges := fun _ he ↦ he
    have hImg : RelEdge.map Subtype.val '' E' = W.edges := by
      ext e; refine ⟨by rintro ⟨_, he₀, rfl⟩; exact he₀, fun he ↦ ?_⟩
      refine ⟨⟨e.rel, fun i ↦ ⟨e.args i, Or.inr (Or.inr
        (Set.mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩))⟩⟩, he, by cases e; rfl⟩
    let q : W → Y' := fun w ↦ if hw : w ∈ Y' then ⟨w, hw⟩ else ⟨w₀, Or.inl rfl⟩
    have hq_val {w : W} (hw : w ∈ Y') : (q w : W) = w := by simp [q, hw]
    let qHom : W ⟶ (⟨Y', E'⟩ : RelStr sig) := ⟨q, fun e he ↦ by
      change (e.map q).map Subtype.val ∈ W.edges
      rw [RelEdge.map_comp, RelEdge.map_eq_self fun i ↦
        hq_val (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩)))]; exact he⟩
    let iHom : (⟨Y', E'⟩ : RelStr sig) ⟶ W := ⟨Subtype.val, hE'⟩
    refine ⟨Y', E', hE', hY'_lt, hImg, f ≫ (hornReflector H).map qHom, ?_⟩
    rw [Category.assoc, ← Functor.map_comp]; ext1; ext x
    have hsf : hornReflection H W (s (f.hom x)) = f.hom x := Quotient.out_eq (f.hom x)
    have hlhs : ((hornReflector H).map (qHom ≫ iHom)).hom (f.hom x) =
        hornReflection H W (s (f.hom x)) := by
      conv_lhs => rw [← hsf]
      rw [hornReflection_apply, hornReflector_map_mk_apply]
      exact congrArg (hornReflection H W) (hq_val (Or.inr (Or.inl ⟨x, rfl⟩)))
    exact hlhs.trans hsf
  · rw [not_nonempty_iff] at hW
    have hXempty : IsEmpty X := ⟨fun x ↦ hW.false (Quotient.exists_rep (f.hom x)).choose⟩
    have hWedges : (∅ : Set (RelEdge sig W)) = W.edges :=
      Set.ext fun e ↦ ⟨by rintro ⟨⟩, fun _ ↦ hW.false (e.args ⟨0, sig.arity_pos e.rel⟩)⟩
    refine ⟨∅, ∅, by rintro _ ⟨⟩, (hasCardinalLT_iff_cardinal_mk_lt _ _).1
        (hasCardinalLT_of_finite _ _ haleph), by simpa using hWedges,
      ObjectProperty.homMk ⟨fun x ↦ hXempty.elim x,
        fun e _ ↦ hXempty.elim (e.args ⟨0, sig.arity_pos e.rel⟩)⟩,
      by ext1; ext x; exact hXempty.elim x⟩

/-- **Lemma B.1 (item 1, `lem:compact`)**: `X : HornModel H` is `κ`-compact iff every morphism
`f : X ⟶ Refl W` (`W : RelStr sig`) factors through `Refl ⟨W, E'⟩` for some `E' ⊆ W.edges` with
`Cardinal.mk E' < κ`. -/
theorem isCardinalCompact_iff_forall_reflector_hom (H : HornTheory sig lam)
    [Fact lam.IsRegular] [H.ExpressesEquality] (κ : Cardinal.{u}) (X : HornModel H) :
    IsCardinalCompact H κ X ↔
      ∀ (W : RelStr sig) (f : X ⟶ (hornReflector H).obj W),
        ∃ (E' : Set (RelEdge sig W)) (hE' : E' ⊆ W.edges),
          Cardinal.mk E' < κ ∧ ∃ f' : X ⟶ (hornReflector H).obj ⟨W, E'⟩,
            f' ≫ (hornReflector H).map
              (⟨_root_.id, hE'⟩ : (⟨W, E'⟩ : RelStr sig) ⟶ W) = f := by
  refine ⟨fun hComp W f ↦ ?_, fun hFac C ↦ hFac C.struct C.coverHom⟩
  let s : ((hornReflector H).obj W).obj.carrier → W := Quotient.out
  let eqEdges := HornTheory.ExpressesEquality.eqEdges (H := H)
  let Ef : Set (RelEdge sig (X ⊕ W)) :=
    ⋃ x : X, eqEdges.image (fun ψ ↦ ψ.map (substPair (Sum.inl x) (Sum.inr (s (f.hom x)))))
  let Etot : Set (RelEdge sig (X ⊕ W)) := Ef ∪ (RelEdge.map Sum.inr '' W.edges)
  have hent_eq (x : X) :
      HornEntails H Etot (.eq (Sum.inl x : X ⊕ W) (Sum.inr (s (f.hom x)))) :=
    (HornEntails.eq_of_eqEdges H (Sum.inl x) (Sum.inr (s (f.hom x)))).mono <|
      (Set.subset_iUnion (fun a : X ↦ eqEdges.image
        (fun ψ ↦ ψ.map (substPair (Sum.inl a) (Sum.inr (s (f.hom a)))))) x).trans
        Set.subset_union_left
  let C : HornCover H X :=
    { Y := X ⊕ W, inj := Sum.inl, injective := Sum.inl_injective, edges := Etot,
      entails_edges := fun e he ↦ by
        have he' :
            e.map (hornReflection H W ∘ s ∘ f.hom) ∈ (hornReflectObj H W).obj.edges := by
          rw [show hornReflection H W ∘ s ∘ f.hom = f.hom from
            funext fun x ↦ Quotient.out_eq (f.hom x)]; exact f.hom.map_edges he
        rw [← RelEdge.map_comp] at he'
        have hderW := (mem_hornReflectStr_edges_map_mk_iff H W (e.map (s ∘ f.hom))).1 he'
        have hderInr :
            HornEntails H Etot (.rel (e.map ((Sum.inr : W → X ⊕ W) ∘ s ∘ f.hom))) := by
          have hm := hderW.map (Sum.inr : W → X ⊕ W)
          rw [HornConcl.map_rel, RelEdge.map_comp] at hm
          exact hm.mono Set.subset_union_right
        rcases e with ⟨α, args⟩
        exact HornEntails.congr hderInr fun i ↦ .symm (hent_eq (args i)) }
  let inrHom : W ⟶ C.struct := ⟨Sum.inr, fun _ he ↦ Or.inr ⟨_, he, rfl⟩⟩
  let h : (hornReflector H).obj W ⟶ (hornReflector H).obj C.struct :=
    (hornReflector H).map inrHom
  have hcov_eq : C.coverHom = f ≫ h := by
    ext1; ext x
    have hrhs : (f ≫ h).hom x =
        hornReflection H C.struct (Sum.inr (s (f.hom x))) := by
      change h.hom (f.hom x) = _
      conv_lhs => rw [← Quotient.out_eq (f.hom x)]
      dsimp only [h]; rw [hornReflector_map_mk_apply]; rfl
    exact (Quotient.sound (hent_eq x)).trans hrhs.symm
  obtain ⟨E₁, hE₁, hcard₁, l, hl⟩ := hComp C
  let E' : Set (RelEdge sig W) := {e ∈ W.edges | e.map Sum.inr ∈ E₁}
  have hE' : E' ⊆ W.edges := fun _ he ↦ he.1
  have hcard' : Cardinal.mk E' < κ :=
    (Cardinal.mk_le_of_injective (f := fun p : E' ↦ (⟨p.1.map Sum.inr, p.2.2⟩ : E₁))
      fun _ _ h ↦ Subtype.ext (RelEdge.map_injective Sum.inr_injective
        (congrArg Subtype.val h))).trans_lt hcard₁
  let k : X ⊕ W → W := Sum.elim (s ∘ f.hom) _root_.id
  have hk_gen (E₂ : Set (RelEdge sig W)) (E_src : Set (RelEdge sig (X ⊕ W)))
      (hE_src : E_src ⊆ Etot)
      (hE₂ : ∀ e₀ : RelEdge sig W, e₀ ∈ W.edges → e₀.map Sum.inr ∈ E_src → e₀ ∈ E₂) :
      ∀ ⦃e₁ : RelEdge sig (X ⊕ W)⦄, e₁ ∈ E_src →
        e₁.map (hornReflection H ⟨W, E₂⟩ ∘ k) ∈ (hornReflectObj H ⟨W, E₂⟩).obj.edges := by
    intro e₁ he₁; rcases hE_src he₁ with hef | ⟨e₀, he₀W, rfl⟩
    · rw [Set.mem_iUnion] at hef; obtain ⟨x, ψ, hψ, rfl⟩ := hef
      dsimp only; rw [RelEdge.map_comp, comp_substPair]; dsimp only [Function.comp_apply]
      rw [show k (Sum.inl x) = k (Sum.inr (s (f.hom x))) from rfl, substPair_self]
      obtain ⟨v, _, hax⟩ := HornTheory.ExpressesEquality.refl_axiom (H := H) ψ hψ
      rw [show (fun _ : Bool ↦ hornReflection H ⟨W, E₂⟩ (k (Sum.inr (s (f.hom x))))) =
          hornReflection H ⟨W, E₂⟩ ∘ (fun _ : Bool ↦ k (Sum.inr (s (f.hom x)))) from rfl,
        ← RelEdge.map_comp]
      refine (mem_hornReflectStr_edges_map_mk_iff H ⟨W, E₂⟩ _).2 ?_
      have hstep :=
        HornEntails.step (H := H) (E := E₂) hax (fun _ ↦ s (f.hom x)) (by rintro _ ⟨⟩)
      simpa [show (ψ.map (fun _ ↦ v)).map (fun _ ↦ s (f.hom x)) =
        ψ.map (fun _ ↦ k (Sum.inr (s (f.hom x)))) by rw [RelEdge.map_comp]; rfl] using hstep
    · rw [RelEdge.map_comp]
      exact (mem_hornReflectStr_edges_map_mk_iff H ⟨W, E₂⟩ e₀).2
        (.base (hE₂ e₀ he₀W he₁))
  let pSharp : (hornReflector H).obj ⟨X ⊕ W, E₁⟩ ⟶ (hornReflector H).obj ⟨W, E'⟩ :=
    hornReflectLift H ⟨hornReflection H ⟨W, E'⟩ ∘ k, hk_gen E' E₁ hE₁ fun _ h1 h2 ↦ ⟨h1, h2⟩⟩
  let rInv : (hornReflector H).obj C.struct ⟶ (hornReflector H).obj W :=
    hornReflectLift H
      (⟨hornReflection H W ∘ k, hk_gen W.edges Etot Set.Subset.rfl fun _ h1 _ ↦ h1⟩ :
        C.struct ⟶ (hornReflectObj H W).obj)
  have hh_rInv : h ≫ rInv = 𝟙 ((hornReflector H).obj W) := by
    ext1; ext q; obtain ⟨w, rfl⟩ := Quotient.exists_rep q; rfl
  have hsq : (hornReflector H).map (C.subIncl hE₁) ≫ rInv =
      pSharp ≫ (hornReflector H).map (⟨_root_.id, hE'⟩ : (⟨W, E'⟩ : RelStr sig) ⟶ W) := by
    ext1; ext q; obtain ⟨z, rfl⟩ := Quotient.exists_rep q; rfl
  refine ⟨E', hE', hcard', l ≫ pSharp, ?_⟩
  rw [Category.assoc, ← hsq, ← Category.assoc, hl.trans hcov_eq, Category.assoc, hh_rInv,
    Category.comp_id]

/-- **Lemma B.1 (item 2, `lem:compact`)**: when `Cardinal.mk X < κ` (`κ` regular),
`X : HornModel H` is `κ`-compact iff every `f : X ⟶ Refl W` factors through `Refl ⟨Y', E'⟩` for a
`< κ`-carrier, `< κ`-edge substructure `⟨Y', E'⟩ ⟶ W` carried by `Subtype.val : Y' → W`. -/
theorem isCardinalCompact_iff_forall_sub_reflector_hom (H : HornTheory sig lam)
    [Fact lam.IsRegular] [H.ExpressesEquality] (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (X : HornModel H) (hX : Cardinal.mk X < κ) :
    IsCardinalCompact H κ X ↔
      ∀ (W : RelStr sig) (f : X ⟶ (hornReflector H).obj W),
        ∃ (Y' : Set W) (E' : Set (RelEdge sig Y'))
          (hE' : ∀ ⦃e : RelEdge sig Y'⦄, e ∈ E' → e.map Subtype.val ∈ W.edges),
          Cardinal.mk Y' < κ ∧ Cardinal.mk E' < κ ∧ ∃ f' : X ⟶ (hornReflector H).obj ⟨Y', E'⟩,
            f' ≫ (hornReflector H).map
              (⟨Subtype.val, hE'⟩ : (⟨Y', E'⟩ : RelStr sig) ⟶ W) = f := by
  rw [isCardinalCompact_iff_forall_reflector_hom]
  refine ⟨fun hFac W f ↦ ?_, fun hSub W f ↦ ?_⟩
  · obtain ⟨E₀, hE₀, hcardE₀, f₀, hf₀⟩ := hFac W f
    obtain ⟨Y', E', hE'₀, hcardY', _, f', hf'⟩ :=
      exists_sub_relStr_factor_reflector_hom H κ X ⟨W, E₀⟩ f₀ hX hcardE₀
    have hE' : ∀ ⦃e : RelEdge sig Y'⦄, e ∈ E' → e.map Subtype.val ∈ W.edges :=
      fun _ he ↦ hE₀ (hE'₀ he)
    have hcardE' : Cardinal.mk E' < κ :=
      (Cardinal.mk_le_of_injective (f := fun p : E' ↦ (⟨p.1.map Subtype.val, hE'₀ p.2⟩ : E₀))
        fun _ _ h ↦ Subtype.ext (RelEdge.map_injective Subtype.val_injective
          (congrArg Subtype.val h))).trans_lt hcardE₀
    refine ⟨Y', E', hE', hcardY', hcardE', f', ?_⟩
    let i₁ : (⟨Y', E'⟩ : RelStr sig) ⟶ ⟨W, E₀⟩ := ⟨Subtype.val, hE'₀⟩
    let i₂ : (⟨W, E₀⟩ : RelStr sig) ⟶ W := ⟨_root_.id, hE₀⟩
    let i₁₂ : (⟨Y', E'⟩ : RelStr sig) ⟶ W := ⟨Subtype.val, hE'⟩
    have hcomp : i₁₂ = i₁ ≫ i₂ := by ext x; rfl
    change f' ≫ (hornReflector H).map i₁₂ = f
    rw [hcomp, Functor.map_comp, ← Category.assoc, hf', hf₀]
  · obtain ⟨Y', E', hE', _, hcardE', f', hf'⟩ := hSub W f
    let E₀ : Set (RelEdge sig W) := RelEdge.map Subtype.val '' E'
    refine ⟨E₀, by rintro _ ⟨e, he, rfl⟩; exact hE' he, Cardinal.mk_image_le.trans_lt hcardE',
      f' ≫ (hornReflector H).map (⟨Subtype.val, fun _ he ↦ ⟨_, he, rfl⟩⟩ :
        (⟨Y', E'⟩ : RelStr sig) ⟶ ⟨W, E₀⟩),
      by rw [Category.assoc, ← Functor.map_comp]; exact hf'⟩

end AppendixBFactorization

/-! ### 3. Proposition 3.18 (`P:fpchar`): Characterization of Weak `κ`-Presentability -/

section WeakPresentabilityChar
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}}

private def coverEdgeSubsetsDiagram {H : HornTheory sig lam} {X : HornModel H}
    (C : HornCover H X) (κ : Cardinal.{u}) : HasCardinalLT.Set C.edges κ ⥤ RelStr sig where
  obj S := ⟨C.Y, Subtype.val '' S.1⟩
  map h := ⟨_root_.id, by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, leOfHom h hp, rfl⟩⟩

private def coverEdgeSubsetsCocone {H : HornTheory sig lam} {X : HornModel H}
    (C : HornCover H X) (κ : Cardinal.{u}) : Cocone (coverEdgeSubsetsDiagram C κ) where
  pt := C.struct
  ι := { app _ := ⟨_root_.id, by rintro _ ⟨p, _, rfl⟩; exact p.2⟩ }

private def isColimitCoverEdgeSubsetsCocone {H : HornTheory sig lam} {X : HornModel H}
    (C : HornCover H X) (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    IsColimit (coverEdgeSubsetsCocone C κ) := by
  let S₀ : HasCardinalLT.Set C.edges κ := ⟨∅, hasCardinalLT_of_finite _ _ hκ⟩
  have hS₀ (s : Cocone (coverEdgeSubsetsDiagram C κ)) (S : HasCardinalLT.Set C.edges κ) (y : C.Y) :
      s.ι.app S y = s.ι.app S₀ y :=
    DFunLike.congr_fun (s.w (homOfLE (show S₀ ≤ S from Set.empty_subset S.1))) y
  refine { desc s := ⟨fun y ↦ s.ι.app S₀ y, fun e he ↦ ?_⟩
           fac s S := by ext y; exact (hS₀ s S y).symm
           uniq s _ hm := by ext y; exact DFunLike.congr_fun (hm S₀) y }
  let Se : HasCardinalLT.Set C.edges κ := ⟨{⟨e, he⟩}, hasCardinalLT_of_finite _ _ hκ⟩
  exact (RelEdge.map_congr fun i ↦ hS₀ s Se (e.args i) :
      e.map (fun y : C.Y ↦ (s.ι.app Se y : s.pt)) =
        e.map (fun y : C.Y ↦ (s.ι.app S₀ y : s.pt))) ▸
    (s.ι.app Se).map_edges ⟨⟨e, he⟩, Set.mem_singleton _, rfl⟩

/-- **Proposition 3.18 (`P:fpchar`)**: in `HornModel H`, an object `X` is weakly `κ`-presentable
iff `X` is `κ`-compact and `Cardinal.mk X < κ`. -/
theorem isWeaklyPresentable_iff_isCardinalCompact_and_card_lt (H : HornTheory sig lam)
    [Fact lam.IsRegular] [H.ExpressesEquality] (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (X : HornModel H) :
    IsWeaklyPresentable H κ X ↔ IsCardinalCompact H κ X ∧ Cardinal.mk X < κ := by
  have haleph : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  refine ⟨fun hW ↦ ⟨fun C ↦ ?_, hW.card_lt H⟩, fun ⟨hComp, hX⟩ ↦ ?_⟩
  · have _ := (hornReflectAdjunction H).isLeftAdjoint
    let hcR := isColimitOfPreserves (hornReflector H) (isColimitCoverEdgeSubsetsCocone C κ haleph)
    obtain ⟨S, f, hf⟩ := hW.exists_hom_of_isColimit H hcR C.coverHom
    exact ⟨Subtype.val '' S.1, by rintro _ ⟨p, _, rfl⟩; exact p.2,
      (hasCardinalLT_iff_cardinal_mk_lt _ κ).1 <| S.2.of_surjective
        (fun p : S.1 ↦ ⟨p.1.1, p.1, p.2, rfl⟩)
        (by rintro ⟨_, p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩),
      f, hf⟩
  · rw [isWeaklyPresentable_iff_forall_exists_hom]; intro J _ _ D c hc f
    let c₀ := colimit.cocone (D ⋙ HornModel.incl H)
    let hc₀ := colimit.isColimit (D ⋙ HornModel.incl H)
    have _ := (hornReflectAdjunction H).isLeftAdjoint
    let εIso : (D ⋙ HornModel.incl H) ⋙ hornReflector H ≅ D :=
      NatIso.ofComponents (fun j ↦ asIso ((hornReflectAdjunction H).counit.app (D.obj j)))
        fun {j₁ j₂} u ↦ (hornReflectAdjunction H).counit.naturality (D.map u)
    let hcD := (IsColimit.precomposeInvEquiv εIso ((hornReflector H).mapCocone c₀)).2
      (isColimitOfPreserves (hornReflector H) hc₀)
    let eColim : (hornReflector H).obj c₀.pt ≅ c.pt := hcD.coconePointUniqueUpToIso hc
    obtain ⟨Y', E', hE', hcardY', hcardE', f', hf'⟩ :=
      (isCardinalCompact_iff_forall_sub_reflector_hom H κ X hX).1 hComp c₀.pt (f ≫ eColim.inv)
    have _ : IsCardinalPresentable (⟨Y', E'⟩ : RelStr sig) κ :=
      (isCardinalPresentable_relStr_iff κ ⟨Y', E'⟩).2 ⟨hcardY', hcardE'⟩
    obtain ⟨i, j', hj'⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc₀
      (⟨Subtype.val, hE'⟩ : (⟨Y', E'⟩ : RelStr sig) ⟶ c₀.pt)
    refine ⟨i, f' ≫ (hornReflector H).map j' ≫ (εIso.app i).hom, ?_⟩
    have hnat : (εIso.app i).hom ≫ c.ι.app i =
        (hornReflector H).map (c₀.ι.app i) ≫ eColim.hom := by
      have hcomp := hcD.comp_coconePointUniqueUpToIso_hom hc i
      change (εIso.inv.app i ≫ (hornReflector H).map (c₀.ι.app i)) ≫ eColim.hom =
          c.ι.app i at hcomp
      rw [← hcomp, ← Category.assoc, ← Category.assoc (εIso.app i).hom,
        show (εIso.app i).hom ≫ εIso.inv.app i = (εIso.app i).hom ≫ (εIso.app i).inv from rfl,
        (εIso.app i).hom_inv_id, Category.id_comp]
    rw [Category.assoc, Category.assoc, hnat, ← Category.assoc ((hornReflector H).map j'),
      ← Functor.map_comp, hj', ← Category.assoc f', hf', Category.assoc, eColim.inv_hom_id,
      Category.comp_id]

end WeakPresentabilityChar

end Papers.arxiv_2107_03880
end

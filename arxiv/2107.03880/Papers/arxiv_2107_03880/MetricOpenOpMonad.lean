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

public import Papers.arxiv_2107_03880.CompactExamples
public import Papers.arxiv_2107_03880.CompleteMetricSpaces
public import Papers.arxiv_2107_03880.MonadCorrespondence

import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Metric Open-Ball Operation Monad and Failure of Discrete-Arity Presentation

Formalization of the final Remark of Section 5 (`monad-presentations.tex:1908–1926`) of
`arXiv:2107.03880v1`:
1. Every enriched `ℵ₁`-accessible monad on `Met` (`HornModel metricHornTheory`) is presented by
   an `ℵ₁`-ary relational algebraic theory
   (`exists_relAlgTheory_of_enriched_accessible_monad_metric`).
2. For `κ < λ` (`κ = ℵ₀`, `λ = ℵ₁`), the signature endofunctor
   `openHalfBallFunctor X = {(x, y) ∈ X² | d(x, y) < 1 / 2}` (equipped with the subspace of the
   supremum product metric) is enriched and `ℵ₀`-accessible (finitary), generating a finitary free
   monad `openHalfBallFreeMonad : Monad (HornModel metricHornTheory)` via Adámek's theorem.
3. Every free-algebra monad `freeVarietyMonad Th` whose operation signature has discrete
   (equivalently, internally `ℵ₀`-presentable) arities maps `metricD2ToX3 : D_2 ⟶ X_{1/3}`
   surjectively (`surjective_freeVarietyMonad_of_discrete_arity`), whereas `openHalfBallFreeMonad`
   fails to map `metricD2ToX3` surjectively
   (`not_surjective_openHalfBallFreeMonad_map_metricD2ToX3`),
   so `openHalfBallFreeMonad` is not presented by any theory with internally `ℵ₀`-presentable
   operation arities—and in particular by no `ℵ₀`-ary relational algebraic theory
   (`not_monadIso_freeVarietyMonad_openHalfBallFreeMonad`,
   `not_monadIso_freeVarietyMonad_aleph0_openHalfBallFreeMonad`).

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `exists_relAlgTheory_of_enriched_accessible_monad_metric`.
- `openHalfBallMet`, `openHalfBallFunctor`, `isEnrichedFunctor_openHalfBallFunctor`,
  `isCardinalAccessible_openHalfBallFunctor`.
- `openHalfBallFreeMonad`, `isCardinalAccessible_openHalfBallFreeMonad`.
- `metricD2`, `metricX3`, `metricD2ToX3`, `threePointThirdMet`,
  `surjective_freeVarietyMonad_of_discrete_arity`,
  `not_surjective_openHalfBallFreeMonad_map_metricD2ToX3`,
  `not_functorIso_freeVarietyMonad_openHalfBallFreeMonad`,
  `not_monadIso_freeVarietyMonad_openHalfBallFreeMonad`,
  `not_monadIso_freeVarietyMonad_aleph0_openHalfBallFreeMonad`.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 5, final Remark (`1908–1926`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits

universe u

/-! ### 1. `ℵ₁`-Accessible Monads on `Met` -/

/-- **Section 5, final Remark (`1912–1915`)**: every enriched `ℵ₁`-accessible monad `T` on
`HornModel metricHornTheory` is presented by an `ℵ₁`-ary relational algebraic theory `Th` via a
monad isomorphism `T ≅ freeVarietyMonad Th` and concrete equivalence `Variety Th ≌ T.Algebra`
over `HornModel metricHornTheory`. -/
theorem exists_relAlgTheory_of_enriched_accessible_monad_metric
    (T : Monad (HornModel metricHornTheory.{u})) (hEnr : IsEnrichedMonad T)
    (hAcc : let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
      (T : HornModel metricHornTheory.{u} ⥤
        HornModel metricHornTheory.{u}).IsCardinalAccessible (Cardinal.aleph.{u} 1)) :
    let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
    ∃ (Th : RelAlgTheory metricHornTheory.{u} (Cardinal.aleph.{u} 1))
      (_ : T ≅ freeVarietyMonad Th) (e : Variety Th ≌ T.Algebra),
      e.functor ⋙ T.forget = Variety.forget Th := by
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  let _ := hAcc
  exact exists_relAlgTheory_of_enriched_accessible_monad T hEnr

/-! ### 2. Open `(1 / 2)`-Ball Endofunctor and Its Finitary Free Monad -/

section OpenHalfBall

/-- Subspace `{(x, y) ∈ X × X | dist x y < 1 / 2}` of `hornModelToOneBoundedMet X × _` under
the supremum metric `max (dist p.1 q.1) (dist p.2 q.2)`. -/
@[expose] noncomputable def openHalfBallMet (X : HornModel metricHornTheory.{u}) :
    OneBoundedMet.{u} where
  carrier := {p : hornModelToOneBoundedMet X × hornModelToOneBoundedMet X // dist p.1 p.2 < 1 / 2}
  instMetricSpace := inferInstance
  dist_le_one p q :=
    max_le ((hornModelToOneBoundedMet X).dist_le_one p.1.1 q.1.1)
      ((hornModelToOneBoundedMet X).dist_le_one p.1.2 q.1.2)

@[simp, grind =] lemma openHalfBallMet_dist (X : HornModel metricHornTheory.{u})
    (p q : openHalfBallMet X) :
    dist p q = max (@dist (hornModelToOneBoundedMet X) _ p.1.1 q.1.1)
      (@dist (hornModelToOneBoundedMet X) _ p.1.2 q.1.2) := rfl

lemma nonExpansiveHom_of_hom_dist_le {X Y : HornModel metricHornTheory.{u}}
    (f : X ⟶ Y) (x₁ x₂ : hornModelToOneBoundedMet X) :
    @dist (hornModelToOneBoundedMet Y) _ (f.hom x₁) (f.hom x₂) ≤ dist x₁ x₂ :=
  (hornModelMetricEquivOneBoundedMet.functor.map f).dist_le x₁ x₂

/-- Signature endofunctor `F X = {(x, y) ∈ X² | d(x, y) < 1 / 2}` on
`HornModel metricHornTheory`. -/
@[expose] noncomputable def openHalfBallFunctor :
    HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u} where
  obj X := hornModelMetricEquivOneBoundedMet.inverse.obj (openHalfBallMet X)
  map {X Y} f := hornModelMetricEquivOneBoundedMet.inverse.map
    ⟨fun p ↦ ⟨(f.hom p.1.1, f.hom p.1.2),
        lt_of_le_of_lt (nonExpansiveHom_of_hom_dist_le f p.1.1 p.1.2) p.2⟩,
      fun p q ↦ max_le_max (nonExpansiveHom_of_hom_dist_le f p.1.1 q.1.1)
        (nonExpansiveHom_of_hom_dist_le f p.1.2 q.1.2)⟩
  map_id _ := by ext1; exact RelStr.hom_ext fun _ ↦ Subtype.ext rfl
  map_comp _ _ := by ext1; exact RelStr.hom_ext fun _ ↦ Subtype.ext rfl

@[simp, grind =] lemma openHalfBallFunctor_map_apply {X Y : HornModel metricHornTheory.{u}}
    (f : X ⟶ Y) (p : openHalfBallFunctor.obj X) :
    ((openHalfBallFunctor.map f).hom p).1 = (f.hom p.1.1, f.hom p.1.2) := rfl

/-- `openHalfBallFunctor` is an enriched endofunctor on `HornModel metricHornTheory`. -/
theorem isEnrichedFunctor_openHalfBallFunctor :
    IsEnrichedFunctor openHalfBallFunctor.{u} := by
  rw [isEnrichedFunctor_iff]
  rintro X Y e he
  obtain ⟨⟨ε⟩, f₁, f₂, rfl⟩ := exists_binRelEdge e
  let F := openHalfBallFunctor.{u}
  let mapFn : (X.obj ⟶ Y.obj) → relInternalHom (F.obj X).obj (F.obj Y).obj :=
    fun g ↦ (F.map (ObjectProperty.homMk g)).hom
  let eF : RelEdge metricRelSignature (relInternalHom (F.obj X).obj (F.obj Y).obj) :=
    metricEdge ε (mapFn f₁) (mapFn f₂)
  have heq : (metricEdge ε f₁ f₂).map mapFn = eF := binRelEdge_map mapFn (ULift.up ε) f₁ f₂
  change (metricEdge ε f₁ f₂).map mapFn ∈
    ((hornInternalHom metricHornTheory.{u} (F.obj X)).obj (F.obj Y)).obj.edges
  rw [heq]
  refine (mem_relInternalHom_edges_iff (F.obj X).obj (F.obj Y).obj eF).2 fun p ↦ ?_
  rw [binRelEdge_map (fun g : relInternalHom (F.obj X).obj (F.obj Y).obj ↦ g p) (ULift.up ε)]
  have hx (z : X) : metricEdge ε (f₁ z) (f₂ z) ∈ Y.obj.edges := by
    have hcomp :
        (metricEdge ε (f₁ : relInternalHom X.obj Y.obj) f₂).map
          (fun g : relInternalHom X.obj Y.obj ↦ g z) =
        metricEdge ε (f₁ z) (f₂ z) :=
      binRelEdge_map (fun g : relInternalHom X.obj Y.obj ↦ g z) (ULift.up ε) f₁ f₂
    exact hcomp ▸ (mem_relInternalHom_edges_iff X.obj Y.obj _).1 he z
  have hdx (z : X) :
      @dist (hornModelToOneBoundedMet Y) _ (f₁ z) (f₂ z) ≤ (ε.1 : ℝ) :=
    (mem_edges_metricEdge_iff_dist_le Y ε (f₁ z) (f₂ z)).1 (hx z)
  let p₁ : openHalfBallMet Y := (mapFn f₁) p
  let p₂ : openHalfBallMet Y := (mapFn f₂) p
  have hmem :
      metricEdge ε p₁ p₂ ∈
        (hornModelMetricEquivOneBoundedMet.inverse.obj (openHalfBallMet Y)).obj.edges := by
    refine (mem_binRelEdges (X := openHalfBallMet Y) _ (ULift.up ε) p₁ p₂).2 ?_
    rw [openHalfBallMet_dist]
    exact max_le (hdx p.1.1) (hdx p.1.2)
  exact hmem

private lemma filteredMetric_lift_pair {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) {c : Cocone D} (hc : IsColimit c)
    (p : openHalfBallMet c.pt) :
    ∃ (k : J) (a b : D.obj k),
      (c.ι.app k).hom a = p.1.1 ∧ (c.ι.app k).hom b = p.1.2 ∧
        hornModelDist (D.obj k) a b < 1 / 2 := by
  obtain ⟨j₁, a₁, ha₁⟩ :=
    hornModel_jointly_surjective_of_isColimit metricHornTheory.{u} hc p.1.1
  obtain ⟨j₂, a₂, ha₂⟩ :=
    hornModel_jointly_surjective_of_isColimit metricHornTheory.{u} hc p.1.2
  let j₀ := IsFiltered.max j₁ j₂
  let u₁ := IsFiltered.leftToMax j₁ j₂
  let u₂ := IsFiltered.rightToMax j₁ j₂
  let a₀ : D.obj j₀ := (D.map u₁).hom a₁
  let b₀ : D.obj j₀ := (D.map u₂).hom a₂
  have ha₀ : (c.ι.app j₀).hom a₀ = p.1.1 :=
    (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w u₁)) a₁).trans ha₁
  have hb₀ : (c.ι.app j₀).hom b₀ = p.1.2 :=
    (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w u₂)) a₂).trans ha₂
  have hpre : filteredMetricPreDist D ⟨j₀, a₀⟩ ⟨j₀, b₀⟩ < 1 / 2 := by
    rw [dist_filteredMetricColimitCocone D hc j₀ a₀ b₀, ha₀, hb₀]
    exact p.2
  obtain ⟨k₀, w₁, w₂, hlt⟩ := exists_of_filteredMetricPreDist_lt D hpre
  let k := IsFiltered.coeq w₁ w₂
  let q := IsFiltered.coeqHom w₁ w₂
  have hcoeq : w₁ ≫ q = w₂ ≫ q := IsFiltered.coeq_condition w₁ w₂
  let a' : D.obj k := (D.map (w₁ ≫ q)).hom a₀
  let b' : D.obj k := (D.map (w₁ ≫ q)).hom b₀
  have hcomp_a : a' = (D.map q).hom ((D.map w₁).hom a₀) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp w₁ q)) a₀
  have hcomp_b : b' = (D.map q).hom ((D.map w₂).hom b₀) := by
    dsimp only [b']
    rw [hcoeq]
    exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp w₂ q)) b₀
  have hd : hornModelDist (D.obj k) a' b' < 1 / 2 := by
    rw [hcomp_a, hcomp_b]
    exact (metricHom_dist_le (D.map q) _ _).trans_lt hlt
  refine ⟨k, a', b', ?_, ?_, hd⟩
  · exact (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w (w₁ ≫ q))) a₀).trans ha₀
  · exact (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w (w₁ ≫ q))) b₀).trans hb₀

private lemma openHalfBall_cocone_dist_le {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ HornModel metricHornTheory.{u}} {c : Cocone D} (hc : IsColimit c)
    (s : Cocone (D ⋙ openHalfBallFunctor.{u}))
    {k₁ k₂ : J} (a₁ b₁ : D.obj k₁) (h₁ : hornModelDist (D.obj k₁) a₁ b₁ < 1 / 2)
    (a₂ b₂ : D.obj k₂) (h₂ : hornModelDist (D.obj k₂) a₂ b₂ < 1 / 2) :
    hornModelDist s.pt
        ((s.ι.app k₁).hom ⟨(a₁, b₁), h₁⟩) ((s.ι.app k₂).hom ⟨(a₂, b₂), h₂⟩) ≤
      max (hornModelDist c.pt ((c.ι.app k₁).hom a₁) ((c.ι.app k₂).hom a₂))
        (hornModelDist c.pt ((c.ι.app k₁).hom b₁) ((c.ι.app k₂).hom b₂)) := by
  let d₁ := hornModelDist c.pt ((c.ι.app k₁).hom a₁) ((c.ι.app k₂).hom a₂)
  let d₂ := hornModelDist c.pt ((c.ι.app k₁).hom b₁) ((c.ι.app k₂).hom b₂)
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  let j₀ := IsFiltered.max k₁ k₂
  let α₁ := IsFiltered.leftToMax k₁ k₂
  let α₂ := IsFiltered.rightToMax k₁ k₂
  let a₁' : D.obj j₀ := (D.map α₁).hom a₁
  let b₁' : D.obj j₀ := (D.map α₁).hom b₁
  let a₂' : D.obj j₀ := (D.map α₂).hom a₂
  let b₂' : D.obj j₀ := (D.map α₂).hom b₂
  have hca₁ : (c.ι.app j₀).hom a₁' = (c.ι.app k₁).hom a₁ :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w α₁)) a₁
  have hcb₁ : (c.ι.app j₀).hom b₁' = (c.ι.app k₁).hom b₁ :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w α₁)) b₁
  have hca₂ : (c.ι.app j₀).hom a₂' = (c.ι.app k₂).hom a₂ :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w α₂)) a₂
  have hcb₂ : (c.ι.app j₀).hom b₂' = (c.ι.app k₂).hom b₂ :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w α₂)) b₂
  have hpre_a : filteredMetricPreDist D ⟨j₀, a₁'⟩ ⟨j₀, a₂'⟩ < d₁ + η := by
    rw [dist_filteredMetricColimitCocone D hc j₀ a₁' a₂', hca₁, hca₂]
    exact lt_add_of_pos_right d₁ hη
  have hpre_b : filteredMetricPreDist D ⟨j₀, b₁'⟩ ⟨j₀, b₂'⟩ < d₂ + η := by
    rw [dist_filteredMetricColimitCocone D hc j₀ b₁' b₂', hcb₁, hcb₂]
    exact lt_add_of_pos_right d₂ hη
  obtain ⟨m₁, u₁, v₁, hlt₁⟩ := exists_of_filteredMetricPreDist_lt D hpre_a
  obtain ⟨m₂, u₂, v₂, hlt₂⟩ := exists_of_filteredMetricPreDist_lt D hpre_b
  let p₁ := IsFiltered.leftToMax m₁ m₂
  let p₂ := IsFiltered.rightToMax m₁ m₂
  let q₁ := IsFiltered.coeqHom (u₁ ≫ p₁) (u₂ ≫ p₂)
  let m := IsFiltered.coeq (v₁ ≫ p₁ ≫ q₁) (v₂ ≫ p₂ ≫ q₁)
  let q₂ := IsFiltered.coeqHom (v₁ ≫ p₁ ≫ q₁) (v₂ ≫ p₂ ≫ q₁)
  let f₁ : m₁ ⟶ m := p₁ ≫ q₁ ≫ q₂
  let f₂ : m₂ ⟶ m := p₂ ≫ q₁ ≫ q₂
  let β₁ : j₀ ⟶ m := u₁ ≫ f₁
  let β₂ : j₀ ⟶ m := v₁ ≫ f₁
  have hβ₁₂ : β₁ = u₂ ≫ f₂ := by
    have hcoeq := IsFiltered.coeq_condition (u₁ ≫ p₁) (u₂ ≫ p₂)
    dsimp only [β₁, f₁, f₂]
    simpa [Category.assoc] using congrArg (· ≫ q₂) hcoeq
  have hβ₂₂ : β₂ = v₂ ≫ f₂ := by
    have hcoeq := IsFiltered.coeq_condition (v₁ ≫ p₁ ≫ q₁) (v₂ ≫ p₂ ≫ q₁)
    dsimp only [β₂, f₁, f₂]
    simpa [Category.assoc] using hcoeq
  have hcomp {i₁ i₂ i₃ : J} (g₁ : i₁ ⟶ i₂) (g₂ : i₂ ⟶ i₃) (x : D.obj i₁) :
      (D.map (g₁ ≫ g₂)).hom x = (D.map g₂).hom ((D.map g₁).hom x) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp g₁ g₂)) x
  have hda : hornModelDist (D.obj m) ((D.map β₁).hom a₁') ((D.map β₂).hom a₂') < d₁ + η := by
    dsimp only [β₁, β₂]
    rw [hcomp u₁ f₁, hcomp v₁ f₁]
    exact (metricHom_dist_le (D.map f₁) _ _).trans_lt hlt₁
  have hdb : hornModelDist (D.obj m) ((D.map β₁).hom b₁') ((D.map β₂).hom b₂') < d₂ + η := by
    rw [hβ₁₂, hβ₂₂, hcomp u₂ f₂, hcomp v₂ f₂]
    exact (metricHom_dist_le (D.map f₂) _ _).trans_lt hlt₂
  have h1' : hornModelDist (D.obj m)
      ((D.map (α₁ ≫ β₁)).hom a₁) ((D.map (α₁ ≫ β₁)).hom b₁) < 1 / 2 :=
    (metricHom_dist_le (D.map (α₁ ≫ β₁)) a₁ b₁).trans_lt h₁
  have h2' : hornModelDist (D.obj m)
      ((D.map (α₂ ≫ β₂)).hom a₂) ((D.map (α₂ ≫ β₂)).hom b₂) < 1 / 2 :=
    (metricHom_dist_le (D.map (α₂ ≫ β₂)) a₂ b₂).trans_lt h₂
  let z₁ : openHalfBallMet (D.obj m) :=
    ⟨((D.map (α₁ ≫ β₁)).hom a₁, (D.map (α₁ ≫ β₁)).hom b₁), h1'⟩
  let z₂ : openHalfBallMet (D.obj m) :=
    ⟨((D.map (α₂ ≫ β₂)).hom a₂, (D.map (α₂ ≫ β₂)).hom b₂), h2'⟩
  have hfz₁ : (openHalfBallFunctor.map (D.map (α₁ ≫ β₁))).hom ⟨(a₁, b₁), h₁⟩ = z₁ :=
    Subtype.ext rfl
  have hfz₂ : (openHalfBallFunctor.map (D.map (α₂ ≫ β₂))).hom ⟨(a₂, b₂), h₂⟩ = z₂ :=
    Subtype.ext rfl
  have hw₁ : (s.ι.app m).hom z₁ = (s.ι.app k₁).hom ⟨(a₁, b₁), h₁⟩ :=
    hfz₁ ▸ DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w (α₁ ≫ β₁))) ⟨(a₁, b₁), h₁⟩
  have hw₂ : (s.ι.app m).hom z₂ = (s.ι.app k₂).hom ⟨(a₂, b₂), h₂⟩ :=
    hfz₂ ▸ DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w (α₂ ≫ β₂))) ⟨(a₂, b₂), h₂⟩
  have hdz : hornModelDist (openHalfBallFunctor.obj (D.obj m)) z₁ z₂ < max d₁ d₂ + η := by
    have hdm : hornModelDist (openHalfBallFunctor.obj (D.obj m)) z₁ z₂ = dist z₁ z₂ :=
      dist_hornModelToOneBoundedMet (openHalfBallMet (D.obj m)) z₁ z₂
    rw [hdm, openHalfBallMet_dist]
    have ha₁m : (D.map (α₁ ≫ β₁)).hom a₁ = (D.map β₁).hom a₁' := hcomp α₁ β₁ a₁
    have hb₁m : (D.map (α₁ ≫ β₁)).hom b₁ = (D.map β₁).hom b₁' := hcomp α₁ β₁ b₁
    have ha₂m : (D.map (α₂ ≫ β₂)).hom a₂ = (D.map β₂).hom a₂' := hcomp α₂ β₂ a₂
    have hb₂m : (D.map (α₂ ≫ β₂)).hom b₂ = (D.map β₂).hom b₂' := hcomp α₂ β₂ b₂
    dsimp only [z₁, z₂]
    rw [ha₁m, hb₁m, ha₂m, hb₂m]
    exact max_lt (hda.trans_le (add_le_add (le_max_left d₁ d₂) le_rfl))
      (hdb.trans_le (add_le_add (le_max_right d₁ d₂) le_rfl))
  rw [← hw₁, ← hw₂]
  exact (metricHom_dist_le (s.ι.app m) z₁ z₂).trans_lt hdz

/-- `openHalfBallFunctor` is `ℵ₀`-accessible (finitary) on `HornModel metricHornTheory`. -/
theorem isCardinalAccessible_openHalfBallFunctor :
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
    openHalfBallFunctor.{u}.IsCardinalAccessible Cardinal.aleph0.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  let F := openHalfBallFunctor.{u}
  let liftPt (p : F.obj c.pt) := filteredMetric_lift_pair D hc p
  exact
    { desc s :=
        let descFun : (F.obj c.pt).obj.carrier → s.pt.obj.carrier := fun p ↦
          let k := (liftPt p).choose
          let a := (liftPt p).choose_spec.choose
          let b := (liftPt p).choose_spec.choose_spec.choose
          let hab := (liftPt p).choose_spec.choose_spec.choose_spec.2.2
          (s.ι.app k).hom ⟨(a, b), hab⟩
        ObjectProperty.homMk ⟨descFun, fun e he ↦ by
          obtain ⟨⟨ε⟩, p, q, rfl⟩ := exists_binRelEdge e
          let p' : openHalfBallMet c.pt := p
          let q' : openHalfBallMet c.pt := q
          have hmap : (metricEdge ε p' q').map descFun =
              metricEdge ε (descFun p') (descFun q') :=
            binRelEdge_map descFun (ULift.up ε) p' q'
          change (metricEdge ε p' q').map descFun ∈ s.pt.obj.edges
          rw [hmap]
          refine (models_metricEdge_iff_dist_le s.pt ε _ _).2 ?_
          have hpq : dist p' q' ≤ (ε.1 : ℝ) := by
            have hdm : hornModelDist (F.obj c.pt) p' q' = dist p' q' :=
              dist_hornModelToOneBoundedMet (openHalfBallMet c.pt) p' q'
            rw [← hdm]
            exact (mem_edges_metricEdge_iff_dist_le (F.obj c.pt) ε p' q').1 he
          let kp := (liftPt p').choose
          let ap := (liftPt p').choose_spec.choose
          let bp := (liftPt p').choose_spec.choose_spec.choose
          have hp1 : (c.ι.app kp).hom ap = p'.1.1 :=
            (liftPt p').choose_spec.choose_spec.choose_spec.1
          have hp2 : (c.ι.app kp).hom bp = p'.1.2 :=
            (liftPt p').choose_spec.choose_spec.choose_spec.2.1
          have hpa := (liftPt p').choose_spec.choose_spec.choose_spec.2.2
          let kq := (liftPt q').choose
          let aq := (liftPt q').choose_spec.choose
          let bq := (liftPt q').choose_spec.choose_spec.choose
          have hq1 : (c.ι.app kq).hom aq = q'.1.1 :=
            (liftPt q').choose_spec.choose_spec.choose_spec.1
          have hq2 : (c.ι.app kq).hom bq = q'.1.2 :=
            (liftPt q').choose_spec.choose_spec.choose_spec.2.1
          have hqa := (liftPt q').choose_spec.choose_spec.choose_spec.2.2
          have hbd := openHalfBall_cocone_dist_le hc s ap bp hpa aq bq hqa
          rw [hp1, hp2, hq1, hq2] at hbd
          exact hbd.trans hpq⟩
      fac s j := by
        ext1; refine RelStr.hom_ext fun x ↦ ?_
        let p : (F.obj c.pt).obj.carrier := (F.map (c.ι.app j)).hom x
        let k := (liftPt p).choose
        let a := (liftPt p).choose_spec.choose
        let b := (liftPt p).choose_spec.choose_spec.choose
        have hp1 : (c.ι.app k).hom a = (c.ι.app j).hom x.1.1 :=
          (liftPt p).choose_spec.choose_spec.choose_spec.1
        have hp2 : (c.ι.app k).hom b = (c.ι.app j).hom x.1.2 :=
          (liftPt p).choose_spec.choose_spec.choose_spec.2.1
        have hab := (liftPt p).choose_spec.choose_spec.choose_spec.2.2
        have hbd := openHalfBall_cocone_dist_le hc s a b hab x.1.1 x.1.2 x.2
        rw [hp1, hp2, hornModelDist_self, hornModelDist_self, max_self] at hbd
        exact hornModelDist_eq_zero s.pt (le_antisymm hbd (hornModelDist_nonneg s.pt _ _))
      uniq s m hm := by
        ext1; refine RelStr.hom_ext fun p ↦ ?_
        let k := (liftPt p).choose
        let a := (liftPt p).choose_spec.choose
        let b := (liftPt p).choose_spec.choose_spec.choose
        have ha : (c.ι.app k).hom a = (p : openHalfBallMet c.pt).1.1 :=
          (liftPt p).choose_spec.choose_spec.choose_spec.1
        have hb : (c.ι.app k).hom b = (p : openHalfBallMet c.pt).1.2 :=
          (liftPt p).choose_spec.choose_spec.choose_spec.2.1
        have hab := (liftPt p).choose_spec.choose_spec.choose_spec.2.2
        have hp_eq : (F.map (c.ι.app k)).hom ⟨(a, b), hab⟩ = p :=
          Subtype.ext (Prod.ext ha hb)
        change m.hom p = (s.ι.app k).hom ⟨(a, b), hab⟩
        rw [← hp_eq]
        exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hm k)) ⟨(a, b), hab⟩ }

/-- `IsCardinalAccessible` instance for `openHalfBallFunctor`. -/
noncomputable instance instIsCardinalAccessibleOpenHalfBallFunctor :
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
    openHalfBallFunctor.{u}.IsCardinalAccessible Cardinal.aleph0.{u} :=
  isCardinalAccessible_openHalfBallFunctor

noncomputable instance instHasInitialOpenHalfBallFreeAlg (X : HornModel metricHornTheory.{u}) :
    HasInitial (Endofunctor.Algebra
      (Endofunctor.freeAlgEndofunctor openHalfBallFunctor.{u} X)) :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  Endofunctor.hasInitial_algebra_of_isCardinalAccessible
    (Endofunctor.freeAlgEndofunctor openHalfBallFunctor.{u} X) Cardinal.aleph0.{u}

/-- The finitary (`ℵ₀`-accessible) free monad on `HornModel metricHornTheory` generated by the
single binary operation `openHalfBallFunctor` of type `{(x, y) ∈ A² | d(x, y) < 1 / 2} → A`. -/
@[expose] noncomputable def openHalfBallFreeMonad : Monad (HornModel metricHornTheory.{u}) :=
  Endofunctor.freeMonad openHalfBallFunctor.{u}

/-- `openHalfBallFreeMonad` is `ℵ₀`-accessible (finitary). -/
theorem isCardinalAccessible_openHalfBallFreeMonad :
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
    (openHalfBallFreeMonad.{u} :
      HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u}).IsCardinalAccessible
        Cardinal.aleph0.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  exact PaperLib.CategoryTheory.Endofunctor.Algebra.isCardinalAccessible_freeMonad
    openHalfBallFunctor.{u} Cardinal.aleph0.{u}

end OpenHalfBall

/-! ### 3. Impossibility of Any Discrete-Arity Presentation of `openHalfBallFreeMonad` -/

section Separation

/-- Two-point discrete `1`-bounded metric space `D_2 = {0, 1}` with `d(0, 1) = 1`. -/
@[expose] noncomputable def metricD2 : HornModel metricHornTheory.{u} :=
  hornModelMetricEquivOneBoundedMet.inverse.obj
    (twoPointOneBoundedMet.{u} 1 zero_lt_one le_rfl)

/-- Two-point `1`-bounded metric space `X_{1/3} = {0, 1}` with `d(0, 1) = 1 / 3`. -/
@[expose] noncomputable def metricX3 : HornModel metricHornTheory.{u} :=
  hornModelMetricEquivOneBoundedMet.inverse.obj
    (twoPointOneBoundedMet.{u} (1 / 3 : ℝ) (by norm_num) (by norm_num))

/-- Identity-carrier morphism `metricD2ToX3 : metricD2 ⟶ metricX3` in
`HornModel metricHornTheory`. -/
@[expose] noncomputable def metricD2ToX3 : metricD2.{u} ⟶ metricX3.{u} :=
  hornModelMetricEquivOneBoundedMet.inverse.map
    ⟨_root_.id, fun x y ↦ by
      change (if x.down = y.down then (0 : ℝ) else 1 / 3) ≤
        if x.down = y.down then 0 else 1
      split_ifs <;> norm_num⟩

private lemma metricD2ToX3_apply (x : ULift.{u} Bool) : metricD2ToX3.{u}.hom x = x := rfl

/-- Any relational algebraic theory `Th` whose operation arities are discrete (`d(x, y) = 1` for
`x ≠ y`) induces a free-algebra monad `freeVarietyMonad Th` that maps `metricD2ToX3`
surjectively. -/
theorem surjective_freeVarietyMonad_of_discrete_arity {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (Th : RelAlgTheory metricHornTheory.{u} κ)
    (hdisc : ∀ (σ : Th.signature.Op) (x y : hornModelToOneBoundedMet (Th.signature.arity σ)),
      x ≠ y → dist x y = 1) :
    Function.Surjective ((freeVarietyMonad Th).map metricD2ToX3.{u}).hom := by
  let S₀ := Th.signature
  let adj := Variety.freeAdj Th
  let V₂ := (Variety.free Th).obj metricD2.{u}
  let V₃ := (Variety.free Th).obj metricX3.{u}
  let Tf : V₂ ⟶ V₃ := (Variety.free Th).map metricD2ToX3.{u}
  let E : Set V₃.obj := Set.range Tf.hom
  have hclosed : ∀ (σ : S₀.Op) (g : (S₀.arity σ).obj ⟶ V₃.obj.carrier.obj),
      (∀ i, g i ∈ E) → (V₃.obj.interp σ).hom g ∈ E := fun σ g hg ↦ by
    let bFn : (S₀.arity σ) → V₂.obj := fun i ↦ (hg i).choose
    have hb_eq (i : S₀.arity σ) : Tf.hom (bFn i) = g i := (hg i).choose_spec
    let bHom : (S₀.arity σ).obj ⟶ V₂.obj.carrier.obj :=
      ⟨bFn, fun e he ↦ by
        obtain ⟨⟨ε⟩, x, y, rfl⟩ := exists_binRelEdge e
        change (metricEdge ε x y).map bFn ∈ V₂.obj.carrier.obj.edges
        rw [binRelEdge_map]
        refine (mem_edges_metricEdge_iff_dist_le V₂.obj.carrier ε _ _).2 ?_
        by_cases hxy : x = y
        · subst hxy; exact (dist_self _).le.trans (Rat.cast_nonneg.2 ε.2.1)
        · have hx_dist : @dist (hornModelToOneBoundedMet (S₀.arity σ)) _ x y ≤ (ε.1 : ℝ) :=
            (mem_edges_metricEdge_iff_dist_le (S₀.arity σ) ε x y).1 he
          rw [hdisc σ x y hxy] at hx_dist
          exact ((hornModelToOneBoundedMet V₂.obj.carrier).dist_le_one _ _).trans hx_dist⟩
    have hg_eq : bHom ≫ Tf.hom.hom.hom = g := RelStr.hom_ext fun i ↦ hb_eq i
    refine ⟨(V₂.obj.interp σ).hom bHom, ?_⟩
    exact (Tf.hom.comm_apply σ bHom).trans (congrArg (V₃.obj.interp σ).hom hg_eq)
  let A_sub := V₃.obj.inducedSubalgebra E hclosed
  let ι_alg := V₃.obj.inducedSubalgebraHom E hclosed
  have hT_sub : Th.IsModel A_sub :=
    V₃.property.of_isSubalgebra (V₃.obj.isSubalgebra_inducedSubalgebraHom E hclosed)
  let V_sub : Variety Th := ⟨A_sub, hT_sub⟩
  let ι_V : V_sub ⟶ V₃ := ObjectProperty.homMk ι_alg
  have hbase (x : metricX3.{u}) : (adj.unit.app metricX3.{u}).hom x ∈ E := by
    let x₂ : metricD2.{u} := x
    have hx₂ : metricD2ToX3.{u}.hom x₂ = x := rfl
    have hnat := DFunLike.congr_fun
      (congrArg InducedCategory.Hom.hom (adj.unit.naturality metricD2ToX3.{u})) x₂
    change (adj.unit.app metricX3.{u}).hom (metricD2ToX3.{u}.hom x₂) =
        Tf.hom ((adj.unit.app metricD2.{u}).hom x₂) at hnat
    rw [hx₂] at hnat
    exact ⟨(adj.unit.app metricD2.{u}).hom x₂, hnat.symm⟩
  let η₀ : metricX3.{u} ⟶ (Variety.forget Th).obj V_sub := ObjectProperty.homMk
    ⟨fun x ↦ ⟨(adj.unit.app metricX3.{u}).hom x, hbase x⟩,
      fun _ he ↦ (adj.unit.app metricX3.{u}).hom.map_edges he⟩
  have hη₀ : η₀ ≫ (Variety.forget Th).map ι_V = adj.unit.app metricX3.{u} := by
    ext1; ext x; rfl
  let s : V₃ ⟶ V_sub := (adj.homEquiv metricX3.{u} V_sub).symm η₀
  have hs_id : s ≫ ι_V = 𝟙 V₃ := (adj.homEquiv metricX3.{u} V₃).injective (by
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, hη₀,
      Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact (Category.comp_id (adj.unit.app metricX3.{u})).symm)
  intro z
  have hz : (s.hom z).1 = z :=
    DFunLike.congr_fun (congrArg (fun k : V₃ ⟶ V₃ ↦ k.hom) hs_id) z
  obtain ⟨w, hw⟩ := (s.hom z).2
  exact ⟨w, hw.trans hz⟩

/-- Three-point `1`-bounded metric space `B₀ = {0, 1, 2}` with uniform distance `1 / 3` between
distinct points. -/
@[expose] noncomputable def threePointThirdMet : OneBoundedMet.{u} where
  carrier := ULift.{u} (Fin 3)
  instMetricSpace :=
    { dist := fun a b ↦ if a = b then 0 else 1 / 3
      dist_self := fun _ ↦ by simp
      dist_comm := fun a b ↦ by by_cases h : a = b <;> simp [h, eq_comm]
      dist_triangle := fun a b c ↦ by
        by_cases hac : a = c
        · subst hac; simp; split_ifs <;> norm_num
        · by_cases hab : a = b
          · subst hab; simp [hac]
          · by_cases hbc : b = c
            · subst hbc; simp [hac]
            · simp [hac, hab, hbc]
      edist := fun a b ↦ ENNReal.ofReal (if a = b then 0 else 1 / 3)
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {a b} h ↦ by
        by_contra hne
        simp only [hne, ↓reduceIte] at h
        norm_num at h }
  dist_le_one a b := by
    change (if a = b then (0 : ℝ) else 1 / 3) ≤ 1
    split_ifs <;> norm_num

private lemma dist_threePointThirdMet_of_ne {a b : ULift.{u} (Fin 3)} (h : a ≠ b) :
    @dist threePointThirdMet.{u} _ a b = 1 / 3 := by
  change (if a = b then (0 : ℝ) else 1 / 3) = 1 / 3
  simp [h]

private lemma dist_threePointThirdMet_le (a b : ULift.{u} (Fin 3)) :
    @dist threePointThirdMet.{u} _ a b ≤ 1 / 3 := by
  change (if a = b then (0 : ℝ) else 1 / 3) ≤ 1 / 3
  split_ifs <;> norm_num

private noncomputable def threePointAlg :
    Endofunctor.Algebra openHalfBallFunctor.{u} := by
  classical
  let strFun : openHalfBallMet (hornModelMetricEquivOneBoundedMet.inverse.obj
      threePointThirdMet.{u}) → threePointThirdMet.{u} :=
    fun p ↦ if p.1.1 = p.1.2 then p.1.1 else ⟨2⟩
  let strHom : openHalfBallMet (hornModelMetricEquivOneBoundedMet.inverse.obj
      threePointThirdMet.{u}) ⟶ threePointThirdMet.{u} :=
    ⟨strFun, fun p q ↦ by
      by_cases hpq : strFun p = strFun q
      · rw [hpq, dist_self]; exact dist_nonneg
      · have hpq_ne : p ≠ q := fun h ↦ hpq (congrArg strFun h)
        have hcomp : p.1.1 ≠ q.1.1 ∨ p.1.2 ≠ q.1.2 := by
          by_contra h; push Not at h
          exact hpq_ne (Subtype.ext (Prod.ext h.1 h.2))
        have hd_lhs : dist (strFun p) (strFun q) = 1 / 3 :=
          dist_threePointThirdMet_of_ne hpq
        have hdm1 : @dist (hornModelToOneBoundedMet (hornModelMetricEquivOneBoundedMet.inverse.obj
            threePointThirdMet.{u})) _ p.1.1 q.1.1 =
            @dist threePointThirdMet.{u} _ p.1.1 q.1.1 :=
          dist_hornModelToOneBoundedMet threePointThirdMet.{u} p.1.1 q.1.1
        have hdm2 : @dist (hornModelToOneBoundedMet (hornModelMetricEquivOneBoundedMet.inverse.obj
            threePointThirdMet.{u})) _ p.1.2 q.1.2 =
            @dist threePointThirdMet.{u} _ p.1.2 q.1.2 :=
          dist_hornModelToOneBoundedMet threePointThirdMet.{u} p.1.2 q.1.2
        have hd_rhs : dist p q = 1 / 3 := by
          rw [openHalfBallMet_dist, hdm1, hdm2]
          rcases hcomp with h1 | h2
          · have h1' : @dist threePointThirdMet.{u} _ p.1.1 q.1.1 = 1 / 3 :=
              dist_threePointThirdMet_of_ne h1
            have h2' : @dist threePointThirdMet.{u} _ p.1.2 q.1.2 ≤ 1 / 3 :=
              dist_threePointThirdMet_le p.1.2 q.1.2
            rw [h1']; exact max_eq_left h2'
          · have h2' : @dist threePointThirdMet.{u} _ p.1.2 q.1.2 = 1 / 3 :=
              dist_threePointThirdMet_of_ne h2
            have h1' : @dist threePointThirdMet.{u} _ p.1.1 q.1.1 ≤ 1 / 3 :=
              dist_threePointThirdMet_le p.1.1 q.1.1
            rw [h2']; exact max_eq_right h1'
        linarith⟩
  exact ⟨hornModelMetricEquivOneBoundedMet.inverse.obj threePointThirdMet.{u},
    hornModelMetricEquivOneBoundedMet.inverse.map strHom⟩

private lemma dist_metricD2_lt_half_eq {x y : metricD2.{u}}
    (h : @dist (hornModelToOneBoundedMet metricD2.{u}) _ x y < 1 / 2) : x = y := by
  have hd : @dist (hornModelToOneBoundedMet metricD2.{u}) _ x y =
      if x.down = y.down then (0 : ℝ) else 1 :=
    dist_hornModelToOneBoundedMet (twoPointOneBoundedMet.{u} 1 zero_lt_one le_rfl) x y
  by_cases hxy : x.down = y.down
  · exact ULift.ext hxy
  · rw [hd, ite_eq_right hxy] at h; linarith

private noncomputable def d2Alg : Endofunctor.Algebra openHalfBallFunctor.{u} :=
  { a := metricD2.{u}
    str := ObjectProperty.homMk
      ⟨fun p ↦ p.1.1, fun e he ↦ by
        obtain ⟨⟨ε⟩, p, q, rfl⟩ := exists_binRelEdge e
        let p' : openHalfBallMet metricD2.{u} := p
        let q' : openHalfBallMet metricD2.{u} := q
        change (metricEdge ε p' q').map (fun x : openHalfBallMet metricD2.{u} ↦ x.1.1) ∈
          metricD2.{u}.obj.edges
        rw [binRelEdge_map]
        have hpq : dist p' q' ≤ (ε.1 : ℝ) :=
          (mem_binRelEdges (X := openHalfBallMet metricD2.{u}) _ (ULift.up ε) p' q').1 he
        rw [openHalfBallMet_dist] at hpq
        exact (mem_edges_metricEdge_iff_dist_le metricD2.{u} ε p'.1.1 q'.1.1).2
          ((le_max_left _ _).trans hpq)⟩ }

/-- **Section 5, final Remark (negative separation)**: `openHalfBallFreeMonad` does NOT map
`metricD2ToX3 : metricD2 ⟶ metricX3` surjectively. -/
theorem not_surjective_openHalfBallFreeMonad_map_metricD2ToX3 :
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
    ¬ Function.Surjective ((openHalfBallFreeMonad.{u}.map metricD2ToX3.{u}).hom) := by
  classical
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  intro _ hsurj
  let F := openHalfBallFunctor.{u}
  let L := Endofunctor.freeAlgFunctor F
  let U := Endofunctor.Algebra.forget F
  let adj := Endofunctor.freeAlgAdjunction F
  let B₀ := threePointAlg.{u}
  let ι₀ : metricX3.{u} ⟶ U.obj B₀ := hornModelMetricEquivOneBoundedMet.inverse.map
    ⟨fun b ↦ if b.down then ⟨1⟩ else ⟨0⟩, fun x y ↦ by
      change @dist threePointThirdMet.{u} _ (if x.down then ⟨1⟩ else ⟨0⟩)
          (if y.down then ⟨1⟩ else ⟨0⟩) ≤
        @dist (twoPointOneBoundedMet.{u} (1 / 3 : ℝ) (by norm_num) (by norm_num)) _ x y
      rcases x with ⟨false | true⟩ <;> rcases y with ⟨false | true⟩
      · exact (dist_self _).le.trans dist_nonneg
      · refine (dist_threePointThirdMet_le _ _).trans ?_
        change (1 / 3 : ℝ) ≤ if (false = true) then 0 else 1 / 3; simp
      · refine (dist_threePointThirdMet_le _ _).trans ?_
        change (1 / 3 : ℝ) ≤ if (true = false) then 0 else 1 / 3; simp
      · exact (dist_self _).le.trans dist_nonneg⟩
  let q : L.obj metricX3.{u} ⟶ B₀ := (adj.homEquiv metricX3.{u} B₀).symm ι₀
  have hq_unit : adj.unit.app metricX3.{u} ≫ U.map q = ι₀ :=
    (adj.homEquiv metricX3.{u} B₀).apply_symm_apply ι₀
  have hq0 : q.f.hom ((openHalfBallFreeMonad.{u}.η.app metricX3.{u}).hom ⟨false⟩) =
      (⟨0⟩ : ULift.{u} (Fin 3)) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hq_unit) ⟨false⟩
  have hq1 : q.f.hom ((openHalfBallFreeMonad.{u}.η.app metricX3.{u}).hom ⟨true⟩) =
      (⟨1⟩ : ULift.{u} (Fin 3)) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hq_unit) ⟨true⟩
  have hdist_X3 :
      @dist (hornModelToOneBoundedMet (openHalfBallFreeMonad.{u}.obj metricX3.{u})) _
        ((openHalfBallFreeMonad.{u}.η.app metricX3.{u}).hom ⟨false⟩)
        ((openHalfBallFreeMonad.{u}.η.app metricX3.{u}).hom ⟨true⟩) < 1 / 2 := by
    have hle := nonExpansiveHom_of_hom_dist_le (openHalfBallFreeMonad.{u}.η.app metricX3.{u})
      (⟨false⟩ : ULift.{u} Bool) ⟨true⟩
    have hx3 : @dist (hornModelToOneBoundedMet metricX3.{u}) _
        (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ = 1 / 3 := by
      refine (dist_hornModelToOneBoundedMet
        (twoPointOneBoundedMet.{u} (1 / 3 : ℝ) (by norm_num) (by norm_num))
        ⟨false⟩ ⟨true⟩).trans ?_
      change (if false = true then (0 : ℝ) else 1 / 3) = 1 / 3; simp
    linarith
  let pairX3 : F.obj (L.obj metricX3.{u}).a :=
    ⟨((openHalfBallFreeMonad.{u}.η.app metricX3.{u}).hom ⟨false⟩,
      (openHalfBallFreeMonad.{u}.η.app metricX3.{u}).hom ⟨true⟩), hdist_X3⟩
  let target : openHalfBallFreeMonad.{u}.obj metricX3.{u} := (L.obj metricX3.{u}).str.hom pairX3
  have hq_target : q.f.hom target = (⟨2⟩ : ULift.{u} (Fin 3)) := by
    have hcomm := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom q.h) pairX3
    have hfp1 : ((F.map q.f).hom pairX3).1.1 = (⟨0⟩ : ULift.{u} (Fin 3)) := hq0
    have hfp2 : ((F.map q.f).hom pairX3).1.2 = (⟨1⟩ : ULift.{u} (Fin 3)) := hq1
    change B₀.str.hom ((F.map q.f).hom pairX3) = q.f.hom target at hcomm
    rw [← hcomm]
    change (if ((F.map q.f).hom pairX3).1.1 = ((F.map q.f).hom pairX3).1.2 then _ else ⟨2⟩) =
      (⟨2⟩ : ULift.{u} (Fin 3))
    have hne : ((F.map q.f).hom pairX3).1.1 ≠ ((F.map q.f).hom pairX3).1.2 := by
      rw [hfp1, hfp2]
      exact fun h ↦ absurd (congrArg (fun v : ULift.{u} (Fin 3) ↦ v.down.val) h) (by norm_num)
    simp only [hne, ↓reduceIte]
  let r : L.obj metricD2.{u} ⟶ d2Alg.{u} := (adj.homEquiv metricD2.{u} d2Alg.{u}).symm (𝟙 _)
  have hr_unit : adj.unit.app metricD2.{u} ≫ U.map r = 𝟙 metricD2.{u} :=
    (adj.homEquiv metricD2.{u} d2Alg.{u}).apply_symm_apply (𝟙 metricD2.{u})
  let ψHom : L.obj metricD2.{u} ⟶ B₀ := L.map metricD2ToX3.{u} ≫ q
  let ψ : (openHalfBallFreeMonad.{u}.obj metricD2.{u}).obj.carrier → B₀.a.obj.carrier := ψHom.f.hom
  let E : Set (openHalfBallFreeMonad.{u}.obj metricD2.{u}) :=
    {z | ψ z = if (r.f.hom z).down then (⟨1⟩ : ULift.{u} (Fin 3)) else ⟨0⟩}
  have hbase (x : metricD2.{u}) : (openHalfBallFreeMonad.{u}.η.app metricD2.{u}).hom x ∈ E := by
    have hr_x : r.f.hom ((openHalfBallFreeMonad.{u}.η.app metricD2.{u}).hom x) = x :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hr_unit) x
    have hnat : ((L.map metricD2ToX3.{u}).f.hom ((adj.unit.app metricD2.{u}).hom x)) =
        (adj.unit.app metricX3.{u}).hom x := by
      have h := DFunLike.congr_fun
        (congrArg InducedCategory.Hom.hom (adj.unit.naturality metricD2ToX3.{u})).symm x
      change (U.map (L.map metricD2ToX3.{u})).hom ((adj.unit.app metricD2.{u}).hom x) =
        (adj.unit.app metricX3.{u}).hom (metricD2ToX3.{u}.hom x) at h
      have hx_eq : metricD2ToX3.{u}.hom x = x := rfl
      rwa [hx_eq] at h
    have hψ_x : ψ ((openHalfBallFreeMonad.{u}.η.app metricD2.{u}).hom x) =
        if x.down then (⟨1⟩ : ULift.{u} (Fin 3)) else ⟨0⟩ := by
      change q.f.hom ((L.map metricD2ToX3.{u}).f.hom ((adj.unit.app metricD2.{u}).hom x)) = _
      rw [hnat]
      exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hq_unit) x
    change ψ ((openHalfBallFreeMonad.{u}.η.app metricD2.{u}).hom x) = _
    rw [hr_x, hψ_x]
  have hclosed (p : F.obj (L.obj metricD2.{u}).a)
      (hp1 : p.1.1 ∈ E) (hp2 : p.1.2 ∈ E) : (L.obj metricD2.{u}).str.hom p ∈ E := by
    have hr_eq : r.f.hom p.1.1 = r.f.hom p.1.2 := by
      have hd := (nonExpansiveHom_of_hom_dist_le r.f p.1.1 p.1.2).trans_lt p.2
      exact dist_metricD2_lt_half_eq hd
    have hψ_eq : ψ p.1.1 = ψ p.1.2 := by
      change ψ p.1.1 = _ at hp1
      change ψ p.1.2 = _ at hp2
      rw [hp1, hp2, hr_eq]
    have hr_str : r.f.hom ((L.obj metricD2.{u}).str.hom p) = r.f.hom p.1.1 := by
      have hr_comm := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom r.h) p
      change d2Alg.{u}.str.hom ((F.map r.f).hom p) = r.f.hom ((L.obj metricD2.{u}).str.hom p)
        at hr_comm
      exact hr_comm.symm
    have hψ_str : ψ ((L.obj metricD2.{u}).str.hom p) = ψ p.1.1 := by
      have hψ_comm := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom ψHom.h) p
      change B₀.str.hom ((F.map ψHom.f).hom p) = ψ ((L.obj metricD2.{u}).str.hom p) at hψ_comm
      rw [← hψ_comm]
      change (if ψ p.1.1 = ψ p.1.2 then ψ p.1.1 else ⟨2⟩) = ψ p.1.1
      simp only [hψ_eq, ↓reduceIte]
    change ψ ((L.obj metricD2.{u}).str.hom p) =
      if (r.f.hom ((L.obj metricD2.{u}).str.hom p)).down then ⟨1⟩ else ⟨0⟩
    rw [hψ_str, hr_str]
    exact hp1
  let FX2 := L.obj metricD2.{u}
  let E_model : HornModel metricHornTheory.{u} :=
    ⟨FX2.a.obj.induced E Subtype.val, FX2.a.property.induced Subtype.val_injective⟩
  let ι_E : E_model ⟶ FX2.a := ObjectProperty.homMk (FX2.a.obj.inducedHom E Subtype.val)
  let subStr : F.obj E_model ⟶ E_model := ObjectProperty.homMk
    ⟨fun p ↦ ⟨FX2.str.hom ((F.map ι_E).hom p), hclosed _ (p.1.1).2 (p.1.2).2⟩,
      fun {e} he ↦ ((F.map ι_E ≫ FX2.str).hom.map_edges he)⟩
  let Sub_alg : Endofunctor.Algebra F := { a := E_model, str := subStr }
  let ι_alg : Sub_alg ⟶ FX2 := { f := ι_E, h := rfl }
  let η₀ : metricD2.{u} ⟶ U.obj Sub_alg := ObjectProperty.homMk
    ⟨fun x ↦ ⟨(openHalfBallFreeMonad.{u}.η.app metricD2.{u}).hom x, hbase x⟩,
      fun _ he ↦ (openHalfBallFreeMonad.{u}.η.app metricD2.{u}).hom.map_edges he⟩
  let s : FX2 ⟶ Sub_alg := (adj.homEquiv metricD2.{u} Sub_alg).symm η₀
  have hs_id : s ≫ ι_alg = 𝟙 FX2 := (adj.homEquiv metricD2.{u} FX2).injective (by
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    ext1; ext x; rfl)
  obtain ⟨z, hz⟩ := hsurj target
  have hz_mem : z ∈ E := by
    have hzs : (s.f.hom z).1 = z :=
      DFunLike.congr_fun (congrArg (fun k : FX2 ⟶ FX2 ↦ k.f.hom) hs_id) z
    exact hzs ▸ (s.f.hom z).2
  have hq_eq : ψ z = q.f.hom target := by
    change q.f.hom ((openHalfBallFreeMonad.{u}.map metricD2ToX3.{u}).hom z) = q.f.hom target
    rw [hz]
  change ψ z = if (r.f.hom z).down then (⟨1⟩ : ULift.{u} (Fin 3)) else ⟨0⟩ at hz_mem
  rw [hq_eq, hq_target] at hz_mem
  cases h : (r.f.hom z).down
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hz_mem
    exact absurd (congrArg (fun v : ULift.{u} (Fin 3) ↦ v.down.val) hz_mem) (by norm_num)
  · simp only [h, ↓reduceIte] at hz_mem
    exact absurd (congrArg (fun v : ULift.{u} (Fin 3) ↦ v.down.val) hz_mem) (by norm_num)

/-- **Section 5, final Remark (functor-iso separation)**: for any regular cardinal `κ` and any
relational algebraic theory `Th : RelAlgTheory metricHornTheory κ` whose operation arities are
internally `ℵ₀`-presentable (i.e. discrete), the underlying endofunctor of `freeVarietyMonad Th`
is never naturally isomorphic to `openHalfBallFreeMonad`. -/
theorem not_functorIso_freeVarietyMonad_openHalfBallFreeMonad {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (Th : RelAlgTheory metricHornTheory.{u} κ)
    (hpres : ∀ σ : Th.signature.Op,
      let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
      IsInternallyPresentable metricHornTheory.{u} Cardinal.aleph0.{u} (Th.signature.arity σ)) :
    IsEmpty ((freeVarietyMonad Th :
        HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u}) ≅
      (openHalfBallFreeMonad.{u} :
        HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u})) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  refine ⟨fun α ↦ ?_⟩
  have hdisc : ∀ (σ : Th.signature.Op) (x y : hornModelToOneBoundedMet (Th.signature.arity σ)),
      x ≠ y → dist x y = 1 := fun σ ↦
    ((isInternallyPresentable_metric_iff_finite_discrete (Th.signature.arity σ)).1
      (hpres σ)).2
  have hsurj_L : Function.Surjective ((freeVarietyMonad Th).map metricD2ToX3.{u}).hom :=
    surjective_freeVarietyMonad_of_discrete_arity Th hdisc
  have hsurj_inv : Function.Surjective (α.hom.app metricX3.{u}).hom := fun y ↦
    ⟨(α.inv.app metricX3.{u}).hom y,
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (α.inv_hom_id_app metricX3.{u})) y⟩
  have hcomp : Function.Surjective
      ((α.hom.app metricD2.{u} ≫ openHalfBallFreeMonad.{u}.map metricD2ToX3.{u}).hom) := by
    have hnat := α.hom.naturality metricD2ToX3.{u}
    change ((freeVarietyMonad Th).map metricD2ToX3.{u} ≫ α.hom.app metricX3.{u}) =
      (α.hom.app metricD2.{u} ≫ openHalfBallFreeMonad.{u}.map metricD2ToX3.{u}) at hnat
    rw [← hnat]
    exact hsurj_inv.comp hsurj_L
  exact not_surjective_openHalfBallFreeMonad_map_metricD2ToX3
    (hcomp.of_comp (f := (openHalfBallFreeMonad.{u}.map metricD2ToX3.{u}).hom)
      (g := (α.hom.app metricD2.{u}).hom))

/-- **Section 5, final Remark (monad-iso separation)**: for any regular cardinal `κ` and any
relational algebraic theory `Th : RelAlgTheory metricHornTheory κ` whose operation arities are
internally `ℵ₀`-presentable (i.e. discrete), `freeVarietyMonad Th` is never isomorphic as a monad
to `openHalfBallFreeMonad`. -/
theorem not_monadIso_freeVarietyMonad_openHalfBallFreeMonad {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (Th : RelAlgTheory metricHornTheory.{u} κ)
    (hpres : ∀ σ : Th.signature.Op,
      let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
      IsInternallyPresentable metricHornTheory.{u} Cardinal.aleph0.{u} (Th.signature.arity σ)) :
    IsEmpty (freeVarietyMonad Th ≅ openHalfBallFreeMonad.{u}) := by
  refine ⟨fun α ↦ ?_⟩
  let β : (freeVarietyMonad Th :
      HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u}) ≅
      (openHalfBallFreeMonad.{u} :
        HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u}) :=
    { hom := α.hom.toNatTrans
      inv := α.inv.toNatTrans
      hom_inv_id := congrArg MonadHom.toNatTrans α.hom_inv_id
      inv_hom_id := congrArg MonadHom.toNatTrans α.inv_hom_id }
  exact (not_functorIso_freeVarietyMonad_openHalfBallFreeMonad Th hpres).false β

/-- **Section 5, final Remark (`ω`-ary corollary)**: no `ℵ₀`-ary relational algebraic theory
`Th : RelAlgTheory metricHornTheory ℵ₀` has `freeVarietyMonad Th ≅ openHalfBallFreeMonad`. -/
theorem not_monadIso_freeVarietyMonad_aleph0_openHalfBallFreeMonad
    (Th : RelAlgTheory metricHornTheory.{u} Cardinal.aleph0.{u}) :
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
    IsEmpty (freeVarietyMonad Th ≅ openHalfBallFreeMonad.{u}) :=
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  not_monadIso_freeVarietyMonad_openHalfBallFreeMonad Th
    fun σ ↦ Th.signature.isInternallyPresentable_arity σ

end Separation

end Papers.arxiv_2107_03880
end

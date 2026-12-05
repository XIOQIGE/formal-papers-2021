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

public import Papers.arxiv_2107_03880.MonoidalClosed

import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Manhattan Product Examples, Enriched Functors, and Internal Local Presentability

Concrete characterizations of the Manhattan tensor product on partially ordered sets and
`1`-bounded metric spaces, enriched functors and monads on `HornModel H`, internal, weak, and
co-weak `κ`-presentability, essential smallness of internally `κ`-presentable objects, and the
implication from external `λ`-presentability to internal `λ`-presentability.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `hornModel_jointly_surjective_of_isColimit`: colimit injections in `HornModel H` are jointly
  surjective on underlying carriers.
- `posetProdModel`, `posetManhattanIsoProdModel`, `posetManhattanIsoProd`,
  `isLimitPosetManhattanCone`, `isTerminalPosetTensorUnit`: in `HornModel posetHornTheory`, the
  Manhattan product and unit coincide with the binary Cartesian product and terminal object.
- `manhattanOneBoundedMet`, `supOneBoundedMet`, `isLimitSupOneBoundedMetCone`,
  `metricManhattanIso`: in `OneBoundedMet` (`HornModel metricHornTheory`), the Manhattan product
  carries `min (dist x₁ x₂ + dist y₁ y₂) 1`, while binary products carry `max`.
- `IsEnrichedFunctor`, `IsEnrichedFunctor.mapInternalHom`, `IsEnrichedMonad`,
  `IsEnrichedMonad.kleisliInternalHom`: enriched functors and monads preserving pointwise internal
  hom edges on `HornModel H`.
- `ihomColimitComparison`, `IsInternallyPresentable`, `isInternallyPresentable`,
  `IsWeaklyPresentable`, `IsCoWeaklyPresentable`,
  `isInternallyPresentable_iff_weakly_and_coWeakly`, `isWeaklyPresentable_iff_forall_exists_hom`,
  `IsWeaklyPresentable.card_lt`, `instEssentiallySmallIsInternallyPresentable`, `presSmallModel`,
  `presInclusion`: internal, weak, and co-weak `κ`-presentability and essential smallness.
- `isCardinalPresentable_relTensorObj`, `isCardinalPresentable_hornTensorObj`,
  `isInternallyPresentable_of_isCardinalPresentable`: closure of `λ`-presentable objects under
  the Manhattan product and internal `λ`-presentability of `λ`-presentable Horn models.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 3 (`sec:relationalstructures`), Subsection 3.1 (`S:presentableobjects`), Section 4
(`sec:algebras`, smallness of `pres_λ` / `pres_κ`), and Appendix A (`sec:app-relationalstructures`):
- `posetManhattanIsoProd`, `isLimitPosetManhattanCone`, `manhattanOneBoundedMet`,
  `metricManhattanIso` ↔ `E:Manhattan`.
- `IsEnrichedFunctor`, `IsEnrichedMonad` ↔ Definition 3.13 (enriched functors).
- `IsInternallyPresentable`, `IsWeaklyPresentable`, `IsCoWeaklyPresentable`,
  `isInternallyPresentable_iff_weakly_and_coWeakly` ↔ Subsection 3.1 (`1038–1085`).
- `isCardinalPresentable_hornTensorObj`, `isInternallyPresentable_of_isCardinalPresentable` ↔
  `prop:internally-pres` and its proof in Appendix A (`2289–2305`).
- `instEssentiallySmallIsInternallyPresentable`, `presSmallModel`, `presInclusion` ↔
  Section 4 (`1239–1246`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

universe u v

/-! ### 1. Carrier Joint Surjectivity of Colimits in `HornModel H` -/

section ColimitSurjectivity
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} (H : HornTheory sig lam)

/-- Morphisms `X ⟶ Y` in `HornModel H` correspond bijectively to `RelStr`-morphisms
`X.obj ⟶ Y.obj`. -/
def hornModelHomEquiv (X Y : HornModel H) : (X ⟶ Y) ≃ (X.obj ⟶ Y.obj) where
  toFun f := f.hom
  invFun g := ObjectProperty.homMk g
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma hornModelHomEquiv_apply {X Y : HornModel H} (f : X ⟶ Y) :
    hornModelHomEquiv H X Y f = f.hom := by rfl

@[simp, grind =]
lemma hornModelHomEquiv_symm_apply {X Y : HornModel H} (g : X.obj ⟶ Y.obj) :
    (hornModelHomEquiv H X Y).symm g = ObjectProperty.homMk g := by rfl

/-- For any small diagram `D : J ⥤ HornModel H` and colimit cocone `c` of `D`, the cocone legs
`(c.ι.app j).hom` are jointly surjective onto the carrier of `c.pt`. -/
theorem hornModel_jointly_surjective_of_isColimit {J : Type u} [SmallCategory J]
    {D : J ⥤ HornModel H} {c : Cocone D} (hc : IsColimit c) (z : c.pt) :
    ∃ (j : J) (x : D.obj j), (c.ι.app j).hom x = z := by
  let c₀ := colimit.cocone (D ⋙ HornModel.incl H)
  let hc₀ := colimit.isColimit (D ⋙ HornModel.incl H)
  have _ := (hornReflectAdjunction H).isLeftAdjoint
  let hcR : IsColimit ((hornReflector H).mapCocone c₀) :=
    isColimitOfPreserves (hornReflector H) hc₀
  let εIso : (D ⋙ HornModel.incl H) ⋙ hornReflector H ≅ D :=
    NatIso.ofComponents (fun j ↦ asIso ((hornReflectAdjunction H).counit.app (D.obj j)))
      fun {j₁ j₂} f ↦ (hornReflectAdjunction H).counit.naturality (D.map f)
  let hcD : IsColimit ((Cocone.precompose εIso.inv).obj ((hornReflector H).mapCocone c₀)) :=
    (IsColimit.precomposeInvEquiv εIso ((hornReflector H).mapCocone c₀)).2 hcR
  let eColim : (hornReflector H).obj c₀.pt ≅ c.pt := hcD.coconePointUniqueUpToIso hc
  obtain ⟨y, hy⟩ := hornReflection_surjective H c₀.pt (eColim.inv.hom z)
  obtain ⟨j, x, hx⟩ :=
    Types.jointly_surjective_of_isColimit (isColimitOfPreserves (RelStr.forget sig) hc₀) y
  let x₀ : D.obj j := x
  refine ⟨j, x₀, ?_⟩
  have hcomp : (εIso.inv.app j ≫ (hornReflector H).map (c₀.ι.app j)) ≫ eColim.hom = c.ι.app j :=
    hcD.comp_coconePointUniqueUpToIso_hom hc j
  have hval := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hcomp) x₀
  have hε : (εIso.inv.app j).hom x₀ = hornReflection H (D.obj j).obj x₀ := by
    apply ((isIso_relStr_iff (((hornReflectAdjunction H).counit.app (D.obj j)).hom)).1
      ((ObjectProperty.isIso_hom_iff ((hornReflectAdjunction H).counit.app (D.obj j))).2
        inferInstance)).2.1
    have hid : (εIso.inv.app j ≫ (hornReflectAdjunction H).counit.app (D.obj j)).hom x₀ = x₀ :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
        (asIso ((hornReflectAdjunction H).counit.app (D.obj j))).inv_hom_id) x₀
    exact hid.trans (hornReflectAdjunction_counit_app_apply H (D.obj j) x₀).symm
  rw [← hval]
  change eColim.hom.hom (((hornReflector H).map (c₀.ι.app j)).hom ((εIso.inv.app j).hom x₀)) = z
  rw [hε]
  change eColim.hom.hom (hornReflection H c₀.pt (c₀.ι.app j x₀)) = z
  have hx' : c₀.ι.app j x₀ = y := hx
  rw [hx', hy]
  exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom eColim.inv_hom_id) z

end ColimitSurjectivity

/-! ### 2. Example 3.12 (`E:Manhattan`): Posets and `1`-Bounded Metric Spaces -/

section ManhattanExamples

/-- Componentwise binary product model of two poset Horn models `X, Y : HornModel posetHornTheory`
on carrier `X × Y`. -/
@[expose]
def posetProdModel (X Y : HornModel posetHornTheory.{u}) : HornModel posetHornTheory.{u} :=
  hornModelPosetEquivPartOrd.inverse.obj
    (@PartOrd.of (X × Y) (@Prod.instPartialOrder X Y
      (HornModel.posetPartialOrder X) (HornModel.posetPartialOrder Y)))

@[simp, grind =]
lemma mem_posetProdModel_edges_iff (X Y : HornModel posetHornTheory.{u}) (p q : X × Y) :
    posetEdge p q ∈ (posetProdModel X Y).obj.edges ↔
      posetEdge p.1 q.1 ∈ X.obj.edges ∧ posetEdge p.2 q.2 ∈ Y.obj.edges := by
  let pOrd : PartialOrder (X × Y) :=
    @Prod.instPartialOrder X Y (HornModel.posetPartialOrder X) (HornModel.posetPartialOrder Y)
  change posetEdge p q ∈ binRelEdges (X := @PartOrd.of (X × Y) pOrd) (fun _ a b ↦ a ≤ b) ↔ _
  rw [mem_binRelEdges]
  rfl

private lemma eq_posetEdge {S : Type*} (e : RelEdge posetRelSignature.{u} S) :
    e = posetEdge (e.args 0) (e.args 1) := by
  rcases e with ⟨⟨⟩, args⟩
  apply RelEdge.mk_eq_mk_iff.2; funext i; fin_cases i <;> rfl

private lemma posetEdge_map {S T : Type*} (g : S → T) (a b : S) :
    (posetEdge a b).map g = posetEdge (g a) (g b) :=
  binRelEdge_map g PUnit.unit a b

private def posetTensorToProdRelHom (X Y : HornModel posetHornTheory.{u}) :
    (X.obj ⊗ Y.obj) ⟶ (posetProdModel X Y).obj :=
  ⟨fun p ↦ p, fun e he ↦ by
    have he' : posetEdge (e.args 0) (e.args 1) ∈ (X.obj ⊗ Y.obj).edges := eq_posetEdge e ▸ he
    let toProd : (X.obj ⊗ Y.obj).carrier → (posetProdModel X Y).obj.carrier := fun p ↦ p
    have hmap : e.map toProd = posetEdge (toProd (e.args 0)) (toProd (e.args 1)) := by
      rw [eq_posetEdge e]; exact posetEdge_map toProd (e.args 0) (e.args 1)
    rw [hmap]
    refine (mem_posetProdModel_edges_iff X Y (e.args 0) (e.args 1)).2 ?_
    rcases (mem_relTensorObj_edges_iff X.obj Y.obj _).1 he' with ⟨⟨x, hx⟩, he₂⟩ | ⟨⟨y, hy⟩, he₁⟩
    · have h0 : (e.args 0).1 = x := hx 0
      have h1 : (e.args 1).1 = x := hx 1
      have he₂' : posetEdge (e.args 0).2 (e.args 1).2 ∈ Y.obj.edges :=
        posetEdge_map (fun p : X.obj ⊗ Y.obj ↦ p.2) (e.args 0) (e.args 1) ▸ he₂
      refine ⟨?_, he₂'⟩
      rw [h0, h1]
      exact (HornModel.posetPartialOrder X).le_refl x
    · have h0 : (e.args 0).2 = y := hy 0
      have h1 : (e.args 1).2 = y := hy 1
      have he₁' : posetEdge (e.args 0).1 (e.args 1).1 ∈ X.obj.edges :=
        posetEdge_map (fun p : X.obj ⊗ Y.obj ↦ p.1) (e.args 0) (e.args 1) ▸ he₁
      refine ⟨he₁', ?_⟩
      rw [h0, h1]
      exact (HornModel.posetPartialOrder Y).le_refl y⟩

/-- In `HornModel posetHornTheory`, the Manhattan tensor product `X ⊗ Y` is canonically isomorphic
to the componentwise product poset `posetProdModel X Y`. -/
noncomputable def posetManhattanIsoProdModel (X Y : HornModel posetHornTheory.{u}) :
    X ⊗ Y ≅ posetProdModel X Y where
  hom := hornReflectLift posetHornTheory.{u} (posetTensorToProdRelHom X Y)
  inv := ObjectProperty.homMk
    ⟨fun p ↦ hornReflection posetHornTheory.{u} (X.obj ⊗ Y.obj) p, fun e he ↦ by
      have he' : posetEdge (e.args 0) (e.args 1) ∈ (posetProdModel X Y).obj.edges :=
        eq_posetEdge e ▸ he
      rcases (mem_posetProdModel_edges_iff X Y (e.args 0) (e.args 1)).1 he' with ⟨hx, hy⟩
      let p₀ : (X.obj ⊗ Y.obj).carrier := e.args 0
      let p_mid : (X.obj ⊗ Y.obj).carrier := (p₀.1, (e.args 1).2)
      let p₁ : (X.obj ⊗ Y.obj).carrier := e.args 1
      have hL : posetEdge p₀ p_mid ∈ (X.obj ⊗ Y.obj).edges :=
        Or.inl ⟨⟨p₀.1, fun i ↦ by fin_cases i <;> rfl⟩,
          (posetEdge_map (fun p : X.obj ⊗ Y.obj ↦ p.2) p₀ p_mid).symm ▸ hy⟩
      have hR : posetEdge p_mid p₁ ∈ (X.obj ⊗ Y.obj).edges :=
        Or.inr ⟨⟨p₁.2, fun i ↦ by fin_cases i <;> rfl⟩,
          (posetEdge_map (fun p : X.obj ⊗ Y.obj ↦ p.1) p_mid p₁).symm ▸ hx⟩
      let q := hornReflection posetHornTheory.{u} (X.obj ⊗ Y.obj)
      have hqL : posetEdge (q p₀) (q p_mid) ∈ (X ⊗ Y).obj.edges :=
        posetEdge_map (⇑q) p₀ p_mid ▸ q.map_edges hL
      have hqR : posetEdge (q p_mid) (q p₁) ∈ (X ⊗ Y).obj.edges :=
        posetEdge_map (⇑q) p_mid p₁ ▸ q.map_edges hR
      have htrans : posetEdge (q p₀) (q p₁) ∈ (X ⊗ Y).obj.edges :=
        (HornModel.posetPartialOrder (X ⊗ Y)).le_trans (q p₀) (q p_mid) (q p₁) hqL hqR
      let qProd : (posetProdModel X Y).obj.carrier → (X ⊗ Y).obj.carrier := fun p ↦ q p
      have hmap : e.map qProd = posetEdge (qProd (e.args 0)) (qProd (e.args 1)) := by
        rw [eq_posetEdge e]; exact posetEdge_map qProd (e.args 0) (e.args 1)
      exact hmap.symm ▸ htrans⟩
  hom_inv_id := by
    ext1; ext r; obtain ⟨p, rfl⟩ := Quotient.exists_rep r; rfl
  inv_hom_id := by ext1; ext p; rfl

/-- Canonical binary product fan for `posetProdModel X Y` in `HornModel posetHornTheory`. -/
@[expose]
def posetProdCone (X Y : HornModel posetHornTheory.{u}) : BinaryFan X Y :=
  BinaryFan.mk
    (ObjectProperty.homMk ⟨fun p : posetProdModel X Y ↦ p.1, fun e he ↦ by
      have he' : posetEdge (e.args 0) (e.args 1) ∈ (posetProdModel X Y).obj.edges :=
        eq_posetEdge e ▸ he
      rw [eq_posetEdge e, posetEdge_map]
      exact ((mem_posetProdModel_edges_iff X Y _ _).1 he').1⟩ : posetProdModel X Y ⟶ X)
    (ObjectProperty.homMk ⟨fun p : posetProdModel X Y ↦ p.2, fun e he ↦ by
      have he' : posetEdge (e.args 0) (e.args 1) ∈ (posetProdModel X Y).obj.edges :=
        eq_posetEdge e ▸ he
      rw [eq_posetEdge e, posetEdge_map]
      exact ((mem_posetProdModel_edges_iff X Y _ _).1 he').2⟩ : posetProdModel X Y ⟶ Y)

private def isLimitPosetProdCone (X Y : HornModel posetHornTheory.{u}) :
    IsLimit (posetProdCone X Y) :=
  BinaryFan.IsLimit.mk _
    (fun {W} f g ↦ (ObjectProperty.homMk ⟨fun w ↦ (f.hom w, g.hom w), fun e he ↦ by
      have he' : posetEdge (e.args 0) (e.args 1) ∈ W.obj.edges := eq_posetEdge e ▸ he
      let fg : W.obj.carrier → (posetProdModel X Y).obj.carrier := fun w ↦ (f.hom w, g.hom w)
      have hmap : e.map fg = posetEdge (fg (e.args 0)) (fg (e.args 1)) := by
        rw [eq_posetEdge e]; exact posetEdge_map fg (e.args 0) (e.args 1)
      rw [hmap]
      refine (mem_posetProdModel_edges_iff X Y (f.hom (e.args 0), g.hom (e.args 0))
        (f.hom (e.args 1), g.hom (e.args 1))).2 ?_
      exact ⟨by have hm := f.hom.map_edges he'; rwa [posetEdge_map] at hm,
        by have hm := g.hom.map_edges he'; rwa [posetEdge_map] at hm⟩⟩ :
      W ⟶ posetProdModel X Y))
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun {W} _ _ _ h₁ h₂ ↦ by
      ext1; ext w
      exact Prod.ext (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom h₁) w)
        (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom h₂) w))

/-- In `HornModel posetHornTheory`, the Manhattan product `X ⊗ Y` coincides up to canonical
isomorphism with the categorical binary product `Limits.prod X Y`. -/
noncomputable def posetManhattanIsoProd (X Y : HornModel posetHornTheory.{u}) :
    X ⊗ Y ≅ Limits.prod X Y :=
  posetManhattanIsoProdModel X Y ≪≫
    (isLimitPosetProdCone X Y).conePointUniqueUpToIso (limit.isLimit (pair X Y))

/-- The Manhattan tensor product `X ⊗ Y` in `HornModel posetHornTheory` forms a binary Cartesian
product cone via `(posetManhattanIsoProdModel X Y).hom` composed with `Prod.fst` and `Prod.snd`. -/
noncomputable def isLimitPosetManhattanCone (X Y : HornModel posetHornTheory.{u}) :
    IsLimit (BinaryFan.mk
      ((posetManhattanIsoProdModel X Y).hom ≫ (posetProdCone X Y).fst)
      ((posetManhattanIsoProdModel X Y).hom ≫ (posetProdCone X Y).snd)) :=
  IsLimit.ofIsoLimit (isLimitPosetProdCone X Y)
    (Cone.ext (posetManhattanIsoProdModel X Y).symm fun ⟨j⟩ ↦ by
      cases j
      · exact (Iso.inv_hom_id_assoc (posetManhattanIsoProdModel X Y) (posetProdCone X Y).fst).symm
      · exact (Iso.inv_hom_id_assoc (posetManhattanIsoProdModel X Y) (posetProdCone X Y).snd).symm)

/-- The Manhattan monoidal unit `𝟙_ (HornModel posetHornTheory)` is a terminal object, completing
the verification that `HornModel posetHornTheory` (`PartOrd`) is Cartesian closed. -/
noncomputable def isTerminalPosetTensorUnit : IsTerminal (𝟙_ (HornModel posetHornTheory.{u})) := by
  let uPt : (relTensorUnit posetRelSignature.{u}).carrier := PUnit.unit
  let q0 : 𝟙_ (HornModel posetHornTheory.{u}) :=
    hornReflection posetHornTheory.{u} (relTensorUnit posetRelSignature.{u}) uPt
  exact IsTerminal.ofUniqueHom
    (fun W ↦ ObjectProperty.homMk
      ⟨fun _ ↦ q0, fun e _ ↦ by
        rw [eq_posetEdge e, posetEdge_map]
        exact (HornModel.posetPartialOrder (𝟙_ (HornModel posetHornTheory.{u}))).le_refl q0⟩)
    (fun W m ↦ by
      ext1; ext w
      obtain ⟨⟨⟩, hq⟩ := Quotient.exists_rep (m.hom w)
      exact hq.symm)

/-- Truncated Manhattan `1`-bounded metric space on `X × Y`, with distance
`min (dist p.1 q.1 + dist p.2 q.2) 1`. -/
@[expose]
noncomputable def manhattanOneBoundedMet (X Y : OneBoundedMet.{u}) : OneBoundedMet.{u} where
  carrier := X × Y
  instMetricSpace :=
    { dist := fun p q ↦ min (dist p.1 q.1 + dist p.2 q.2) 1
      dist_self := fun p ↦ by simp
      dist_comm := fun p q ↦ by simp [dist_comm]
      dist_triangle := fun p q r ↦ by
        by_cases h1 : 1 ≤ min (dist p.1 q.1 + dist p.2 q.2) 1 +
            min (dist q.1 r.1 + dist q.2 r.2) 1
        · exact (min_le_right _ 1).trans h1
        · push Not at h1
          have hpq : dist p.1 q.1 + dist p.2 q.2 < 1 := by
            by_contra hc; push Not at hc
            have hm : min (dist p.1 q.1 + dist p.2 q.2) 1 = 1 := min_eq_right hc
            have hnn : 0 ≤ min (dist q.1 r.1 + dist q.2 r.2) 1 :=
              le_min (add_nonneg dist_nonneg dist_nonneg) zero_le_one
            linarith
          have hqr : dist q.1 r.1 + dist q.2 r.2 < 1 := by
            by_contra hc; push Not at hc
            have hm : min (dist q.1 r.1 + dist q.2 r.2) 1 = 1 := min_eq_right hc
            have hnn : 0 ≤ min (dist p.1 q.1 + dist p.2 q.2) 1 :=
              le_min (add_nonneg dist_nonneg dist_nonneg) zero_le_one
            linarith
          rw [min_eq_left hpq.le, min_eq_left hqr.le]
          exact (min_le_left _ 1).trans (by
            have ht1 := dist_triangle p.1 q.1 r.1
            have ht2 := dist_triangle p.2 q.2 r.2
            linarith)
      edist := fun p q ↦ ENNReal.ofReal (min (dist p.1 q.1 + dist p.2 q.2) 1)
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {p q} h ↦ by
        have hlt : min (dist p.1 q.1 + dist p.2 q.2) 1 < 1 := by rw [h]; exact zero_lt_one
        have hsum : dist p.1 q.1 + dist p.2 q.2 = 0 := by
          rcases min_cases (dist p.1 q.1 + dist p.2 q.2) 1 with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hm.symm.trans h
          · linarith
        have h1 : dist p.1 q.1 = 0 :=
          le_antisymm (by linarith [dist_nonneg (x := p.2) (y := q.2)]) dist_nonneg
        have h2 : dist p.2 q.2 = 0 :=
          le_antisymm (by linarith [dist_nonneg (x := p.1) (y := q.1)]) dist_nonneg
        exact Prod.ext (eq_of_dist_eq_zero h1) (eq_of_dist_eq_zero h2) }
  dist_le_one _ _ := min_le_right _ _

@[simp, grind =]
lemma manhattanOneBoundedMet_dist (X Y : OneBoundedMet.{u}) (p q : manhattanOneBoundedMet X Y) :
    dist p q = min (dist p.1 q.1 + dist p.2 q.2) 1 := rfl

/-- Supremum `1`-bounded metric space on `X × Y`, carrying the binary Cartesian product metric
`max (dist p.1 q.1) (dist p.2 q.2)` in `OneBoundedMet`. -/
@[expose]
noncomputable def supOneBoundedMet (X Y : OneBoundedMet.{u}) : OneBoundedMet.{u} where
  carrier := X × Y
  instMetricSpace := Prod.metricSpaceMax
  dist_le_one p q := max_le (X.dist_le_one p.1 q.1) (Y.dist_le_one p.2 q.2)

@[simp, grind =]
lemma supOneBoundedMet_dist (X Y : OneBoundedMet.{u}) (p q : supOneBoundedMet X Y) :
    dist p q = max (dist p.1 q.1) (dist p.2 q.2) := rfl

/-- `supOneBoundedMet X Y` with projections `Prod.fst` and `Prod.snd` is a binary product cone in
`OneBoundedMet`. -/
noncomputable def isLimitSupOneBoundedMetCone (X Y : OneBoundedMet.{u}) :
    IsLimit (BinaryFan.mk (X := X) (Y := Y)
      (P := supOneBoundedMet X Y)
      ⟨Prod.fst, fun _ _ ↦ le_max_left _ _⟩
      ⟨Prod.snd, fun _ _ ↦ le_max_right _ _⟩) :=
  BinaryFan.IsLimit.mk _
    (fun {W} f g ↦
      (⟨fun w ↦ (f w, g w), fun w₁ w₂ ↦ max_le (f.dist_le w₁ w₂) (g.dist_le w₁ w₂)⟩ :
        W ⟶ supOneBoundedMet X Y))
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ h₁ h₂ ↦ OneBoundedMet.hom_ext fun w ↦
      Prod.ext (DFunLike.congr_fun h₁ w) (DFunLike.congr_fun h₂ w))

/-- In `OneBoundedMet` (via `hornModelMetricEquivOneBoundedMet`), the Manhattan product of `X` and
`Y` is canonically isomorphic to `manhattanOneBoundedMet X Y` with metric
`min (dist x₁ x₂ + dist y₁ y₂) 1`. -/
noncomputable def metricManhattanIso (X Y : OneBoundedMet.{u}) :
    hornModelMetricEquivOneBoundedMet.functor.obj
      (hornModelMetricEquivOneBoundedMet.inverse.obj X ⊗
        hornModelMetricEquivOneBoundedMet.inverse.obj Y) ≅
      manhattanOneBoundedMet X Y := by
  let MX := hornModelMetricEquivOneBoundedMet.inverse.obj X
  let MY := hornModelMetricEquivOneBoundedMet.inverse.obj Y
  let MZ := hornModelMetricEquivOneBoundedMet.inverse.obj (manhattanOneBoundedMet X Y)
  let toMan : MX.obj ⊗ MY.obj → MZ := fun p ↦ p
  have hfwd : ∀ ⦃e : RelEdge metricRelSignature.{u} (MX.obj ⊗ MY.obj)⦄,
      e ∈ (MX.obj ⊗ MY.obj).edges → e.map toMan ∈ MZ.obj.edges := by
    intro e he
    obtain ⟨⟨ε⟩, p, q, rfl⟩ := exists_binRelEdge e
    rw [binRelEdge_map toMan (ULift.up ε) p q]
    refine (mem_binRelEdges (X := manhattanOneBoundedMet X Y)
      (fun δ a b ↦ dist a b ≤ (δ.down.1 : ℝ)) (ULift.up ε) (toMan p) (toMan q)).2 ?_
    let px : X := p.1; let qx : X := q.1; let py : Y := p.2; let qy : Y := q.2
    change min (dist px qx + dist py qy) 1 ≤ (ε.1 : ℝ)
    rcases (mem_relTensorObj_edges_iff MX.obj MY.obj (metricEdge ε p q)).1 he with
      ⟨⟨x, hx⟩, he₂⟩ | ⟨⟨y, hy⟩, he₁⟩
    · have hpq : px = qx := (hx 0).trans (hx 1).symm
      have hm : (metricEdge ε p q).map (fun r : MX.obj ⊗ MY.obj ↦ r.2) = metricEdge ε py qy :=
        binRelEdge_map (fun r : MX.obj ⊗ MY.obj ↦ r.2) (ULift.up ε) p q
      have hd₂ : dist py qy ≤ (ε.1 : ℝ) :=
        (mem_binRelEdges (X := Y) _ (ULift.up ε) py qy).1 (hm ▸ he₂)
      refine (min_le_left _ _).trans ?_
      rw [hpq, dist_self, zero_add]
      exact hd₂
    · have hpq : py = qy := (hy 0).trans (hy 1).symm
      have hm : (metricEdge ε p q).map (fun r : MX.obj ⊗ MY.obj ↦ r.1) = metricEdge ε px qx :=
        binRelEdge_map (fun r : MX.obj ⊗ MY.obj ↦ r.1) (ULift.up ε) p q
      have hd₁ : dist px qx ≤ (ε.1 : ℝ) :=
        (mem_binRelEdges (X := X) _ (ULift.up ε) px qx).1 (hm ▸ he₁)
      refine (min_le_left _ _).trans ?_
      rw [hpq, dist_self, add_zero]
      exact hd₁
  let toMZ : MX ⊗ MY ⟶ MZ := hornReflectLift metricHornTheory.{u} ⟨toMan, hfwd⟩
  let qRefl := hornReflection metricHornTheory.{u} (MX.obj ⊗ MY.obj)
  let sliceLHom (y : MY) : MX ⟶ MX ⊗ MY :=
    ObjectProperty.homMk ⟨fun x : MX ↦ qRefl (x, y), fun e he ↦ by
      rcases e with ⟨α, args⟩
      have hmem : (⟨α, args⟩ : RelEdge metricRelSignature.{u} MX).map
          (fun x : MX ↦ ((x, y) : MX.obj ⊗ MY.obj)) ∈ (MX.obj ⊗ MY.obj).edges :=
        Or.inr ⟨⟨y, fun _ ↦ rfl⟩, he⟩
      exact qRefl.map_edges hmem⟩
  let sliceRHom (x : MX) : MY ⟶ MX ⊗ MY :=
    ObjectProperty.homMk ⟨fun y : MY ↦ qRefl (x, y), fun e he ↦ by
      rcases e with ⟨α, args⟩
      have hmem : (⟨α, args⟩ : RelEdge metricRelSignature.{u} MY).map
          (fun y : MY ↦ ((x, y) : MX.obj ⊗ MY.obj)) ∈ (MX.obj ⊗ MY.obj).edges :=
        Or.inl ⟨⟨x, fun _ ↦ rfl⟩, he⟩
      exact qRefl.map_edges hmem⟩
  let hsliceL (y : Y) : X ⟶ hornModelToOneBoundedMet (MX ⊗ MY) :=
    hornModelMetricEquivOneBoundedMet.counitIso.inv.app X ≫
      hornModelMetricEquivOneBoundedMet.functor.map (sliceLHom y)
  let hsliceR (x : X) : Y ⟶ hornModelToOneBoundedMet (MX ⊗ MY) :=
    hornModelMetricEquivOneBoundedMet.counitIso.inv.app Y ≫
      hornModelMetricEquivOneBoundedMet.functor.map (sliceRHom x)
  have hbwd_dist (p₁ p₂ : manhattanOneBoundedMet X Y) :
      @dist (hornModelToOneBoundedMet (MX ⊗ MY)) _ (qRefl p₁) (qRefl p₂) ≤ dist p₁ p₂ := by
    rw [manhattanOneBoundedMet_dist]
    refine le_min ?_ ((hornModelToOneBoundedMet (MX ⊗ MY)).dist_le_one _ _)
    calc
      @dist (hornModelToOneBoundedMet (MX ⊗ MY)) _ (qRefl (p₁.1, p₁.2)) (qRefl (p₂.1, p₂.2))
        ≤ @dist (hornModelToOneBoundedMet (MX ⊗ MY)) _ (qRefl (p₁.1, p₁.2)) (qRefl (p₂.1, p₁.2)) +
            @dist (hornModelToOneBoundedMet (MX ⊗ MY)) _ (qRefl (p₂.1, p₁.2))
              (qRefl (p₂.1, p₂.2)) := dist_triangle _ _ _
      _ ≤ dist p₁.1 p₂.1 + dist p₁.2 p₂.2 :=
          add_le_add ((hsliceL p₁.2).dist_le p₁.1 p₂.1) ((hsliceR p₂.1).dist_le p₁.2 p₂.2)
  let bwdMet : manhattanOneBoundedMet X Y ⟶ hornModelToOneBoundedMet (MX ⊗ MY) :=
    ⟨qRefl, hbwd_dist⟩
  let fromMZ : MZ ⟶ MX ⊗ MY :=
    hornModelMetricEquivOneBoundedMet.inverse.map bwdMet ≫
      hornModelMetricEquivOneBoundedMet.unitIso.inv.app (MX ⊗ MY)
  let isoH : MX ⊗ MY ≅ MZ :=
    { hom := toMZ
      inv := fromMZ
      hom_inv_id := by ext1; ext r; obtain ⟨p, rfl⟩ := Quotient.exists_rep r; rfl
      inv_hom_id := by ext1; ext p; rfl }
  exact hornModelMetricEquivOneBoundedMet.functor.mapIso isoH ≪≫
    hornModelMetricEquivOneBoundedMet.counitIso.app (manhattanOneBoundedMet X Y)

end ManhattanExamples

/-! ### 3. Enriched Functors and Enriched Monads on `HornModel H` -/

section Enriched
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}

/-- A functor `F : HornModel H ⥤ HornModel H` is *enriched* if it preserves the pointwise
relational structure on internal homs `[X, Y]`. -/
def IsEnrichedFunctor (F : HornModel H ⥤ HornModel H) : Prop :=
  ∀ (X Y : HornModel H) ⦃e : RelEdge sig (X.obj ⟶ Y.obj)⦄,
    e ∈ ((hornInternalHom H X).obj Y).obj.edges →
      e.map (fun g ↦ (F.map (ObjectProperty.homMk g)).hom) ∈
        ((hornInternalHom H (F.obj X)).obj (F.obj Y)).obj.edges

lemma isEnrichedFunctor_def (F : HornModel H ⥤ HornModel H) :
    IsEnrichedFunctor F ↔
      ∀ (X Y : HornModel H) ⦃e : RelEdge sig (X.obj ⟶ Y.obj)⦄,
        e ∈ ((hornInternalHom H X).obj Y).obj.edges →
          e.map (fun g ↦ (F.map (ObjectProperty.homMk g)).hom) ∈
            ((hornInternalHom H (F.obj X)).obj (F.obj Y)).obj.edges := by rfl

@[simp, grind =]
theorem isEnrichedFunctor_iff (F : HornModel H ⥤ HornModel H) :
    IsEnrichedFunctor F ↔
      ∀ (X Y : HornModel H) ⦃e : RelEdge sig (X.obj ⟶ Y.obj)⦄,
        e ∈ ((hornInternalHom H X).obj Y).obj.edges →
          e.map (fun g ↦ (F.map (ObjectProperty.homMk g)).hom) ∈
            ((hornInternalHom H (F.obj X)).obj (F.obj Y)).obj.edges := by rfl

namespace IsEnrichedFunctor

/-- The identity functor on `HornModel H` is enriched. -/
theorem id : IsEnrichedFunctor (𝟭 (HornModel H)) := fun X Y e he ↦ by
  have hid : (fun g : X.obj ⟶ Y.obj ↦ ((𝟭 (HornModel H)).map (ObjectProperty.homMk g)).hom) =
      _root_.id := rfl
  rwa [hid, RelEdge.map_id]

/-- Composition of enriched endofunctors on `HornModel H` is enriched. -/
theorem comp {F G : HornModel H ⥤ HornModel H} (hF : IsEnrichedFunctor F)
    (hG : IsEnrichedFunctor G) : IsEnrichedFunctor (F ⋙ G) := fun X Y e he ↦ by
  have h1 := hF X Y he
  have h2 := hG (F.obj X) (F.obj Y) h1
  rwa [RelEdge.map_comp] at h2

/-- Enrichment is invariant under natural isomorphism of functors on `HornModel H`. -/
theorem of_iso {F G : HornModel H ⥤ HornModel H} (hF : IsEnrichedFunctor F) (α : F ≅ G) :
    IsEnrichedFunctor G := fun X Y e he ↦ by
  have h1 := hF X Y he
  rcases e with ⟨rel, args⟩
  refine (mem_relInternalHom_edges_iff (G.obj X).obj (G.obj Y).obj _).2 fun x ↦ ?_
  have hx := (mem_relInternalHom_edges_iff (F.obj X).obj (F.obj Y).obj _).1 h1
    ((α.inv.app X).hom x)
  have hnat (g : X.obj ⟶ Y.obj) :
      (G.map (ObjectProperty.homMk g)).hom x =
        (α.hom.app Y).hom ((F.map (ObjectProperty.homMk g)).hom ((α.inv.app X).hom x)) := by
    have hcomm : α.inv.app X ≫ F.map (ObjectProperty.homMk g) ≫ α.hom.app Y =
        G.map (ObjectProperty.homMk g) := by
      rw [α.hom.naturality (ObjectProperty.homMk g), Iso.inv_hom_id_app_assoc]
    exact (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hcomm) x).symm
  have hmap : ({ rel := rel, args := fun i ↦ (G.map (ObjectProperty.homMk (args i))).hom x } :
      RelEdge sig (G.obj Y)) =
      ({ rel := rel,
         args := fun i ↦ (F.map (ObjectProperty.homMk (args i))).hom ((α.inv.app X).hom x) } :
        RelEdge sig (F.obj Y)).map (α.hom.app Y).hom :=
    RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ hnat (args i))
  change ({ rel := rel, args := fun i ↦ (G.map (ObjectProperty.homMk (args i))).hom x } :
    RelEdge sig (G.obj Y)) ∈ (G.obj Y).obj.edges
  rw [hmap]
  exact (α.hom.app Y).hom.map_edges hx

/-- Bundled internal-hom action `[X, Y] ⟶ [F X, F Y]` in `HornModel H` of an enriched functor. -/
def mapInternalHom {F : HornModel H ⥤ HornModel H} (hF : IsEnrichedFunctor F)
    (X Y : HornModel H) :
    (hornInternalHom H X).obj Y ⟶ (hornInternalHom H (F.obj X)).obj (F.obj Y) :=
  ObjectProperty.homMk ⟨fun g ↦ (F.map (ObjectProperty.homMk g)).hom, fun _ he ↦ hF X Y he⟩

@[simp, grind =]
lemma mapInternalHom_hom_apply {F : HornModel H ⥤ HornModel H} (hF : IsEnrichedFunctor F)
    (X Y : HornModel H) (g : X.obj ⟶ Y.obj) :
    (hF.mapInternalHom X Y).hom g = (F.map (ObjectProperty.homMk g)).hom := by rfl

end IsEnrichedFunctor

/-- A monad `T : Monad (HornModel H)` is *enriched* if its underlying endofunctor is enriched. -/
def IsEnrichedMonad (T : Monad (HornModel H)) : Prop :=
  IsEnrichedFunctor (T : HornModel H ⥤ HornModel H)

lemma isEnrichedMonad_def (T : Monad (HornModel H)) :
    IsEnrichedMonad T ↔ IsEnrichedFunctor (T : HornModel H ⥤ HornModel H) := by rfl

@[simp, grind =]
theorem isEnrichedMonad_iff (T : Monad (HornModel H)) :
    IsEnrichedMonad T ↔ IsEnrichedFunctor (T : HornModel H ⥤ HornModel H) := by rfl

/-- Bundled Kleisli extension `[X, T Y] ⟶ [T X, T Y]` in `HornModel H` for an enriched monad `T`,
sending `f ↦ T(f) ≫ μ_Y`. -/
def IsEnrichedMonad.kleisliInternalHom {T : Monad (HornModel H)} (hT : IsEnrichedMonad T)
    (X Y : HornModel H) :
    (hornInternalHom H X).obj (T.obj Y) ⟶ (hornInternalHom H (T.obj X)).obj (T.obj Y) :=
  IsEnrichedFunctor.mapInternalHom hT X (T.obj Y) ≫
    (hornInternalHom H (T.obj X)).map (T.μ.app Y)

@[simp, grind =]
lemma IsEnrichedMonad.kleisliInternalHom_hom_apply {T : Monad (HornModel H)}
    (hT : IsEnrichedMonad T) (X Y : HornModel H) (f : X.obj ⟶ (T.obj Y).obj) :
    (hT.kleisliInternalHom X Y).hom f =
      (T.map (ObjectProperty.homMk f) ≫ T.μ.app Y).hom := by rfl

end Enriched

/-! ### 4. Internal, Weak, and Co-Weak `κ`-Presentability and `prop:internally-pres` -/

section InternalPresentability
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} (H : HornTheory sig lam)

/-- Canonical comparison morphism `colim_j [X, D_j] ⟶ [X, colim_j D_j]` in `HornModel H` for a
cocone `c` of `D : J ⥤ HornModel H` and colimit `(cI, hcI)` of `D ⋙ hornInternalHom H X`. -/
def ihomColimitComparison (X : HornModel H) {J : Type u} [SmallCategory J]
    {D : J ⥤ HornModel H} (c : Cocone D) {cI : Cocone (D ⋙ hornInternalHom H X)}
    (hcI : IsColimit cI) : cI.pt ⟶ (hornInternalHom H X).obj c.pt :=
  hcI.desc ((hornInternalHom H X).mapCocone c)

@[simp, grind =]
lemma ihomColimitComparison_comp_ι (X : HornModel H) {J : Type u} [SmallCategory J]
    {D : J ⥤ HornModel H} (c : Cocone D) {cI : Cocone (D ⋙ hornInternalHom H X)}
    (hcI : IsColimit cI) (j : J) :
    cI.ι.app j ≫ ihomColimitComparison H X c hcI = (hornInternalHom H X).map (c.ι.app j) :=
  hcI.fac ((hornInternalHom H X).mapCocone c) j

/-- An object `X : HornModel H` is *internally `κ`-presentable* if its internal hom functor
`hornInternalHom H X : HornModel H ⥤ HornModel H` is `κ`-accessible. -/
@[expose]
def IsInternallyPresentable (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : HornModel H) : Prop :=
  (hornInternalHom H X).IsCardinalAccessible κ

lemma isInternallyPresentable_def (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : HornModel H) :
    IsInternallyPresentable H κ X ↔ (hornInternalHom H X).IsCardinalAccessible κ := Iff.rfl

@[simp, grind =]
theorem isInternallyPresentable_iff (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : HornModel H) :
    IsInternallyPresentable H κ X ↔ (hornInternalHom H X).IsCardinalAccessible κ := Iff.rfl

/-- Object property on `HornModel H` selecting internally `κ`-presentable models. -/
@[expose]
def isInternallyPresentable (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    ObjectProperty (HornModel H) :=
  IsInternallyPresentable H κ

/-- An object `X : HornModel H` is *weakly `κ`-presentable* if for every `κ`-filtered colimit
`(c, hc)` of `D : J ⥤ HornModel H` and colimit `(cI, hcI)` of `D ⋙ hornInternalHom H X`, the
comparison morphism `ihomColimitComparison H X c hcI` is surjective on underlying carriers. -/
def IsWeaklyPresentable (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : HornModel H) : Prop :=
  ∀ ⦃J : Type u⦄ [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ HornModel H)
    {c : Cocone D} (_ : IsColimit c) {cI : Cocone (D ⋙ hornInternalHom H X)}
    (hcI : IsColimit cI), Function.Surjective (ihomColimitComparison H X c hcI).hom

lemma isWeaklyPresentable_def (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : HornModel H) :
    IsWeaklyPresentable H κ X ↔
      ∀ ⦃J : Type u⦄ [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ HornModel H)
        {c : Cocone D} (_ : IsColimit c) {cI : Cocone (D ⋙ hornInternalHom H X)}
        (hcI : IsColimit cI), Function.Surjective (ihomColimitComparison H X c hcI).hom := by rfl

/-- An object `X : HornModel H` is *co-weakly `κ`-presentable* if for every `κ`-filtered colimit
`(c, hc)` of `D : J ⥤ HornModel H` and colimit `(cI, hcI)` of `D ⋙ hornInternalHom H X`, the
comparison morphism `ihomColimitComparison H X c hcI` is an embedding (`IsEmbedding`). -/
def IsCoWeaklyPresentable (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : HornModel H) : Prop :=
  ∀ ⦃J : Type u⦄ [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ HornModel H)
    {c : Cocone D} (_ : IsColimit c) {cI : Cocone (D ⋙ hornInternalHom H X)}
    (hcI : IsColimit cI), (ihomColimitComparison H X c hcI).hom.IsEmbedding

lemma isCoWeaklyPresentable_def (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : HornModel H) :
    IsCoWeaklyPresentable H κ X ↔
      ∀ ⦃J : Type u⦄ [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ HornModel H)
        {c : Cocone D} (_ : IsColimit c) {cI : Cocone (D ⋙ hornInternalHom H X)}
        (hcI : IsColimit cI), (ihomColimitComparison H X c hcI).hom.IsEmbedding := by rfl

/-- Decomposition of internal `κ`-presentability into weak and co-weak `κ`-presentability. -/
theorem isInternallyPresentable_iff_weakly_and_coWeakly (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (X : HornModel H) :
    IsInternallyPresentable H κ X ↔
      IsWeaklyPresentable H κ X ∧ IsCoWeaklyPresentable H κ X := by
  rw [isInternallyPresentable_iff, isWeaklyPresentable_def, isCoWeaklyPresentable_def]
  refine ⟨fun hI ↦ ⟨fun J _ _ D c hc cI hcI ↦ ?_, fun J _ _ D c hc cI hcI ↦ ?_⟩,
    fun ⟨hW, hCW⟩ ↦ ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩⟩
  · have _ : (hornInternalHom H X).IsCardinalAccessible κ := hI
    have _ := Functor.preservesColimitsOfShape_of_isCardinalAccessible (hornInternalHom H X) κ J
    have hcF : IsColimit ((hornInternalHom H X).mapCocone c) :=
      isColimitOfPreserves (hornInternalHom H X) hc
    have hiso : IsIso (ihomColimitComparison H X c hcI) := by
      have heq : ihomColimitComparison H X c hcI =
          (hcI.coconePointUniqueUpToIso hcF).hom := rfl
      rw [heq]; infer_instance
    exact ((isIso_relStr_iff _).1 ((ObjectProperty.isIso_hom_iff _).2 hiso)).1
  · have _ : (hornInternalHom H X).IsCardinalAccessible κ := hI
    have _ := Functor.preservesColimitsOfShape_of_isCardinalAccessible (hornInternalHom H X) κ J
    have hcF : IsColimit ((hornInternalHom H X).mapCocone c) :=
      isColimitOfPreserves (hornInternalHom H X) hc
    have hiso : IsIso (ihomColimitComparison H X c hcI) := by
      have heq : ihomColimitComparison H X c hcI =
          (hcI.coconePointUniqueUpToIso hcF).hom := rfl
      rw [heq]; infer_instance
    exact ((isIso_relStr_iff _).1 ((ObjectProperty.isIso_hom_iff _).2 hiso)).2
  · let cI := colimit.cocone (D ⋙ hornInternalHom H X)
    let hcI := colimit.isColimit (D ⋙ hornInternalHom H X)
    have hiso_hom : IsIso (ihomColimitComparison H X c hcI).hom :=
      (isIso_relStr_iff _).2 ⟨hW D hc hcI, hCW D hc hcI⟩
    have _ : IsIso (ihomColimitComparison H X c hcI) :=
      (ObjectProperty.isIso_hom_iff _).1 hiso_hom
    exact ⟨IsColimit.ofIsoColimit hcI (Cocone.ext (asIso (ihomColimitComparison H X c hcI))
      fun j ↦ ihomColimitComparison_comp_ι H X c hcI j)⟩

/-- Every internally `κ`-presentable object in `HornModel H` is weakly `κ`-presentable. -/
theorem IsInternallyPresentable.isWeaklyPresentable {κ : Cardinal.{u}} [Fact κ.IsRegular]
    {X : HornModel H} (hX : IsInternallyPresentable H κ X) : IsWeaklyPresentable H κ X :=
  ((isInternallyPresentable_iff_weakly_and_coWeakly H κ X).1 hX).1

/-- Monotonicity of `IsInternallyPresentable` in the regular cardinal `κ ≤ μ`. -/
theorem IsInternallyPresentable.of_le {κ μ : Cardinal.{u}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    {X : HornModel H} (hX : IsInternallyPresentable H κ X) (hle : κ ≤ μ) :
    IsInternallyPresentable H μ X := by
  have _ : (hornInternalHom H X).IsCardinalAccessible κ := hX
  exact Functor.isCardinalAccessible_of_le (hornInternalHom H X) hle

/-- Invariance of `IsInternallyPresentable` under isomorphism in `HornModel H`. -/
theorem IsInternallyPresentable.of_iso {κ : Cardinal.{u}} [Fact κ.IsRegular] {X Y : HornModel H}
    (e : X ≅ Y) (hX : IsInternallyPresentable H κ X) : IsInternallyPresentable H κ Y := by
  have _ : (hornInternalHom H X).IsCardinalAccessible κ := hX
  let natIso : hornInternalHom H X ≅ hornInternalHom H Y :=
    NatIso.ofComponents
      (fun Z ↦ (HornTheory.IsModel H).isoMk (RelStr.isoMk
        { toFun := fun (g : X.obj ⟶ Z.obj) ↦ (e.inv.hom ≫ g : Y.obj ⟶ Z.obj)
          invFun := fun (g : Y.obj ⟶ Z.obj) ↦ (e.hom.hom ≫ g : X.obj ⟶ Z.obj)
          left_inv := fun (g : X.obj ⟶ Z.obj) ↦ by
            have hid : e.hom.hom ≫ e.inv.hom = 𝟙 X.obj :=
              congrArg InducedCategory.Hom.hom e.hom_inv_id
            change e.hom.hom ≫ e.inv.hom ≫ g = g
            rw [← Category.assoc, hid, Category.id_comp]
          right_inv := fun (g : Y.obj ⟶ Z.obj) ↦ by
            have hid : e.inv.hom ≫ e.hom.hom = 𝟙 Y.obj :=
              congrArg InducedCategory.Hom.hom e.inv_hom_id
            change e.inv.hom ≫ e.hom.hom ≫ g = g
            rw [← Category.assoc, hid, Category.id_comp] }
        fun a ↦ by
          rcases a with ⟨rel, args⟩
          refine ⟨fun ha x ↦ ?_, fun ha y ↦ ?_⟩
          · have hx := ha (e.hom.hom x)
            have hcomp :
                RelEdge.mk (sig := sig) rel
                  (fun i ↦ RelHom.toFun (args i) (e.inv.hom (e.hom.hom x))) =
                RelEdge.mk (sig := sig) rel (fun i ↦ RelHom.toFun (args i) x) :=
              RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ congrArg (RelHom.toFun (args i))
                (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom e.hom_inv_id) x))
            change RelEdge.mk (sig := sig) rel (fun i ↦ RelHom.toFun (args i) x) ∈ Z.obj.edges
            rw [← hcomp]
            exact hx
          · exact ha (e.inv.hom y)))
      (fun _ ↦ by ext1; ext g; exact RelStr.hom_ext fun _ ↦ rfl)
  exact Functor.isCardinalAccessible_of_natIso natIso κ

/-- `isInternallyPresentable H κ` is closed under isomorphisms in `HornModel H`. -/
instance instIsClosedUnderIsomorphismsIsInternallyPresentable (κ : Cardinal.{u})
    [Fact κ.IsRegular] :
    (isInternallyPresentable H κ).IsClosedUnderIsomorphisms where
  of_iso e hX := hX.of_iso H e

/-- Equivalence between `IsWeaklyPresentable H κ X` and existence of factorizations of every
morphism `f : X ⟶ c.pt` into a `κ`-filtered colimit through some cocone leg `c.ι.app j`. -/
theorem isWeaklyPresentable_iff_forall_exists_hom (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (X : HornModel H) :
    IsWeaklyPresentable H κ X ↔
      ∀ ⦃J : Type u⦄ [SmallCategory J] [IsCardinalFiltered J κ] (D : J ⥤ HornModel H)
        {c : Cocone D} (_ : IsColimit c) (f : X ⟶ c.pt),
        ∃ (j : J) (g : X ⟶ D.obj j), g ≫ c.ι.app j = f := by
  rw [isWeaklyPresentable_def]
  refine ⟨fun hW J _ _ D c hc f ↦ ?_, fun hfac J _ _ D c hc cI hcI f₀ ↦ ?_⟩
  · let cI := colimit.cocone (D ⋙ hornInternalHom H X)
    let hcI := colimit.isColimit (D ⋙ hornInternalHom H X)
    obtain ⟨w, hw⟩ := hW D hc hcI f.hom
    obtain ⟨j, g₀, rfl⟩ := hornModel_jointly_surjective_of_isColimit H hcI w
    refine ⟨j, ObjectProperty.homMk g₀, ?_⟩
    ext1
    have hcomp := DFunLike.congr_fun
      (congrArg InducedCategory.Hom.hom (ihomColimitComparison_comp_ι H X c hcI j)) g₀
    exact hcomp.symm.trans hw
  · obtain ⟨j, g, hg⟩ := hfac D hc (ObjectProperty.homMk f₀)
    refine ⟨(cI.ι.app j).hom g.hom, ?_⟩
    have hcomp := DFunLike.congr_fun
      (congrArg InducedCategory.Hom.hom (ihomColimitComparison_comp_ι H X c hcI j)) g.hom
    exact hcomp.trans (congrArg InducedCategory.Hom.hom hg)

/-- Every morphism `f : X ⟶ c.pt` out of a weakly `κ`-presentable object into a `κ`-filtered
colimit factors through one of the cocone injections `c.ι.app j`. -/
theorem IsWeaklyPresentable.exists_hom_of_isColimit {κ : Cardinal.{u}} [Fact κ.IsRegular]
    {X : HornModel H} (hX : IsWeaklyPresentable H κ X) {J : Type u} [SmallCategory J]
    [IsCardinalFiltered J κ] {D : J ⥤ HornModel H} {c : Cocone D} (hc : IsColimit c)
    (f : X ⟶ c.pt) :
    ∃ (j : J) (g : X ⟶ D.obj j), g ≫ c.ι.app j = f :=
  (isWeaklyPresentable_iff_forall_exists_hom H κ X).1 hX D hc f

/-- Every weakly `κ`-presentable object `X : HornModel H` (`κ` regular) has underlying carrier of
cardinality strictly less than `κ`. -/
theorem IsWeaklyPresentable.card_lt {κ : Cardinal.{u}} [Fact κ.IsRegular] {X : HornModel H}
    (hX : IsWeaklyPresentable H κ X) : Cardinal.mk X < κ := by
  have haleph : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  let diagR : HasCardinalLT.Set X κ ⥤ RelStr sig :=
    { obj A := X.obj.induced A.1 Subtype.val
      map h := ⟨Set.inclusion (leOfHom h), fun _ he ↦ he⟩ }
  let coconeR : Cocone diagR :=
    { pt := X.obj
      ι := { app A := X.obj.inducedHom A.1 Subtype.val
             naturality _ _ _ := by ext a; rfl } }
  have hcR : IsColimit coconeR := by
    let ptSet (x : X) : HasCardinalLT.Set X κ := ⟨{x}, hasCardinalLT_of_finite _ _ haleph⟩
    have hpt (s : Cocone diagR) (A : HasCardinalLT.Set X κ) (a : A.1) :
        s.ι.app A a = s.ι.app (ptSet a.1) ⟨a.1, Set.mem_singleton a.1⟩ :=
      DFunLike.congr_fun (s.w (homOfLE (show ptSet a.1 ≤ A from Set.singleton_subset_iff.2 a.2)))
        ⟨a.1, Set.mem_singleton a.1⟩
    refine { desc s := ⟨fun x ↦ s.ι.app (ptSet x) ⟨x, Set.mem_singleton x⟩, ?_⟩
             fac s A := by ext a; exact (hpt s A a).symm
             uniq s _ hm := by
               ext x; exact DFunLike.congr_fun (hm (ptSet x)) ⟨x, Set.mem_singleton x⟩ }
    rintro ⟨α, args⟩ he
    have hrng : HasCardinalLT (Set.range args) κ :=
      (hasCardinalLT_of_finite (Fin (sig.arity α)) κ haleph).of_surjective
        (fun i ↦ ⟨args i, i, rfl⟩) fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩
    let Ae : HasCardinalLT.Set X κ := ⟨Set.range args, hrng⟩
    let e₀ : RelEdge sig Ae.1 := ⟨α, fun i ↦ ⟨args i, i, rfl⟩⟩
    have hmap : (⟨α, args⟩ : RelEdge sig X).map
        (fun x : X ↦ (s.ι.app (ptSet x) ⟨x, Set.mem_singleton x⟩ : s.pt)) =
        e₀.map (fun a : Ae.1 ↦ (s.ι.app Ae a : s.pt)) := by
      dsimp [e₀]; simp only [RelEdge.map_def, RelEdge.mk_eq_mk_iff]
      exact funext fun i ↦ (hpt s Ae ⟨args i, i, rfl⟩).symm
    exact hmap.symm ▸ (s.ι.app Ae).map_edges he
  let diagM : HasCardinalLT.Set X κ ⥤ HornModel H :=
    (HornTheory.IsModel H).lift diagR fun _ ↦ X.property.induced Subtype.val_injective
  let coconeM : Cocone diagM :=
    { pt := X
      ι := { app A := ObjectProperty.homMk (coconeR.ι.app A)
             naturality _ _ u := by ext1; exact coconeR.w u } }
  have hcM : IsColimit coconeM := isColimitOfReflects (HornModel.incl H) hcR
  obtain ⟨A, g, hg⟩ := hX.exists_hom_of_isColimit H hcM (𝟙 X)
  have hA : A.1 = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    have hx : (g.hom x).1 = x := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hg) x
    exact hx ▸ (g.hom x).2
  have hcard := A.2
  rwa [hA, hasCardinalLT_iff_of_equiv (Equiv.Set.univ X), hasCardinalLT_iff_cardinal_mk_lt] at hcard

/-- Every internally `κ`-presentable object `X : HornModel H` (`κ` regular) has underlying carrier
of cardinality strictly less than `κ`. -/
theorem IsInternallyPresentable.card_lt {κ : Cardinal.{u}} [Fact κ.IsRegular] {X : HornModel H}
    (hX : IsInternallyPresentable H κ X) : Cardinal.mk X < κ :=
  (hX.isWeaklyPresentable H).card_lt H

private abbrev SmallSubModelIdx (H : HornTheory sig lam) (κ : Cardinal.{u}) : Type u :=
  { p : Σ (S : Set κ.ord.ToType), Set (RelEdge sig S) // H.IsModel ⟨p.1, p.2⟩ }

private def smallSubModelObj (H : HornTheory sig lam) (κ : Cardinal.{u})
    (m : SmallSubModelIdx H κ) : HornModel H :=
  ⟨⟨m.1.1, m.1.2⟩, m.2⟩

/-- For any regular cardinal `κ : Cardinal.{u}`, the object property `isInternallyPresentable H κ`
is essentially `u`-small. -/
instance instEssentiallySmallIsInternallyPresentable (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    ObjectProperty.EssentiallySmall.{u} (isInternallyPresentable H κ) := by
  let ValidIdx : Type u :=
    { m : SmallSubModelIdx H κ // IsInternallyPresentable H κ (smallSubModelObj H κ m) }
  refine ⟨ObjectProperty.ofObj (fun v : ValidIdx ↦ smallSubModelObj H κ v.1),
    inferInstance, fun X hX ↦ ?_⟩
  have hlt : Cardinal.mk X < Cardinal.mk κ.ord.ToType := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact hX.card_lt H
  obtain ⟨emb⟩ := (Cardinal.le_def X κ.ord.ToType).1 hlt.le
  let S : Set κ.ord.ToType := Set.range emb
  let eqv : X ≃ S := Equiv.ofInjective emb emb.injective
  let E : Set (RelEdge sig S) := {e | e.map eqv.symm ∈ X.obj.edges}
  let isoR : X.obj ≅ (⟨S, E⟩ : RelStr sig) :=
    RelStr.isoMk eqv fun a ↦ by
      change (a.map eqv).map eqv.symm ∈ X.obj.edges ↔ a ∈ X.obj.edges
      rw [RelEdge.map_comp]
      have hid : (eqv.symm ∘ eqv : X → X) = id := funext eqv.symm_apply_apply
      rw [hid, RelEdge.map_id]
  have hmod : H.IsModel ⟨S, E⟩ :=
    ObjectProperty.IsClosedUnderIsomorphisms.of_iso isoR X.property
  let m : SmallSubModelIdx H κ := ⟨⟨S, E⟩, hmod⟩
  let isoM : X ≅ smallSubModelObj H κ m := (HornTheory.IsModel H).isoMk isoR
  let v : ValidIdx := ⟨m, hX.of_iso H isoM⟩
  exact ⟨smallSubModelObj H κ v.1, ⟨v⟩, ⟨isoM⟩⟩

/-- The full subcategory of internally `κ`-presentable objects in `HornModel H` is essentially
`u`-small for every regular cardinal `κ : Cardinal.{u}`. -/
instance instEssentiallySmallFullSubcategoryIsInternallyPresentable (κ : Cardinal.{u})
    [Fact κ.IsRegular] :
    EssentiallySmall.{u} (isInternallyPresentable H κ).FullSubcategory :=
  inferInstance

/-- Chosen `Type u` small category `pres_κ` representing all internally `κ`-presentable objects of
`HornModel H` up to isomorphism. -/
abbrev presSmallModel (κ : Cardinal.{u}) [Fact κ.IsRegular] : Type u :=
  SmallModel.{u} (isInternallyPresentable H κ).FullSubcategory

/-- Canonical fully faithful inclusion functor `pres_κ ⥤ HornModel H`. -/
noncomputable def presInclusion (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    presSmallModel H κ ⥤ HornModel H :=
  (equivSmallModel.{u} (isInternallyPresentable H κ).FullSubcategory).inverse ⋙
    (isInternallyPresentable H κ).ι

/-- `presInclusion H κ` is full. -/
noncomputable instance instFullPresInclusion (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (presInclusion H κ).Full :=
  ((equivSmallModel.{u} (isInternallyPresentable H κ).FullSubcategory).fullyFaithfulInverse.comp
    (isInternallyPresentable H κ).fullyFaithfulι).full

/-- `presInclusion H κ` is faithful. -/
noncomputable instance instFaithfulPresInclusion (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (presInclusion H κ).Faithful :=
  ((equivSmallModel.{u} (isInternallyPresentable H κ).FullSubcategory).fullyFaithfulInverse.comp
    (isInternallyPresentable H κ).fullyFaithfulι).faithful

/-- Every object in the image of `presInclusion H κ` is internally `κ`-presentable. -/
theorem isInternallyPresentable_presInclusion_obj (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (γ : presSmallModel H κ) :
    IsInternallyPresentable H κ ((presInclusion H κ).obj γ) :=
  ((equivSmallModel.{u} (isInternallyPresentable H κ).FullSubcategory).inverse.obj γ).property

/-- Every internally `κ`-presentable object `X : HornModel H` is isomorphic to
`(presInclusion H κ).obj γ` for some `γ : presSmallModel H κ`. -/
theorem exists_iso_presInclusion_obj (κ : Cardinal.{u}) [Fact κ.IsRegular]
    {X : HornModel H} (hX : IsInternallyPresentable H κ X) :
    ∃ γ : presSmallModel H κ, Nonempty (X ≅ (presInclusion H κ).obj γ) := by
  let Xsub : (isInternallyPresentable H κ).FullSubcategory := ⟨X, hX⟩
  let eqv := equivSmallModel.{u} (isInternallyPresentable H κ).FullSubcategory
  exact ⟨eqv.functor.obj Xsub, ⟨(isInternallyPresentable H κ).ι.mapIso (eqv.unitIso.app Xsub)⟩⟩

/-- In `RelStr sig`, the class of `κ`-presentable objects (`κ` regular) is closed under the tensor
product `X ⊗ Y`. -/
theorem isCardinalPresentable_relTensorObj {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (X Y : RelStr sig) [IsCardinalPresentable X κ] [IsCardinalPresentable Y κ] :
    IsCardinalPresentable (X ⊗ Y) κ := by
  have haleph : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  rcases (isCardinalPresentable_relStr_iff κ X).1 ‹_› with ⟨hX, hEX⟩
  rcases (isCardinalPresentable_relStr_iff κ Y).1 ‹_› with ⟨hY, hEY⟩
  rw [isCardinalPresentable_relStr_iff]
  have hXY : Cardinal.mk (X × Y) < κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt haleph hX hY
  refine ⟨hXY, ?_⟩
  let fL : X × Y.edges → RelEdge sig (X × Y) :=
    fun p ↦ ⟨p.2.1.rel, fun i ↦ (p.1, p.2.1.args i)⟩
  let fR : Y × X.edges → RelEdge sig (X × Y) :=
    fun p ↦ ⟨p.2.1.rel, fun i ↦ (p.2.1.args i, p.1)⟩
  let cov : (X × Y.edges) ⊕ (Y × X.edges) → RelEdge sig (X × Y) := Sum.elim fL fR
  have hsub : (X ⊗ Y).edges ⊆ Set.range cov := by
    rintro ⟨α, args⟩ (⟨⟨x, hx⟩, he₂⟩ | ⟨⟨y, hy⟩, he₁⟩)
    · refine ⟨Sum.inl (x, ⟨⟨α, fun i ↦ (args i).2⟩, he₂⟩), ?_⟩
      dsimp [cov, fL]; apply RelEdge.mk_eq_mk_iff.2; funext i
      exact Prod.ext (hx i).symm rfl
    · refine ⟨Sum.inr (y, ⟨⟨α, fun i ↦ (args i).1⟩, he₁⟩), ?_⟩
      dsimp [cov, fR]; apply RelEdge.mk_eq_mk_iff.2; funext i
      exact Prod.ext rfl (hy i).symm
  have hdom : Cardinal.mk ((X × Y.edges) ⊕ (Y × X.edges)) < κ := by
    rw [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt haleph
      (Cardinal.mul_lt_of_lt haleph hX hEY) (Cardinal.mul_lt_of_lt haleph hY hEX)
  exact (Cardinal.mk_subtype_mono hsub).trans_lt (Cardinal.mk_range_le.trans_lt hdom)

/-- In `HornModel H` (`lam` regular), the class of externally `lam`-presentable objects is closed
under the Manhattan tensor product `X ⊗ Y`. -/
theorem isCardinalPresentable_hornTensorObj [Fact lam.IsRegular]
    (X Y : HornModel H) [IsCardinalPresentable X lam] [IsCardinalPresentable Y lam] :
    IsCardinalPresentable (X ⊗ Y) lam := by
  obtain ⟨X₀, hX₀, ⟨eX⟩⟩ := (isCardinalPresentable_hornModel_iff_exists_hornReflector H X).1 ‹_›
  obtain ⟨Y₀, hY₀, ⟨eY⟩⟩ := (isCardinalPresentable_hornModel_iff_exists_hornReflector H Y).1 ‹_›
  have _ : IsCardinalPresentable (X₀ ⊗ Y₀) lam := isCardinalPresentable_relTensorObj X₀ Y₀
  let isoTensor : X ⊗ Y ≅ (hornReflector H).obj (X₀ ⊗ Y₀) :=
    (eX ⊗ᵢ eY) ≪≫ Functor.Monoidal.μIso (hornReflector H) X₀ Y₀
  exact (isCardinalPresentable_hornModel_iff_exists_hornReflector H (X ⊗ Y)).2
    ⟨X₀ ⊗ Y₀, inferInstance, ⟨isoTensor⟩⟩

/-- **Proposition 3.14 (`prop:internally-pres`)**: every externally `lam`-presentable object in
`HornModel H` (`lam` regular) is internally `lam`-presentable. -/
theorem isInternallyPresentable_of_isCardinalPresentable [Fact lam.IsRegular]
    (X : HornModel H) [IsCardinalPresentable X lam] :
    IsInternallyPresentable H lam X := by
  have _ : (MonoidalCategory.tensorRight X).PreservesCardinalPresentable lam :=
    { le_inverseImage_isCardinalPresentable Y hY := by
        rw [ObjectProperty.prop_inverseImage_iff, CategoryTheory.isCardinalPresentable_iff]
        rw [CategoryTheory.isCardinalPresentable_iff] at hY
        exact isCardinalPresentable_hornTensorObj H Y X }
  exact Adjunction.isCardinalAccessible_rightAdjoint_of_preservesCardinalPresentable
    (hornTensorRightAdjunction H X) lam

end InternalPresentability

end Papers.arxiv_2107_03880
end

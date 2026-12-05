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

public import Papers.arxiv_2107_03880.CompactModels

import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.Fintype.Order
import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Examples of Internally Finitely Presentable Horn Models

Concrete characterizations and counterexamples for internal `ℵ₀`-presentability in
`HornModel H` (`expl:internal-fp`, items 1 and 2; item 3, `item:non-distrib-fp`, lives in
`NonDistribAlphaExamples.lean`):
- Filtered metric colimit infrastructure (`filteredMetricColimitMet`,
  `filteredMetricColimitCocone`, `isColimitFilteredMetricColimitCocone`,
  `dist_filteredMetricColimitCocone`) in `HornModel metricHornTheory`.
- Full characterization of internally `ℵ₀`-presentable `1`-bounded metric spaces
  (`isInternallyPresentable_metric_iff_finite_discrete`) together with failure of external
  `ℵ₀`-presentability for all nonempty metric spaces
  (`not_isFinitelyPresentable_metric_of_nonempty`)
  and failure of weak `ℵ₀`-presentability when finite or discrete fails
  (`isWeaklyPresentable_metric_implies_finite_discrete`).
- Explicit non-distributive complete lattice `NonDistribCompleteLattice` witnessing failure of
  internal `ℵ₀`-presentability for the two-element discrete `L`-valued relation
  (`not_isInternallyPresentable_twoElement_nonDistribLattice`).

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `filteredMetricPreDist`, `filteredMetricColimitMet`, `filteredMetricColimitCocone`,
  `isColimitFilteredMetricColimitCocone`, `dist_filteredMetricColimitCocone`: filtered colimits in
  `HornModel metricHornTheory` and exact distance formula.
- `not_isFinitelyPresentable_metric_of_nonempty`,
  `isInternallyPresentable_metric_of_finite_discrete`,
  `isWeaklyPresentable_metric_implies_finite_discrete`,
  `isInternallyPresentable_metric_iff_finite_discrete`: complete characterization of internally
  `ℵ₀`-presentable `1`-bounded metric spaces.
- `NonDistribCompleteLattice`, `NonDistribCompleteLattice.le`,
  `instCompleteLatticeNonDistribCompleteLattice`, `nonDistribCompleteLattice_not_distrib`,
  `not_isInternallyPresentable_twoElement_nonDistribLattice`: non-distributive complete lattice
  counterexample.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Subsection 3.1 (`expl:internal-fp`, items 1 and 2) and Appendix B (`sec:app-compact`,
`2319–2329`); item 3 (`item:non-distrib-fp`, `2330–2332`) lives in `NonDistribAlphaExamples.lean`:
- `not_isFinitelyPresentable_metric_of_nonempty`,
  `isInternallyPresentable_metric_of_finite_discrete`,
  `isWeaklyPresentable_metric_implies_finite_discrete`,
  `isInternallyPresentable_metric_iff_finite_discrete` ↔ `expl:internal-fp` (item 1).
- `NonDistribCompleteLattice`, `nonDistribCompleteLattice_not_distrib`,
  `not_isInternallyPresentable_twoElement_nonDistribLattice` ↔ `expl:internal-fp` (item 2) and
  Appendix B (`2319–2329`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

universe u v

/-! ### 1. Filtered Metric Colimits and `expl:internal-fp` Item 1 -/

section FilteredMetricColimits

/-- Finite metric space on `S` where distinct `a, b` have distance `1 / (N + 1)` and all other
distinct pairs have distance `1`. -/
@[expose] noncomputable def pairCloseMet {S : Type u} [DecidableEq S] (a b : S) (N : ℕ) :
    OneBoundedMet.{u} where
  carrier := S
  instMetricSpace :=
    { dist := fun x y ↦ if x = y then 0 else
        if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 / (N + 1 : ℝ) else 1
      dist_self := fun _ ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm, and_comm, or_comm]
      dist_triangle := fun x y z ↦ by
        have hpos : (0 : ℝ) < 1 / (N + 1 : ℝ) := by positivity
        have hle1 : (1 / (N + 1 : ℝ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        by_cases hxz : x = z
        · subst hxz; simp only [↓reduceIte]; split_ifs <;> linarith
        · by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · by_cases hyz : y = z
            · subst hyz; simp [hxz]
            · simp only [hxz, hxy, hyz, ↓reduceIte]
              by_cases hp1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a) <;>
                by_cases hp2 : (y = a ∧ z = b) ∨ (y = b ∧ z = a)
              · rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  rcases hp2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                  first | exact absurd rfl hxz | exact absurd h1.symm hxz
              · simp only [hp1, hp2, ↓reduceIte]; split_ifs <;> linarith
              · simp only [hp1, hp2, ↓reduceIte]; split_ifs <;> linarith
              · simp only [hp1, hp2, ↓reduceIte]; split_ifs <;> linarith
      edist := fun x y ↦ ENNReal.ofReal (if x = y then 0 else
        if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 / (N + 1 : ℝ) else 1)
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        by_contra hne; simp only [hne, ↓reduceIte, one_div] at h; split_ifs at h
        · exact inv_ne_zero (by positivity) h
        · norm_num at h }
  dist_le_one := fun x y ↦ by
    change (if x = y then (0 : ℝ) else
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 / (N + 1 : ℝ) else 1) ≤ 1
    split_ifs <;> first | exact zero_le_one | exact le_rfl |
      exact div_le_one_of_le₀ (by linarith) (by positivity)

lemma dist_pairCloseMet {S : Type u} [DecidableEq S] (a b : S) (N : ℕ) (x y : S) :
    @dist (pairCloseMet a b N).carrier (pairCloseMet a b N).instMetricSpace.toDist x y =
      if x = y then 0 else
        if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 / (N + 1 : ℝ) else 1 := rfl

/-- Model in `HornModel metricHornTheory` associated to `pairCloseMet a b N`. -/
@[expose] noncomputable def pairCloseMetModel {S : Type u} [DecidableEq S] (a b : S) (N : ℕ) :
    HornModel metricHornTheory.{u} :=
  hornModelMetricEquivOneBoundedMet.inverse.obj (pairCloseMet a b N)

/-- Terminal `1`-point metric model `{*}` in `HornModel metricHornTheory`. -/
@[expose] noncomputable def unitMetricObj : HornModel metricHornTheory.{u} :=
  pairCloseMetModel (⟨()⟩ : ULift.{u} PUnit.{1}) ⟨()⟩ 0

private noncomputable def twoPointDecayChain :
    ULift.{u} ℕ ⥤ HornModel metricHornTheory.{u} where
  obj n := pairCloseMetModel (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ n.down
  map {m n} h := ObjectProperty.homMk
    (binRelHomMk _root_.id fun ε (a b : ULift.{u} Bool) hab ↦ by
      have hle : (m.down : ℝ) + 1 ≤ n.down + 1 := by exact_mod_cast Nat.succ_le_succ h.down.down
      have hab' :
          @dist (pairCloseMet (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ m.down).carrier
            (pairCloseMet (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ m.down).instMetricSpace.toDist a b ≤
          (ε.down.1 : ℝ) := hab
      rw [dist_pairCloseMet] at hab'
      change @dist (pairCloseMet (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ n.down).carrier
          (pairCloseMet (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ n.down).instMetricSpace.toDist a b ≤
        (ε.down.1 : ℝ)
      rw [dist_pairCloseMet]
      split_ifs at hab' ⊢
      · exact hab'
      · exact (one_div_le_one_div_of_le (by positivity) hle).trans hab'
      · exact hab')
  map_id _ := by ext1; ext x; rfl
  map_comp _ _ := by ext1; ext x; rfl

private noncomputable def twoPointDecayCocone : Cocone twoPointDecayChain.{u} where
  pt := unitMetricObj.{u}
  ι := { app _ := ObjectProperty.homMk
           (binRelHomMk (fun _ ↦ (⟨()⟩ : ULift.{u} PUnit.{1})) fun ε _ _ _ ↦ by
             rw [dist_pairCloseMet, ite_eq_left rfl]
             exact Rat.cast_nonneg.2 ε.down.2.1)
         naturality _ _ _ := by ext1; ext x; rfl }

private noncomputable def isColimitTwoPointDecayCocone :
    IsColimit twoPointDecayCocone.{u} := by
  let z0 : ULift.{u} ℕ := ⟨0⟩
  have hmerge (s : Cocone twoPointDecayChain.{u}) :
      (s.ι.app z0).hom ⟨false⟩ = (s.ι.app z0).hom ⟨true⟩ := by
    apply hornModelDist_eq_zero s.pt
    refine le_antisymm (le_of_forall_pos_lt_add fun η hη ↦ ?_) (hornModelDist_nonneg s.pt _ _)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    let fn : ULift.{u} Bool → s.pt.obj.carrier := (s.ι.app ⟨n⟩).hom
    have hw (b : ULift.{u} Bool) : fn b = (s.ι.app z0).hom b :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w (homOfLE (Nat.zero_le n)))) b
    let edge01 : RelEdge metricRelSignature.{u} (ULift.{u} Bool) :=
      metricEdge (UnitIntervalRat.invSucc n) (⟨false⟩ : ULift.{u} Bool) ⟨true⟩
    have hmem : edge01 ∈ (twoPointDecayChain.obj ⟨n⟩).obj.edges := by
      refine (mem_binRelEdges _ (ULift.up (UnitIntervalRat.invSucc n))
        (⟨false⟩ : ULift.{u} Bool) ⟨true⟩).2 ?_
      change @dist (pairCloseMet (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ n).carrier
        (pairCloseMet (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ n).instMetricSpace.toDist
        ⟨false⟩ ⟨true⟩ ≤ ((UnitIntervalRat.invSucc n).1 : ℝ)
      rw [dist_pairCloseMet]; simp
    have hmap : edge01.map fn ∈ s.pt.obj.edges :=
      (s.ι.app ⟨n⟩).hom.map_edges hmem
    have hmap' : metricEdge (UnitIntervalRat.invSucc n)
        ((s.ι.app z0).hom ⟨false⟩) ((s.ι.app z0).hom ⟨true⟩) ∈ s.pt.obj.edges := by
      have heq : edge01.map fn = metricEdge (UnitIntervalRat.invSucc n)
          ((s.ι.app z0).hom ⟨false⟩) ((s.ι.app z0).hom ⟨true⟩) := by
        dsimp only [edge01]
        rw [binRelEdge_map fn, hw ⟨false⟩, hw ⟨true⟩]
      rwa [← heq]
    have hle := (models_metricEdge_iff_dist_le s.pt (UnitIntervalRat.invSucc n)
      ((s.ι.app z0).hom ⟨false⟩) ((s.ι.app z0).hom ⟨true⟩)).1 hmap'
    have hn' : ((UnitIntervalRat.invSucc n).1 : ℝ) < η := by simpa using hn
    have hle' : hornModelDist s.pt ((s.ι.app z0).hom ⟨false⟩) ((s.ι.app z0).hom ⟨true⟩) ≤
        ((UnitIntervalRat.invSucc n).1 : ℝ) := hle
    exact (hle'.trans_lt hn').trans_eq (zero_add η).symm
  exact
    { desc s := ObjectProperty.homMk
        ⟨fun _ ↦ (s.ι.app z0).hom ⟨false⟩, fun e _ ↦ by
          obtain ⟨⟨ε⟩, a, b, rfl⟩ := exists_binRelEdge e
          change (metricEdge ε a b).map _ ∈ s.pt.obj.edges
          rw [binRelEdge_map]
          exact (models_metricEdge_iff_dist_le s.pt ε _ _).2
            ((hornModelDist_self s.pt _).le.trans (Rat.cast_nonneg.2 ε.2.1))⟩
      fac s zn := by
        ext1; ext ⟨b⟩
        have hw : (s.ι.app zn).hom ⟨b⟩ = (s.ι.app z0).hom ⟨b⟩ :=
          DFunLike.congr_fun
            (congrArg InducedCategory.Hom.hom (s.w (homOfLE (Nat.zero_le zn.down)))) ⟨b⟩
        cases b
        · exact hw.symm
        · exact (hmerge s).trans hw.symm
      uniq s m hm := by
        ext1; ext ⟨⟨⟩⟩
        exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hm z0)) ⟨false⟩ }

/-- **Example 3.15 (item 1, external failure, `expl:internal-fp`)**: no nonempty `1`-bounded metric
space (`[Nonempty X]`) is externally `ℵ₀`-presentable in `HornModel metricHornTheory`, because
its hom-functor fails to preserve the colimit of the `ω`-chain `D_n = {0, 1}` with
`d(0, 1) = 1 / (n + 1)`. -/
theorem not_isFinitelyPresentable_metric_of_nonempty
    (X : HornModel metricHornTheory.{u}) [Nonempty X] :
    ¬ IsCardinalPresentable X Cardinal.aleph0.{u} := by
  intro hPres
  have _ : IsCardinalFiltered (ULift.{u} ℕ) Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff (ULift.{u} ℕ)).2 inferInstance
  let constHom (b : Bool) : X ⟶ twoPointDecayChain.obj ⟨0⟩ :=
    ObjectProperty.homMk ⟨fun _ ↦ ⟨b⟩, fun e _ ↦ by
      obtain ⟨⟨ε⟩, x, y, rfl⟩ := exists_binRelEdge e
      change (metricEdge ε x y).map (fun _ ↦ (⟨b⟩ : ULift.{u} Bool)) ∈
        (twoPointDecayChain.obj ⟨0⟩).obj.edges
      rw [binRelEdge_map]
      refine (mem_binRelEdges _ (ULift.up ε) (⟨b⟩ : ULift.{u} Bool) ⟨b⟩).2 ?_
      change @dist (pairCloseMet (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ 0).carrier
        (pairCloseMet (⟨false⟩ : ULift.{u} Bool) ⟨true⟩ 0).instMetricSpace.toDist ⟨b⟩ ⟨b⟩ ≤
        (ε.1 : ℝ)
      rw [dist_pairCloseMet, ite_eq_left rfl]
      exact Rat.cast_nonneg.2 ε.2.1⟩
  obtain ⟨k, u, hk⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u}
    isColimitTwoPointDecayCocone (constHom false) (constHom true) (by ext1; ext x; rfl)
  cases DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hk) (Classical.arbitrary X)

/-- Set of eventual distance upper bounds between elements `p` and `q` in a diagram
`D : J ⥤ HornModel metricHornTheory`. -/
def filteredMetricSpanSet {J : Type u} [SmallCategory J]
    (D : J ⥤ HornModel metricHornTheory.{u}) (p q : Σ j : J, (D.obj j).obj.carrier) : Set ℝ :=
  {r : ℝ | ∃ (k : J) (u : p.1 ⟶ k) (v : q.1 ⟶ k),
    hornModelDist (D.obj k) ((D.map u).hom p.2) ((D.map v).hom q.2) ≤ r}

/-- Infimum pseudometric pre-distance between `p` and `q` in a filtered metric diagram `D`. -/
noncomputable def filteredMetricPreDist {J : Type u} [SmallCategory J]
    (D : J ⥤ HornModel metricHornTheory.{u}) (p q : Σ j : J, (D.obj j).obj.carrier) : ℝ :=
  sInf (filteredMetricSpanSet D p q)

lemma filteredMetricSpanSet_nonempty {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) (p q : Σ j : J, (D.obj j).obj.carrier) :
    (filteredMetricSpanSet D p q).Nonempty :=
  ⟨1, IsFiltered.max p.1 q.1, IsFiltered.leftToMax p.1 q.1, IsFiltered.rightToMax p.1 q.1,
    hornModelDist_le_one (D.obj _) _ _⟩

lemma filteredMetricSpanSet_bddBelow {J : Type u} [SmallCategory J]
    (D : J ⥤ HornModel metricHornTheory.{u}) (p q : Σ j : J, (D.obj j).obj.carrier) :
    BddBelow (filteredMetricSpanSet D p q) :=
  ⟨0, by rintro _ ⟨_, _, _, hr⟩; exact (hornModelDist_nonneg _ _ _).trans hr⟩

lemma exists_of_filteredMetricPreDist_lt {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) {p q : Σ j : J, (D.obj j).obj.carrier} {r : ℝ}
    (h : filteredMetricPreDist D p q < r) :
    ∃ (k : J) (u : p.1 ⟶ k) (v : q.1 ⟶ k),
      hornModelDist (D.obj k) ((D.map u).hom p.2) ((D.map v).hom q.2) < r := by
  obtain ⟨s, ⟨k, u, v, hs⟩, hsr⟩ :=
    (csInf_lt_iff (filteredMetricSpanSet_bddBelow D p q)
      (filteredMetricSpanSet_nonempty D p q)).1 h
  exact ⟨k, u, v, hs.trans_lt hsr⟩

lemma metricHom_dist_le {M N : HornModel metricHornTheory.{u}} (g : M ⟶ N) (a b : M) :
    hornModelDist N (g.hom a) (g.hom b) ≤ hornModelDist M a b :=
  (hornModelMetricEquivOneBoundedMet.functor.map g).dist_le a b

lemma filteredMetricPreDist_self {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) (p : Σ j : J, (D.obj j).obj.carrier) :
    filteredMetricPreDist D p p = 0 :=
  le_antisymm (csInf_le (filteredMetricSpanSet_bddBelow D p p)
    ⟨p.1, 𝟙 p.1, 𝟙 p.1, (hornModelDist_self (D.obj p.1) _).le⟩)
    (le_csInf (filteredMetricSpanSet_nonempty D p p)
      (by rintro _ ⟨_, _, _, hr⟩; exact (hornModelDist_nonneg _ _ _).trans hr))

lemma filteredMetricPreDist_comm {J : Type u} [SmallCategory J]
    (D : J ⥤ HornModel metricHornTheory.{u}) (p q : Σ j : J, (D.obj j).obj.carrier) :
    filteredMetricPreDist D p q = filteredMetricPreDist D q p := by
  have hset : filteredMetricSpanSet D p q = filteredMetricSpanSet D q p := by
    ext r; exact ⟨fun ⟨k, u, v, hr⟩ ↦ ⟨k, v, u, by rwa [hornModelDist_comm]⟩,
      fun ⟨k, u, v, hr⟩ ↦ ⟨k, v, u, by rwa [hornModelDist_comm]⟩⟩
  simp [filteredMetricPreDist, hset]

lemma filteredMetricPreDist_triangle {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) (p q r : Σ j : J, (D.obj j).obj.carrier) :
    filteredMetricPreDist D p r ≤ filteredMetricPreDist D p q + filteredMetricPreDist D q r := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨r₁, ⟨k₁, u₁, v₁, hr₁⟩, hlt₁⟩ :=
    (csInf_lt_iff (filteredMetricSpanSet_bddBelow D p q) (filteredMetricSpanSet_nonempty D p q)).1
      (lt_add_of_pos_right _ (half_pos hη))
  obtain ⟨r₂, ⟨k₂, u₂, v₂, hr₂⟩, hlt₂⟩ :=
    (csInf_lt_iff (filteredMetricSpanSet_bddBelow D q r) (filteredMetricSpanSet_nonempty D q r)).1
      (lt_add_of_pos_right _ (half_pos hη))
  let k₀ := IsFiltered.max k₁ k₂; let a₁ := IsFiltered.leftToMax k₁ k₂
  let a₂ := IsFiltered.rightToMax k₁ k₂
  let k := IsFiltered.coeq (v₁ ≫ a₁) (u₂ ≫ a₂); let w := IsFiltered.coeqHom (v₁ ≫ a₁) (u₂ ≫ a₂)
  have hw : (D.map (v₁ ≫ a₁ ≫ w)).hom q.2 = (D.map (u₂ ≫ a₂ ≫ w)).hom q.2 :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (congrArg D.map
      (by simpa [Category.assoc] using IsFiltered.coeq_condition (v₁ ≫ a₁) (u₂ ≫ a₂)))) q.2
  have hcomp {i₁ i₂ i₃ : J} (g₁ : i₁ ⟶ i₂) (g₂ : i₂ ⟶ i₃) (x : D.obj i₁) :
      (D.map (g₁ ≫ g₂)).hom x = (D.map g₂).hom ((D.map g₁).hom x) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp g₁ g₂)) x
  have h1 : hornModelDist (D.obj k) ((D.map (u₁ ≫ a₁ ≫ w)).hom p.2)
      ((D.map (v₁ ≫ a₁ ≫ w)).hom q.2) ≤ r₁ := by
    rw [hcomp u₁ (a₁ ≫ w), hcomp v₁ (a₁ ≫ w)]
    exact (metricHom_dist_le (D.map (a₁ ≫ w)) _ _).trans hr₁
  have h2 : hornModelDist (D.obj k) ((D.map (u₂ ≫ a₂ ≫ w)).hom q.2)
      ((D.map (v₂ ≫ a₂ ≫ w)).hom r.2) ≤ r₂ := by
    rw [hcomp u₂ (a₂ ≫ w), hcomp v₂ (a₂ ≫ w)]
    exact (metricHom_dist_le (D.map (a₂ ≫ w)) _ _).trans hr₂
  have htri : hornModelDist (D.obj k) ((D.map (u₁ ≫ a₁ ≫ w)).hom p.2)
      ((D.map (v₂ ≫ a₂ ≫ w)).hom r.2) ≤ r₁ + r₂ :=
    (hornModelDist_triangle (D.obj k) _ ((D.map (v₁ ≫ a₁ ≫ w)).hom q.2) _).trans
      (by rw [← hw] at h2; exact add_le_add h1 h2)
  have hd_le : filteredMetricPreDist D p r ≤ r₁ + r₂ :=
    csInf_le (filteredMetricSpanSet_bddBelow D p r) ⟨k, u₁ ≫ a₁ ≫ w, v₂ ≫ a₂ ≫ w, htri⟩
  change r₁ < filteredMetricPreDist D p q + η / 2 at hlt₁
  change r₂ < filteredMetricPreDist D q r + η / 2 at hlt₂
  linarith

lemma filteredMetricPreDist_congr {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) {p₁ p₂ q₁ q₂ : Σ j : J, (D.obj j).obj.carrier}
    (hp : filteredMetricPreDist D p₁ p₂ = 0) (hq : filteredMetricPreDist D q₁ q₂ = 0) :
    filteredMetricPreDist D p₁ q₁ = filteredMetricPreDist D p₂ q₂ := by
  have step {a b c d : Σ j : J, (D.obj j).obj.carrier} (h1 : filteredMetricPreDist D a b = 0)
      (h2 : filteredMetricPreDist D c d = 0) :
      filteredMetricPreDist D a c ≤ filteredMetricPreDist D b d := by
    have t1 := filteredMetricPreDist_triangle D a b c
    have t2 := filteredMetricPreDist_triangle D b d c
    rw [h1, zero_add] at t1; rw [(filteredMetricPreDist_comm D d c).trans h2, add_zero] at t2
    exact t1.trans t2
  exact le_antisymm (step hp hq)
    (step ((filteredMetricPreDist_comm D p₂ p₁).trans hp)
      ((filteredMetricPreDist_comm D q₂ q₁).trans hq))

/-- Explicit quotient `1`-bounded metric space computing the filtered colimit of `D`. -/
@[expose] noncomputable def filteredMetricColimitMet {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) : OneBoundedMet.{u} where
  carrier := Quot fun p q : Σ j : J, (D.obj j).obj.carrier ↦ filteredMetricPreDist D p q = 0
  instMetricSpace :=
    { dist := Quot.lift₂ (filteredMetricPreDist D)
        (fun _ _ _ hq ↦ filteredMetricPreDist_congr D (filteredMetricPreDist_self D _) hq)
        (fun _ _ _ hp ↦ filteredMetricPreDist_congr D hp (filteredMetricPreDist_self D _))
      dist_self := fun x ↦ Quot.inductionOn x (filteredMetricPreDist_self D)
      dist_comm := fun x y ↦ Quot.inductionOn x fun p ↦ Quot.inductionOn y fun q ↦
        filteredMetricPreDist_comm D p q
      dist_triangle := fun x y z ↦ Quot.inductionOn x fun p ↦ Quot.inductionOn y fun q ↦
        Quot.inductionOn z fun r ↦ filteredMetricPreDist_triangle D p q r
      edist := fun x y ↦ ENNReal.ofReal (Quot.lift₂ (filteredMetricPreDist D)
        (fun _ _ _ hq ↦ filteredMetricPreDist_congr D (filteredMetricPreDist_self D _) hq)
        (fun _ _ _ hp ↦ filteredMetricPreDist_congr D hp (filteredMetricPreDist_self D _)) x y)
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {x y} h ↦
        Quot.inductionOn x (fun p ↦ Quot.inductionOn y (fun q h0 ↦ Quot.sound h0)) h }
  dist_le_one := fun x y ↦ Quot.inductionOn x fun p ↦ Quot.inductionOn y fun q ↦ by
    have hmem : (1 : ℝ) ∈ filteredMetricSpanSet D p q :=
      ⟨IsFiltered.max p.1 q.1, IsFiltered.leftToMax p.1 q.1, IsFiltered.rightToMax p.1 q.1,
        hornModelDist_le_one (D.obj _) _ _⟩
    exact csInf_le (filteredMetricSpanSet_bddBelow D p q) hmem

/-- Explicit colimit cocone in `HornModel metricHornTheory` carried by
`filteredMetricColimitMet D`. -/
@[expose] noncomputable def filteredMetricColimitCocone
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) : Cocone D where
  pt := hornModelMetricEquivOneBoundedMet.inverse.obj (filteredMetricColimitMet D)
  ι :=
    { app j := ObjectProperty.homMk
        ⟨fun a ↦ (Quot.mk
            (fun p q : Σ j : J, (D.obj j).obj.carrier ↦ filteredMetricPreDist D p q = 0)
            ⟨j, a⟩ : (filteredMetricColimitMet D).carrier),
          fun e he ↦ by
            obtain ⟨⟨ε⟩, a, b, rfl⟩ := exists_binRelEdge e
            have hda : hornModelDist (D.obj j) ((D.map (𝟙 j)).hom a) ((D.map (𝟙 j)).hom b) ≤
                (ε.1 : ℝ) := by
              rw [D.map_id]; exact (models_metricEdge_iff_dist_le (D.obj j) ε a b).1 he
            have hmem : (ε.1 : ℝ) ∈ filteredMetricSpanSet D ⟨j, a⟩ ⟨j, b⟩ := ⟨j, 𝟙 j, 𝟙 j, hda⟩
            have hle : filteredMetricPreDist D ⟨j, a⟩ ⟨j, b⟩ ≤ (ε.1 : ℝ) :=
              csInf_le (filteredMetricSpanSet_bddBelow D ⟨j, a⟩ ⟨j, b⟩) hmem
            let fn : (D.obj j).obj.carrier → (filteredMetricColimitMet D).carrier :=
              fun a ↦ Quot.mk _ ⟨j, a⟩
            change (binRelEdge (ULift.up ε) a b).map fn ∈
              binRelEdges (X := (filteredMetricColimitMet D).carrier)
                (fun δ x y ↦ dist x y ≤ (δ.down.1 : ℝ))
            rw [binRelEdge_map fn]; exact (mem_binRelEdges _ (ULift.up ε) _ _).2 hle⟩
      naturality {j₁ j₂} u := by
        refine ObjectProperty.hom_ext _ (RelStr.hom_ext fun a ↦ Quot.sound ?_)
        have h0 : (0 : ℝ) ∈ filteredMetricSpanSet D ⟨j₂, (D.map u).hom a⟩ ⟨j₁, a⟩ :=
          ⟨j₂, 𝟙 j₂, u, by rw [D.map_id]; exact (hornModelDist_self (D.obj j₂) _).le⟩
        exact le_antisymm (csInf_le (filteredMetricSpanSet_bddBelow D _ _) h0)
          (le_csInf (filteredMetricSpanSet_nonempty D _ _)
            (by rintro _ ⟨_, _, _, hr⟩; exact (hornModelDist_nonneg _ _ _).trans hr)) }

lemma hornModelDist_le_filteredMetricPreDist {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ HornModel metricHornTheory.{u}} (p q : Σ j : J, (D.obj j).obj.carrier)
    (s : Cocone D) :
    hornModelDist s.pt ((s.ι.app p.1).hom p.2) ((s.ι.app q.1).hom q.2) ≤
      filteredMetricPreDist D p q := by
  refine le_csInf (filteredMetricSpanSet_nonempty D p q) ?_
  rintro r ⟨k, u, v, hr⟩
  rw [← DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w u)) p.2,
    ← DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w v)) q.2]
  exact (metricHom_dist_le (s.ι.app k) _ _).trans hr

/-- `filteredMetricColimitCocone D` is a colimit cocone in `HornModel metricHornTheory`. -/
noncomputable def isColimitFilteredMetricColimitCocone {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) : IsColimit (filteredMetricColimitCocone D) :=
  { desc s :=
      let fL : (filteredMetricColimitMet D).carrier → s.pt.obj.carrier :=
        Quot.lift (fun p ↦ (s.ι.app p.1).hom p.2) fun p q
            (hpq : filteredMetricPreDist D p q = 0) ↦
          hornModelDist_eq_zero s.pt (le_antisymm
            ((hornModelDist_le_filteredMetricPreDist p q s).trans hpq.le)
            (hornModelDist_nonneg s.pt _ _))
      ObjectProperty.homMk
        ⟨(fL : (filteredMetricColimitCocone D).pt.obj.carrier → s.pt.obj.carrier), fun e he ↦ by
          obtain ⟨⟨ε⟩, x, y, rfl⟩ := exists_binRelEdge e
          let x₀ : (filteredMetricColimitMet D).carrier := x
          let y₀ : (filteredMetricColimitMet D).carrier := y
          change (metricEdge ε x₀ y₀).map fL ∈ s.pt.obj.edges
          rw [binRelEdge_map fL]
          refine (models_metricEdge_iff_dist_le s.pt ε _ _).2 ?_
          have he' : binRelEdge (ULift.up ε) x₀ y₀ ∈
              binRelEdges (X := (filteredMetricColimitMet D).carrier)
                (fun δ a b ↦ dist a b ≤ (δ.down.1 : ℝ)) := he
          have hxy : @dist (filteredMetricColimitMet D).carrier _ x₀ y₀ ≤ (ε.1 : ℝ) :=
            (mem_binRelEdges (X := (filteredMetricColimitMet D).carrier)
              (fun δ a b ↦ dist a b ≤ (δ.down.1 : ℝ)) (ULift.up ε) x₀ y₀).1 he'
          exact Quot.inductionOn (motive := fun x₁ : (filteredMetricColimitMet D).carrier ↦
              ∀ y₁ : (filteredMetricColimitMet D).carrier,
                @dist (filteredMetricColimitMet D).carrier _ x₁ y₁ ≤ (ε.1 : ℝ) →
                hornModelDist s.pt (fL x₁) (fL y₁) ≤ (ε.1 : ℝ)) x₀
            (fun p y₁ ↦ Quot.inductionOn
              (motive := fun y₁ : (filteredMetricColimitMet D).carrier ↦
                @dist (filteredMetricColimitMet D).carrier _ (Quot.mk _ p) y₁ ≤ (ε.1 : ℝ) →
                  hornModelDist s.pt ((s.ι.app p.1).hom p.2) (fL y₁) ≤ (ε.1 : ℝ)) y₁
              fun q hpq ↦ (hornModelDist_le_filteredMetricPreDist p q s).trans hpq) y₀ hxy⟩
    fac _ _ := by ext1; exact RelStr.hom_ext fun _ ↦ rfl
    uniq s m hm := by
      ext1; refine RelStr.hom_ext fun x ↦ ?_
      let x₀ : (filteredMetricColimitMet D).carrier := x
      change m.hom x₀ = Quot.lift (fun p ↦ (s.ι.app p.1).hom p.2) _ x₀
      exact Quot.inductionOn (motive := fun x₁ : (filteredMetricColimitMet D).carrier ↦
          m.hom x₁ = Quot.lift (fun p ↦ (s.ι.app p.1).hom p.2) _ x₁) x₀ fun p ↦
        DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hm p.1)) p.2 }

/-- Exact distance formula in any filtered colimit `c` of `1`-bounded metric spaces. -/
theorem dist_filteredMetricColimitCocone {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel metricHornTheory.{u}) {c : Cocone D} (hc : IsColimit c)
    (j : J) (a b : D.obj j) :
    filteredMetricPreDist D ⟨j, a⟩ ⟨j, b⟩ =
      hornModelDist c.pt ((c.ι.app j).hom a) ((c.ι.app j).hom b) := by
  let cQ := filteredMetricColimitCocone D
  let hcQ := isColimitFilteredMetricColimitCocone D
  let eColim : cQ.pt ≅ c.pt := hcQ.coconePointUniqueUpToIso hc
  have hq : hornModelDist cQ.pt ((cQ.ι.app j).hom a) ((cQ.ι.app j).hom b) =
      filteredMetricPreDist D ⟨j, a⟩ ⟨j, b⟩ := by
    let q0 : (filteredMetricColimitMet D).carrier := Quot.mk
      (fun p q : Σ j : J, (D.obj j).obj.carrier ↦ filteredMetricPreDist D p q = 0) ⟨j, a⟩
    let q1 : (filteredMetricColimitMet D).carrier := Quot.mk
      (fun p q : Σ j : J, (D.obj j).obj.carrier ↦ filteredMetricPreDist D p q = 0) ⟨j, b⟩
    exact dist_hornModelToOneBoundedMet (filteredMetricColimitMet D) q0 q1
  have h1 := metricHom_dist_le eColim.inv ((c.ι.app j).hom a) ((c.ι.app j).hom b)
  have h2 := metricHom_dist_le eColim.hom ((cQ.ι.app j).hom a) ((cQ.ι.app j).hom b)
  have hi (x : D.obj j) : eColim.inv.hom ((c.ι.app j).hom x) = (cQ.ι.app j).hom x :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
      (hcQ.comp_coconePointUniqueUpToIso_inv hc j)) x
  have hh (x : D.obj j) : eColim.hom.hom ((cQ.ι.app j).hom x) = (c.ι.app j).hom x :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
      (hcQ.comp_coconePointUniqueUpToIso_hom hc j)) x
  rw [hi a, hi b, hq] at h1; rw [hh a, hh b, hq] at h2; exact le_antisymm h1 h2

/-- **Example 3.15 (item 1, positive half, `expl:internal-fp`)**: every finite discrete `1`-bounded
metric space (`[Finite X]` with `dist x y = 1` for `x ≠ y`) is internally `ℵ₀`-presentable in
`HornModel metricHornTheory`. -/
theorem isInternallyPresentable_metric_of_finite_discrete
    (X : HornModel metricHornTheory.{u}) [Finite X]
    (hdisc : ∀ x y : hornModelToOneBoundedMet X, x ≠ y → dist x y = 1) :
    IsInternallyPresentable metricHornTheory.{u} Cardinal.aleph0.{u} X := by
  classical
  rw [isInternallyPresentable_iff_weakly_and_coWeakly]; refine ⟨?_, ?_⟩
  · rw [isWeaklyPresentable_iff_isCardinalCompact_and_card_lt, isCardinalCompact_iff]
    refine ⟨fun C ↦ ⟨∅, Set.empty_subset _, (hasCardinalLT_iff_cardinal_mk_lt _ _).1
        (hasCardinalLT_of_finite _ _ le_rfl),
      ObjectProperty.homMk ⟨hornReflection metricHornTheory.{u} ⟨C.Y, ∅⟩ ∘ C.inj, fun e he ↦ by
        obtain ⟨⟨ε⟩, x, y, rfl⟩ := exists_binRelEdge e; rw [binRelEdge_map]
        refine (models_metricEdge_iff_dist_le ((hornReflector metricHornTheory.{u}).obj ⟨C.Y, ∅⟩)
          ε _ _).2 ?_
        by_cases hxy : x = y
        · subst hxy; exact (hornModelDist_self _ _).le.trans (Rat.cast_nonneg.2 ε.2.1)
        · have hm := (models_metricEdge_iff_dist_le X ε x y).1 he; rw [hdisc x y hxy] at hm
          exact (hornModelDist_le_one _ _ _).trans hm⟩, ?_⟩, Cardinal.mk_lt_aleph0⟩
    ext1; ext x
    change ((hornReflector metricHornTheory.{u}).map (C.subIncl (Set.empty_subset _))).hom
      (hornReflection metricHornTheory.{u} ⟨C.Y, ∅⟩ (C.inj x)) = C.coverHom.hom x
    rw [hornReflection_apply, hornReflector_map_mk_apply, HornCover.subIncl_apply,
      HornCover.coverHom_hom_apply]
  · rw [isCoWeaklyPresentable_def]; intro J _ _ D c hc cI hcI
    have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
    let F := D ⋙ hornInternalHom metricHornTheory.{u} X
    let cmp := (ihomColimitComparison metricHornTheory.{u} X c hcI).hom
    let appF {j : J} (u : F.obj j) : X.obj ⟶ (D.obj j).obj := u
    let appC (w : ((hornInternalHom metricHornTheory.{u} X).obj c.pt).obj.carrier) :
        X.obj ⟶ c.pt.obj := w
    have hstage (j : J) (u v : F.obj j) (δ : UnitIntervalRat)
        (hδ : ∀ x : X, filteredMetricPreDist D ⟨j, appF u x⟩ ⟨j, appF v x⟩ < (δ.1 : ℝ)) :
        metricEdge δ ((cI.ι.app j).hom u) ((cI.ι.app j).hom v) ∈ cI.pt.obj.edges := by
      have hex (x : X) : ∃ (mx : J) (αx : j ⟶ mx),
          hornModelDist (D.obj mx) ((D.map αx).hom (appF u x))
            ((D.map αx).hom (appF v x)) ≤ (δ.1 : ℝ) := by
        obtain ⟨r, ⟨k, w₁, w₂, hr⟩, hlt⟩ :=
          (csInf_lt_iff (filteredMetricSpanSet_bddBelow D ⟨j, appF u x⟩ ⟨j, appF v x⟩)
            (filteredMetricSpanSet_nonempty D ⟨j, appF u x⟩ ⟨j, appF v x⟩)).1 (hδ x)
        refine ⟨IsFiltered.coeq w₁ w₂, w₁ ≫ IsFiltered.coeqHom w₁ w₂, ?_⟩
        have h1 : (D.map (w₁ ≫ IsFiltered.coeqHom w₁ w₂)).hom (appF u x) =
            (D.map (IsFiltered.coeqHom w₁ w₂)).hom ((D.map w₁).hom (appF u x)) :=
          DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp _ _)) _
        have h2 : (D.map (w₁ ≫ IsFiltered.coeqHom w₁ w₂)).hom (appF v x) =
            (D.map (IsFiltered.coeqHom w₁ w₂)).hom ((D.map w₂).hom (appF v x)) := by
          rw [IsFiltered.coeq_condition]
          exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp _ _)) _
        rw [h1, h2]; exact (metricHom_dist_le (D.map _) _ _).trans (hr.trans hlt.le)
      choose mx αx hαx using hex; let _ : Fintype X := Fintype.ofFinite X
      have hfin : ∀ S : Finset X, ∃ (m : J) (α : j ⟶ m), ∀ x ∈ S,
          hornModelDist (D.obj m) ((D.map α).hom (appF u x))
            ((D.map α).hom (appF v x)) ≤ (δ.1 : ℝ) := by
        intro S; induction S using Finset.induction_on with
        | empty => exact ⟨j, 𝟙 j, by simp⟩
        | @insert a S _ ih =>
          obtain ⟨m₁, α₁, h₁⟩ := ih
          let m₀ := IsFiltered.max m₁ (mx a); let b₁ := IsFiltered.leftToMax m₁ (mx a)
          let b₂ := IsFiltered.rightToMax m₁ (mx a)
          let m := IsFiltered.coeq (α₁ ≫ b₁) (αx a ≫ b₂)
          let w := IsFiltered.coeqHom (α₁ ≫ b₁) (αx a ≫ b₂)
          have hα_a : α₁ ≫ b₁ ≫ w = αx a ≫ b₂ ≫ w := by
            simpa [Category.assoc] using IsFiltered.coeq_condition (α₁ ≫ b₁) (αx a ≫ b₂)
          have hmap {m' : J} (γ : j ⟶ m') (β : m' ⟶ m) (z : D.obj j) :
              (D.map (γ ≫ β)).hom z = (D.map β).hom ((D.map γ).hom z) :=
            DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp _ _)) _
          refine ⟨m, α₁ ≫ b₁ ≫ w, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hxS
          · rw [hα_a, hmap, hmap]; exact (metricHom_dist_le (D.map _) _ _).trans (hαx x)
          · rw [hmap, hmap]; exact (metricHom_dist_le (D.map _) _ _).trans (h₁ x hxS)
      obtain ⟨m, α, hα⟩ := hfin Finset.univ
      have hmem_m : metricEdge δ ((F.map α).hom u) ((F.map α).hom v) ∈ (F.obj m).obj.edges := by
        refine (mem_relInternalHom_edges_iff X.obj (D.obj m).obj _).2 fun x ↦ ?_
        rw [binRelEdge_map (fun g : relInternalHom X.obj (D.obj m).obj ↦ g x) (ULift.up δ)]
        exact (models_metricEdge_iff_dist_le (D.obj m) δ _ _).2 (hα x (Finset.mem_univ x))
      have hmap_cI : (metricEdge δ ((F.map α).hom u) ((F.map α).hom v)).map (cI.ι.app m).hom ∈
          cI.pt.obj.edges := (cI.ι.app m).hom.map_edges hmem_m
      rw [binRelEdge_map (cI.ι.app m).hom] at hmap_cI
      have hw_u : (cI.ι.app m).hom ((F.map α).hom u) = (cI.ι.app j).hom u :=
        DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (cI.w α)) u
      have hw_v : (cI.ι.app m).hom ((F.map α).hom v) = (cI.ι.app j).hom v :=
        DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (cI.w α)) v
      rwa [hw_u, hw_v] at hmap_cI
    have hstage_pair (w₁ w₂ : cI.pt) :
        ∃ (j : J) (u v : F.obj j), (cI.ι.app j).hom u = w₁ ∧ (cI.ι.app j).hom v = w₂ := by
      obtain ⟨j₁, u₁, rfl⟩ := hornModel_jointly_surjective_of_isColimit metricHornTheory.{u} hcI w₁
      obtain ⟨j₂, u₂, rfl⟩ := hornModel_jointly_surjective_of_isColimit metricHornTheory.{u} hcI w₂
      exact ⟨IsFiltered.max j₁ j₂, (F.map (IsFiltered.leftToMax j₁ j₂)).hom u₁,
        (F.map (IsFiltered.rightToMax j₁ j₂)).hom u₂,
        DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (cI.w _)) u₁,
        DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (cI.w _)) u₂⟩
    have hcmp_app (j : J) (u : F.obj j) (x : X) :
        appC (cmp ((cI.ι.app j).hom u)) x = (c.ι.app j).hom (appF u x) :=
      DFunLike.congr_fun (congrArg appC (DFunLike.congr_fun
        (congrArg InducedCategory.Hom.hom
          (ihomColimitComparison_comp_ι metricHornTheory.{u} X c hcI j)) u)) x
    refine ⟨fun w₁ w₂ hcmp ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨j, u, v, rfl, rfl⟩ := hstage_pair w₁ w₂
      apply hornModelDist_eq_zero cI.pt
      refine le_antisymm (le_of_forall_pos_lt_add fun η hη ↦ ?_) (hornModelDist_nonneg cI.pt _ _)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
      have hmem := hstage j u v (UnitIntervalRat.invSucc n) fun x ↦ by
        have hxeq : (c.ι.app j).hom (appF u x) = (c.ι.app j).hom (appF v x) :=
          (hcmp_app j u x).symm.trans
            ((DFunLike.congr_fun (congrArg appC hcmp) x).trans (hcmp_app j v x))
        rw [dist_filteredMetricColimitCocone D hc, hxeq, hornModelDist_self]
        change (0 : ℝ) < ((UnitIntervalRat.invSucc n).1 : ℝ)
        simp only [UnitIntervalRat.val_invSucc]; positivity
      have hle := (models_metricEdge_iff_dist_le cI.pt (UnitIntervalRat.invSucc n) _ _).1 hmem
      have hn' : ((UnitIntervalRat.invSucc n).1 : ℝ) < η := by simpa using hn
      have hle' : hornModelDist cI.pt ((cI.ι.app j).hom u) ((cI.ι.app j).hom v) ≤
          ((UnitIntervalRat.invSucc n).1 : ℝ) := hle
      exact (hle'.trans_lt hn').trans_eq (zero_add η).symm
    · obtain ⟨⟨ε⟩, w₁, w₂, rfl⟩ := exists_binRelEdge e
      obtain ⟨j, u, v, rfl, rfl⟩ := hstage_pair w₁ w₂
      rw [binRelEdge_map] at he
      refine models_metric_arch cI.pt ε _ _ fun δ hδ ↦ hstage j u v δ fun x ↦ ?_
      have hx_edge : metricEdge ε ((c.ι.app j).hom (appF u x))
          ((c.ι.app j).hom (appF v x)) ∈ c.pt.obj.edges := by
        have hcomp :
            (metricEdge ε (appC (cmp ((cI.ι.app j).hom u)))
                (appC (cmp ((cI.ι.app j).hom v)))).map
              (fun g : X.obj ⟶ c.pt.obj ↦ g x) =
            metricEdge ε ((c.ι.app j).hom (appF u x)) ((c.ι.app j).hom (appF v x)) := by
          rw [binRelEdge_map (fun g : X.obj ⟶ c.pt.obj ↦ g x),
            hcmp_app j u x, hcmp_app j v x]
        rw [← hcomp]; exact (mem_relInternalHom_edges_iff X.obj c.pt.obj _).1 he x
      rw [dist_filteredMetricColimitCocone D hc]
      exact ((models_metricEdge_iff_dist_le c.pt ε _ _).1 hx_edge).trans_lt (Rat.cast_lt.2 hδ)

private noncomputable def expandMetric (X : OneBoundedMet.{u}) [DecidableEq X.carrier] (n : ℕ) :
    OneBoundedMet.{u} where
  carrier := X.carrier
  instMetricSpace :=
    { dist := fun u v ↦ if u = v then 0 else min 1 (dist u v + 1 / (n + 1 : ℝ))
      dist_self := fun _ ↦ by simp
      dist_comm := fun u v ↦ by by_cases h : u = v <;> simp [h, eq_comm, dist_comm]
      dist_triangle := fun u v w ↦ by
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        by_cases huw : u = w
        · subst huw; rw [ite_eq_left rfl]
          have hn1 : 0 ≤ (if u = v then (0 : ℝ) else min 1 (dist u v + 1 / (n + 1 : ℝ))) := by
            split_ifs
            · exact le_rfl
            · exact le_min zero_le_one (add_nonneg dist_nonneg hpos.le)
          have hn2 : 0 ≤ (if v = u then (0 : ℝ) else min 1 (dist v u + 1 / (n + 1 : ℝ))) := by
            split_ifs
            · exact le_rfl
            · exact le_min zero_le_one (add_nonneg dist_nonneg hpos.le)
          exact add_nonneg hn1 hn2
        · by_cases huv : u = v
          · subst huv; simp [huw]
          · by_cases hvw : v = w
            · subst hvw; simp [huw]
            · simp only [huw, huv, hvw, ↓reduceIte]
              rcases min_cases 1 (dist u v + 1 / (n + 1 : ℝ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                rcases min_cases 1 (dist v w + 1 / (n + 1 : ℝ)) with ⟨h2, _⟩ | ⟨h2, _⟩
              · rw [h1, h2]; exact (min_le_left _ _).trans (by
                  have hnn : 0 ≤ (1 : ℝ) := zero_le_one; linarith)
              · rw [h1]; exact (min_le_left _ _).trans (by
                  have hnn : 0 ≤ dist v w + 1 / (n + 1 : ℝ) := add_nonneg dist_nonneg hpos.le
                  linarith)
              · rw [h2]; exact (min_le_left _ _).trans (by
                  have hnn : 0 ≤ dist u v + 1 / (n + 1 : ℝ) := add_nonneg dist_nonneg hpos.le
                  linarith)
              · rw [h1, h2]
                exact (min_le_right _ _).trans (by
                  have ht := dist_triangle u v w; linarith)
      edist := fun u v ↦ ENNReal.ofReal (if u = v then 0 else min 1 (dist u v + 1 / (n + 1 : ℝ)))
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {u v} h ↦ by
        by_contra hne; simp only [hne, ↓reduceIte] at h
        have hpos : (0 : ℝ) < min 1 (dist u v + 1 / (n + 1 : ℝ)) :=
          lt_min zero_lt_one (add_pos_of_nonneg_of_pos dist_nonneg (by positivity))
        linarith }
  dist_le_one u v := by
    change (if u = v then (0 : ℝ) else min 1 (dist u v + 1 / (n + 1 : ℝ))) ≤ 1
    split_ifs
    · exact zero_le_one
    · exact min_le_left _ _

private lemma expandMetric_dist_apply (X : OneBoundedMet.{u}) [DecidableEq X.carrier]
    (n : ℕ) (u v : X.carrier) :
    @dist (expandMetric X n).carrier (expandMetric X n).instMetricSpace.toDist u v =
      if u = v then 0 else min 1 (dist u v + 1 / (n + 1 : ℝ)) := rfl

/-- **Example 3.15 (item 1, converse, `expl:internal-fp`)**: every weakly `ℵ₀`-presentable
`1`-bounded metric space in `HornModel metricHornTheory` is finite and discrete (`dist x y = 1` for
all `x ≠ y`). -/
theorem isWeaklyPresentable_metric_implies_finite_discrete
    (X : HornModel metricHornTheory.{u})
    (hW : IsWeaklyPresentable metricHornTheory.{u} Cardinal.aleph0.{u} X) :
    Finite X ∧ ∀ x y : hornModelToOneBoundedMet X, x ≠ y → dist x y = 1 := by
  classical
  refine ⟨Cardinal.lt_aleph0_iff_finite.1 (hW.card_lt metricHornTheory.{u}), fun x y hxy ↦ ?_⟩
  let Xm := hornModelToOneBoundedMet X
  by_contra hne
  have hlt1 : dist x y < 1 := lt_of_le_of_ne (Xm.dist_le_one x y) hne
  let D : ULift.{u} ℕ ⥤ HornModel metricHornTheory.{u} :=
    { obj n := hornModelMetricEquivOneBoundedMet.inverse.obj (expandMetric Xm n.down)
      map {m n} h := hornModelMetricEquivOneBoundedMet.inverse.map
        ⟨_root_.id, fun (u v : Xm.carrier) ↦ by
          change @dist (expandMetric Xm n.down).carrier
              (expandMetric Xm n.down).instMetricSpace.toDist u v ≤
            @dist (expandMetric Xm m.down).carrier
              (expandMetric Xm m.down).instMetricSpace.toDist u v
          rw [expandMetric_dist_apply, expandMetric_dist_apply]
          by_cases huv : u = v
          · simp [huv]
          · simp only [huv, ↓reduceIte]
            have hle : (1 : ℝ) / (n.down + 1 : ℝ) ≤ 1 / (m.down + 1 : ℝ) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.succ_le_succ h.down.down)
            exact min_le_min le_rfl (add_le_add le_rfl hle)⟩
      map_id _ := by ext1; ext _; rfl
      map_comp _ _ := by ext1; ext _; rfl }
  let c : Cocone D :=
    { pt := X
      ι :=
        { app n := ObjectProperty.homMk ⟨_root_.id, fun e he ↦ by
            obtain ⟨⟨ε⟩, (u : Xm.carrier), (v : Xm.carrier), rfl⟩ := exists_binRelEdge e
            change (metricEdge ε u v).map _root_.id ∈ X.obj.edges
            rw [binRelEdge_map]
            have hduv : @dist (expandMetric Xm n.down).carrier
                (expandMetric Xm n.down).instMetricSpace.toDist u v ≤ (ε.1 : ℝ) :=
              (mem_binRelEdges (X := expandMetric Xm n.down) _ (ULift.up ε) u v).1 he
            refine (mem_edges_metricEdge_iff_dist_le X ε u v).2 ?_
            by_cases huv : u = v
            · subst huv; exact (dist_self u).le.trans (Rat.cast_nonneg.2 ε.2.1)
            · have hlt : dist u v ≤ @dist (expandMetric Xm n.down).carrier
                  (expandMetric Xm n.down).instMetricSpace.toDist u v := by
                rw [expandMetric_dist_apply, ite_eq_right huv]
                refine le_min (Xm.dist_le_one u v) ?_
                linarith [show (0 : ℝ) ≤ 1 / (n.down + 1 : ℝ) by positivity]
              exact hlt.trans hduv⟩
          naturality _ _ _ := by ext1; ext _; rfl } }
  have hc : IsColimit c :=
    { desc s := ObjectProperty.homMk ⟨(s.ι.app ⟨0⟩).hom, fun e he ↦ by
        obtain ⟨⟨ε⟩, (u : Xm.carrier), (v : Xm.carrier), rfl⟩ := exists_binRelEdge e
        have hmap : (metricEdge ε u v).map (s.ι.app ⟨0⟩).hom =
            metricEdge ε ((s.ι.app ⟨0⟩).hom u) ((s.ι.app ⟨0⟩).hom v) :=
          binRelEdge_map (s.ι.app ⟨0⟩).hom (ULift.up ε) u v
        change (metricEdge ε u v).map (s.ι.app ⟨0⟩).hom ∈ s.pt.obj.edges
        rw [hmap]
        refine (models_metricEdge_iff_dist_le s.pt ε _ _).2 ?_
        have hduv : dist u v ≤ (ε.1 : ℝ) := (mem_edges_metricEdge_iff_dist_le X ε u v).1 he
        by_cases hε1 : ε.1 = 1
        · rw [hε1]; exact_mod_cast hornModelDist_le_one s.pt _ _
        · have hε_lt : (ε.1 : ℝ) < 1 :=
            lt_of_le_of_ne (by exact_mod_cast ε.2.2) (by exact_mod_cast hε1)
          refine le_of_forall_pos_lt_add fun η hη ↦ ?_
          obtain ⟨δ, hδ_gt, hδ_lt⟩ :=
            exists_rat_btwn (lt_min (lt_add_of_pos_right (ε.1 : ℝ) hη) hε_lt)
          have hδ0 : 0 ≤ δ := by
            have h0 : (0 : ℝ) ≤ δ := ((Rat.cast_nonneg.2 ε.2.1).trans_lt hδ_gt).le
            exact_mod_cast h0
          have hδ1 : δ ≤ 1 := by
            have h1 : (δ : ℝ) ≤ 1 := hδ_lt.le.trans (min_le_right _ _)
            exact_mod_cast h1
          let δq : UnitIntervalRat := ⟨δ, hδ0, hδ1⟩
          have hpos_gap : 0 < (δ : ℝ) - (ε.1 : ℝ) := sub_pos.2 hδ_gt
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos_gap
          have hdk : @dist (expandMetric Xm k).carrier (expandMetric Xm k).instMetricSpace.toDist
              u v ≤ (δq.1 : ℝ) := by
            rw [expandMetric_dist_apply]
            split_ifs
            · exact Rat.cast_nonneg.2 hδ0
            · exact (min_le_right _ _).trans (by linarith)
          have hk_edge : metricEdge δq u v ∈ (D.obj ⟨k⟩).obj.edges :=
            (mem_binRelEdges (X := expandMetric Xm k) _ (ULift.up δq) u v).2 hdk
          let fn : Xm.carrier → s.pt.obj.carrier := (s.ι.app ⟨k⟩).hom
          have hs_edge : (metricEdge δq u v).map fn ∈ s.pt.obj.edges :=
            (s.ι.app ⟨k⟩).hom.map_edges hk_edge
          rw [binRelEdge_map fn] at hs_edge
          have hw (z : X) : fn z = (s.ι.app ⟨0⟩).hom z :=
            DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
              (s.w (homOfLE (Nat.zero_le k)))) z
          rw [hw u, hw v] at hs_edge
          have hs_le := (models_metricEdge_iff_dist_le s.pt δq _ _).1 hs_edge
          exact hs_le.trans_lt (hδ_lt.trans_le (min_le_left _ _))⟩
      fac s n := by
        ext1; ext z
        exact (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
          (s.w (homOfLE (Nat.zero_le n.down)))) z).symm
      uniq s m hm := by
        ext1; ext z
        exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hm ⟨0⟩)) z }
  have _ : IsCardinalFiltered (ULift.{u} ℕ) Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff (ULift.{u} ℕ)).2 inferInstance
  obtain ⟨k, g, hg⟩ := hW.exists_hom_of_isColimit metricHornTheory.{u} hc (𝟙 X)
  have hgid : ∀ z : X, g.hom z = z := fun z ↦
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hg) z
  have hle_k : @dist (expandMetric Xm k.down).carrier
      (expandMetric Xm k.down).instMetricSpace.toDist (g.hom x) (g.hom y) ≤ dist x y := by
    have h1 := (hornModelMetricEquivOneBoundedMet.functor.map g).dist_le x y
    change hornModelDist (D.obj k) (g.hom x) (g.hom y) ≤ hornModelDist X x y at h1
    have hd1 : hornModelDist (D.obj k) (g.hom x) (g.hom y) =
        @dist (expandMetric Xm k.down).carrier
          (expandMetric Xm k.down).instMetricSpace.toDist (g.hom x) (g.hom y) :=
      dist_hornModelToOneBoundedMet (expandMetric Xm k.down) (g.hom x) (g.hom y)
    rw [hd1] at h1
    exact h1
  have hle_xy : @dist (expandMetric Xm k.down).carrier
      (expandMetric Xm k.down).instMetricSpace.toDist x y ≤ dist x y := by
    simpa [hgid x, hgid y] using hle_k
  rw [expandMetric_dist_apply, ite_eq_right hxy] at hle_xy
  have hpos : (0 : ℝ) < 1 / (k.down + 1 : ℝ) := by positivity
  rcases min_cases (1 : ℝ) (dist x y + 1 / (k.down + 1 : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith

/-- **Example 3.15 (item 1, full characterization, `expl:internal-fp`)**: a `1`-bounded metric
space `X : HornModel metricHornTheory` is internally `ℵ₀`-presentable iff it is finite and discrete
(`dist x y = 1` for all `x ≠ y`). -/
theorem isInternallyPresentable_metric_iff_finite_discrete
    (X : HornModel metricHornTheory.{u}) :
    IsInternallyPresentable metricHornTheory.{u} Cardinal.aleph0.{u} X ↔
      Finite X ∧ ∀ x y : hornModelToOneBoundedMet X, x ≠ y → dist x y = 1 :=
  ⟨fun hInt ↦ isWeaklyPresentable_metric_implies_finite_discrete X
      (hInt.isWeaklyPresentable metricHornTheory.{u}),
   fun ⟨_hFin, hDisc⟩ ↦ isInternallyPresentable_metric_of_finite_discrete X hDisc⟩

end FilteredMetricColimits

/-! ### 2. `expl:internal-fp` Item 2: Non-Distributive Complete Lattice Counterexample -/

section NonDistribLattice

/-- **Example 3.15 (item 2, `expl:internal-fp`)**: complete lattice consisting of two copies
`l x`, `r x` (`x : ℝ`) of `ℝ` together with `⊥`, `⊤`, and an element `b` satisfying `l 0 ≤ b` and
`r 0 ≤ b`, where binary joins fail to distribute over directed infima. -/
inductive NonDistribCompleteLattice : Type
  | bot | l (x : ℝ) | r (x : ℝ) | b | top

/-- Explicit partial order relation on `NonDistribCompleteLattice`. -/
@[expose] def NonDistribCompleteLattice.le :
    NonDistribCompleteLattice → NonDistribCompleteLattice → Prop
  | .bot, _ => True
  | _, .top => True
  | .l x, .l y => x ≤ y
  | .r x, .r y => x ≤ y
  | .l x, .b => x ≤ 0
  | .r x, .b => x ≤ 0
  | .b, .b => True
  | _, _ => False

private noncomputable def nonDistribLeff (S : Set NonDistribCompleteLattice) : Set ℝ :=
  {x : ℝ | .l x ∈ S} ∪ (by classical exact if .b ∈ S then {0} else ∅)

private noncomputable def nonDistribReff (S : Set NonDistribCompleteLattice) : Set ℝ :=
  {x : ℝ | .r x ∈ S} ∪ (by classical exact if .b ∈ S then {0} else ∅)

/-- Infimum operation on `NonDistribCompleteLattice`. -/
noncomputable def nonDistribSInf (S : Set NonDistribCompleteLattice) :
    NonDistribCompleteLattice := by
  classical
  exact if .bot ∈ S then .bot
    else if ∀ z ∈ S, z = .top then .top
    else if ∀ z ∈ S, z = .b ∨ z = .top then .b
    else if (∀ z ∈ S, (∃ x, z = .l x) ∨ z = .b ∨ z = .top) ∧ BddBelow (nonDistribLeff S) then
      .l (sInf (nonDistribLeff S))
    else if (∀ z ∈ S, (∃ x, z = .r x) ∨ z = .b ∨ z = .top) ∧ BddBelow (nonDistribReff S) then
      .r (sInf (nonDistribReff S))
    else .bot

lemma nonDistrib_le_refl (a : NonDistribCompleteLattice) :
    NonDistribCompleteLattice.le a a := by
  cases a <;> simp [NonDistribCompleteLattice.le]

lemma nonDistrib_le_trans {a b₀ c : NonDistribCompleteLattice}
    (hab : NonDistribCompleteLattice.le a b₀) (hbc : NonDistribCompleteLattice.le b₀ c) :
    NonDistribCompleteLattice.le a c := by
  cases a <;> cases b₀ <;> cases c <;>
    simp_all only [NonDistribCompleteLattice.le] <;>
    linarith

lemma nonDistrib_le_antisymm {a b₀ : NonDistribCompleteLattice}
    (hab : NonDistribCompleteLattice.le a b₀) (hba : NonDistribCompleteLattice.le b₀ a) :
    a = b₀ := by
  cases a <;> cases b₀ <;>
    simp_all only [NonDistribCompleteLattice.le] <;>
    exact congrArg _ (le_antisymm hab hba)

lemma nonDistribSInf_le (S : Set NonDistribCompleteLattice) (z : NonDistribCompleteLattice)
    (hz : z ∈ S) : NonDistribCompleteLattice.le (nonDistribSInf S) z := by
  classical
  dsimp only [nonDistribSInf]
  split_ifs with h1 h2 h3 h4 h5
  · cases z <;> trivial
  · rw [h2 z hz]; cases z <;> trivial
  · rcases h3 z hz with rfl | rfl <;> trivial
  · rcases h4.1 z hz with ⟨x, rfl⟩ | rfl | rfl
    · exact csInf_le h4.2 (Or.inl hz)
    · exact csInf_le h4.2 (Or.inr (by simp [hz]))
    · trivial
  · rcases h5.1 z hz with ⟨x, rfl⟩ | rfl | rfl
    · exact csInf_le h5.2 (Or.inl hz)
    · exact csInf_le h5.2 (Or.inr (by simp [hz]))
    · trivial
  · cases z <;> trivial

lemma le_nonDistribSInf (S : Set NonDistribCompleteLattice) (w : NonDistribCompleteLattice)
    (hw : ∀ z ∈ S, NonDistribCompleteLattice.le w z) :
    NonDistribCompleteLattice.le w (nonDistribSInf S) := by
  classical
  cases w with
  | bot => cases nonDistribSInf S <;> trivial
  | top =>
    have htop : ∀ z ∈ S, z = .top := fun z hz ↦ by
      have := hw z hz; cases z <;> first | exact False.elim this | rfl
    dsimp only [nonDistribSInf]; split_ifs with h1
    · exact absurd (htop .bot h1) (by simp)
    · trivial
  | b =>
    have hb : ∀ z ∈ S, z = .b ∨ z = .top := fun z hz ↦ by
      have := hw z hz
      cases z <;> first | exact False.elim this | exact Or.inl rfl | exact Or.inr rfl
    dsimp only [nonDistribSInf]; split_ifs with h1 h2
    · rcases hb .bot h1 with h | h <;> cases h
    · trivial
    · trivial
  | l y =>
    have hl : ∀ z ∈ S, (∃ x, z = .l x) ∨ z = .b ∨ z = .top := fun z hz ↦ by
      have := hw z hz
      cases z with
      | l x => exact Or.inl ⟨x, rfl⟩
      | b => exact Or.inr (Or.inl rfl)
      | top => exact Or.inr (Or.inr rfl)
      | bot | r _ => exact False.elim this
    have hbdd : ∀ x ∈ nonDistribLeff S, y ≤ x := by
      rintro x (hxS | hx0)
      · exact hw (.l x) hxS
      · split_ifs at hx0 with hb
        · rw [Set.mem_singleton_iff.1 hx0]; exact hw .b hb
        · cases hx0
    dsimp only [nonDistribSInf]; split_ifs with h1 h2 h3 h4 h5
    · rcases hl .bot h1 with ⟨_, h⟩ | h | h <;> cases h
    · trivial
    · exact hw .b (by
        by_contra hn
        exact absurd (fun z hz ↦ (h3 z hz).resolve_left fun hb ↦ hn (hb ▸ hz)) h2)
    · push Not at h3; obtain ⟨z₀, hz₀, hneb, hnet⟩ := h3
      rcases hl z₀ hz₀ with ⟨x₀, rfl⟩ | rfl | rfl
      · exact le_csInf ⟨x₀, Or.inl hz₀⟩ hbdd
      · exact absurd rfl hneb
      · exact absurd rfl hnet
    · exact absurd ⟨hl, ⟨y, hbdd⟩⟩ h4
    · exact absurd ⟨hl, ⟨y, hbdd⟩⟩ h4
  | r y =>
    have hr : ∀ z ∈ S, (∃ x, z = .r x) ∨ z = .b ∨ z = .top := fun z hz ↦ by
      have := hw z hz
      cases z with
      | r x => exact Or.inl ⟨x, rfl⟩
      | b => exact Or.inr (Or.inl rfl)
      | top => exact Or.inr (Or.inr rfl)
      | bot | l _ => exact False.elim this
    have hbdd : ∀ x ∈ nonDistribReff S, y ≤ x := by
      rintro x (hxS | hx0)
      · exact hw (.r x) hxS
      · split_ifs at hx0 with hb
        · rw [Set.mem_singleton_iff.1 hx0]; exact hw .b hb
        · cases hx0
    dsimp only [nonDistribSInf]; split_ifs with h1 h2 h3 h4 h5
    · rcases hr .bot h1 with ⟨_, h⟩ | h | h <;> cases h
    · trivial
    · exact hw .b (by
        by_contra hn
        exact absurd (fun z hz ↦ (h3 z hz).resolve_left fun hb ↦ hn (hb ▸ hz)) h2)
    · push Not at h3; obtain ⟨z₀, hz₀, hneb, hnet⟩ := h3
      rcases hr z₀ hz₀ with ⟨x₀, rfl⟩ | rfl | rfl
      · rcases h4.1 _ hz₀ with ⟨_, h⟩ | h | h <;> cases h
      · exact absurd rfl hneb
      · exact absurd rfl hnet
    · push Not at h3; obtain ⟨z₀, hz₀, hneb, hnet⟩ := h3
      rcases hr z₀ hz₀ with ⟨x₀, rfl⟩ | rfl | rfl
      · exact le_csInf ⟨x₀, Or.inl hz₀⟩ hbdd
      · exact absurd rfl hneb
      · exact absurd rfl hnet
    · exact absurd ⟨hr, ⟨y, hbdd⟩⟩ h5

/-- `CompleteLattice` instance on `NonDistribCompleteLattice`. -/
noncomputable instance instCompleteLatticeNonDistribCompleteLattice :
    CompleteLattice NonDistribCompleteLattice :=
  @completeLatticeOfInf NonDistribCompleteLattice
    { le := NonDistribCompleteLattice.le
      le_refl := nonDistrib_le_refl
      le_trans := @nonDistrib_le_trans
      le_antisymm := @nonDistrib_le_antisymm }
    ⟨nonDistribSInf⟩
    fun S ↦ ⟨fun z hz ↦ nonDistribSInf_le S z hz, fun w hw ↦ le_nonDistribSInf S w hw⟩

private lemma nonDistrib_le_iff (a b₀ : NonDistribCompleteLattice) :
    a ≤ b₀ ↔ NonDistribCompleteLattice.le a b₀ := Iff.rfl

private lemma nonDistrib_iInf_l :
    (⨅ n : ℕ, NonDistribCompleteLattice.l (1 / (n + 1 : ℝ))) = .l 0 := by
  refine le_antisymm ?_ (le_iInf fun n ↦
    (nonDistrib_le_iff (.l 0) (.l (1 / (n + 1 : ℝ)))).2 <| by
      change (0 : ℝ) ≤ 1 / (n + 1 : ℝ); positivity)
  have hle := iInf_le (fun n : ℕ ↦ NonDistribCompleteLattice.l (1 / (n + 1 : ℝ)))
  generalize (⨅ n : ℕ, NonDistribCompleteLattice.l (1 / (n + 1 : ℝ))) = w at hle ⊢
  cases w with
  | bot => exact (nonDistrib_le_iff .bot (.l 0)).2 trivial
  | l y =>
    refine (nonDistrib_le_iff (.l y) (.l 0)).2 ?_
    change y ≤ (0 : ℝ); refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    exact ((nonDistrib_le_iff (.l y) (.l (1 / (n + 1 : ℝ)))).1 (hle n)).trans_lt
      (by simpa using hn)
  | r _ => exact absurd ((nonDistrib_le_iff _ _).1 (hle 0)) id
  | b => exact absurd ((nonDistrib_le_iff _ _).1 (hle 0)) id
  | top => exact absurd ((nonDistrib_le_iff _ _).1 (hle 0)) id

private lemma nonDistrib_iInf_r :
    (⨅ n : ℕ, NonDistribCompleteLattice.r (1 / (n + 1 : ℝ))) = .r 0 := by
  refine le_antisymm ?_ (le_iInf fun n ↦
    (nonDistrib_le_iff (.r 0) (.r (1 / (n + 1 : ℝ)))).2 <| by
      change (0 : ℝ) ≤ 1 / (n + 1 : ℝ); positivity)
  have hle := iInf_le (fun n : ℕ ↦ NonDistribCompleteLattice.r (1 / (n + 1 : ℝ)))
  generalize (⨅ n : ℕ, NonDistribCompleteLattice.r (1 / (n + 1 : ℝ))) = w at hle ⊢
  cases w with
  | bot => exact (nonDistrib_le_iff .bot (.r 0)).2 trivial
  | r y =>
    refine (nonDistrib_le_iff (.r y) (.r 0)).2 ?_
    change y ≤ (0 : ℝ); refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    exact ((nonDistrib_le_iff (.r y) (.r (1 / (n + 1 : ℝ)))).1 (hle n)).trans_lt
      (by simpa using hn)
  | l _ => exact absurd ((nonDistrib_le_iff _ _).1 (hle 0)) id
  | b => exact absurd ((nonDistrib_le_iff _ _).1 (hle 0)) id
  | top => exact absurd ((nonDistrib_le_iff _ _).1 (hle 0)) id

private lemma nonDistrib_l_sup_r (n : ℕ) :
    NonDistribCompleteLattice.l (1 / (n + 1 : ℝ)) ⊔
      NonDistribCompleteLattice.r (1 / (n + 1 : ℝ)) = .top := by
  have hl : NonDistribCompleteLattice.l (1 / (n + 1 : ℝ)) ≤
      .l (1 / (n + 1 : ℝ)) ⊔ .r (1 / (n + 1 : ℝ)) := le_sup_left
  have hr : NonDistribCompleteLattice.r (1 / (n + 1 : ℝ)) ≤
      .l (1 / (n + 1 : ℝ)) ⊔ .r (1 / (n + 1 : ℝ)) := le_sup_right
  generalize NonDistribCompleteLattice.l (1 / (n + 1 : ℝ)) ⊔
    NonDistribCompleteLattice.r (1 / (n + 1 : ℝ)) = w at hl hr ⊢
  cases w with
  | top => rfl
  | b =>
    have h0 : 1 / (n + 1 : ℝ) ≤ 0 := (nonDistrib_le_iff _ _).1 hl
    linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
  | bot => exact absurd ((nonDistrib_le_iff _ _).1 hl) id
  | l _ => exact absurd ((nonDistrib_le_iff _ _).1 hr) id
  | r _ => exact absurd ((nonDistrib_le_iff _ _).1 hl) id

/-- In `NonDistribCompleteLattice`, binary joins fail to distribute over the countable
antitone infimum of `l (1 / (n + 1))` and `r (1 / (n + 1))`. -/
theorem nonDistribCompleteLattice_not_distrib :
    (⨅ n : ℕ, (NonDistribCompleteLattice.l (1 / (n + 1 : ℝ)) ⊔
      NonDistribCompleteLattice.r (1 / (n + 1 : ℝ)))) ≠
      (⨅ n : ℕ, NonDistribCompleteLattice.l (1 / (n + 1 : ℝ))) ⊔
        (⨅ n : ℕ, NonDistribCompleteLattice.r (1 / (n + 1 : ℝ))) := by
  have hb : NonDistribCompleteLattice.l 0 ⊔ NonDistribCompleteLattice.r 0 = .b := by
    refine le_antisymm (sup_le ((nonDistrib_le_iff (.l 0) .b).2 le_rfl)
      ((nonDistrib_le_iff (.r 0) .b).2 le_rfl)) ?_
    have hl : NonDistribCompleteLattice.l 0 ≤ .l 0 ⊔ .r 0 := le_sup_left
    have hr : NonDistribCompleteLattice.r 0 ≤ .l 0 ⊔ .r 0 := le_sup_right
    generalize NonDistribCompleteLattice.l 0 ⊔ NonDistribCompleteLattice.r 0 = w at hl hr ⊢
    cases w with
    | bot => exact absurd ((nonDistrib_le_iff _ _).1 hl) id
    | l _ => exact absurd ((nonDistrib_le_iff _ _).1 hr) id
    | r _ => exact absurd ((nonDistrib_le_iff _ _).1 hl) id
    | b => rfl
    | top => exact (nonDistrib_le_iff .b .top).2 trivial
  simp only [nonDistrib_l_sup_r, ciInf_const, nonDistrib_iInf_l, nonDistrib_iInf_r, hb]
  intro h; cases h

private noncomputable def nonDistribChainRel (n : ℕ) (p q : ULift.{u} (Fin 2 × Bool)) :
    ULift.{u} NonDistribCompleteLattice :=
  if p = q then ⟨.bot⟩
  else if p = ⟨(0, false)⟩ ∧ q = ⟨(0, true)⟩ then ⟨.l (1 / (n + 1 : ℝ))⟩
  else if p = ⟨(1, false)⟩ ∧ q = ⟨(1, true)⟩ then ⟨.r (1 / (n + 1 : ℝ))⟩
  else ⟨.top⟩

private lemma nonDistribChainRel_antitone {m n : ℕ} (h : m ≤ n)
    (x y : ULift.{u} (Fin 2 × Bool)) :
    nonDistribChainRel n x y ≤ nonDistribChainRel m x y := by
  dsimp only [nonDistribChainRel]; split_ifs
  · exact le_rfl
  · exact (nonDistrib_le_iff _ _).2 <| show (1 / (n + 1 : ℝ)) ≤ 1 / (m + 1 : ℝ) from
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  · exact (nonDistrib_le_iff _ _).2 <| show (1 / (n + 1 : ℝ)) ≤ 1 / (m + 1 : ℝ) from
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  · exact le_rfl

/-- **Example 3.15 (item 2, `expl:internal-fp`)**: over `L = ULift NonDistribCompleteLattice`, the
two-element discrete `L`-valued relation fails to be internally `ℵ₀`-presentable. -/
theorem not_isInternallyPresentable_twoElement_nonDistribLattice :
    let L := ULift.{u} NonDistribCompleteLattice
    let lam : Cardinal.{u} := Order.succ (max Cardinal.aleph0.{u} (Cardinal.mk L))
    let _ : Fact lam.IsRegular := ⟨Cardinal.isRegular_succ (le_max_left _ _)⟩
    let H := latticeHornTheory (Set.univ : Set L)
      ((Cardinal.mk_congr (Equiv.Set.univ L)).trans_lt
        ((le_max_right Cardinal.aleph0.{u} (Cardinal.mk L)).trans_lt (Order.lt_succ _)))
    let X₂ : HornModel H :=
      ⟨⟨ULift.{u} Bool,
          binRelEdges fun (p : (Set.univ : Set L)) (x y : ULift.{u} Bool) ↦
            (if x = y then (⊥ : L) else ⊤) ≤ p.1⟩,
        isModel_lValuedRel _ _ ⟨ULift.{u} Bool, fun x y ↦ if x = y then ⊥ else ⊤⟩⟩
    ¬ IsInternallyPresentable H Cardinal.aleph0.{u} X₂ := by
  intro L lam hReg H X₂ hInt
  have _ : IsCardinalFiltered (ULift.{u} ℕ) Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff (ULift.{u} ℕ)).2 inferInstance
  let D : ULift.{u} ℕ ⥤ HornModel H :=
    { obj n :=
        ⟨⟨ULift.{u} (Fin 2 × Bool),
            binRelEdges fun (p : (Set.univ : Set L)) x y ↦ nonDistribChainRel n.down x y ≤ p.1⟩,
          isModel_lValuedRel _ _ ⟨ULift.{u} (Fin 2 × Bool), nonDistribChainRel n.down⟩⟩
      map {m n} h := ObjectProperty.homMk
        (binRelHomMk _root_.id fun _ x y hxy ↦
          (nonDistribChainRel_antitone h.down.down x y).trans hxy)
      map_id _ := by ext1; exact RelStr.hom_ext fun _ ↦ rfl
      map_comp _ _ := by ext1; exact RelStr.hom_ext fun _ ↦ rfl }
  let c := colimit.cocone D; let hc := colimit.isColimit D
  let cI := colimit.cocone (D ⋙ hornInternalHom H X₂)
  let hcI := colimit.isColimit (D ⋙ hornInternalHom H X₂)
  let cmp := ihomColimitComparison H X₂ c hcI; let z0 : ULift.{u} ℕ := ⟨0⟩
  let appC (w : ((hornInternalHom H X₂).obj c.pt).obj.carrier) : X₂.obj ⟶ c.pt.obj := w
  let appD {n : ULift.{u} ℕ} (w : ((hornInternalHom H X₂).obj (D.obj n)).obj.carrier) :
      X₂.obj ⟶ (D.obj n).obj := w
  let mkLeg (k : Fin 2) : ((D ⋙ hornInternalHom H X₂).obj z0).obj.carrier :=
    (⟨fun x ↦ ⟨(cond x.down 1 0, k.1 == 1)⟩, fun e he ↦ by
      obtain ⟨p, x, y, rfl⟩ := exists_binRelEdge e
      change (latticeEdge p x y).map (fun x : X₂.obj.carrier ↦
        (⟨(cond x.down 1 0, k.1 == 1)⟩ : ULift.{u} (Fin 2 × Bool))) ∈ (D.obj z0).obj.edges
      rw [binRelEdge_map (fun x : X₂.obj.carrier ↦
        (⟨(cond x.down 1 0, k.1 == 1)⟩ : ULift.{u} (Fin 2 × Bool)))]
      rw [mem_binRelEdges] at he ⊢
      by_cases hxy : x = y
      · subst hxy; simp only [nonDistribChainRel, ↓reduceIte]
        change NonDistribCompleteLattice.le .bot p.1.down; trivial
      · rw [ite_eq_right hxy] at he; exact le_top.trans he⟩ : X₂.obj ⟶ (D.obj z0).obj)
  let bEdge : (Set.univ : Set L) := ⟨⟨.b⟩, trivial⟩
  have hcmp_edge : latticeEdge bEdge (cmp.hom ((cI.ι.app z0).hom (mkLeg 0)))
      (cmp.hom ((cI.ι.app z0).hom (mkLeg 1))) ∈ ((hornInternalHom H X₂).obj c.pt).obj.edges := by
    refine (mem_relInternalHom_edges_iff X₂.obj c.pt.obj _).2 fun x ↦ ?_
    rw [binRelEdge_map (fun g : relInternalHom X₂.obj c.pt.obj ↦ g x)]
    have happ (k : Fin 2) :
        appC (cmp.hom ((cI.ι.app z0).hom (mkLeg k))) x =
          (c.ι.app z0).hom ⟨(cond x.down 1 0, k.1 == 1)⟩ :=
      DFunLike.congr_fun (congrArg appC (DFunLike.congr_fun
        (congrArg InducedCategory.Hom.hom (ihomColimitComparison_comp_ι H X₂ c hcI z0))
        (mkLeg k))) x
    change latticeEdge bEdge (appC (cmp.hom ((cI.ι.app z0).hom (mkLeg 0))) x)
      (appC (cmp.hom ((cI.ι.app z0).hom (mkLeg 1))) x) ∈ c.pt.obj.edges
    rw [happ 0, happ 1]
    refine (models_latticeEdge_iff (isMeetDenseSubfamily_univ L) c.pt bEdge _ _).1 ?_
    have hleg (n : ℕ) (p : ULift.{u} (Fin 2 × Bool)) :
        (c.ι.app ⟨n⟩).hom p = (c.ι.app z0).hom p :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (c.w (homOfLE (Nat.zero_le n)))) p
    rcases x with ⟨false | true⟩
    · refine le_trans ?_ (show (⟨.l 0⟩ : L) ≤ ⟨.b⟩ from
        (nonDistrib_le_iff (.l 0) .b).2 le_rfl)
      change (hornModelLValuedRelFn c.pt _ _).down ≤ .l 0
      rw [← nonDistrib_iInf_l]; refine le_iInf fun n ↦ ?_
      change (hornModelLValuedRelFn c.pt ((c.ι.app z0).hom ⟨(0, false)⟩)
        ((c.ι.app z0).hom ⟨(0, true)⟩)).down ≤ _
      rw [← hleg n ⟨(0, false)⟩, ← hleg n ⟨(0, true)⟩]
      refine (models_latticeEdge_iff (isMeetDenseSubfamily_univ L) c.pt
        ⟨⟨.l (1 / (n + 1 : ℝ))⟩, trivial⟩ _ _).2 ?_
      simpa [binRelEdge_map] using (c.ι.app ⟨n⟩).hom.map_edges
        ((mem_binRelEdges _ ⟨⟨.l (1 / (n + 1 : ℝ))⟩, trivial⟩
          (⟨(0, false)⟩ : ULift.{u} (Fin 2 × Bool)) ⟨(0, true)⟩).2 (by simp [nonDistribChainRel]))
    · refine le_trans ?_ (show (⟨.r 0⟩ : L) ≤ ⟨.b⟩ from
        (nonDistrib_le_iff (.r 0) .b).2 le_rfl)
      change (hornModelLValuedRelFn c.pt _ _).down ≤ .r 0
      rw [← nonDistrib_iInf_r]; refine le_iInf fun n ↦ ?_
      change (hornModelLValuedRelFn c.pt ((c.ι.app z0).hom ⟨(1, false)⟩)
        ((c.ι.app z0).hom ⟨(1, true)⟩)).down ≤ _
      rw [← hleg n ⟨(1, false)⟩, ← hleg n ⟨(1, true)⟩]
      refine (models_latticeEdge_iff (isMeetDenseSubfamily_univ L) c.pt
        ⟨⟨.r (1 / (n + 1 : ℝ))⟩, trivial⟩ _ _).2 ?_
      simpa [binRelEdge_map] using (c.ι.app ⟨n⟩).hom.map_edges
        ((mem_binRelEdges _ ⟨⟨.r (1 / (n + 1 : ℝ))⟩, trivial⟩
          (⟨(1, false)⟩ : ULift.{u} (Fin 2 × Bool)) ⟨(1, true)⟩).2 (by simp [nonDistribChainRel]))
  have hcw : IsCoWeaklyPresentable H Cardinal.aleph0.{u} X₂ :=
    ((isInternallyPresentable_iff_weakly_and_coWeakly H Cardinal.aleph0.{u} X₂).1 hInt).2
  rw [isCoWeaklyPresentable_def] at hcw
  have hcI_edge : latticeEdge bEdge ((cI.ι.app z0).hom (mkLeg 0))
      ((cI.ι.app z0).hom (mkLeg 1)) ∈ cI.pt.obj.edges :=
    (hcw D hc hcI).2 _ (by rw [binRelEdge_map]; exact hcmp_edge)
  let SCarrier := ULift.{u} (X₂ → ULift.{u} (Fin 2 × Bool))
  let relS (f g : SCarrier) : L :=
    ⨅ n : ℕ, (nonDistribChainRel n (f.down ⟨false⟩) (g.down ⟨false⟩) ⊔
      nonDistribChainRel n (f.down ⟨true⟩) (g.down ⟨true⟩))
  let s : Cocone (D ⋙ hornInternalHom H X₂) :=
    { pt := ⟨⟨SCarrier, binRelEdges fun (p : (Set.univ : Set L)) f g ↦ relS f g ≤ p.1⟩,
        isModel_lValuedRel _ _ ⟨SCarrier, relS⟩⟩
      ι :=
        { app n := ObjectProperty.homMk ⟨fun w ↦ ⟨fun x ↦ appD w x⟩,
            fun e he ↦ by
              obtain ⟨p, w₁, w₂, rfl⟩ := exists_binRelEdge e
              change (binRelEdge p w₁ w₂).map _ ∈
                binRelEdges (X := SCarrier) fun p f g ↦ relS f g ≤ p.1
              rw [binRelEdge_map, mem_binRelEdges]
              have hpt := (mem_relInternalHom_edges_iff X₂.obj (D.obj n).obj _).1 he
              have hpt0 : binRelEdge p (appD w₁ ⟨false⟩) (appD w₂ ⟨false⟩) ∈
                  binRelEdges (X := ULift.{u} (Fin 2 × Bool))
                    (fun p x y ↦ nonDistribChainRel n.down x y ≤ p.1) := by
                have h0 := hpt ⟨false⟩
                rwa [binRelEdge_map
                  (fun g : relInternalHom X₂.obj (D.obj n).obj ↦ g ⟨false⟩)] at h0
              have hpt1 : binRelEdge p (appD w₁ ⟨true⟩) (appD w₂ ⟨true⟩) ∈
                  binRelEdges (X := ULift.{u} (Fin 2 × Bool))
                    (fun p x y ↦ nonDistribChainRel n.down x y ≤ p.1) := by
                have h1 := hpt ⟨true⟩
                rwa [binRelEdge_map
                  (fun g : relInternalHom X₂.obj (D.obj n).obj ↦ g ⟨true⟩)] at h1
              exact (iInf_le _ n.down).trans (sup_le
                ((mem_binRelEdges _ p _ _).1 hpt0)
                ((mem_binRelEdges _ p _ _).1 hpt1))⟩
          naturality _ _ _ := by ext1; exact RelStr.hom_ext fun _ ↦ rfl } }
  have hs_edge := (hcI.desc s).hom.map_edges hcI_edge
  have hfac (k : Fin 2) :
      (hcI.desc s).hom ((cI.ι.app z0).hom (mkLeg k)) = (s.ι.app z0).hom (mkLeg k) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hcI.fac s z0)) (mkLeg k)
  rw [binRelEdge_map (hcI.desc s).hom, hfac 0, hfac 1, mem_binRelEdges] at hs_edge
  have htop : relS ((s.ι.app z0).hom (mkLeg 0)) ((s.ι.app z0).hom (mkLeg 1)) = ⟨.top⟩ := by
    refine le_antisymm ((nonDistrib_le_iff _ _).2 (by cases (relS _ _).down <;> trivial))
      (le_iInf fun n ↦ ?_)
    have hterm : (nonDistribChainRel n (⟨(0, false)⟩ : ULift.{u} (Fin 2 × Bool))
        ⟨(0, true)⟩ ⊔ nonDistribChainRel n (⟨(1, false)⟩ : ULift.{u} (Fin 2 × Bool))
          ⟨(1, true)⟩) = ⟨.top⟩ :=
      ULift.down_injective (by simp only [nonDistribChainRel]; exact nonDistrib_l_sup_r n)
    change (⟨.top⟩ : L) ≤ nonDistribChainRel n _ _ ⊔ nonDistribChainRel n _ _
    exact hterm.ge
  rw [htop] at hs_edge; exact absurd ((nonDistrib_le_iff _ _).1 hs_edge) id

end NonDistribLattice

end Papers.arxiv_2107_03880
end

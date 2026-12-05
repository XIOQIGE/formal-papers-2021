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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2107_03880.CompactModels
public import Papers.arxiv_2107_03880.VarietyMonadicity

import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.Order.Category.PartOrd
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.OrderClosed

/-!
# Presentability Remarks, Poset Varieties, Complete Metric Spaces, and Finitary Metric Monads

We formalize the paper's key examples and remarks on presentability in relational categories and
varieties:
1. Remark 3.10: finite posets are `ℵ₀`-presentable, countable `1`-bounded metric spaces are
   `ℵ₁`-presentable (externally and internally), and finite `1`-bounded metric spaces with
   rational distances are `ℵ₀`-generated (though not finitely presentable).
2. Remark 4.5: varieties of `S₀`-algebras over `posetHornTheory` (`PartOrd`) coincide with
   ordered varieties of monotone partial operations (`(S₀.arity σ →o A) →o A`) satisfying
   relational inequalities `a_t ≤ a_u`.
3. Example 4.6 (`expl:cmet`): the `ℵ₁`-ary relational algebraic theory `completeMetTheory`
   (`𝕋_CMS`) of complete `1`-bounded metric spaces, uniqueness of limits, concrete equivalence
   `Variety completeMetTheory ≌ CompleteOneBoundedMet` over `OneBoundedMet`, Beck monadicity
   and `ℵ₁`-accessibility of the forgetful functor `CompleteOneBoundedMet ⥤ OneBoundedMet`, and a
   concrete nontrivial `[0, 1]` model.
4. Remark 4.17: every `ℵ₀`-ary relational algebraic theory over `metricHornTheory` induces an
   `ℵ₀`-accessible (finitary) free-algebra monad, whereas non-discrete axiom contexts such as
   `x =_{1/2} y ⊢ x =_0 y` yield non-finitary free-algebra monads, witnessed by the `ω`-chain
   `D_n = {0, 1}` with `d_n(0, 1) = 1/2 + 1 / (n + 3)`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `isCardinalPresentable_poset_of_finite`, `isCardinalPresentable_metric_of_countable`,
  `isInternallyPresentable_metric_of_countable`, `isCardinalGenerated_metric_of_finite_rat`.
- `posetAlgSigmaEquiv`, `posetSatisfies_iff`.
- `CompleteMetOp`, `completeMetSignature`, `cauchyWitness`, `CompleteMetAxiom`,
  `completeMetTheory`, `CompleteOneBoundedMet`, `CompleteOneBoundedMet.forget`,
  `completeSpace_of_varietyCompleteMet`, `varietyCompleteMet_interp_eq_limUnder`,
  `varietyCompleteMetEquiv`, `monadicRightAdjoint_completeMetForget`,
  `isCardinalAccessible_completeMetForget`, `completeMet_nonempty_realWitness`.
- `isCardinalAccessible_aleph0_freeVarietyMonad_discrete`, `halfMetricSpace`,
  `nonFinitaryHalfEqTheory`, `not_isCardinalAccessible_aleph0_nonFinitaryHalfEq`.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Remark 3.10 (`916–925`), Remark 4.5 (`1454–1459`), Example 4.6 (`expl:cmet`, `eq:cauchy`,
`1461–1489`), and Remark 4.17 (`1779–1796`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u

/-! ### 1. Remark 3.10: Presentability and Finite Generation in `Pos` and `Met` -/

section PresentabilityRemarks

/-- **Remark 3.10(1)**: every finite partially ordered set `X : HornModel posetHornTheory` is
`ℵ₀`-presentable (`ω`-presentable). -/
theorem isCardinalPresentable_poset_of_finite (X : HornModel posetHornTheory.{u})
    [Finite X] : IsCardinalPresentable X Cardinal.aleph0.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  rw [isCardinalPresentable_hornModel_iff_card_lt_and_isCardinalGenerated]
  have hX : Cardinal.mk X < Cardinal.aleph0.{u} := Cardinal.lt_aleph0_of_finite X
  refine ⟨hX, X.obj.edges, Set.Subset.rfl, ?_, fun e he ↦ .base he⟩
  have hEdge : Finite (RelEdge posetRelSignature.{u} X) :=
    Finite.of_injective (fun e : RelEdge posetRelSignature.{u} X ↦ (e.args 0, e.args 1))
      fun e₁ e₂ h ↦ by
        rcases e₁ with ⟨⟨⟩, f₁⟩; rcases e₂ with ⟨⟨⟩, f₂⟩
        have h₀ : f₁ 0 = f₂ 0 := (Prod.mk.inj h).1
        have h₁ : f₁ 1 = f₂ 1 := (Prod.mk.inj h).2
        have hfn : f₁ = f₂ := funext fun | ⟨0, _⟩ => h₀ | ⟨1, _⟩ => h₁
        exact congrArg (RelEdge.mk (sig := posetRelSignature.{u}) PUnit.unit) hfn
  have _ : Finite X.obj.edges := Subtype.finite
  exact Cardinal.lt_aleph0_of_finite X.obj.edges

/-- **Remark 3.10(2)**: every countable `1`-bounded metric space `X : HornModel metricHornTheory` is
externally `ℵ₁`-presentable (`ω₁`-presentable). -/
theorem isCardinalPresentable_metric_of_countable (X : HornModel metricHornTheory.{u})
    [Countable X] : IsCardinalPresentable X (Cardinal.aleph.{u} 1) := by
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  rw [isCardinalPresentable_hornModel_iff_card_lt_and_isCardinalGenerated]
  have hX : Cardinal.mk X < Cardinal.aleph.{u} 1 :=
    Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one
  refine ⟨hX, X.obj.edges, Set.Subset.rfl, ?_, fun e he ↦ .base he⟩
  have _ : Countable UnitIntervalRat :=
    Function.Injective.countable (f := fun q : UnitIntervalRat ↦ (q.1.num, q.1.den))
      fun a b h ↦ Subtype.ext (Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  have _ : Countable (RelEdge metricRelSignature.{u} X) :=
    Function.Injective.countable (f := fun e : RelEdge metricRelSignature.{u} X ↦
      (e.rel.down, e.args 0, e.args 1)) fun e₁ e₂ h ↦ by
      rcases e₁ with ⟨⟨ε₁⟩, f₁⟩; rcases e₂ with ⟨⟨ε₂⟩, f₂⟩
      have hε : ε₁ = ε₂ := (Prod.mk.inj h).1
      have h₀ : f₁ 0 = f₂ 0 := (Prod.mk.inj (Prod.mk.inj h).2).1
      have h₁ : f₁ 1 = f₂ 1 := (Prod.mk.inj (Prod.mk.inj h).2).2
      subst hε
      have hfn : f₁ = f₂ := funext fun | ⟨0, _⟩ => h₀ | ⟨1, _⟩ => h₁
      exact congrArg (RelEdge.mk (sig := metricRelSignature.{u}) (ULift.up ε₁)) hfn
  have _ : Countable X.obj.edges := Subtype.countable
  exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one

/-- **Remark 3.10(2b)**: every countable `1`-bounded metric space
`X : HornModel metricHornTheory` is internally `ℵ₁`-presentable. -/
theorem isInternallyPresentable_metric_of_countable (X : HornModel metricHornTheory.{u})
    [Countable X] : IsInternallyPresentable metricHornTheory.{u} (Cardinal.aleph.{u} 1) X := by
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  have _ : IsCardinalPresentable X (Cardinal.aleph.{u} 1) :=
    isCardinalPresentable_metric_of_countable X
  exact isInternallyPresentable_of_isCardinalPresentable metricHornTheory.{u} X

/-- **Remark 3.10(3)**: every finite `1`-bounded metric space `X : HornModel metricHornTheory` whose
pairwise distances in `hornModelToOneBoundedMet X` are rational is `ℵ₀`-generated (`ω`-generated)
under `metricHornTheory`. -/
theorem isCardinalGenerated_metric_of_finite_rat (X : HornModel metricHornTheory.{u})
    [Finite X] (hrat : ∀ a b : hornModelToOneBoundedMet X, ∃ q : ℚ, (q : ℝ) = dist a b) :
    IsCardinalGenerated metricHornTheory.{u} Cardinal.aleph0.{u} X := by
  classical
  have hmem (a b : X) : ∃ ε : UnitIntervalRat,
      (ε.1 : ℝ) = @dist (hornModelToOneBoundedMet X) _ a b ∧ metricEdge ε a b ∈ X.obj.edges := by
    let a' : hornModelToOneBoundedMet X := a
    let b' : hornModelToOneBoundedMet X := b
    obtain ⟨q, hq⟩ := hrat a' b'
    have hq0 : 0 ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := hq ▸ dist_nonneg
      exact_mod_cast this
    have hq1 : q ≤ 1 := by
      have : (q : ℝ) ≤ (1 : ℝ) := hq ▸ (hornModelToOneBoundedMet X).dist_le_one a' b'
      exact_mod_cast this
    let ε : UnitIntervalRat := ⟨q, hq0, hq1⟩
    exact ⟨ε, hq, (mem_edges_metricEdge_iff_dist_le X ε a' b').2 hq.ge⟩
  let g (p : X × X) : RelEdge metricRelSignature.{u} X :=
    metricEdge (hmem p.1 p.2).choose p.1 p.2
  let E : Set (RelEdge metricRelSignature.{u} X) := Set.range g
  refine ⟨E, ?_, ?_, fun e he ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (hmem p.1 p.2).choose_spec.2
  · have _ : Finite (X × X) := inferInstance
    have _ : Finite E := Set.finite_range g
    exact Cardinal.lt_aleph0_of_finite E
  · obtain ⟨⟨ε⟩, a, b, rfl⟩ := exists_binRelEdge e
    have hle : (hmem a b).choose.1 ≤ ε.1 := by
      have hd : @dist (hornModelToOneBoundedMet X) _ a b ≤ (ε.1 : ℝ) :=
        (mem_edges_metricEdge_iff_dist_le X ε a b).1 he
      have hdist : ((hmem a b).choose.1 : ℝ) ≤ (ε.1 : ℝ) := by
        rw [(hmem a b).choose_spec.1]
        exact hd
      exact_mod_cast hdist
    let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
    let κ : (Cardinal.aleph.{u} 1).ord.ToType → X :=
      evalHornVar (Cardinal.aleph.{u} 1) a fun n ↦ if n = 1 then b else a
    have hstep := HornEntails.step (H := metricHornTheory.{u}) (E := E)
      (MetricAxiom.up (hmem a b).choose ε hle) κ (by
        rintro _ rfl
        have hmemE : (metricEdge (hmem a b).choose (hornVar (Cardinal.aleph.{u} 1) 0)
            (hornVar (Cardinal.aleph.{u} 1) 1)).map κ ∈ E := by
          rw [binRelEdge_map]
          have hκ0 : κ (hornVar (Cardinal.aleph.{u} 1) 0) = a := by simp [κ]
          have hκ1 : κ (hornVar (Cardinal.aleph.{u} 1) 1) = b := by simp [κ]
          rw [hκ0, hκ1]
          exact Set.mem_range_self (a, b)
        exact HornEntails.base hmemE)
    simpa [κ, binRelEdge_map] using hstep

end PresentabilityRemarks

/-! ### 2. Remark 4.5: Concrete Characterization of Poset Varieties -/

section PosetVarieties

private lemma posetEdge_map_eq {S T : Type*} (g : S → T) (x y : S) :
    (posetEdge x y).map g = posetEdge (g x) (g y) :=
  binRelEdge_map g PUnit.unit x y

/-- Underlying `PartOrd` of an object `X : HornModel posetHornTheory` via
`HornModel.posetPartialOrder`. -/
@[expose] def posetModelToPartOrd (X : HornModel posetHornTheory.{u}) : PartOrd.{u} :=
  @PartOrd.of X (HornModel.posetPartialOrder X)

private lemma posetModelToPartOrd_le_iff (X : HornModel posetHornTheory.{u})
    (x y : posetModelToPartOrd X) :
    x ≤ y ↔ posetEdge (x : X) (y : X) ∈ X.obj.edges :=
  Iff.rfl

/-- Bijection between `HornModel posetHornTheory` morphisms `X ⟶ Y` and monotone maps
`posetModelToPartOrd X →o posetModelToPartOrd Y`. -/
@[expose] def posetHornHomEquivOrderHom (X Y : HornModel posetHornTheory.{u}) :
    (X.obj ⟶ Y.obj) ≃ (posetModelToPartOrd X →o posetModelToPartOrd Y) where
  toFun f :=
    { toFun := f
      monotone' := fun x y hxy ↦ by
        have hm : (posetEdge (x : X) (y : X)).map (⇑f) ∈ Y.obj.edges :=
          f.map_edges ((posetModelToPartOrd_le_iff X x y).1 hxy)
        have h' : posetEdge (f x : Y) (f y : Y) ∈ Y.obj.edges :=
          (posetEdge_map_eq (⇑f) (x : X) (y : X)).symm ▸ hm
        exact (posetModelToPartOrd_le_iff Y (f x) (f y)).2 h' }
  invFun f :=
    { toFun := f
      map_edges' := fun {e} he ↦ by
        obtain ⟨⟨⟩, x, y, rfl⟩ := exists_binRelEdge e
        have hle : @LE.le (posetModelToPartOrd Y) _ (f x) (f y) :=
          f.monotone ((posetModelToPartOrd_le_iff X x y).2 he)
        have hm : posetEdge (f x : Y) (f y : Y) ∈ Y.obj.edges :=
          (posetModelToPartOrd_le_iff Y (f x) (f y)).1 hle
        exact (posetEdge_map_eq (⇑f) x y).symm ▸ hm }
  left_inv f := RelStr.hom_ext fun _ ↦ rfl
  right_inv f := OrderHom.ext _ _ rfl

@[simp, grind =] lemma posetHornHomEquivOrderHom_apply {X Y : HornModel posetHornTheory.{u}}
    (f : X.obj ⟶ Y.obj) (x : X) :
    posetHornHomEquivOrderHom X Y f x = f x := rfl

@[simp, grind =] lemma posetHornHomEquivOrderHom_symm_apply {X Y : HornModel posetHornTheory.{u}}
    (f : posetModelToPartOrd X →o posetModelToPartOrd Y) (x : X) :
    (posetHornHomEquivOrderHom X Y).symm f x = f x := rfl

/-- Explicit concrete correspondence between `AlgSigma S₀` over `posetHornTheory` and
`HornModel posetHornTheory` carriers equipped with monotone operations
`(posetModelToPartOrd (S₀.arity σ) →o posetModelToPartOrd M) →o posetModelToPartOrd M`. -/
def posetAlgSigmaEquiv {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (S₀ : AlgSignature posetHornTheory.{u} κ) :
    AlgSigma S₀ ≃
      Σ M : HornModel posetHornTheory.{u},
        ∀ σ : S₀.Op,
          (posetModelToPartOrd (S₀.arity σ) →o posetModelToPartOrd M) →o
            posetModelToPartOrd M where
  toFun A :=
    ⟨A.carrier, fun σ ↦
      { toFun := fun f ↦
          (A.interp σ).hom ((posetHornHomEquivOrderHom (S₀.arity σ) A.carrier).symm f)
        monotone' := fun f g hfg ↦ by
          let f' : relInternalHom (S₀.arity σ).obj A.carrier.obj :=
            (posetHornHomEquivOrderHom (S₀.arity σ) A.carrier).symm f
          let g' : relInternalHom (S₀.arity σ).obj A.carrier.obj :=
            (posetHornHomEquivOrderHom (S₀.arity σ) A.carrier).symm g
          have hedge : posetEdge f' g' ∈
              (relInternalHom (S₀.arity σ).obj A.carrier.obj).edges :=
            (mem_relInternalHom_edges_iff (S₀.arity σ).obj A.carrier.obj
              (posetEdge f' g')).2 fun x ↦ by
              have hfx : posetEdge (f' x) (g' x) ∈ A.carrier.obj.edges :=
                (posetModelToPartOrd_le_iff A.carrier (f x) (g x)).1 (hfg x)
              rw [posetEdge_map_eq (fun h : relInternalHom (S₀.arity σ).obj A.carrier.obj ↦ h x)]
              exact hfx
          have hm := ((A.interp σ).hom).map_edges hedge
          rw [posetEdge_map_eq ((A.interp σ).hom : _ → A.carrier.obj)] at hm
          exact (posetModelToPartOrd_le_iff A.carrier _ _).2 hm }⟩
  invFun p :=
    ⟨p.1, fun σ ↦ ObjectProperty.homMk
      { toFun := fun g ↦ (p.2 σ) (posetHornHomEquivOrderHom (S₀.arity σ) p.1 g)
        map_edges' := fun {e} he ↦ by
          obtain ⟨⟨⟩, f₀, g₀, rfl⟩ := exists_binRelEdge e
          let f₀' : (S₀.arity σ).obj ⟶ p.1.obj := f₀
          let g₀' : (S₀.arity σ).obj ⟶ p.1.obj := g₀
          have hle : posetHornHomEquivOrderHom (S₀.arity σ) p.1 f₀' ≤
              posetHornHomEquivOrderHom (S₀.arity σ) p.1 g₀' := fun x ↦ by
            have hx := (mem_relInternalHom_edges_iff (S₀.arity σ).obj p.1.obj
              (posetEdge f₀' g₀')).1 he x
            rw [posetEdge_map_eq (fun h : relInternalHom (S₀.arity σ).obj p.1.obj ↦ h x)] at hx
            exact (posetModelToPartOrd_le_iff p.1 (f₀' x) (g₀' x)).2 hx
          have hmono := (posetModelToPartOrd_le_iff p.1 _ _).1 ((p.2 σ).monotone hle)
          change (posetEdge f₀ g₀).map
            (fun g : relInternalHom (S₀.arity σ).obj p.1.obj ↦
              ((p.2 σ) (posetHornHomEquivOrderHom (S₀.arity σ) p.1 g) : p.1)) ∈ p.1.obj.edges
          rw [posetEdge_map_eq]
          exact hmono }⟩
  left_inv A := by
    cases A
    refine congrArg (AlgSigma.mk _)
      (funext fun σ ↦ ObjectProperty.hom_ext _ (RelStr.hom_ext fun _ ↦ rfl))
  right_inv p := by
    rcases p with ⟨M, ops⟩
    refine congrArg (Sigma.mk _) (funext fun σ ↦ OrderHom.ext _ _ rfl)

/-- **Remark 4.5**: Over `posetHornTheory`, an `S₀`-algebra `A` satisfies an inequality relation
`X ⊢ t ≤ u` (`posetEdge t u`) if and only if for every monotone valuation
`e : posetModelToPartOrd X →o posetModelToPartOrd A.carrier`, both `t` and `u` evaluate to defined
elements `a_t, a_u : A` satisfying `a_t ≤ a_u` in the induced partial order on `A`. -/
theorem posetSatisfies_iff {κ : Cardinal.{u}} [Fact κ.IsRegular]
    {S₀ : AlgSignature posetHornTheory.{u} κ} (A : AlgSigma S₀)
    (X : HornModel posetHornTheory.{u}) (t u : Term S₀ X) :
    A.Satisfies ⟨X, posetEdge t u⟩ ↔
      ∀ e : posetModelToPartOrd X →o posetModelToPartOrd A.carrier,
        ∃ a_t a_u : posetModelToPartOrd A.carrier,
          Eval A (fun x : X ↦ (e x : A)) t (a_t : A) ∧
          Eval A (fun x : X ↦ (e x : A)) u (a_u : A) ∧ a_t ≤ a_u := by
  rw [AlgSigma.satisfies_iff_exists_vals]
  refine ⟨fun h e ↦ ?_, fun h v ↦ ?_⟩
  · let e' : X.obj ⟶ A.carrier.obj := (posetHornHomEquivOrderHom X A.carrier).symm e
    obtain ⟨vals, hvals, hedge⟩ := h (ObjectProperty.homMk e')
    exact ⟨vals 0, vals 1, hvals 0, hvals 1,
      (posetModelToPartOrd_le_iff A.carrier (vals 0) (vals 1)).2
        ((binArgs_apply_zero_one vals).symm ▸ hedge)⟩
  · obtain ⟨a_t, a_u, ht, hu, hle⟩ := h (posetHornHomEquivOrderHom X A.carrier v.hom)
    refine ⟨binArgs a_t a_u, fun i ↦ ?_,
      (posetModelToPartOrd_le_iff A.carrier a_t a_u).1 hle⟩
    fin_cases i
    · exact ht
    · exact hu

end PosetVarieties

/-! ### 3. Example 4.6 (`expl:cmet`): Theory of Complete `1`-Bounded Metric Spaces -/

section CompleteMetricSpaces

private lemma nonExpansiveHom_of_hornHom_dist_le {X Y : HornModel metricHornTheory.{u}}
    (f : X ⟶ Y) (x₁ x₂ : hornModelToOneBoundedMet X) :
    @dist (hornModelToOneBoundedMet Y) _ (f.hom x₁) (f.hom x₂) ≤ dist x₁ x₂ :=
  (hornModelMetricEquivOneBoundedMet.functor.map f).dist_le x₁ x₂

/-- Operation symbol `Lim_Γ` of `completeMetTheory` (`𝕋_CMS`): a small representative
`γ : presSmallModel metricHornTheory ℵ₁` paired with a surjective Cauchy sequence
`seq : ℕ → (presInclusion metricHornTheory ℵ₁).obj γ`. -/
structure CompleteMetOp : Type u where
  /-- Small `pres_{ℵ₁}` index of the arity space `Γ`. -/
  γ : presSmallModel metricHornTheory.{u} (Cardinal.aleph.{u} 1)
  /-- Enumeration `(x_n)_{n ∈ ω}` of `Γ`. -/
  seq : ℕ → hornModelToOneBoundedMet
    ((presInclusion metricHornTheory.{u} (Cardinal.aleph.{u} 1)).obj γ)
  /-- Surjectivity condition `Γ = {x_n | n ∈ ω}`. -/
  surj : Function.Surjective seq
  /-- Cauchy condition on `(x_n)` in the induced `1`-bounded metric on `Γ`. -/
  cauchy : CauchySeq seq

/-- The `ℵ₁`-ary algebraic signature `Σ_CMS` of complete `1`-bounded metric spaces, whose operation
symbols are `CompleteMetOp` and whose operation arity at `σ` is `(presInclusion ...).obj σ.γ`. -/
@[expose] noncomputable def completeMetSignature :
    AlgSignature metricHornTheory.{u} (Cardinal.aleph.{u} 1) :=
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  AlgSignature.ofPres CompleteMetOp.{u} CompleteMetOp.γ

@[simp] lemma completeMetSignature_arity (σ : CompleteMetOp.{u}) :
    completeMetSignature.arity σ =
      (presInclusion metricHornTheory.{u} (Cardinal.aleph.{u} 1)).obj σ.γ :=
  rfl

/-- Canonical Cauchy modulus `N_ε : ℕ` (`eq:cauchy`) for an operation `σ : CompleteMetOp` and a
positive rational threshold `ε : UnitIntervalRat`. -/
noncomputable def cauchyWitness (σ : CompleteMetOp.{u}) (ε : UnitIntervalRat) (hε : 0 < ε.1) :
    ℕ :=
  Classical.choose ((Metric.cauchySeq_iff (u := σ.seq)).1 σ.cauchy (ε.1 : ℝ) (Rat.cast_pos.2 hε))

/-- Specification of `cauchyWitness σ ε hε`: for all `m, n ≥ N_ε`,
`dist (σ.seq m) (σ.seq n) < ε`. -/
theorem cauchyWitness_spec (σ : CompleteMetOp.{u}) (ε : UnitIntervalRat) (hε : 0 < ε.1)
    {m n : ℕ} (hm : cauchyWitness σ ε hε ≤ m) (hn : cauchyWitness σ ε hε ≤ n) :
    dist (σ.seq m) (σ.seq n) < (ε.1 : ℝ) :=
  Classical.choose_spec
    ((Metric.cauchySeq_iff (u := σ.seq)).1 σ.cauchy (ε.1 : ℝ) (Rat.cast_pos.2 hε))
    m hm n hn

/-- Axiom predicate of `completeMetTheory` (`𝕋_CMS`): for each `σ : CompleteMetOp`, rational
`ε > 0`, and `k ≥ cauchyWitness σ ε hε`, the `Σ`-relation
`arity σ ⊢ Lim_Γ(x_n) =_ε x_k`. -/
inductive CompleteMetAxiom : SigmaRelation completeMetSignature.{u} → Prop
  /-- Limit-distance axiom `Γ ⊢ Lim_Γ(x_n) =_ε x_k` for `k ≥ N_ε`. -/
  | limDist (σ : CompleteMetOp.{u}) (ε : UnitIntervalRat) (hε : 0 < ε.1) (k : ℕ)
      (hk : cauchyWitness σ ε hε ≤ k) :
      CompleteMetAxiom
        ⟨completeMetSignature.arity σ,
          metricEdge ε (genericOpTerm completeMetSignature σ) (Term.var (σ.seq k))⟩

/-- The `ℵ₁`-ary relational algebraic theory `𝕋_CMS` (`completeMetTheory`) of complete `1`-bounded
metric spaces over `metricHornTheory`. -/
@[expose] noncomputable def completeMetTheory :
    RelAlgTheory metricHornTheory.{u} (Cardinal.aleph.{u} 1) :=
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  { signature := completeMetSignature.{u}
    axioms := {r | CompleteMetAxiom r}
    isInternallyPresentable_ctx := by
      rintro _ ⟨σ, ε, hε, k, hk⟩
      exact isInternallyPresentable_presInclusion_obj
        metricHornTheory.{u} (Cardinal.aleph.{u} 1) σ.γ }

/-- Full subcategory `CMS ↪ Met` of complete `1`-bounded metric spaces on `OneBoundedMet`. -/
abbrev CompleteOneBoundedMet : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : OneBoundedMet.{u} ↦ CompleteSpace X)

/-- Coercion from `X : CompleteOneBoundedMet` to its underlying carrier type. -/
instance CompleteOneBoundedMet.instCoeSort :
    CoeSort CompleteOneBoundedMet.{u} (Type u) :=
  ⟨fun X ↦ X.obj⟩

/-- `CompleteSpace` instance on the underlying carrier of every `X : CompleteOneBoundedMet`. -/
instance CompleteOneBoundedMet.instCompleteSpace (X : CompleteOneBoundedMet.{u}) :
    CompleteSpace X.obj :=
  X.property

/-- Forgetful inclusion functor `CompleteOneBoundedMet ⥤ OneBoundedMet`. -/
@[expose] def CompleteOneBoundedMet.forget : CompleteOneBoundedMet.{u} ⥤ OneBoundedMet.{u} :=
  ObjectProperty.ι (fun X : OneBoundedMet.{u} ↦ CompleteSpace X)

@[simp] lemma CompleteOneBoundedMet.forget_obj (X : CompleteOneBoundedMet.{u}) :
    CompleteOneBoundedMet.forget.obj X = X.obj := rfl

@[simp] lemma CompleteOneBoundedMet.forget_map {X Y : CompleteOneBoundedMet.{u}} (f : X ⟶ Y) :
    CompleteOneBoundedMet.forget.map f = f.hom := rfl

/-- Interpretation `(A.obj.interp σ).hom e.hom` viewed in
`hornModelToOneBoundedMet A.obj.carrier`. -/
@[expose] noncomputable def interpInMet (A : Variety completeMetTheory.{u})
    (σ : CompleteMetOp.{u}) (e : completeMetSignature.arity σ ⟶ A.obj.carrier) :
    hornModelToOneBoundedMet A.obj.carrier :=
  (A.obj.interp σ).hom e.hom

/-- Evaluation sequence `n ↦ e.hom (σ.seq n)` viewed in
`hornModelToOneBoundedMet A.obj.carrier`. -/
@[expose] noncomputable def evalInMet (A : Variety completeMetTheory.{u})
    (σ : CompleteMetOp.{u}) (e : completeMetSignature.arity σ ⟶ A.obj.carrier) (n : ℕ) :
    hornModelToOneBoundedMet A.obj.carrier :=
  e.hom (σ.seq n)

/-- In any model `A : Variety completeMetTheory`, every operation `(A.obj.interp σ).hom e`
is the topological limit of `n ↦ e.hom (σ.seq n)` in `hornModelToOneBoundedMet A.obj.carrier`. -/
theorem varietyCompleteMet_tendsto_interp (A : Variety completeMetTheory.{u})
    (σ : CompleteMetOp.{u})
    (e : completeMetSignature.arity σ ⟶ A.obj.carrier) :
    Filter.Tendsto
      (evalInMet A σ e)
      Filter.atTop
      (nhds (interpInMet A σ e)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hδ
  let q' : ℚ := min q 1
  have hq'_pos : 0 < q' := lt_min (Rat.cast_pos.1 hq_pos) zero_lt_one
  have hq'_le : q' ≤ 1 := min_le_right q 1
  let ε : UnitIntervalRat := ⟨q', hq'_pos.le, hq'_le⟩
  refine ⟨cauchyWitness σ ε hq'_pos, fun k hk ↦ ?_⟩
  have hsat : A.obj.Satisfies
      ⟨completeMetSignature.arity σ,
        metricEdge ε (genericOpTerm completeMetSignature σ) (Term.var (σ.seq k))⟩ :=
    (RelAlgTheory.isModel_iff completeMetTheory A.obj).1 A.property
      (CompleteMetAxiom.limDist σ ε hq'_pos k hk)
  obtain ⟨vals, hvals, hedge⟩ := (AlgSigma.satisfies_iff_exists_vals A.obj _).1 hsat e
  have hv0 : vals 0 = (A.obj.interp σ).hom e.hom := by
    have hev := hvals 0
    have hop : genericOpTerm completeMetSignature σ =
        Term.op (S₀ := completeMetSignature) σ Term.var :=
      (Term.subst_id _).symm.trans (genericOpTerm_subst completeMetSignature σ Term.var)
    change Eval A.obj e.hom (genericOpTerm completeMetSignature σ) (vals 0) at hev
    rw [hop] at hev
    have heop : Eval A.obj e.hom (Term.op (S₀ := completeMetSignature) σ Term.var)
        ((A.obj.interp σ).hom e.hom) :=
      Eval.op (A := A.obj) (e₀ := e.hom) σ Term.var e.hom
        (fun _ ↦ Eval.var _) (fun _ ha ↦ e.hom.map_edges ha)
    exact hev.unique heop
  have hv1 : vals 1 = e.hom (σ.seq k) := by
    have hev := hvals 1
    change Eval A.obj e.hom (Term.var (σ.seq k)) (vals 1) at hev
    exact (eval_var_iff A.obj e.hom (σ.seq k) (vals 1)).1 hev
  have hedge' : metricEdge ε (vals 0) (vals 1) ∈ A.obj.carrier.obj.edges :=
    (binArgs_apply_zero_one vals).symm ▸ hedge
  have hdist : @dist (hornModelToOneBoundedMet A.obj.carrier) _
      (evalInMet A σ e k) (interpInMet A σ e) ≤ (ε.1 : ℝ) := by
    rw [dist_comm]
    change @dist (hornModelToOneBoundedMet A.obj.carrier) _
      ((A.obj.interp σ).hom e.hom) (e.hom (σ.seq k)) ≤ (ε.1 : ℝ)
    rw [← hv0, ← hv1]
    exact (mem_edges_metricEdge_iff_dist_le A.obj.carrier ε (vals 0) (vals 1)).1 hedge'
  exact hdist.trans_lt (lt_of_le_of_lt (Rat.cast_le.2 (min_le_left q 1)) hq_lt)

/-- **Uniqueness of limit operations in Example 4.6**: in every `A : Variety completeMetTheory`,
`(A.obj.interp σ).hom e` equals the unique limit `Filter.atTop.limUnder (fun n ↦ e (σ.seq n))`
in `hornModelToOneBoundedMet A.obj.carrier`. -/
theorem varietyCompleteMet_interp_eq_limUnder (A : Variety completeMetTheory.{u})
    (σ : CompleteMetOp.{u})
    (e : completeMetSignature.arity σ ⟶ A.obj.carrier) :
    let _ : Nonempty (hornModelToOneBoundedMet A.obj.carrier) := ⟨evalInMet A σ e 0⟩
    interpInMet A σ e =
      Filter.atTop.limUnder (evalInMet A σ e) :=
  let _ : Nonempty (hornModelToOneBoundedMet A.obj.carrier) := ⟨evalInMet A σ e 0⟩
  (varietyCompleteMet_tendsto_interp A σ e).limUnder_eq.symm

private abbrev coeInvMet {X : OneBoundedMet.{u}}
    (x : (hornModelMetricEquivOneBoundedMet.inverse.obj X).obj.carrier) : X := x

private abbrev coeFromMet {M : HornModel metricHornTheory.{u}}
    (x : hornModelToOneBoundedMet M) : M.obj.carrier := x

/-- **Completeness in Example 4.6**: every model `A : Variety completeMetTheory` has a complete
underlying `1`-bounded metric space `hornModelToOneBoundedMet A.obj.carrier`. -/
theorem completeSpace_of_varietyCompleteMet (A : Variety completeMetTheory.{u}) :
    CompleteSpace (hornModelToOneBoundedMet A.obj.carrier) := by
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let Γmet : OneBoundedMet.{u} :=
    { carrier := Set.range u
      instMetricSpace := inferInstance
      dist_le_one := fun x y ↦
        (hornModelToOneBoundedMet A.obj.carrier).dist_le_one x.1 y.1 }
  let Γ : HornModel metricHornTheory.{u} :=
    hornModelMetricEquivOneBoundedMet.inverse.obj Γmet
  have _ : Countable Γ :=
    (Set.countable_range u).to_subtype
  have hΓ_pres : IsInternallyPresentable metricHornTheory.{u} (Cardinal.aleph.{u} 1) Γ :=
    isInternallyPresentable_metric_of_countable Γ
  obtain ⟨γ, ⟨isoΓ⟩⟩ :=
    exists_iso_presInclusion_obj metricHornTheory.{u} (Cardinal.aleph.{u} 1) hΓ_pres
  let fwd : Γmet ⟶ hornModelToOneBoundedMet ((presInclusion metricHornTheory.{u}
      (Cardinal.aleph.{u} 1)).obj γ) :=
    hornModelMetricEquivOneBoundedMet.counitIso.inv.app Γmet ≫
      hornModelMetricEquivOneBoundedMet.functor.map isoΓ.hom
  let bwd : hornModelToOneBoundedMet ((presInclusion metricHornTheory.{u}
      (Cardinal.aleph.{u} 1)).obj γ) ⟶ Γmet :=
    hornModelMetricEquivOneBoundedMet.functor.map isoΓ.inv ≫
      hornModelMetricEquivOneBoundedMet.counitIso.hom.app Γmet
  let seq : ℕ → hornModelToOneBoundedMet ((presInclusion metricHornTheory.{u}
      (Cardinal.aleph.{u} 1)).obj γ) :=
    fun n ↦ fwd ⟨u n, n, rfl⟩
  have hsurj : Function.Surjective seq := fun y ↦ by
    have hbf : bwd ≫ fwd =
        𝟙 (hornModelToOneBoundedMet ((presInclusion metricHornTheory.{u}
          (Cardinal.aleph.{u} 1)).obj γ)) := by
      change (hornModelMetricEquivOneBoundedMet.functor.map isoΓ.inv ≫
          hornModelMetricEquivOneBoundedMet.counitIso.hom.app Γmet) ≫
        (hornModelMetricEquivOneBoundedMet.counitIso.inv.app Γmet ≫
          hornModelMetricEquivOneBoundedMet.functor.map isoΓ.hom) = _
      rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, isoΓ.inv_hom_id]
      exact hornModelMetricEquivOneBoundedMet.functor.map_id _
    have hb : fwd (bwd y) = y :=
      congrFun
        (congrArg (fun f : hornModelToOneBoundedMet ((presInclusion metricHornTheory.{u}
            (Cardinal.aleph.{u} 1)).obj γ) ⟶
          hornModelToOneBoundedMet ((presInclusion metricHornTheory.{u}
            (Cardinal.aleph.{u} 1)).obj γ) ↦ (f : _ → _)) hbf) y
    obtain ⟨n, hn⟩ := (bwd y).2
    refine ⟨n, ?_⟩
    dsimp [seq]
    have hpt : (⟨u n, n, rfl⟩ : Γmet) = bwd y := Subtype.ext hn
    rw [hpt]
    exact hb
  have hcauchy : CauchySeq seq := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn ↦ (fwd.dist_le ⟨u m, m, rfl⟩ ⟨u n, n, rfl⟩).trans_lt (hN m hm n hn)⟩
  let σ : CompleteMetOp.{u} := ⟨γ, seq, hsurj, hcauchy⟩
  let inclA : Γ.obj ⟶ A.obj.carrier.obj :=
    { toFun := fun x ↦ coeFromMet (coeInvMet x).1
      map_edges' := fun {e} he ↦ by
        obtain ⟨⟨ε⟩, x, y, rfl⟩ := exists_binRelEdge e
        let x' : Γmet := coeInvMet x
        let y' : Γmet := coeInvMet y
        have hd : @dist (hornModelToOneBoundedMet A.obj.carrier) _ x'.1 y'.1 ≤ (ε.1 : ℝ) :=
          (mem_binRelEdges (X := Γmet) _ _ x' y').1 he
        rw [binRelEdge_map]
        exact (mem_edges_metricEdge_iff_dist_le A.obj.carrier ε x'.1 y'.1).2 hd }
  let e : completeMetSignature.arity σ ⟶ A.obj.carrier :=
    isoΓ.inv ≫ ObjectProperty.homMk inclA
  have he_seq (n : ℕ) : e.hom (σ.seq n) = u n := by
    have hfb : fwd ≫ bwd = 𝟙 Γmet := by
      change (hornModelMetricEquivOneBoundedMet.counitIso.inv.app Γmet ≫
          hornModelMetricEquivOneBoundedMet.functor.map isoΓ.hom) ≫
        (hornModelMetricEquivOneBoundedMet.functor.map isoΓ.inv ≫
          hornModelMetricEquivOneBoundedMet.counitIso.hom.app Γmet) = _
      rw [Category.assoc, ← Functor.map_comp_assoc, isoΓ.hom_inv_id,
        hornModelMetricEquivOneBoundedMet.functor.map_id,
        Category.id_comp, Iso.inv_hom_id_app]
      rfl
    have hcomp : bwd (σ.seq n) = ⟨u n, n, rfl⟩ :=
      congrFun (congrArg (fun f : Γmet ⟶ Γmet ↦ (f : Γmet → Γmet)) hfb) ⟨u n, n, rfl⟩
    exact congrArg Subtype.val hcomp
  refine ⟨interpInMet A σ e, ?_⟩
  have hfun : evalInMet A σ e = u := funext he_seq
  exact hfun ▸ varietyCompleteMet_tendsto_interp A σ e

/-- Canonical Cauchy-limit helper for an algebra valuation `g` out of `completeMetSignature.arity σ`
into `hornModelMetricEquivOneBoundedMet.inverse.obj X`. -/
private lemma cauchySeq_map_of_hornHom {X : OneBoundedMet.{u}} (σ : CompleteMetOp.{u})
    (g : (completeMetSignature.arity σ).obj ⟶
      (hornModelMetricEquivOneBoundedMet.inverse.obj X).obj) :
    CauchySeq (fun n : ℕ ↦ coeInvMet (g (σ.seq n))) :=
  Metric.cauchySeq_iff.2 fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 σ.cauchy δ hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    let g' : completeMetSignature.arity σ ⟶ hornModelMetricEquivOneBoundedMet.inverse.obj X :=
      ObjectProperty.homMk g
    let gMet : hornModelToOneBoundedMet (completeMetSignature.arity σ) ⟶
        hornModelToOneBoundedMet (hornModelMetricEquivOneBoundedMet.inverse.obj X) :=
      hornModelMetricEquivOneBoundedMet.functor.map g'
    have hd : @dist (hornModelToOneBoundedMet (hornModelMetricEquivOneBoundedMet.inverse.obj X)) _
        (gMet (σ.seq m)) (gMet (σ.seq n)) ≤ dist (σ.seq m) (σ.seq n) :=
      gMet.dist_le (σ.seq m) (σ.seq n)
    have hdg : dist (coeInvMet (g (σ.seq m))) (coeInvMet (g (σ.seq n))) ≤
        dist (σ.seq m) (σ.seq n) := by
      rw [← dist_hornModelToOneBoundedMet X]
      exact hd
    exact hdg.trans_lt (hN m hm n hn)

/-- Chosen limit point in `X` of the Cauchy sequence `n ↦ g (σ.seq n)`. -/
private noncomputable def interpLimPt {X : OneBoundedMet.{u}} (σ : CompleteMetOp.{u})
    (g : (completeMetSignature.arity σ).obj ⟶
      (hornModelMetricEquivOneBoundedMet.inverse.obj X).obj) : X :=
  let _ : Nonempty X := ⟨coeInvMet (g (σ.seq 0))⟩
  Filter.atTop.limUnder (fun n : ℕ ↦ coeInvMet (g (σ.seq n)))

private lemma interpLimPt_eq_of_tendsto {X : OneBoundedMet.{u}} (σ : CompleteMetOp.{u})
    (g : (completeMetSignature.arity σ).obj ⟶
      (hornModelMetricEquivOneBoundedMet.inverse.obj X).obj)
    {l : X}
    (hl : Filter.Tendsto (fun n : ℕ ↦ coeInvMet (g (σ.seq n))) Filter.atTop (nhds l)) :
    interpLimPt σ g = l := by
  let _ : Nonempty X := ⟨coeInvMet (g (σ.seq 0))⟩
  exact hl.limUnder_eq

private noncomputable def completeMetInterpFun (X : CompleteOneBoundedMet.{u})
    (σ : completeMetSignature.{u}.Op)
    (g : ((hornInternalHom metricHornTheory.{u} (completeMetSignature.{u}.arity σ)).obj
      (hornModelMetricEquivOneBoundedMet.inverse.obj X.obj)).obj.carrier) :
    (hornModelMetricEquivOneBoundedMet.inverse.obj X.obj).obj.carrier :=
  let σ' : CompleteMetOp.{u} := σ
  interpLimPt σ' g

/-- Construct the canonical `CompleteMetAxiom`-satisfying `completeMetSignature`-algebra on any
complete `1`-bounded metric space `X : CompleteOneBoundedMet`. -/
private noncomputable def completeOneBoundedMetToVariety (X : CompleteOneBoundedMet.{u}) :
    Variety completeMetTheory.{u} :=
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  let interp (σ : completeMetSignature.{u}.Op) :
      (hornInternalHom metricHornTheory.{u}
        (completeMetSignature.{u}.arity σ)).obj
          (hornModelMetricEquivOneBoundedMet.inverse.obj X.obj) ⟶
        hornModelMetricEquivOneBoundedMet.inverse.obj X.obj :=
    let σ' : CompleteMetOp.{u} := σ
    ObjectProperty.homMk
      { toFun := completeMetInterpFun X σ
        map_edges' := fun {e} he ↦ by
          obtain ⟨⟨ε⟩, g₁, g₂, rfl⟩ := exists_binRelEdge e
          let g₁' : (completeMetSignature.arity σ).obj ⟶
              (hornModelMetricEquivOneBoundedMet.inverse.obj X.obj).obj := g₁
          let g₂' : (completeMetSignature.arity σ).obj ⟶
              (hornModelMetricEquivOneBoundedMet.inverse.obj X.obj).obj := g₂
          let s₁ : ℕ → X.obj := fun n ↦ coeInvMet (g₁' (σ'.seq n))
          let s₂ : ℕ → X.obj := fun n ↦ coeInvMet (g₂' (σ'.seq n))
          obtain ⟨l₁, hl₁⟩ := cauchySeq_tendsto_of_complete (cauchySeq_map_of_hornHom σ' g₁')
          obtain ⟨l₂, hl₂⟩ := cauchySeq_tendsto_of_complete (cauchySeq_map_of_hornHom σ' g₂')
          have hle_pt (n : ℕ) : dist (s₁ n) (s₂ n) ≤ (ε.1 : ℝ) := by
            have hx := (mem_relInternalHom_edges_iff (completeMetSignature.arity σ).obj
              (hornModelMetricEquivOneBoundedMet.inverse.obj X.obj).obj
              (metricEdge ε g₁' g₂')).1 he (σ'.seq n)
            rw [binRelEdge_map] at hx
            exact (mem_binRelEdges (X := X.obj) _ _ _ _).1 hx
          have hdist : dist l₁ l₂ ≤ (ε.1 : ℝ) :=
            le_of_tendsto_of_tendsto' (hl₁.dist hl₂) tendsto_const_nhds hle_pt
          have hv₁ : coeInvMet (completeMetInterpFun X σ g₁) = l₁ :=
            interpLimPt_eq_of_tendsto σ' g₁' hl₁
          have hv₂ : coeInvMet (completeMetInterpFun X σ g₂) = l₂ :=
            interpLimPt_eq_of_tendsto σ' g₂' hl₂
          rw [binRelEdge_map]
          refine (mem_binRelEdges (X := X.obj) _ _ _ _).2 ?_
          change dist (coeInvMet (completeMetInterpFun X σ g₁))
            (coeInvMet (completeMetInterpFun X σ g₂)) ≤ (ε.1 : ℝ)
          rw [hv₁, hv₂]
          exact hdist }
  let A : AlgSigma completeMetSignature.{u} :=
    ⟨hornModelMetricEquivOneBoundedMet.inverse.obj X.obj, interp⟩
  have hA : completeMetTheory.{u}.IsModel A := by
    let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
    rw [RelAlgTheory.isModel_iff (T := completeMetTheory.{u}) A]
    rintro _ ⟨σ, ε, hε, k, hk⟩
    dsimp only [completeMetTheory]
    rw [AlgSigma.satisfies_iff_exists_vals]
    dsimp only
    intro v
    let s : ℕ → X.obj := fun n ↦ coeInvMet (v.hom (σ.seq n))
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_map_of_hornHom σ v.hom)
    have hle_n (n : ℕ) (hn : cauchyWitness σ ε hε ≤ n) : dist (s n) (s k) ≤ (ε.1 : ℝ) := by
      have hd := (hornModelMetricEquivOneBoundedMet.functor.map v).dist_le (σ.seq n) (σ.seq k)
      have hds : dist (s n) (s k) ≤ dist (σ.seq n) (σ.seq k) := by
        rw [← dist_hornModelToOneBoundedMet X.obj]
        exact hd
      exact hds.trans (cauchyWitness_spec σ ε hε hn hk).le
    have hdist : dist l (s k) ≤ (ε.1 : ℝ) :=
      le_of_tendsto (hl.dist tendsto_const_nhds)
        (Filter.eventually_atTop.2 ⟨cauchyWitness σ ε hε, hle_n⟩)
    have heq_l : coeInvMet ((A.interp σ).hom v.hom) = l := interpLimPt_eq_of_tendsto σ v.hom hl
    have hop : genericOpTerm completeMetSignature σ =
        Term.op (S₀ := completeMetSignature) σ Term.var :=
      (Term.subst_id _).symm.trans (genericOpTerm_subst completeMetSignature σ Term.var)
    refine ⟨binArgs ((A.interp σ).hom v.hom) (v.hom (σ.seq k)), fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change Eval A v.hom (genericOpTerm completeMetSignature σ) ((A.interp σ).hom v.hom)
        rw [hop]
        exact Eval.op (S₀ := completeMetSignature) σ Term.var v.hom
          (fun _ ↦ Eval.var _) (fun _ ha ↦ v.hom.map_edges ha)
      · exact Eval.var _
    · change metricEdge ε ((A.interp σ).hom v.hom) (v.hom (σ.seq k)) ∈
        (hornModelMetricEquivOneBoundedMet.inverse.obj X.obj).obj.edges
      refine (mem_binRelEdges (X := X.obj) _ _ _ _).2 ?_
      change dist (coeInvMet ((A.interp σ).hom v.hom)) (s k) ≤ (ε.1 : ℝ)
      rw [heq_l]
      exact hdist
  ⟨A, hA⟩

/-- Concrete categorical equivalence `Variety completeMetTheory ≌ CompleteOneBoundedMet`
extending `hornModelMetricEquivOneBoundedMet`. -/
noncomputable def varietyCompleteMetEquiv :
    Variety completeMetTheory.{u} ≌ CompleteOneBoundedMet.{u} where
  functor :=
    { obj A :=
        ⟨hornModelToOneBoundedMet A.obj.carrier, completeSpace_of_varietyCompleteMet A⟩
      map {A B} f := ObjectProperty.homMk (hornModelMetricEquivOneBoundedMet.functor.map f.hom.hom)
      map_id _ := ObjectProperty.hom_ext _ (by ext x; rfl)
      map_comp _ _ := ObjectProperty.hom_ext _ (by ext x; rfl) }
  inverse :=
    { obj X := completeOneBoundedMetToVariety X
      map {X Y} f :=
        ObjectProperty.homMk
          { hom := hornModelMetricEquivOneBoundedMet.inverse.map f.hom
            comm := fun σ ↦ by
              apply ObjectProperty.hom_ext
              apply RelStr.hom_ext
              intro (g : (completeMetSignature.arity σ).obj ⟶
                (hornModelMetricEquivOneBoundedMet.inverse.obj X.obj).obj)
              let sY : ℕ → Y.obj := fun n ↦ f.hom (coeInvMet (g (σ.seq n)))
              obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_map_of_hornHom σ g)
              have hfl : Filter.Tendsto sY Filter.atTop (nhds (f.hom l)) :=
                (f.hom.lipschitzWith_one.uniformContinuous.continuous.tendsto l).comp hl
              have hL : f.hom (interpLimPt σ g) = f.hom l :=
                congrArg f.hom (interpLimPt_eq_of_tendsto σ g hl)
              have hR : interpLimPt σ
                  (g ≫ (hornModelMetricEquivOneBoundedMet.inverse.map f.hom).hom) = f.hom l :=
                interpLimPt_eq_of_tendsto σ _ hfl
              exact hL.trans hR.symm }
      map_id _ := ObjectProperty.hom_ext _ (AlgSigma.hom_ext (by ext1; ext x; rfl))
      map_comp _ _ := ObjectProperty.hom_ext _ (AlgSigma.hom_ext (by ext1; ext x; rfl)) }
  unitIso := NatIso.ofComponents
    (fun A ↦ ObjectProperty.isoMk (RelAlgTheory.IsModel completeMetTheory)
      (AlgSigma.isoMk (hornModelMetricEquivOneBoundedMet.unitIso.app A.obj.carrier) fun σ ↦ by
        apply ObjectProperty.hom_ext
        apply RelStr.hom_ext
        intro (g : (completeMetSignature.arity σ).obj ⟶ A.obj.carrier.obj)
        let g' : completeMetSignature.arity σ ⟶ A.obj.carrier := ObjectProperty.homMk g
        have ht : Filter.Tendsto
            (fun n ↦ evalInMet A σ g' n)
            Filter.atTop
            (nhds (interpInMet A σ g')) :=
          varietyCompleteMet_tendsto_interp A σ g'
        have hval : interpLimPt (X := hornModelToOneBoundedMet A.obj.carrier) σ
            (g ≫ (hornModelMetricEquivOneBoundedMet.unitIso.app A.obj.carrier).hom.hom) =
            ((A.obj.interp σ).hom g : hornModelToOneBoundedMet A.obj.carrier) :=
          interpLimPt_eq_of_tendsto σ _ ht
        exact hval.symm))
    (fun _ ↦ ObjectProperty.hom_ext _ (AlgSigma.hom_ext (by ext1; ext x; rfl)))
  counitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk (fun Y : OneBoundedMet.{u} ↦ CompleteSpace Y)
      (hornModelMetricEquivOneBoundedMet.counitIso.app X.obj))
    (fun _ ↦ ObjectProperty.hom_ext _ (by ext x; rfl))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (by ext x; rfl)

/-- Natural isomorphism between
`Variety.forget completeMetTheory ⋙ hornModelMetricEquivOneBoundedMet.functor`
and `varietyCompleteMetEquiv.functor ⋙ CompleteOneBoundedMet.forget`. -/
noncomputable def varietyCompleteMetEquivForgetIso :
    Variety.forget completeMetTheory.{u} ⋙ hornModelMetricEquivOneBoundedMet.functor ≅
      varietyCompleteMetEquiv.functor ⋙ CompleteOneBoundedMet.forget :=
  NatIso.ofComponents (fun X ↦ Iso.refl (hornModelToOneBoundedMet X.obj.carrier))
    fun _ ↦ OneBoundedMet.hom_ext fun _ ↦ rfl

private lemma isSplitPair_of_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (α : F ≅ G) {X Y : C} {f g : X ⟶ Y} (h : F.IsSplitPair f g) : G.IsSplitPair f g := by
  obtain ⟨Z, π, ⟨sp⟩⟩ := h.splittable
  refine ⟨⟨Z, α.inv.app Y ≫ π,
    ⟨{ rightSection := sp.rightSection ≫ α.hom.app Y
       leftSection := α.inv.app Y ≫ sp.leftSection ≫ α.hom.app X
       condition := by
         rw [← Category.assoc, α.inv.naturality f, Category.assoc, sp.condition,
           ← Category.assoc, ← α.inv.naturality g, Category.assoc]
       rightSection_π := by
         rw [Category.assoc, Iso.hom_inv_id_app_assoc, sp.rightSection_π]
       leftSection_bottom := by
         calc (α.inv.app Y ≫ sp.leftSection ≫ α.hom.app X) ≫ G.map g
           _ = α.inv.app Y ≫ sp.leftSection ≫ (α.hom.app X ≫ G.map g) := by
             simp only [Category.assoc]
           _ = α.inv.app Y ≫ sp.leftSection ≫ (F.map g ≫ α.hom.app Y) := by
             rw [← α.hom.naturality g]
           _ = α.inv.app Y ≫ (sp.leftSection ≫ F.map g) ≫ α.hom.app Y := by
             simp only [Category.assoc]
           _ = α.inv.app Y ≫ α.hom.app Y := by
             rw [sp.leftSection_bottom, Category.id_comp]
           _ = 𝟙 (G.obj Y) := Iso.inv_hom_id_app α Y
       leftSection_top := by
         calc (α.inv.app Y ≫ sp.leftSection ≫ α.hom.app X) ≫ G.map f
           _ = α.inv.app Y ≫ sp.leftSection ≫ (α.hom.app X ≫ G.map f) := by
             simp only [Category.assoc]
           _ = α.inv.app Y ≫ sp.leftSection ≫ (F.map f ≫ α.hom.app Y) := by
             rw [← α.hom.naturality f]
           _ = α.inv.app Y ≫ (sp.leftSection ≫ F.map f) ≫ α.hom.app Y := by
             simp only [Category.assoc]
           _ = α.inv.app Y ≫ (π ≫ sp.rightSection) ≫ α.hom.app Y := by
             rw [sp.leftSection_top]
           _ = (α.inv.app Y ≫ π) ≫ sp.rightSection ≫ α.hom.app Y := by
             simp only [Category.assoc] }⟩⟩⟩

private lemma isSplitPair_of_postcomp_equiv {C D E : Type*} [Category C] [Category D] [Category E]
    (V : C ⥤ D) (e : D ≌ E) {X Y : C} {f g : X ⟶ Y} (h : (V ⋙ e.functor).IsSplitPair f g) :
    V.IsSplitPair f g := by
  obtain ⟨Z, π, ⟨sp⟩⟩ := h.splittable
  let sp' := sp.map e.inverse
  exact isSplitPair_of_natIso (Functor.isoWhiskerLeft V e.unitIso.symm ≪≫ Functor.rightUnitor V)
    ⟨⟨e.inverse.obj Z, e.inverse.map π, ⟨sp'⟩⟩⟩

/-- **Example 4.6 (monadicity)**: the forgetful functor
`CompleteOneBoundedMet.forget : CompleteOneBoundedMet ⥤ OneBoundedMet` is monadic. -/
noncomputable instance monadicRightAdjoint_completeMetForget :
    MonadicRightAdjoint (CompleteOneBoundedMet.forget.{u}) := by
  let L₀ : OneBoundedMet.{u} ⥤ CompleteOneBoundedMet.{u} :=
    hornModelMetricEquivOneBoundedMet.inverse ⋙
      Variety.free completeMetTheory.{u} ⋙ varietyCompleteMetEquiv.functor
  let adj₁ : hornModelMetricEquivOneBoundedMet.inverse ⊣
      hornModelMetricEquivOneBoundedMet.functor :=
    hornModelMetricEquivOneBoundedMet.symm.toAdjunction
  let adj₂ : Variety.free completeMetTheory.{u} ⊣ Variety.forget completeMetTheory.{u} :=
    Variety.freeAdj completeMetTheory.{u}
  let adj₃ : varietyCompleteMetEquiv.functor ⊣ varietyCompleteMetEquiv.inverse :=
    varietyCompleteMetEquiv.toAdjunction
  let adjL : L₀ ⊣ (varietyCompleteMetEquiv.inverse ⋙ Variety.forget completeMetTheory.{u} ⋙
      hornModelMetricEquivOneBoundedMet.functor) :=
    (adj₁.comp adj₂).comp adj₃
  have hIso : varietyCompleteMetEquiv.inverse ⋙ Variety.forget completeMetTheory.{u} ⋙
      hornModelMetricEquivOneBoundedMet.functor ≅ CompleteOneBoundedMet.forget.{u} :=
    Functor.isoWhiskerLeft varietyCompleteMetEquiv.inverse varietyCompleteMetEquivForgetIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight varietyCompleteMetEquiv.counitIso CompleteOneBoundedMet.forget ≪≫
      Functor.leftUnitor CompleteOneBoundedMet.forget
  let adj : L₀ ⊣ CompleteOneBoundedMet.forget.{u} := adjL.ofNatIsoRight hIso
  have _ : CompleteOneBoundedMet.forget.{u}.ReflectsIsomorphisms :=
    inferInstanceAs
      ((ObjectProperty.ι (fun X : OneBoundedMet.{u} ↦ CompleteSpace X)).ReflectsIsomorphisms)
  have _ : Monad.HasCoequalizerOfIsSplitPair CompleteOneBoundedMet.forget.{u} :=
    ⟨fun {A B} f g _ ↦ by
      let V := Variety.forget completeMetTheory.{u}
      let H := hornModelMetricEquivOneBoundedMet.functor
      let E := varietyCompleteMetEquiv
      have hspF : (E.inverse ⋙ V ⋙ H).IsSplitPair f g :=
        isSplitPair_of_natIso hIso.symm ‹_›
      have _ : V.IsSplitPair (E.inverse.map f) (E.inverse.map g) :=
        isSplitPair_of_postcomp_equiv V hornModelMetricEquivOneBoundedMet
          (isSplitPair_of_natIso (Functor.associator E.inverse V H) hspF)
      let _ := Monad.createsGSplitCoequalizersOfMonadic V (E.inverse.map f) (E.inverse.map g)
      have _ : HasCoequalizer (E.inverse.map f) (E.inverse.map g) :=
        hasColimit_of_created (parallelPair (E.inverse.map f) (E.inverse.map g)) V
      have hIsoPar : parallelPair f g ⋙ E.inverse ≅
          parallelPair (E.inverse.map f) (E.inverse.map g) :=
        parallelPairIsoMk (Iso.refl _) (Iso.refl _)
      have _ : HasColimit (parallelPair f g ⋙ E.inverse) :=
        hasColimit_of_iso hIsoPar
      let c_inv := colimit.cocone (parallelPair f g ⋙ E.inverse)
      have _ : E.functor.IsEquivalence := inferInstance
      let _ : PreservesColimit (parallelPair f g ⋙ E.inverse) E.functor := inferInstance
      let αPar : parallelPair f g ≅ (parallelPair f g ⋙ E.inverse) ⋙ E.functor :=
        parallelPairIsoMk (E.counitIso.symm.app A) (E.counitIso.symm.app B)
      exact ⟨⟨(Cocone.precompose αPar.hom).obj (E.functor.mapCocone c_inv),
        (IsColimit.precomposeHomEquiv αPar _).symm
          (isColimitOfPreserves E.functor
            (colimit.isColimit (parallelPair f g ⋙ E.inverse)))⟩⟩⟩
  have _ : Monad.PreservesColimitOfIsSplitPair CompleteOneBoundedMet.forget.{u} :=
    ⟨fun {A B} f g _ ↦ by
      let V := Variety.forget completeMetTheory.{u}
      let H := hornModelMetricEquivOneBoundedMet.functor
      let E := varietyCompleteMetEquiv
      have hspF : (E.inverse ⋙ V ⋙ H).IsSplitPair f g :=
        isSplitPair_of_natIso hIso.symm ‹_›
      have _ : V.IsSplitPair (E.inverse.map f) (E.inverse.map g) :=
        isSplitPair_of_postcomp_equiv V hornModelMetricEquivOneBoundedMet
          (isSplitPair_of_natIso (Functor.associator E.inverse V H) hspF)
      let _ := Monad.createsGSplitCoequalizersOfMonadic V (E.inverse.map f) (E.inverse.map g)
      have _ : HasCoequalizer (E.inverse.map f) (E.inverse.map g) :=
        hasColimit_of_created (parallelPair (E.inverse.map f) (E.inverse.map g)) V
      have _ : PreservesColimit (parallelPair (E.inverse.map f) (E.inverse.map g)) V :=
        preservesColimit_of_createsColimit_and_hasColimit _ V
      have hIsoPar : parallelPair f g ⋙ E.inverse ≅
          parallelPair (E.inverse.map f) (E.inverse.map g) :=
        parallelPairIsoMk (Iso.refl _) (Iso.refl _)
      have _ : PreservesColimit (parallelPair f g ⋙ E.inverse) V :=
        preservesColimit_of_iso_diagram V hIsoPar.symm
      have _ : E.inverse.IsEquivalence := inferInstance
      have _ : H.IsEquivalence := inferInstance
      let _ : PreservesColimit (parallelPair f g) E.inverse := inferInstance
      let _ : PreservesColimit ((parallelPair f g ⋙ E.inverse) ⋙ V) H := inferInstance
      have _ : PreservesColimit (parallelPair f g) (E.inverse ⋙ V) :=
        comp_preservesColimit E.inverse V
      have _ : PreservesColimit (parallelPair f g) ((E.inverse ⋙ V) ⋙ H) :=
        comp_preservesColimit (E.inverse ⋙ V) H
      have _ : PreservesColimit (parallelPair f g) (E.inverse ⋙ V ⋙ H) :=
        preservesColimit_of_natIso (parallelPair f g) (Functor.associator E.inverse V H)
      exact preservesColimit_of_natIso (parallelPair f g) hIso⟩
  exact Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms adj

/-- **Example 4.6 (`ℵ₁`-accessibility)**: the forgetful functor
`CompleteOneBoundedMet.forget : CompleteOneBoundedMet ⥤ OneBoundedMet` is `ℵ₁`-accessible. -/
theorem isCardinalAccessible_completeMetForget :
    let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
    (CompleteOneBoundedMet.forget.{u}).IsCardinalAccessible (Cardinal.aleph.{u} 1) := by
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  have hIso : varietyCompleteMetEquiv.inverse ⋙ Variety.forget completeMetTheory.{u} ⋙
      hornModelMetricEquivOneBoundedMet.functor ≅ CompleteOneBoundedMet.forget.{u} :=
    Functor.isoWhiskerLeft varietyCompleteMetEquiv.inverse varietyCompleteMetEquivForgetIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight varietyCompleteMetEquiv.counitIso CompleteOneBoundedMet.forget ≪≫
      Functor.leftUnitor CompleteOneBoundedMet.forget
  have _ : varietyCompleteMetEquiv.inverse.IsEquivalence := inferInstance
  have _ : hornModelMetricEquivOneBoundedMet.functor.IsEquivalence := inferInstance
  have _ : varietyCompleteMetEquiv.inverse.IsCardinalAccessible (Cardinal.aleph.{u} 1) :=
    ⟨fun J _ _ ↦ inferInstance⟩
  have _ : (Variety.forget completeMetTheory.{u}).IsCardinalAccessible (Cardinal.aleph.{u} 1) :=
    isCardinalAccessible_varietyForget completeMetTheory.{u}
  have _ : hornModelMetricEquivOneBoundedMet.functor.IsCardinalAccessible (Cardinal.aleph.{u} 1) :=
    ⟨fun J _ _ ↦ inferInstance⟩
  exact Functor.isCardinalAccessible_of_natIso hIso (Cardinal.aleph.{u} 1)

/-- Non-degenerate concrete model `[0, 1] : Type` (`Set.Icc (0 : ℝ) 1`) in
`CompleteOneBoundedMet.{0}` and `Variety completeMetTheory.{0}`. -/
noncomputable def completeMet_nonempty_realWitness :
    CompleteOneBoundedMet.{0} × Variety completeMetTheory.{0} :=
  let unitInterval : CompleteOneBoundedMet.{0} :=
    ⟨{ carrier := Set.Icc (0 : ℝ) 1
       instMetricSpace := inferInstance
       dist_le_one := fun x y ↦ by
         change |x.1 - y.1| ≤ 1
         rw [abs_sub_le_iff]
         constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2] },
     (isClosed_Icc (a := (0 : ℝ)) (b := 1)).completeSpace_coe⟩
  (unitInterval, varietyCompleteMetEquiv.inverse.obj unitInterval)

end CompleteMetricSpaces

/-! ### 4. Remark 4.17: Finitary vs. Non-Finitary Metric Monads -/

section MetricMonadFinitarity

/-- **Remark 4.17 (positive part)**: every `ℵ₀`-ary relational algebraic theory
`T : RelAlgTheory metricHornTheory ℵ₀` induces an `ℵ₀`-accessible (finitary) free-algebra monad
`freeVarietyMonad T` on `HornModel metricHornTheory`. -/
theorem isCardinalAccessible_aleph0_freeVarietyMonad_discrete
    (T : RelAlgTheory metricHornTheory.{u} Cardinal.aleph0.{u}) :
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
    (freeVarietyMonad T :
      HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u}).IsCardinalAccessible
        Cardinal.aleph0.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  exact isCardinalAccessible_freeVarietyMonad T

/-- Two-point `1`-bounded metric space on `ULift Bool` with distance `d01` between distinct
points. -/
@[expose] noncomputable def twoPointOneBoundedMet (d01 : ℝ) (hd0 : 0 < d01) (hd1 : d01 ≤ 1) :
    OneBoundedMet.{u} where
  carrier := ULift.{u} Bool
  instMetricSpace :=
    { dist := fun a b ↦ if a.down = b.down then 0 else d01
      dist_self := fun _ ↦ by simp
      dist_comm := fun a b ↦ by by_cases h : a.down = b.down <;> simp [h, eq_comm]
      dist_triangle := fun a b c ↦ by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
          simp <;> linarith
      edist := fun a b ↦ ENNReal.ofReal (if a.down = b.down then 0 else d01)
      edist_dist := fun _ _ ↦ rfl
      eq_of_dist_eq_zero := fun {a b} h ↦ by
        by_cases hab : a.down = b.down
        · exact congrArg ULift.up hab
        · simp [hab] at h; linarith }
  dist_le_one a b := by
    change (if a.down = b.down then (0 : ℝ) else d01) ≤ 1
    split_ifs <;> linarith

/-- Two-point `1`-bounded metric space `{0, 1}_{1/2}` with distance `d(0, 1) = 1 / 2`. -/
@[expose] noncomputable def halfMetricSpace : HornModel metricHornTheory.{u} :=
  hornModelMetricEquivOneBoundedMet.inverse.obj
    (twoPointOneBoundedMet.{u} (1 / 2 : ℝ) (by norm_num) (by norm_num))

/-- Signature with no operations (`PEmpty`) over `metricHornTheory` at arity `ℵ₁`. -/
@[expose] noncomputable def emptyMetricSignature :
    AlgSignature metricHornTheory.{u} (Cardinal.aleph.{u} 1) :=
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  ⟨PEmpty.{u + 1}, PEmpty.elim, fun σ ↦ σ.elim⟩

/-- Single `Σ`-relation `X_{1/2} ⊢ 0 =_0 1` equating points at distance `1 / 2`. -/
@[expose] noncomputable def halfEqRelation : SigmaRelation emptyMetricSignature.{u} :=
  ⟨halfMetricSpace.{u},
    metricEdge UnitIntervalRat.zero
      (Term.var (ULift.up false : ULift.{u} Bool))
      (Term.var (ULift.up true : ULift.{u} Bool))⟩

/-- **Remark 4.17 (negative theory)**: the `ℵ₁`-ary relational algebraic theory on
`metricHornTheory` with empty operation signature and the single non-discrete axiom
`X_{1/2} ⊢ 0 =_0 1`. -/
@[expose] noncomputable def nonFinitaryHalfEqTheory :
    RelAlgTheory metricHornTheory.{u} (Cardinal.aleph.{u} 1) :=
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  { signature := emptyMetricSignature.{u}
    axioms := {halfEqRelation.{u}}
    isInternallyPresentable_ctx := by
      rintro _ rfl
      have _ : Countable halfMetricSpace.{u}.obj.carrier :=
        inferInstanceAs (Countable (ULift.{u} Bool))
      exact isInternallyPresentable_metric_of_countable halfMetricSpace.{u} }

/-- `n`-th step `D_n = {0, 1}` of the `ω`-chain with `d_n(0, 1) = 1 / 2 + 1 / (n + 3)`. -/
@[expose] noncomputable def chainStepMet (n : ℕ) : OneBoundedMet.{u} :=
  twoPointOneBoundedMet.{u} (1 / 2 + 1 / (n + 3 : ℝ))
    (by positivity)
    (by
      have hn : (3 : ℝ) ≤ (n + 3 : ℝ) := by exact_mod_cast Nat.le_add_left 3 n
      have hd : 1 / (n + 3 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn
      linarith)

private noncomputable def chainStepHom {m n : ℕ} (hmn : m ≤ n) :
    chainStepMet.{u} m ⟶ chainStepMet.{u} n :=
  ⟨_root_.id, fun x y ↦ by
    change (if x.down = y.down then (0 : ℝ) else 1 / 2 + 1 / (n + 3 : ℝ)) ≤
      (if x.down = y.down then (0 : ℝ) else 1 / 2 + 1 / (m + 3 : ℝ))
    split_ifs
    · exact le_rfl
    · have hm : (m + 3 : ℝ) ≤ (n + 3 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 3
      have hmpos : (0 : ℝ) < (m + 3 : ℝ) := by positivity
      exact add_le_add_right (one_div_le_one_div_of_le hmpos hm) (1 / 2 : ℝ)⟩

private noncomputable def chainDiagram : ℕ ⥤ HornModel metricHornTheory.{u} where
  obj n := hornModelMetricEquivOneBoundedMet.inverse.obj (chainStepMet.{u} n)
  map h := hornModelMetricEquivOneBoundedMet.inverse.map (chainStepHom (leOfHom h))
  map_id _ := by ext1; ext x; rfl
  map_comp _ _ := by ext1; ext x; rfl

private noncomputable def chainCocone : Cocone chainDiagram.{u} where
  pt := halfMetricSpace.{u}
  ι :=
    { app n := hornModelMetricEquivOneBoundedMet.inverse.map
        ⟨_root_.id, fun x y ↦ by
          change (if x.down = y.down then (0 : ℝ) else 1 / 2) ≤
            (if x.down = y.down then (0 : ℝ) else 1 / 2 + 1 / (n + 3 : ℝ))
          split_ifs
          · exact le_rfl
          · have hpos : (0 : ℝ) ≤ 1 / (n + 3 : ℝ) := by positivity
            linarith⟩
      naturality _ _ _ := by ext1; ext x; rfl }

private noncomputable def chainToN (n : ℕ) (x : chainCocone.{u}.pt.obj.carrier) :
    (chainDiagram.{u}.obj n).obj.carrier :=
  x

private noncomputable def isColimit_chainCocone : IsColimit chainCocone.{u} where
  desc s := ObjectProperty.homMk
    { toFun := fun x ↦ (s.ι.app 0).hom (chainToN 0 x)
      map_edges' := fun {e} he ↦ by
        obtain ⟨⟨ε⟩, x, y, rfl⟩ := exists_binRelEdge e
        let x' : ULift.{u} Bool := x
        let y' : ULift.{u} Bool := y
        have hd_half :
            (if x'.down = y'.down then (0 : ℝ) else 1 / 2) ≤ (ε.1 : ℝ) :=
          (mem_binRelEdges
            (X := twoPointOneBoundedMet.{u} (1 / 2 : ℝ) (by norm_num) (by norm_num))
            _ (ULift.up ε) x' y').1 he
        have hx_eq (n : ℕ) (z : chainCocone.{u}.pt.obj.carrier) :
            ((s.ι.app n).hom (chainToN n z) : s.pt) =
              ((s.ι.app 0).hom (chainToN 0 z) : s.pt) :=
          congrFun
            (congrArg (fun (f : (chainDiagram.{u}.obj 0).obj ⟶ s.pt.obj) ↦ (f : _ → _))
              (congrArg InducedCategory.Hom.hom (s.w (homOfLE (Nat.zero_le n)))))
            (chainToN 0 z)
        by_cases hxy : x'.down = y'.down
        · have hpt : x' = y' := congrArg ULift.up hxy
          have hxy' : x = y := hpt
          subst hxy'
          rw [binRelEdge_map]
          have hd0 : @dist (hornModelToOneBoundedMet s.pt) _
              ((s.ι.app 0).hom (chainToN 0 x)) ((s.ι.app 0).hom (chainToN 0 x)) = 0 :=
            dist_self _
          exact (mem_edges_metricEdge_iff_dist_le s.pt ε _ _).2
            (hd0.le.trans (Rat.cast_nonneg.2 ε.2.1))
        · have hd_ge : (1 / 2 : ℝ) ≤ (ε.1 : ℝ) := by simpa [hxy] using hd_half
          rw [binRelEdge_map]
          refine (mem_edges_metricEdge_iff_dist_le s.pt ε _ _).2 ?_
          refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
          have hN_lt : (1 / (N + 3 : ℝ) : ℝ) < δ := by
            have hlt : (N + 1 : ℝ) < (N + 3 : ℝ) := by linarith
            have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
            exact (one_div_lt_one_div_of_lt hpos hlt).trans hN
          have hdist_N : @dist (hornModelToOneBoundedMet s.pt) _
              ((s.ι.app N).hom (chainToN N x)) ((s.ι.app N).hom (chainToN N y)) ≤
              1 / 2 + 1 / (N + 3 : ℝ) := by
            have hdn := nonExpansiveHom_of_hornHom_dist_le (s.ι.app N)
              (chainToN N x) (chainToN N y)
            have hdx : @dist (hornModelToOneBoundedMet (chainDiagram.{u}.obj N)) _
                (chainToN N x) (chainToN N y) = 1 / 2 + 1 / (N + 3 : ℝ) := by
              refine (dist_hornModelToOneBoundedMet (chainStepMet.{u} N) x' y').trans ?_
              change (if x'.down = y'.down then (0 : ℝ) else 1 / 2 + 1 / (N + 3 : ℝ)) = _
              simp [hxy]
            exact hdn.trans_eq hdx
          rw [hx_eq N x, hx_eq N y] at hdist_N
          linarith }
  fac s n := by
    ext1
    apply RelStr.hom_ext
    intro (x : ULift.{u} Bool)
    exact (congrFun
      (congrArg (fun (f : (chainDiagram.{u}.obj 0).obj ⟶ s.pt.obj) ↦ (f : _ → _))
        (congrArg InducedCategory.Hom.hom (s.w (homOfLE (Nat.zero_le n))))) x).symm
  uniq s m hm := by
    ext1
    apply RelStr.hom_ext
    intro (x : ULift.{u} Bool)
    exact congrFun
      (congrArg (fun (f : (chainDiagram.{u}.obj 0).obj ⟶ s.pt.obj) ↦ (f : _ → _))
        (congrArg InducedCategory.Hom.hom (hm 0))) x

private noncomputable def chainStepToVariety (n : ℕ) : Variety nonFinitaryHalfEqTheory.{u} :=
  let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
  let A : AlgSigma emptyMetricSignature.{u} :=
    ⟨chainDiagram.{u}.obj n, fun σ ↦ σ.elim⟩
  have hA : nonFinitaryHalfEqTheory.{u}.IsModel A := by
    let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
    rw [RelAlgTheory.isModel_iff (T := nonFinitaryHalfEqTheory.{u}) A]
    rintro _ rfl
    dsimp only [nonFinitaryHalfEqTheory]
    rw [AlgSigma.satisfies_iff_exists_vals]
    intro v
    have hd : @dist (hornModelToOneBoundedMet (chainDiagram.{u}.obj n)) _
        (v.hom (ULift.up false : ULift.{u} Bool))
        (v.hom (ULift.up true : ULift.{u} Bool)) ≤ (1 / 2 : ℝ) := by
      have hdv := nonExpansiveHom_of_hornHom_dist_le v
        (ULift.up false : ULift.{u} Bool) (ULift.up true : ULift.{u} Bool)
      have hd_half : @dist (hornModelToOneBoundedMet halfMetricSpace.{u}) _
          (ULift.up false : ULift.{u} Bool)
          (ULift.up true : ULift.{u} Bool) = (1 / 2 : ℝ) := by
        refine (dist_hornModelToOneBoundedMet
          (twoPointOneBoundedMet.{u} (1 / 2 : ℝ) (by norm_num) (by norm_num))
          (ULift.up false : ULift.{u} Bool) (ULift.up true : ULift.{u} Bool)).trans ?_
        change (if false = true then (0 : ℝ) else 1 / 2) = 1 / 2
        simp
      exact hdv.trans_eq hd_half
    let p₀ : ULift.{u} Bool := v.hom (ULift.up false : ULift.{u} Bool)
    let p₁ : ULift.{u} Bool := v.hom (ULift.up true : ULift.{u} Bool)
    have hdist_step : @dist (hornModelToOneBoundedMet (chainDiagram.{u}.obj n)) _ p₀ p₁ =
        if p₀.down = p₁.down then (0 : ℝ) else 1 / 2 + 1 / (n + 3 : ℝ) :=
      dist_hornModelToOneBoundedMet (chainStepMet.{u} n) p₀ p₁
    have heq_pts : v.hom (ULift.up false : ULift.{u} Bool) =
        v.hom (ULift.up true : ULift.{u} Bool) := by
      by_cases hdown : p₀.down = p₁.down
      · exact congrArg ULift.up hdown
      · have hle : (if p₀.down = p₁.down then (0 : ℝ) else 1 / 2 + 1 / (n + 3 : ℝ)) ≤ 1 / 2 :=
          hdist_step.symm.trans_le hd
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdown)] at hle
        have hpos : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
        linarith
    refine ⟨binArgs (v.hom (ULift.up false : ULift.{u} Bool))
        (v.hom (ULift.up true : ULift.{u} Bool)), fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact Eval.var _
    · change metricEdge UnitIntervalRat.zero (v.hom (ULift.up false : ULift.{u} Bool))
          (v.hom (ULift.up true : ULift.{u} Bool)) ∈
        (chainDiagram.{u}.obj n).obj.edges
      rw [heq_pts]
      let p₁' : hornModelToOneBoundedMet (chainDiagram.{u}.obj n) :=
        v.hom (ULift.up true : ULift.{u} Bool)
      exact (mem_edges_metricEdge_iff_dist_le (chainDiagram.{u}.obj n) UnitIntervalRat.zero
        p₁' p₁').2 (by rw [dist_self]; exact Rat.cast_nonneg.2 UnitIntervalRat.zero.2.1)
  ⟨A, hA⟩

private noncomputable def chainStepToVarietyHom {m n : ℕ} (h : m ⟶ n) :
    chainStepToVariety.{u} m ⟶ chainStepToVariety.{u} n :=
  ObjectProperty.homMk ⟨chainDiagram.{u}.map h, fun σ ↦ PEmpty.elim σ⟩

/-- **Remark 4.17 (negative counterexample)**: `freeVarietyMonad nonFinitaryHalfEqTheory` fails
to be `ℵ₀`-accessible (finitary). -/
theorem not_isCardinalAccessible_aleph0_nonFinitaryHalfEq :
    let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
    ¬ (freeVarietyMonad nonFinitaryHalfEqTheory.{u} :
        HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u}).IsCardinalAccessible
          Cardinal.aleph0.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := instFactIsRegularAleph0
  intro _ hAcc
  let T : HornModel metricHornTheory.{u} ⥤ HornModel metricHornTheory.{u} :=
    Variety.free nonFinitaryHalfEqTheory.{u} ⋙ Variety.forget nonFinitaryHalfEqTheory.{u}
  have hT_acc :
      (Variety.free nonFinitaryHalfEqTheory.{u} ⋙
        Variety.forget nonFinitaryHalfEqTheory.{u}).IsCardinalAccessible Cardinal.aleph0.{u} :=
    freeVarietyMonad_toFunctor nonFinitaryHalfEqTheory.{u} ▸ hAcc
  have _ : T.IsCardinalAccessible Cardinal.aleph0.{u} := hT_acc
  have _ : IsCardinalFiltered (ULift.{u} ℕ) Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff (ULift.{u} ℕ)).2 inferInstance
  let _ : PreservesColimitsOfShape (ULift.{u} ℕ) T :=
    T.preservesColimitsOfShape_of_isCardinalAccessible Cardinal.aleph0.{u} (ULift.{u} ℕ)
  let adj := Variety.freeAdj nonFinitaryHalfEqTheory.{u}
  let uChain : ULift.{u} ℕ ⥤ HornModel metricHornTheory.{u} :=
    ({ obj := ULift.down
       map := fun {a b} f ↦ homOfLE (X := ℕ) (leOfHom (X := ULift.{u} ℕ) f) } :
      ULift.{u} ℕ ⥤ ℕ) ⋙ chainDiagram.{u}
  let uCocone : Cocone uChain :=
    { pt := halfMetricSpace.{u}
      ι := { app n := chainCocone.ι.app n.down } }
  let huColim : IsColimit uCocone :=
    { desc s := isColimit_chainCocone.desc
        { pt := s.pt
          ι :=
            { app n := s.ι.app ⟨n⟩
              naturality _ _ f :=
                s.ι.naturality (homOfLE (X := ULift.{u} ℕ) (leOfHom (X := ℕ) f)) } }
      fac s n := isColimit_chainCocone.fac
        { pt := s.pt
          ι :=
            { app m := s.ι.app ⟨m⟩
              naturality _ _ f :=
                s.ι.naturality (homOfLE (X := ULift.{u} ℕ) (leOfHom (X := ℕ) f)) } } n.down
      uniq s m hm := isColimit_chainCocone.uniq
        { pt := s.pt
          ι :=
            { app n := s.ι.app ⟨n⟩
              naturality _ _ f :=
                s.ι.naturality (homOfLE (X := ULift.{u} ℕ) (leOfHom (X := ℕ) f)) } } m
          fun n ↦ hm ⟨n⟩ }
  let stepIso (n : ℕ) :
      (Variety.forget nonFinitaryHalfEqTheory.{u}).obj (chainStepToVariety.{u} n) ≅
        chainDiagram.{u}.obj n :=
    Iso.refl _
  let rAlg (n : ℕ) :
      (Variety.free nonFinitaryHalfEqTheory.{u}).obj (chainDiagram.{u}.obj n) ⟶
        chainStepToVariety.{u} n :=
    (adj.homEquiv (chainDiagram.{u}.obj n) (chainStepToVariety.{u} n)).symm (stepIso n).inv
  let r (n : ℕ) : T.obj (chainDiagram.{u}.obj n) ⟶ chainDiagram.{u}.obj n :=
    (Variety.forget nonFinitaryHalfEqTheory.{u}).map (rAlg n) ≫ (stepIso n).hom
  have hr_nat {m n : ℕ} (h : m ⟶ n) :
      T.map (chainDiagram.{u}.map h) ≫ r n = r m ≫ chainDiagram.{u}.map h := by
    have hAlg :
        (Variety.free nonFinitaryHalfEqTheory.{u}).map (chainDiagram.{u}.map h) ≫ rAlg n =
          rAlg m ≫ chainStepToVarietyHom h := by
      have hL :
          (Variety.free nonFinitaryHalfEqTheory.{u}).map (chainDiagram.{u}.map h) ≫ rAlg n =
            (adj.homEquiv (chainDiagram.{u}.obj m) (chainStepToVariety.{u} n)).symm
              (chainDiagram.{u}.map h ≫ (stepIso n).inv) := by
        dsimp [rAlg]
        rw [adj.homEquiv_naturality_left_symm]
      have hR : rAlg m ≫ chainStepToVarietyHom h =
          (adj.homEquiv (chainDiagram.{u}.obj m) (chainStepToVariety.{u} n)).symm
            (chainDiagram.{u}.map h ≫ (stepIso n).inv) := by
        apply (adj.homEquiv (chainDiagram.{u}.obj m) (chainStepToVariety.{u} n)).injective
        rw [adj.homEquiv_naturality_right]
        dsimp [rAlg]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        ext1
        ext x
        rfl
      exact hL.trans hR.symm
    have hForget := congrArg
      (fun k ↦ (Variety.forget nonFinitaryHalfEqTheory.{u}).map k ≫ (stepIso n).hom) hAlg
    rw [Functor.map_comp, Category.assoc] at hForget
    rw [Functor.map_comp, Category.assoc] at hForget
    have hnat_step : (Variety.forget nonFinitaryHalfEqTheory.{u}).map (chainStepToVarietyHom h) ≫
        (stepIso n).hom = (stepIso m).hom ≫ chainDiagram.{u}.map h := by
      ext1
      ext x
      rfl
    rw [hnat_step, ← Category.assoc] at hForget
    exact hForget
  let ιApp (n : ℕ) : chainDiagram.{u}.obj n ⟶ halfMetricSpace.{u} :=
    chainCocone.ι.app n
  have hιApp_w {m n : ℕ} (h : m ⟶ n) :
      chainDiagram.{u}.map h ≫ ιApp n = ιApp m :=
    chainCocone.w h
  let cT : Cocone (uChain ⋙ T) :=
    { pt := halfMetricSpace.{u}
      ι :=
        { app n := r n.down ≫ ιApp n.down
          naturality m n f := by
            dsimp [uChain]
            rw [← Category.assoc,
              hr_nat (homOfLE (X := ℕ) (leOfHom (X := ULift.{u} ℕ) f)), Category.assoc,
              hιApp_w (homOfLE (X := ℕ) (leOfHom (X := ULift.{u} ℕ) f))]
            simp } }
  let hcT : IsColimit (T.mapCocone uCocone) := isColimitOfPreserves T huColim
  let h_desc : T.obj halfMetricSpace.{u} ⟶ halfMetricSpace.{u} := hcT.desc cT
  have h0 : T.map (uCocone.ι.app ⟨0⟩) ≫ h_desc = r 0 ≫ uCocone.ι.app ⟨0⟩ :=
    hcT.fac cT ⟨0⟩
  have hη0 : adj.unit.app (chainDiagram.{u}.obj 0) ≫ r 0 = 𝟙 (chainDiagram.{u}.obj 0) := by
    have heq := adj.homEquiv_unit (chainDiagram.{u}.obj 0) (chainStepToVariety.{u} 0) (rAlg 0)
    dsimp [rAlg] at heq
    rw [Equiv.apply_symm_apply] at heq
    have hcomp0 := congrArg (· ≫ (stepIso 0).hom) heq.symm
    rw [Category.assoc, Iso.inv_hom_id] at hcomp0
    exact hcomp0
  have hcomp :
      uCocone.ι.app ⟨0⟩ ≫ adj.unit.app halfMetricSpace.{u} ≫ h_desc = uCocone.ι.app ⟨0⟩ := by
    have hnat := adj.unit.naturality (uCocone.ι.app ⟨0⟩)
    dsimp [uChain, uCocone] at hnat
    have hlast : 𝟙 (chainDiagram.{u}.obj 0) ≫ uCocone.ι.app ⟨0⟩ = uCocone.ι.app ⟨0⟩ := by
      dsimp only [uChain]
      exact Category.id_comp _
    calc uCocone.ι.app ⟨0⟩ ≫ adj.unit.app halfMetricSpace.{u} ≫ h_desc
      _ = (uCocone.ι.app ⟨0⟩ ≫ adj.unit.app halfMetricSpace.{u}) ≫ h_desc :=
        (Category.assoc _ _ _).symm
      _ = (adj.unit.app (chainDiagram.{u}.obj 0) ≫ T.map (uCocone.ι.app ⟨0⟩)) ≫ h_desc :=
        congrArg (· ≫ h_desc) hnat
      _ = adj.unit.app (chainDiagram.{u}.obj 0) ≫ T.map (uCocone.ι.app ⟨0⟩) ≫ h_desc :=
        Category.assoc _ _ _
      _ = adj.unit.app (chainDiagram.{u}.obj 0) ≫ r 0 ≫ uCocone.ι.app ⟨0⟩ :=
        congrArg (adj.unit.app (chainDiagram.{u}.obj 0) ≫ ·) h0
      _ = (adj.unit.app (chainDiagram.{u}.obj 0) ≫ r 0) ≫ uCocone.ι.app ⟨0⟩ :=
        (Category.assoc _ _ _).symm
      _ = 𝟙 (chainDiagram.{u}.obj 0) ≫ uCocone.ι.app ⟨0⟩ :=
        congrArg (fun k : chainDiagram.{u}.obj 0 ⟶ chainDiagram.{u}.obj 0 ↦
          k ≫ uCocone.ι.app ⟨0⟩) hη0
      _ = uCocone.ι.app ⟨0⟩ := hlast
  have hcollapse : (adj.unit.app halfMetricSpace.{u}).hom (ULift.up false : ULift.{u} Bool) =
      (adj.unit.app halfMetricSpace.{u}).hom (ULift.up true : ULift.{u} Bool) := by
    let _ : Fact (Cardinal.aleph.{u} 1).IsRegular := instFactIsRegularAlephOne
    have hsat : ((Variety.free nonFinitaryHalfEqTheory.{u}).obj halfMetricSpace.{u}).obj.Satisfies
        halfEqRelation.{u} :=
      (RelAlgTheory.isModel_iff nonFinitaryHalfEqTheory.{u} _).1
        ((Variety.free nonFinitaryHalfEqTheory.{u}).obj halfMetricSpace.{u}).property
        (Set.mem_singleton halfEqRelation.{u})
    obtain ⟨vals, hvals, hedge⟩ :=
      (AlgSigma.satisfies_iff_exists_vals _ _).1 hsat (adj.unit.app halfMetricSpace.{u})
    let v₀ : hornModelToOneBoundedMet (T.obj halfMetricSpace.{u}) := vals 0
    let v₁ : hornModelToOneBoundedMet (T.obj halfMetricSpace.{u}) := vals 1
    have hv0 : (v₀ : (T.obj halfMetricSpace.{u}).obj.carrier) =
        (adj.unit.app halfMetricSpace.{u}).hom (ULift.up false : ULift.{u} Bool) := by
      have h := hvals 0
      change Eval _ _ (Term.var (ULift.up false : ULift.{u} Bool)) (vals 0) at h
      exact (eval_var_iff _ _ _ _).1 h
    have hv1 : (v₁ : (T.obj halfMetricSpace.{u}).obj.carrier) =
        (adj.unit.app halfMetricSpace.{u}).hom (ULift.up true : ULift.{u} Bool) := by
      have h := hvals 1
      change Eval _ _ (Term.var (ULift.up true : ULift.{u} Bool)) (vals 1) at h
      exact (eval_var_iff _ _ _ _).1 h
    have hedge01 : metricEdge UnitIntervalRat.zero (vals 0) (vals 1) ∈
        (T.obj halfMetricSpace.{u}).obj.edges :=
      (binArgs_apply_zero_one vals).symm ▸ hedge
    have hedge' : metricEdge UnitIntervalRat.zero v₀ v₁ ∈
        (T.obj halfMetricSpace.{u}).obj.edges :=
      hedge01
    have hdist0 : dist v₀ v₁ ≤ (0 : ℝ) := by
      simpa using (mem_edges_metricEdge_iff_dist_le (T.obj halfMetricSpace.{u})
        UnitIntervalRat.zero v₀ v₁).1 hedge'
    have heq_vals : v₀ = v₁ :=
      eq_of_dist_eq_zero (le_antisymm hdist0 dist_nonneg)
    exact hv0.symm.trans (heq_vals.trans hv1)
  have hfalse : (uCocone.ι.app ⟨0⟩).hom (ULift.up false : ULift.{u} Bool) =
      (uCocone.ι.app ⟨0⟩).hom (ULift.up true : ULift.{u} Bool) := by
    have hf0 := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hcomp)
      (ULift.up false : ULift.{u} Bool)
    have hf1 := DFunLike.congr_fun (congrArg InducedCategory.Hom.hom hcomp)
      (ULift.up true : ULift.{u} Bool)
    have heq_mid :
        h_desc.hom ((adj.unit.app halfMetricSpace.{u}).hom
          ((uCocone.ι.app ⟨0⟩).hom (ULift.up false : ULift.{u} Bool))) =
        h_desc.hom ((adj.unit.app halfMetricSpace.{u}).hom
          ((uCocone.ι.app ⟨0⟩).hom (ULift.up true : ULift.{u} Bool))) := by
      change h_desc.hom ((adj.unit.app halfMetricSpace.{u}).hom (ULift.up false : ULift.{u} Bool)) =
        h_desc.hom ((adj.unit.app halfMetricSpace.{u}).hom (ULift.up true : ULift.{u} Bool))
      exact congrArg h_desc.hom hcollapse
    exact hf0.symm.trans (heq_mid.trans hf1)
  have hne : (ULift.up false : ULift.{u} Bool) ≠ ULift.up true := by decide
  exact hne hfalse

end MetricMonadFinitarity

end Papers.arxiv_2107_03880
end

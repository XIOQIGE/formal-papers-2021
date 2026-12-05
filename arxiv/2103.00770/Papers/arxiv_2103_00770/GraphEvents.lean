module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Deviation estimates for
Eulerian edit numbers of random graphs", arXiv:2103.00770 (v1), https://arxiv.org/abs/2103.00770.
Original paper copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2103_00770.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bernoulli Edge Indicators and High-Probability Graph Events in `G(Fin n, p)`

This module formalizes the probability-space representation of the binomial random graph via
independent and identically distributed `{0, 1}` Bernoulli edge-indicator random variables, together
with the high-probability structural estimates on connectedness, common neighbors, and maximum
clique size in `G(Fin n, p)` and its complement.

## Main declarations

- **Bernoulli edge-indicator representation**: `Papers.arxiv_2103_00770.offDiagEdge`,
  `Papers.arxiv_2103_00770.fromEdgeIndicators`,
  `Papers.arxiv_2103_00770.fromEdgeIndicators_def`,
  `Papers.arxiv_2103_00770.fromEdgeIndicators_adj`,
  `Papers.arxiv_2103_00770.measurable_fromEdgeIndicators`,
  `Papers.arxiv_2103_00770.IsIIDBernoulliEdgeFamily`,
  `Papers.arxiv_2103_00770.isIIDBernoulliEdgeFamily_def`,
  `Papers.arxiv_2103_00770.isIIDBernoulliEdgeFamily_iff`,
  `Papers.arxiv_2103_00770.map_fromEdgeIndicators_eq_binomialRandom`,
  `Papers.arxiv_2103_00770.canonicalEdgeIndicators`,
  `Papers.arxiv_2103_00770.canonicalEdgeIndicators_def`,
  `Papers.arxiv_2103_00770.canonicalEdgeIndicators_apply`,
  `Papers.arxiv_2103_00770.fromEdgeIndicators_canonicalEdgeIndicators`, and
  `Papers.arxiv_2103_00770.isIIDBernoulliEdgeFamily_binomialRandom`.
- **High-probability structural events**: `Papers.arxiv_2103_00770.connectedEvent_prob_ge`,
  `Papers.arxiv_2103_00770.twoCommonNeighborsEvent_prob_ge`,
  `Papers.arxiv_2103_00770.commonNeighborEvent_prob_ge`,
  `Papers.arxiv_2103_00770.commonNeighborEvent_inter_compl_prob_ge`,
  `Papers.arxiv_2103_00770.cliqueBoundEvent_prob_ge`,
  and `Papers.arxiv_2103_00770.cliqueBoundEvent_inter_compl_prob_ge`.

## Source correspondence

- `intro` (probability-space model of `G(n, p)` via i.i.d. `{0, 1}` edge indicators):
  `Papers.arxiv_2103_00770.offDiagEdge`, `Papers.arxiv_2103_00770.fromEdgeIndicators`,
  `Papers.arxiv_2103_00770.IsIIDBernoulliEdgeFamily`,
  `Papers.arxiv_2103_00770.map_fromEdgeIndicators_eq_binomialRandom`,
  `Papers.arxiv_2103_00770.canonicalEdgeIndicators`,
  `Papers.arxiv_2103_00770.fromEdgeIndicators_canonicalEdgeIndicators`,
  and `Papers.arxiv_2103_00770.isIIDBernoulliEdgeFamily_binomialRandom`.
- `prelim` (`t_lem`, `f_con`, `e_good`, `e_clique`):
  `Papers.arxiv_2103_00770.connectedEvent_prob_ge`,
  `Papers.arxiv_2103_00770.twoCommonNeighborsEvent_prob_ge`,
  `Papers.arxiv_2103_00770.commonNeighborEvent_prob_ge`,
  `Papers.arxiv_2103_00770.commonNeighborEvent_inter_compl_prob_ge`,
  `Papers.arxiv_2103_00770.cliqueBoundEvent_prob_ge`,
  and `Papers.arxiv_2103_00770.cliqueBoundEvent_inter_compl_prob_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00770

open SimpleGraph

open Filter MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Probability-space i.i.d. `{0, 1}` Bernoulli edge-indicator representation -/

section EdgeIndicators

/-- The type of unordered off-diagonal vertex pairs (edges of the complete graph) on `V`. -/
def offDiagEdge (V : Type*) : Type _ :=
  {e : Sym2 V // ¬ e.IsDiag}

/-- Definitional unfolding of `Papers.arxiv_2103_00770.offDiagEdge`. -/
theorem offDiagEdge_def (V : Type*) :
    offDiagEdge V = {e : Sym2 V // ¬ e.IsDiag} :=
  rfl

/-- Finite enumeration instance for `Papers.arxiv_2103_00770.offDiagEdge V` on a finite decidable
vertex type. -/
instance instFintypeOffDiagEdge (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype (offDiagEdge V) :=
  inferInstanceAs (Fintype {e : Sym2 V // ¬ e.IsDiag})

/-- Finiteness instance for `Papers.arxiv_2103_00770.offDiagEdge V` on a finite vertex type. -/
instance instFiniteOffDiagEdge (V : Type*) [Finite V] : Finite (offDiagEdge V) :=
  inferInstanceAs (Finite {e : Sym2 V // ¬ e.IsDiag})

/-- Countability instance for `Papers.arxiv_2103_00770.offDiagEdge V` on a countable vertex
type. -/
instance instCountableOffDiagEdge (V : Type*) [Countable V] : Countable (offDiagEdge V) :=
  let _ : Countable (Sym2 V) :=
    Function.Surjective.countable (Quot.exists_rep (α := V × V) (r := Sym2.Rel V))
  Subtype.countable

/-- The cardinality of `offDiagEdge V` on a finite vertex type `V` is `(Fintype.card V).choose 2`.
-/
@[simp]
theorem card_offDiagEdge (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (offDiagEdge V) = (Fintype.card V).choose 2 :=
  Sym2.card_subtype_not_diag

/-- Constructs a simple graph on `V` at sample point `ω : Ω` from a family of real-valued
off-diagonal edge-indicator random variables `X : offDiagEdge V → Ω → ℝ` by including each
off-diagonal pair `e` whenever `X e ω = 1`. -/
def fromEdgeIndicators {V Ω : Type*} (X : offDiagEdge V → Ω → ℝ) (ω : Ω) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, X ⟨e, h⟩ ω = 1}

/-- Definitional unfolding of `Papers.arxiv_2103_00770.fromEdgeIndicators`. -/
theorem fromEdgeIndicators_def {V Ω : Type*} (X : offDiagEdge V → Ω → ℝ) (ω : Ω) :
    fromEdgeIndicators X ω =
      SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, X ⟨e, h⟩ ω = 1} :=
  rfl

/-- Adjacency in `fromEdgeIndicators X ω` holds if and only if `u ≠ v` and the corresponding
off-diagonal edge indicator equals `1` at `ω`. -/
@[simp, grind =]
theorem fromEdgeIndicators_adj {V Ω : Type*} {X : offDiagEdge V → Ω → ℝ} {ω : Ω} {u v : V} :
    (fromEdgeIndicators X ω).Adj u v ↔
      ∃ huv : u ≠ v, X (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ : offDiagEdge V) ω = 1 := by
  rw [fromEdgeIndicators_def, fromEdgeSet_adj]
  simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
  exact ⟨fun ⟨⟨huv, hX⟩, _⟩ ↦ ⟨huv, hX⟩, fun ⟨huv, hX⟩ ↦ ⟨⟨huv, hX⟩, huv⟩⟩

/-- If every coordinate `X e` is measurable, then `fromEdgeIndicators X : Ω → SimpleGraph V` is
measurable for any vertex type `V`. -/
theorem measurable_fromEdgeIndicators {V Ω : Type*} [MeasurableSpace Ω]
    {X : offDiagEdge V → Ω → ℝ} (hX : ∀ e : offDiagEdge V, Measurable (X e)) :
    Measurable (fromEdgeIndicators X) := by
  refine measurable_iff_adj.mpr fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    have hfalse : (fun ω : Ω ↦ (fromEdgeIndicators X ω).Adj u u) = fun _ ↦ False := by
      ext ω; simp
    rw [hfalse]
    exact measurable_const
  · let e₀ : offDiagEdge V := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
    have heq : (fun ω : Ω ↦ (fromEdgeIndicators X ω).Adj u v) = fun ω ↦ X e₀ ω = 1 := by
      ext ω; simp [e₀, huv]
    rw [heq]
    exact (hX e₀).comp measurable_id |>.eq_const 1

/-- Predicate stating that `X : offDiagEdge V → Ω → ℝ` is an independent and identically
distributed `{0, 1}`-valued Bernoulli(`p`) family of edge-indicator random variables under `μ`:
each `X e` is measurable, the family `X` is mutually independent under `μ`, and each coordinate
satisfies `μ.real {ω | X e ω = 1} = p` and `μ.real {ω | X e ω = 0} = 1 - p`. -/
def IsIIDBernoulliEdgeFamily {V Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : unitInterval) (X : offDiagEdge V → Ω → ℝ) : Prop :=
  (∀ e : offDiagEdge V, Measurable (X e)) ∧
    ProbabilityTheory.iIndepFun X μ ∧
    ∀ e : offDiagEdge V,
      μ.real {ω | X e ω = 1} = (p : ℝ) ∧ μ.real {ω | X e ω = 0} = 1 - (p : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2103_00770.IsIIDBernoulliEdgeFamily`. -/
theorem isIIDBernoulliEdgeFamily_def {V Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : unitInterval) (X : offDiagEdge V → Ω → ℝ) :
    IsIIDBernoulliEdgeFamily μ p X =
      ((∀ e : offDiagEdge V, Measurable (X e)) ∧
        ProbabilityTheory.iIndepFun X μ ∧
        ∀ e : offDiagEdge V,
          μ.real {ω | X e ω = 1} = (p : ℝ) ∧ μ.real {ω | X e ω = 0} = 1 - (p : ℝ)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2103_00770.IsIIDBernoulliEdgeFamily`. -/
@[simp, grind =]
theorem isIIDBernoulliEdgeFamily_iff {V Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : unitInterval} {X : offDiagEdge V → Ω → ℝ} :
    IsIIDBernoulliEdgeFamily μ p X ↔
      (∀ e : offDiagEdge V, Measurable (X e)) ∧
        ProbabilityTheory.iIndepFun X μ ∧
        ∀ e : offDiagEdge V,
          μ.real {ω | X e ω = 1} = (p : ℝ) ∧ μ.real {ω | X e ω = 0} = 1 - (p : ℝ) :=
  Iff.rfl

private lemma measureReal_not_eq_one_of_isIIDBernoulliEdgeFamily {V Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : unitInterval} {X : offDiagEdge V → Ω → ℝ}
    (hX : IsIIDBernoulliEdgeFamily μ p X) (e : offDiagEdge V) :
    μ.real {ω : Ω | X e ω ≠ 1} = 1 - (p : ℝ) := by
  have hm1 : MeasurableSet (X e ⁻¹' ({1} : Set ℝ)) := (hX.1 e) (measurableSet_singleton 1)
  have hcompl : {ω : Ω | X e ω ≠ 1} = (X e ⁻¹' ({1} : Set ℝ))ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub hm1]
  exact congrArg (1 - ·) (hX.2.2 e).1

/-- Pushing `μ` forward along `fromEdgeIndicators X` for any i.i.d. `{0, 1}` Bernoulli(`p`) edge
family `X` on a finite vertex type `V` recovers the binomial random graph measure `G(V, p)`. -/
theorem map_fromEdgeIndicators_eq_binomialRandom {V Ω : Type*} [Finite V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : unitInterval}
    {X : offDiagEdge V → Ω → ℝ} (hX : IsIIDBernoulliEdgeFamily μ p X) :
    μ.map (fromEdgeIndicators X) = G(V, p) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hm_fg : Measurable (fromEdgeIndicators X) := measurable_fromEdgeIndicators hX.1
  refine Measure.ext_of_measureReal_singleton fun Γ ↦ ?_
  rw [map_measureReal_apply hm_fg (measurableSet_singleton Γ), binomialRandom_real_singleton]
  let A : offDiagEdge V → Set Ω := fun e ↦
    if e.1 ∈ Γ.edgeSet then {ω : Ω | X e ω = 1} else {ω : Ω | X e ω ≠ 1}
  have hpre : fromEdgeIndicators X ⁻¹' {Γ} = ⋂ e : offDiagEdge V, A e := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, A]
    constructor
    · rintro rfl ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      by_cases hmem : s(u, v) ∈ (fromEdgeIndicators X ω).edgeSet
      · rw [ite_eq_left hmem]
        exact (fromEdgeIndicators_adj.mp ((fromEdgeIndicators X ω).mem_edgeSet.mp hmem)).2
      · rw [ite_eq_right hmem]
        exact fun hX1 ↦ hmem ((fromEdgeIndicators X ω).mem_edgeSet.mpr
          (fromEdgeIndicators_adj.mpr ⟨huv, hX1⟩))
    · intro hω
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · let e₀ : offDiagEdge V := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
        have hωe := hω e₀
        by_cases hΓ : Γ.Adj u v
        · rw [ite_eq_left (Γ.mem_edgeSet.mpr hΓ)] at hωe
          exact iff_of_true (fromEdgeIndicators_adj.mpr ⟨huv, hωe⟩) hΓ
        · rw [ite_eq_right (fun hm ↦ hΓ (Γ.mem_edgeSet.mp hm))] at hωe
          exact iff_of_false (fun hadj ↦ hωe (fromEdgeIndicators_adj.mp hadj).2) hΓ
  have hmeasA : ∀ e : offDiagEdge V,
      MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (X e)] (A e) := fun e ↦ by
    dsimp only [A]
    split_ifs
    · exact ⟨{1}, measurableSet_singleton 1, rfl⟩
    · exact ⟨{1}ᶜ, (measurableSet_singleton 1).compl, rfl⟩
  rw [hpre, measureReal_def, hX.2.1.meas_iInter hmeasA, ENNReal.toReal_prod]
  have hprod : ∏ e : offDiagEdge V, μ.real (A e) =
      (p : ℝ) ^ Γ.edgeSet.ncard *
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - Γ.edgeSet.ncard) := by
    have hval : ∀ e : offDiagEdge V,
        μ.real (A e) = if e.1 ∈ Γ.edgeSet then (p : ℝ) else 1 - (p : ℝ) := fun e ↦ by
      dsimp only [A]
      split_ifs with he
      · exact (hX.2.2 e).1
      · exact measureReal_not_eq_one_of_isIIDBernoulliEdgeFamily hX e
    simp_rw [hval]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcard1 : #(Finset.univ.filter fun e : offDiagEdge V ↦ e.1 ∈ Γ.edgeSet) =
        Γ.edgeSet.ncard := by
      have hfin : Γ.edgeSet.Finite := Set.toFinite Γ.edgeSet
      rw [Set.ncard_eq_toFinset_card Γ.edgeSet hfin]
      refine Finset.card_bij (fun e _ ↦ e.1)
        (fun e he ↦ (Set.Finite.mem_toFinset hfin).mpr (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
      have heΓ : e ∈ Γ.edgeSet := (Set.Finite.mem_toFinset hfin).mp he
      exact ⟨⟨e, Γ.not_isDiag_of_mem_edgeSet heΓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heΓ⟩,
        rfl⟩
    have hcard2 : #(Finset.univ.filter fun e : offDiagEdge V ↦ e.1 ∉ Γ.edgeSet) =
        (Fintype.card V).choose 2 - Γ.edgeSet.ncard := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (offDiagEdge V))) (p := fun e : offDiagEdge V ↦ e.1 ∈ Γ.edgeSet)
      rw [Finset.card_univ, card_offDiagEdge, hcard1] at hadd
      omega
    rw [hcard1, hcard2]
  simpa [measureReal_def] using hprod

/-- The canonical `{0, 1}`-valued off-diagonal edge-indicator family on `SimpleGraph V`, sending
`e : offDiagEdge V` and `H : SimpleGraph V` to `1` if `e.1 ∈ H.edgeSet` and `0` otherwise. -/
noncomputable def canonicalEdgeIndicators (V : Type*) :
    offDiagEdge V → SimpleGraph V → ℝ :=
  fun e H ↦ ({H' : SimpleGraph V | e.1 ∈ H'.edgeSet}).indicator (1 : SimpleGraph V → ℝ) H

/-- Definitional unfolding of `Papers.arxiv_2103_00770.canonicalEdgeIndicators`. -/
theorem canonicalEdgeIndicators_def (V : Type*) :
    canonicalEdgeIndicators V =
      fun (e : offDiagEdge V) (H : SimpleGraph V) ↦
        ({H' : SimpleGraph V | e.1 ∈ H'.edgeSet}).indicator (1 : SimpleGraph V → ℝ) H :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2103_00770.canonicalEdgeIndicators` under decidability
of edge membership. -/
@[simp]
theorem canonicalEdgeIndicators_apply {V : Type*} (e : offDiagEdge V) (H : SimpleGraph V)
    [Decidable (e.1 ∈ H.edgeSet)] :
    canonicalEdgeIndicators V e H = if e.1 ∈ H.edgeSet then 1 else 0 := by
  rw [canonicalEdgeIndicators_def]
  by_cases he : e.1 ∈ H.edgeSet <;> simp [he]

/-- Reconstructing a graph from its `canonicalEdgeIndicators` recovers the graph identically. -/
@[simp, grind =]
theorem fromEdgeIndicators_canonicalEdgeIndicators {V : Type*} (H : SimpleGraph V) :
    fromEdgeIndicators (canonicalEdgeIndicators V) H = H := by
  classical
  ext u v
  rw [fromEdgeIndicators_adj]
  refine ⟨fun ⟨huv, h1⟩ ↦ by_contra fun hnot ↦ ?_, fun hadj ↦ ⟨hadj.ne, ?_⟩⟩
  · let e₀ : offDiagEdge V := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
    change canonicalEdgeIndicators V e₀ H = 1 at h1
    simp [show e₀.1 ∉ H.edgeSet from fun hm ↦ hnot (H.mem_edgeSet.mp hm)] at h1
  · let e₀ : offDiagEdge V := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hadj.ne⟩
    change canonicalEdgeIndicators V e₀ H = 1
    simp [show e₀.1 ∈ H.edgeSet from H.mem_edgeSet.mpr hadj]

/-- On any countable vertex type `V`, `canonicalEdgeIndicators V` is an i.i.d. `{0, 1}`
Bernoulli(`p`) edge-indicator family on `SimpleGraph V` equipped with `G(V, p)`. -/
theorem isIIDBernoulliEdgeFamily_binomialRandom (V : Type*) [Countable V] (p : unitInterval) :
    IsIIDBernoulliEdgeFamily G(V, p) p (canonicalEdgeIndicators V) := by
  have hmeas_edge : ∀ e : offDiagEdge V,
      MeasurableSet {H : SimpleGraph V | e.1 ∈ H.edgeSet} := by
    rintro ⟨e, _⟩
    induction e using Sym2.ind with | _ u v =>
    have hpre : {H : SimpleGraph V | s(u, v) ∈ H.edgeSet} =
        (fun H : SimpleGraph V ↦ H.Adj u v) ⁻¹' {True} := by ext H; simp [mem_edgeSet]
    rw [hpre]
    exact (measurable_iff_adj.mp measurable_id u v) (MeasurableSet.singleton True)
  have hm : ∀ e : offDiagEdge V, Measurable (canonicalEdgeIndicators V e) := fun e ↦
    measurable_const.indicator (hmeas_edge e)
  have hind : ProbabilityTheory.iIndepFun (canonicalEdgeIndicators V) G(V, p) := by
    let P : Sym2 V → Measure Prop := fun e ↦ Ber(¬ e.IsDiag, False, p)
    let ind : Prop → ℝ := fun b ↦ ({True} : Set Prop).indicator (fun _ ↦ (1 : ℝ)) b
    have hm_ind : Measurable ind := measurable_const.indicator .of_discrete
    have hiid_pi : ProbabilityTheory.iIndepFun
        (fun (e : offDiagEdge V) (q : Sym2 V → Prop) ↦ ind (q e.1)) (Measure.infinitePi P) := by
      have hi := TauCeti.Probability.iIndepFun_eval_infinitePi P
      have hsub := hi.precomp (g := (Subtype.val : offDiagEdge V → Sym2 V)) Subtype.val_injective
      exact hsub.comp (fun _ ↦ ind) (fun _ ↦ hm_ind)
    have hmap_G : G(V, p) =
        (Measure.infinitePi P).map (fromEdgeSet ∘ fun q : Sym2 V → Prop ↦ {e | q e}) := by
      rw [binomialRandom_eq_map, setBernoulli_eq_map,
        Measure.map_map measurable_fromEdgeSet measurable_setOfPred]
      rfl
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hm_push : Measurable (fromEdgeSet ∘ fun q : Sym2 V → Prop ↦ {e | q e}) :=
      measurable_fromEdgeSet.comp measurable_setOfPred
    have hcomp : ∀ e : offDiagEdge V,
        canonicalEdgeIndicators V e ∘ (fromEdgeSet ∘ fun q : Sym2 V → Prop ↦ {a | q a}) =
          fun q ↦ ind (q e.1) := fun ⟨e, he⟩ ↦ by
      ext q
      induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      by_cases hq : q s(u, v) <;> simp [canonicalEdgeIndicators_def, ind, huv, hq]
    have hm_inter : MeasurableSet (⋂ e ∈ S, canonicalEdgeIndicators V e ⁻¹' sets e) :=
      S.measurableSet_biInter fun e he ↦ hm e (hsets e he)
    rw [hmap_G, Measure.map_apply hm_push hm_inter]
    have hlhs : (fromEdgeSet ∘ fun q : Sym2 V → Prop ↦ {a | q a}) ⁻¹'
          (⋂ e ∈ S, canonicalEdgeIndicators V e ⁻¹' sets e) =
        ⋂ e ∈ S, (fun q : Sym2 V → Prop ↦ ind (q e.1)) ⁻¹' sets e := by
      ext q
      simp only [Set.mem_preimage, Set.mem_iInter]
      refine forall₂_congr fun e _ ↦ ?_
      simpa [Function.comp_apply] using congrArg (· ∈ sets e) (congrFun (hcomp e) q)
    rw [hlhs,
      (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hiid_pi) S hsets]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [Measure.map_apply hm_push (hm e (hsets e he)), ← Set.preimage_comp, hcomp e]
  have hprob : ∀ e : offDiagEdge V,
      (G(V, p)).real {H | canonicalEdgeIndicators V e H = 1} = (p : ℝ) ∧
        (G(V, p)).real {H | canonicalEdgeIndicators V e H = 0} = 1 - (p : ℝ) := fun e ↦ by
    have hdisj : ({e.1} : Set (Sym2 V)) \ Sym2.diagSet = {e.1} := by
      ext x; simp +contextual [e.2]
    have h1_set : {H : SimpleGraph V | canonicalEdgeIndicators V e H = 1} =
        {H : SimpleGraph V | fromEdgeSet {e.1} ≤ H} := by
      classical ext H; simp [fromEdgeSet_le, hdisj]
    have hfin : (fromEdgeSet ({e.1} : Set (Sym2 V))).edgeSet.Finite := by
      rw [edgeSet_fromEdgeSet, hdisj]; exact Set.finite_singleton e.1
    have hp1 : (G(V, p)).real {H | canonicalEdgeIndicators V e H = 1} = (p : ℝ) := by
      rw [h1_set, binomialRandom_real_le p hfin, edgeSet_fromEdgeSet, hdisj, Set.ncard_singleton,
        pow_one]
    have hm1 : MeasurableSet (canonicalEdgeIndicators V e ⁻¹' ({1} : Set ℝ)) :=
      (hm e) (measurableSet_singleton 1)
    have h0_set : {H : SimpleGraph V | canonicalEdgeIndicators V e H = 0} =
        (canonicalEdgeIndicators V e ⁻¹' ({1} : Set ℝ))ᶜ := by
      classical ext H; by_cases heH : e.1 ∈ H.edgeSet <;> simp [heH]
    have hp0 : (G(V, p)).real {H | canonicalEdgeIndicators V e H = 0} = 1 - (p : ℝ) := by
      rw [h0_set, probReal_compl_eq_one_sub hm1]
      exact congrArg (1 - ·) hp1
    exact ⟨hp1, hp0⟩
  exact ⟨hm, hind, hprob⟩

end EdgeIndicators

/-! ### 2. Asymptotic exponential helper estimates -/

section AsymptoticHelpers

private lemma eventually_log_ge (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ Real.log (n : ℝ) :=
  (tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) C

private lemma one_sub_pow_le_exp_neg {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(x * (m : ℝ))) := by
  calc
    (1 - x) ^ m ≤ (Real.exp (-x)) ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) m
    _ = Real.exp (-(x * (m : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma choose_le_pow (n r : ℕ) : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
  have hnat : n.choose r ≤ n ^ r := by
    calc
      n.choose r ≤ n.choose r * r.factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
      _ = n.descFactorial r := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ n ^ r := Nat.descFactorial_le_pow n r
  exact_mod_cast hnat

private lemma nat_pow_eq_exp_mul_log {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    (n : ℝ) ^ k = (Real.exp (Real.log (n : ℝ))) ^ k := by rw [Real.exp_log hn_pos]
    _ = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ _).symm

private lemma probReal_ge_one_sub_of_compl_le {V : Type*} [Finite V] {p : unitInterval}
    {E : Set (SimpleGraph V)} {δ : ℝ} (hcompl : (G(V, p)).real Eᶜ ≤ δ) :
    1 - δ ≤ (G(V, p)).real E := by
  linarith [probReal_compl_eq_one_sub (μ := G(V, p)) (Set.toFinite E).measurableSet]

private lemma inter_compl_prob_ge_of_symm_bound {E : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    {f g : ℕ → ℝ}
    (hE : ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      f n ≤ (p : ℝ) → (p : ℝ) ≤ 1 - f n → 1 - g n ≤ (G(Fin n, p)).real (E n)) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      f n ≤ (p : ℝ) → (p : ℝ) ≤ 1 - f n →
      1 - 2 * g n ≤ (G(Fin n, p)).real (E n ∩ (Compl.compl ⁻¹' E n)) := by
  obtain ⟨n₀, hn₀⟩ := hE
  refine ⟨n₀, fun n hn p hplo hphi ↦ probReal_ge_one_sub_of_compl_le ?_⟩
  have h1 : 1 - g n ≤ (G(Fin n, p)).real (E n) := hn₀ hn p hplo hphi
  have h2_sym := hn₀ hn (σ p) (by rw [unitInterval.coe_symm_eq]; linarith)
    (by rw [unitInterval.coe_symm_eq]; linarith)
  have h2 : 1 - g n ≤ (G(Fin n, p)).real (Compl.compl ⁻¹' E n) := by
    rwa [← map_compl_binomialRandom (Fin n) p, map_measureReal_apply
      SimpleGraph.measurable_compl (Set.toFinite (E n)).measurableSet] at h2_sym
  calc
    (G(Fin n, p)).real (E n ∩ (Compl.compl ⁻¹' E n))ᶜ
      ≤ (G(Fin n, p)).real (E n)ᶜ + (G(Fin n, p)).real (Compl.compl ⁻¹' E n)ᶜ := by
        rw [Set.compl_inter]; exact measureReal_union_le _ _
    _ = (1 - (G(Fin n, p)).real (E n)) + (1 - (G(Fin n, p)).real (Compl.compl ⁻¹' E n)) := by
        rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
          probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    _ ≤ 2 * g n := by linarith

end AsymptoticHelpers

/-! ### 3. Connectedness high-probability bound -/

section Connectedness

private def cutGraph {V : Type*} (S : Finset V) : SimpleGraph V :=
  fromEdgeSet {e : Sym2 V | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)}

private lemma edgeSet_cutGraph_ncard {V : Type*} [Fintype V] (S : Finset V) :
    (cutGraph S).edgeSet.ncard = #S * (Fintype.card V - #S) := by
  classical
  let F : Finset (Sym2 V) := (S ×ˢ Sᶜ).image Sym2.mk.uncurry
  have hdisj : Disjoint (F : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e he hdiag
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    rw [Finset.mem_product, Finset.mem_compl] at huv
    exact huv.2 ((Sym2.mk_isDiag_iff.mp hdiag) ▸ huv.1)
  have hset : {e : Sym2 V | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)} = (F : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, Finset.mem_image, Finset.mem_product,
      Finset.mem_compl, Prod.exists, Function.uncurry_apply_pair]
    exact ⟨fun ⟨u, hu, v, hv, he⟩ ↦ ⟨u, v, ⟨hu, hv⟩, he.symm⟩,
      fun ⟨u, v, ⟨hu, hv⟩, he⟩ ↦ ⟨u, hu, v, hv, he.symm⟩⟩
  have hinj : Set.InjOn Sym2.mk.uncurry ((S ×ˢ Sᶜ : Finset (V × V)) : Set (V × V)) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_compl] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (h₁.2 h₂.1).elim
  rw [cutGraph, hset, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_coe_finset,
    Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_compl]

private lemma exists_cut_of_not_connected {n : ℕ} (hn : 2 ≤ n) {H : SimpleGraph (Fin n)}
    (hH : ¬ H.Connected) :
    ∃ S : Finset (Fin n), 1 ≤ #S ∧ #S ≤ n / 2 ∧ Disjoint (cutGraph S).edgeSet H.edgeSet := by
  classical
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hnot_pre : ¬ H.Preconnected := fun hpre ↦ hH ⟨hpre⟩
  unfold Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u, v, huv⟩ := hnot_pre
  let C : Finset (Fin n) := Finset.univ.filter (H.Reachable u)
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.rfl⟩
  have hvC : v ∉ C := fun hv ↦ huv (Finset.mem_filter.mp hv).2
  have hC_pos : 1 ≤ #C := Finset.card_pos.mpr ⟨u, huC⟩
  have hC_lt : #C < n := by
    calc
      #C < #(Finset.univ : Finset (Fin n)) :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ C, fun hEq ↦ hvC (hEq ▸ Finset.mem_univ v)⟩)
      _ = n := Fintype.card_fin n
  have hno_cross : ∀ x ∈ C, ∀ y ∉ C, ¬ H.Adj x y := fun x hx y hy hadj ↦
    hy (Finset.mem_filter.mpr
      ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.trans hadj.reachable⟩)
  by_cases hle : #C ≤ n / 2
  · refine ⟨C, hC_pos, hle, Set.disjoint_left.mpr fun e he_cut heH ↦ ?_⟩
    rw [cutGraph, edgeSet_fromEdgeSet] at he_cut
    obtain ⟨⟨x, hx, y, hy, rfl⟩, _⟩ := he_cut
    exact hno_cross x hx y hy (H.mem_edgeSet.mp heH)
  · refine ⟨Cᶜ, ?_, ?_, Set.disjoint_left.mpr fun e he_cut heH ↦ ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin]; omega
    · rw [Finset.card_compl, Fintype.card_fin]; omega
    · rw [cutGraph, edgeSet_fromEdgeSet] at he_cut
      obtain ⟨⟨x, hx, y, hy, rfl⟩, _⟩ := he_cut
      rw [Finset.mem_compl] at hx hy
      push Not at hy
      exact hno_cross y hy x hx (H.mem_edgeSet.mp heH).symm

/-- High-probability connectedness estimate for `G(Fin n, p)`: for all sufficiently large `n` and
every edge probability `p` satisfying `(log n)^2 / n ≤ p ≤ 1 - (log n)^2 / n`, the random graph
`G(Fin n, p)` is connected with probability at least `1 - exp (-(log n)^2 / 8)`. -/
theorem connectedEvent_prob_ge :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / (n : ℝ) →
      1 - Real.exp (-(Real.log (n : ℝ)) ^ 2 / 8) ≤
        (G(Fin n, p)).real (connectedEvent (Fin n)) := by
  have hev := (eventually_log_ge 16).and (eventually_ge_atTop (4 : ℕ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨n₀, fun n hn p hplo _ ↦ ?_⟩
  obtain ⟨hlog16, hn4⟩ := hn₀ n hn
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  let cuts : Finset (Finset (Fin n)) :=
    (Finset.Icc 1 (n / 2)).biUnion fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r
  let bad : Finset (Fin n) → Set (SimpleGraph (Fin n)) :=
    fun S ↦ {H : SimpleGraph (Fin n) | Disjoint (cutGraph S) H}
  have hsub : (connectedEvent (Fin n))ᶜ ⊆ ⋃ S ∈ cuts, bad S := by
    intro H hH
    rw [Set.mem_compl_iff, mem_connectedEvent_iff] at hH
    obtain ⟨S, hS1, hS2, hdisj⟩ := exists_cut_of_not_connected (by omega) hH
    have hmem : S ∈ cuts := Finset.mem_biUnion.mpr
      ⟨#S, Finset.mem_Icc.mpr ⟨hS1, hS2⟩, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩⟩
    exact Set.mem_biUnion hmem (disjoint_edgeSet.mp hdisj)
  have hbad_prob : ∀ r ∈ Finset.Icc 1 (n / 2),
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (G(Fin n, p)).real (bad S) ≤ Real.exp (-(r : ℝ) * (Real.log (n : ℝ)) ^ 2 / 2) := by
    intro r hr S hS
    obtain ⟨_, hr2⟩ := Finset.mem_Icc.mp hr
    rw [binomialRandom_real_disjoint p (Set.toFinite _), edgeSet_cutGraph_ncard, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hS).2]
    refine (one_sub_pow_le_exp_neg p.2.2 (r * (n - r))).trans (Real.exp_le_exp.mpr ?_)
    have hrn : ((n : ℝ) / 2) ≤ ((n - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ n)]
      have hr2r : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ n)
      linarith
    have hnp : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) * (p : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hplo hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at hm
      linarith
    have hp_prod : (r : ℝ) * (Real.log (n : ℝ)) ^ 2 / 2 ≤
        (p : ℝ) * ((r * (n - r) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have h1 := mul_le_mul_of_nonneg_left hrn (mul_nonneg p.2.1 (Nat.cast_nonneg r))
      have h2 := mul_le_mul_of_nonneg_left hnp (Nat.cast_nonneg r)
      linarith
    linarith
  have hpw_disj : (Finset.Icc 1 (n / 2) : Set ℕ).PairwiseDisjoint
      (fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  have hterm_r : ∀ r ∈ Finset.Icc 1 (n / 2),
      (n.choose r : ℝ) * Real.exp (-(r : ℝ) * (Real.log (n : ℝ)) ^ 2 / 2) ≤
        Real.exp (-(Real.log (n : ℝ)) ^ 2 / 4) := by
    intro r hr
    have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    calc
      (n.choose r : ℝ) * Real.exp (-(r : ℝ) * (Real.log (n : ℝ)) ^ 2 / 2)
        ≤ (n : ℝ) ^ r * Real.exp (-(r : ℝ) * (Real.log (n : ℝ)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (choose_le_pow n r) (Real.exp_nonneg _)
      _ = Real.exp ((r : ℝ) * Real.log (n : ℝ) - (r : ℝ) * (Real.log (n : ℝ)) ^ 2 / 2) := by
          rw [nat_pow_eq_exp_mul_log hn0 r, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2 / 4) := by
          apply Real.exp_le_exp.mpr
          set L := Real.log (n : ℝ)
          have h1 : (r : ℝ) * L * (1 - L / 2) ≤ (r : ℝ) * L * (-L / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h3 : (1 : ℝ) * (L ^ 2 / 4) ≤ (r : ℝ) * (L ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hr1r (by positivity)
          linarith [show (r : ℝ) * L - (r : ℝ) * L ^ 2 / 2 = (r : ℝ) * L * (1 - L / 2) by ring,
            show (r : ℝ) * L * (-L / 4) = -(r : ℝ) * (L ^ 2 / 4) by ring]
  have hcompl_le : (G(Fin n, p)).real (connectedEvent (Fin n))ᶜ ≤
      Real.exp (-(Real.log (n : ℝ)) ^ 2 / 8) := by
    calc
      (G(Fin n, p)).real (connectedEvent (Fin n))ᶜ
        ≤ (G(Fin n, p)).real (⋃ S ∈ cuts, bad S) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ S ∈ cuts, (G(Fin n, p)).real (bad S) := measureReal_biUnion_finset_le _ _
      _ = ∑ r ∈ Finset.Icc 1 (n / 2),
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (G(Fin n, p)).real (bad S) :=
          Finset.sum_biUnion hpw_disj
      _ ≤ ∑ r ∈ Finset.Icc 1 (n / 2),
            ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              Real.exp (-(r : ℝ) * (Real.log (n : ℝ)) ^ 2 / 2) :=
          Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum (hbad_prob r hr)
      _ = ∑ r ∈ Finset.Icc 1 (n / 2),
            (n.choose r : ℝ) * Real.exp (-(r : ℝ) * (Real.log (n : ℝ)) ^ 2 / 2) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      _ ≤ ∑ _r ∈ Finset.Icc 1 (n / 2), Real.exp (-(Real.log (n : ℝ)) ^ 2 / 4) :=
          Finset.sum_le_sum hterm_r
      _ = (#(Finset.Icc 1 (n / 2)) : ℝ) * Real.exp (-(Real.log (n : ℝ)) ^ 2 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 1 * Real.exp (-(Real.log (n : ℝ)) ^ 2 / 4) := by
          rw [pow_one]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : n / 2 + 1 - 1 ≤ n)
      _ = Real.exp ((1 : ℝ) * Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ 2 / 4) := by
          rw [nat_pow_eq_exp_mul_log hn0 1, Nat.cast_one, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2 / 8) := Real.exp_le_exp.mpr (by nlinarith)
  exact probReal_ge_one_sub_of_compl_le hcompl_le

end Connectedness

/-! ### 4. Common-neighbor and two-common-neighbors high-probability bounds -/

section CommonNeighbors

private def wedgeAvoidEvent {V : Type*} (u v : V) (R : Finset V) : Set (SimpleGraph V) :=
  {H : SimpleGraph V | ∀ z ∈ R, ¬ (H.Adj u z ∧ H.Adj v z)}

private def wedgeStarGraph {V : Type*} [DecidableEq V] (u : V) (A : Finset V) : SimpleGraph V :=
  fromEdgeSet ((A.image fun z ↦ s(u, z) : Finset (Sym2 V)) : Set (Sym2 V))

private def wedgeNegGraph {V : Type*} [DecidableEq V] (u v : V) (R A : Finset V) : SimpleGraph V :=
  fromEdgeSet
    ((((R \ A).image fun z ↦ s(u, z)) ∪ (A.image fun z ↦ s(v, z)) : Finset (Sym2 V)) :
      Set (Sym2 V))

private lemma wedgeStarGraph_injCard {V : Type*} [DecidableEq V] {u : V} {A : Finset V}
    (huA : u ∉ A) : #((A.image fun z ↦ s(u, z) : Finset (Sym2 V))) = #A :=
  Finset.card_image_of_injOn fun z₁ hz₁ _ _ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, (huA hz₁).elim]

private lemma wedgeStarGraph_edgeSet {V : Type*} [DecidableEq V] {u : V} {A : Finset V}
    (huA : u ∉ A) :
    (wedgeStarGraph u A).edgeSet = ((A.image fun z ↦ s(u, z) : Finset (Sym2 V)) : Set (Sym2 V)) ∧
      (wedgeStarGraph u A).edgeSet.ncard = #A := by
  have hd : Disjoint ((A.image fun z ↦ s(u, z) : Finset (Sym2 V)) : Set (Sym2 V))
      Sym2.diagSet := Set.disjoint_left.mpr fun e he hdiag ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact huA ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hz)
  have hedge : (wedgeStarGraph u A).edgeSet =
      ((A.image fun z ↦ s(u, z) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [wedgeStarGraph, edgeSet_fromEdgeSet, hd.sdiff_eq_left]
  exact ⟨hedge, by rw [hedge, Set.ncard_coe_finset, wedgeStarGraph_injCard huA]⟩

private lemma wedgeNegGraph_edgeSet {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v)
    {R A : Finset V} (hAR : A ⊆ R) (huR : u ∉ R) (hvR : v ∉ R) :
    (wedgeNegGraph u v R A).edgeSet =
      ((((R \ A).image fun z ↦ s(u, z)) ∪ (A.image fun z ↦ s(v, z)) : Finset (Sym2 V)) :
        Set (Sym2 V)) ∧
      (wedgeNegGraph u v R A).edgeSet.ncard = #R - #A + #A := by
  have hd : Disjoint
      ((((R \ A).image fun z ↦ s(u, z)) ∪ (A.image fun z ↦ s(v, z)) : Finset (Sym2 V)) :
        Set (Sym2 V)) Sym2.diagSet := Set.disjoint_left.mpr fun e he hdiag ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with he1 | he2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he1
      exact huR ((Sym2.mk_isDiag_iff.mp hdiag) ▸ (Finset.mem_sdiff.mp hz).1)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he2
      exact hvR ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hAR hz)
  have hedge : (wedgeNegGraph u v R A).edgeSet =
      ((((R \ A).image fun z ↦ s(u, z)) ∪ (A.image fun z ↦ s(v, z)) : Finset (Sym2 V)) :
        Set (Sym2 V)) := by rw [wedgeNegGraph, edgeSet_fromEdgeSet, hd.sdiff_eq_left]
  refine ⟨hedge, ?_⟩
  rw [hedge, Set.ncard_coe_finset, Finset.card_union_of_disjoint]
  · rw [wedgeStarGraph_injCard (fun h ↦ huR (Finset.mem_sdiff.mp h).1),
      wedgeStarGraph_injCard (fun h ↦ hvR (hAR h)), Finset.card_sdiff, Finset.inter_eq_left.mpr hAR]
  · refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp he2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    exacts [huv rfl, hvR (Finset.mem_sdiff.mp hz₁).1]

private lemma wedgeAvoid_prob_eq {V : Type*} [Finite V] (p : unitInterval)
    {u v : V} (huv : u ≠ v) {R : Finset V} (huR : u ∉ R) (hvR : v ∉ R) :
    (G(V, p)).real (wedgeAvoidEvent u v R) = (1 - (p : ℝ) ^ 2) ^ #R := by
  classical
  let cyl : Finset V → Set (SimpleGraph V) := fun A ↦
    {H : SimpleGraph V |
      wedgeStarGraph u A ≤ H ∧ Disjoint (wedgeNegGraph u v R A).edgeSet H.edgeSet}
  have hpart : wedgeAvoidEvent u v R = ⋃ A ∈ R.powerset, cyl A := by
    ext H
    simp only [wedgeAvoidEvent, cyl, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powerset]
    constructor
    · intro hH
      let A : Finset V := R.filter (H.Adj u)
      refine ⟨A, Finset.filter_subset _ _, ?_, Set.disjoint_left.mpr fun e he heH ↦ ?_⟩
      · rw [wedgeStarGraph, fromEdgeSet_le]
        intro e he
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he.1)
        exact H.mem_edgeSet.mpr (Finset.mem_filter.mp hz).2
      · rw [(wedgeNegGraph_edgeSet huv (Finset.filter_subset _ _) huR hvR).1] at he
        rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with he1 | he2
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he1
          obtain ⟨hzR, hzA⟩ := Finset.mem_sdiff.mp hz
          exact hzA (Finset.mem_filter.mpr ⟨hzR, H.mem_edgeSet.mp heH⟩)
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he2
          obtain ⟨hzR, huz⟩ := Finset.mem_filter.mp hz
          exact hH z hzR ⟨huz, H.mem_edgeSet.mp heH⟩
    · rintro ⟨A, hAR, _, hdisj⟩ z hzR ⟨huz, hvz⟩
      have hneg := (wedgeNegGraph_edgeSet huv hAR huR hvR).1
      by_cases hzA : z ∈ A
      · refine Set.disjoint_left.mp hdisj ?_ (H.mem_edgeSet.mpr hvz)
        rw [hneg]
        exact Finset.mem_coe.mpr (Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨z, hzA, rfl⟩)))
      · refine Set.disjoint_left.mp hdisj ?_ (H.mem_edgeSet.mpr huz)
        rw [hneg]
        exact Finset.mem_coe.mpr (Finset.mem_union.mpr
          (Or.inl (Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzR, hzA⟩, rfl⟩)))
  have hpw : (R.powerset : Set (Finset V)).PairwiseDisjoint cyl := by
    intro A₁ hA₁ A₂ hA₂ hne
    refine Set.disjoint_left.mpr fun H h₁ h₂ ↦ ?_
    have hsubA : ∀ {B C : Finset V}, B ⊆ R → C ⊆ R → H ∈ cyl B → H ∈ cyl C → B ⊆ C := by
      intro B C hBR hCR hB hC z hzB
      by_contra hzC
      have he_pos : s(u, z) ∈ H.edgeSet := by
        apply edgeSet_mono hB.1
        rw [(wedgeStarGraph_edgeSet (fun huB ↦ huR (hBR huB))).1]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hzB, rfl⟩)
      have he_neg : s(u, z) ∈ (wedgeNegGraph u v R C).edgeSet := by
        rw [(wedgeNegGraph_edgeSet huv hCR huR hvR).1]
        exact Finset.mem_coe.mpr (Finset.mem_union.mpr
          (Or.inl (Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hBR hzB, hzC⟩, rfl⟩)))
      exact Set.disjoint_left.mp hC.2 he_neg he_pos
    exact hne (Finset.Subset.antisymm
      (hsubA (Finset.mem_powerset.mp hA₁) (Finset.mem_powerset.mp hA₂) h₁ h₂)
      (hsubA (Finset.mem_powerset.mp hA₂) (Finset.mem_powerset.mp hA₁) h₂ h₁))
  have hcyl_prob : ∀ A ∈ R.powerset,
      (G(V, p)).real (cyl A) = (p : ℝ) ^ #A * (1 - (p : ℝ)) ^ (#R - #A + #A) := by
    intro A hA
    have hAR : A ⊆ R := Finset.mem_powerset.mp hA
    have hpos := wedgeStarGraph_edgeSet (fun huA ↦ huR (hAR huA))
    have hneg := wedgeNegGraph_edgeSet huv hAR huR hvR
    have hdisj_pn : Disjoint (wedgeStarGraph u A).edgeSet (wedgeNegGraph u v R A).edgeSet := by
      rw [hpos.1, hneg.1, Set.disjoint_left]
      intro e he1 he2
      obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he1)
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he2) with he2u | he2v
      · obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp he2u
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Finset.mem_sdiff.mp hz₂).2 hz₁
        · exact huR (hAR hz₁)
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp he2v
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact huv rfl
        · exact hvR (hAR hz₁)
    rw [binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _) hdisj_pn,
      hpos.2, hneg.2]
  have hsum_powerset : ∑ A ∈ R.powerset, (p : ℝ) ^ #A * (1 - (p : ℝ)) ^ (#R - #A + #A) =
      (1 - (p : ℝ) ^ 2) ^ #R := by
    have hsplit : R.powerset = (Finset.range (#R + 1)).biUnion (fun k ↦ R.powersetCard k) := by
      ext A
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun h ↦ ⟨#A, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩,
        fun ⟨_, _, h, _⟩ ↦ h⟩
    have hpw_k : (Finset.range (#R + 1) : Set ℕ).PairwiseDisjoint (fun k ↦ R.powersetCard k) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
    have hbinom := add_pow ((p : ℝ) * (1 - (p : ℝ))) (1 - (p : ℝ)) #R
    rw [show (p : ℝ) * (1 - (p : ℝ)) + (1 - (p : ℝ)) = 1 - (p : ℝ) ^ 2 by ring] at hbinom
    rw [hsplit, Finset.sum_biUnion hpw_k, hbinom]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ∑ A ∈ R.powersetCard k, (p : ℝ) ^ #A * (1 - (p : ℝ)) ^ (#R - #A + #A) =
        ∑ _A ∈ R.powersetCard k, (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#R - k + k) :=
      Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hinner, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_pow,
      pow_add (1 - (p : ℝ)) (#R - k) k]
    ring
  rw [hpart, measureReal_biUnion_finset hpw (fun _ _ ↦ (Set.toFinite _).measurableSet),
    Finset.sum_congr rfl hcyl_prob, hsum_powerset]

/-- High-probability two-common-neighbors estimate for `G(Fin n, p)`: for all sufficiently large `n`
and every edge probability `p` satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, every pair of
distinct vertices in `G(Fin n, p)` shares at least two common neighbors with probability at least
`1 - exp (-(log n)^2)`. -/
theorem twoCommonNeighborsEvent_prob_ge :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
        (G(Fin n, p)).real (twoCommonNeighborsEvent (Fin n)) := by
  have hev := (eventually_log_ge 4).and (eventually_ge_atTop (6 : ℕ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨n₀, fun n hn p hplo _ ↦ ?_⟩
  obtain ⟨hlog4, hn6⟩ := hn₀ n hn
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let triples : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
  let bad : (Fin n × Fin n × Fin n) → Set (SimpleGraph (Fin n)) :=
    fun t ↦ wedgeAvoidEvent t.1 t.2.1 (((Finset.univ.erase t.1).erase t.2.1).erase t.2.2)
  have hsub : (twoCommonNeighborsEvent (Fin n))ᶜ ⊆ ⋃ t ∈ triples, bad t := by
    classical
    intro H hH
    rw [Set.mem_compl_iff, mem_twoCommonNeighborsEvent_iff] at hH
    push Not at hH
    obtain ⟨u, v, huv, hlt2⟩ := hH
    let Z : Set (Fin n) := {z : Fin n | H.Adj u z ∧ H.Adj v z}
    have hZ_fin : Z.Finite := Set.toFinite Z
    have hcardZ : #hZ_fin.toFinset < 2 := by rwa [← Set.ncard_eq_toFinset_card Z hZ_fin]
    have hex_w : ∃ w ∈ (Finset.univ.erase u).erase v,
        ∀ z ∈ ((Finset.univ.erase u).erase v).erase w, z ∉ Z := by
      by_cases hZ0 : #hZ_fin.toFinset = 0
      · have hempty : hZ_fin.toFinset = ∅ := Finset.card_eq_zero.mp hZ0
        have hcard_uv : #((Finset.univ : Finset (Fin n)).erase u |>.erase v) = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #((Finset.univ.erase u).erase v))
        refine ⟨w, hw, fun z _ hzZ ↦ ?_⟩
        have hz_mem : z ∈ hZ_fin.toFinset := (Set.Finite.mem_toFinset hZ_fin).mpr hzZ
        rw [hempty] at hz_mem
        exact Finset.notMem_empty z hz_mem
      · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by omega : #hZ_fin.toFinset = 1)
        have hwZ : w ∈ Z :=
          (Set.Finite.mem_toFinset hZ_fin).mp (hw_eq ▸ Finset.mem_singleton_self w)
        have hw_uv : w ∈ (Finset.univ.erase u).erase v :=
          Finset.mem_erase.mpr
            ⟨hwZ.2.ne.symm, Finset.mem_erase.mpr ⟨hwZ.1.ne.symm, Finset.mem_univ w⟩⟩
        refine ⟨w, hw_uv, fun z hz hzZ ↦ ?_⟩
        have hz_mem : z ∈ hZ_fin.toFinset := (Set.Finite.mem_toFinset hZ_fin).mpr hzZ
        rw [hw_eq, Finset.mem_singleton] at hz_mem
        exact (Finset.mem_erase.mp hz).1 hz_mem
    obtain ⟨w, hw, havoid⟩ := hex_w
    have ht_mem : (u, v, w) ∈ triples := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, huv, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
        (Finset.mem_erase.mp hw).1⟩
    exact Set.mem_biUnion ht_mem havoid
  have hbad_prob : ∀ t ∈ triples,
      (G(Fin n, p)).real (bad t) ≤ Real.exp (-(p : ℝ) ^ 2 * ((n - 3 : ℕ) : ℝ)) := by
    rintro ⟨u, v, w⟩ ht
    obtain ⟨_, huv, hwu, hwv⟩ := Finset.mem_filter.mp ht
    let R : Finset (Fin n) := ((Finset.univ.erase u).erase v).erase w
    have hRcard : #R = n - 3 := by
      have hvw_mem : w ∈ (Finset.univ.erase u).erase v :=
        Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
      have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hvw_mem, Finset.card_erase_of_mem hv_mem,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    change (G(Fin n, p)).real (wedgeAvoidEvent u v R) ≤ _
    rw [wedgeAvoid_prob_eq p huv (by simp [R]) (by simp [R]), hRcard]
    exact (one_sub_pow_le_exp_neg (by nlinarith [p.2.1, p.2.2]) (n - 3)).trans_eq (by rw [neg_mul])
  have hp2_bound : (Real.log (n : ℝ)) ^ 4 / 2 ≤ (p : ℝ) ^ 2 * ((n - 3 : ℕ) : ℝ) := by
    have hpsqrt : (Real.log (n : ℝ)) ^ 2 ≤ (p : ℝ) * Real.sqrt (n : ℝ) :=
      (div_le_iff₀ hsqrt_pos).mp hplo
    have hp2n : (Real.log (n : ℝ)) ^ 4 ≤ (p : ℝ) ^ 2 * (n : ℝ) := by
      have hsq := pow_le_pow_left₀ (sq_nonneg _) hpsqrt 2
      rwa [← pow_mul, mul_pow, Real.sq_sqrt hn_pos.le] at hsq
    have hn3 : (n : ℝ) / 2 ≤ ((n - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ n)]
      have hn6r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      linarith
    linarith [mul_le_mul_of_nonneg_left hn3 (sq_nonneg (p : ℝ))]
  have hcard_triples : (#triples : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hnat : #triples ≤ n ^ 3 := by
      calc
        #triples ≤ #(Finset.univ : Finset (Fin n × Fin n × Fin n)) :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n * (n * n) := by simp
        _ = n ^ 3 := by ring
    exact_mod_cast hnat
  have hcompl_le : (G(Fin n, p)).real (twoCommonNeighborsEvent (Fin n))ᶜ ≤
      Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
    calc
      (G(Fin n, p)).real (twoCommonNeighborsEvent (Fin n))ᶜ
        ≤ (G(Fin n, p)).real (⋃ t ∈ triples, bad t) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ t ∈ triples, (G(Fin n, p)).real (bad t) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ triples, Real.exp (-(p : ℝ) ^ 2 * ((n - 3 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hbad_prob
      _ = (#triples : ℝ) * Real.exp (-(p : ℝ) ^ 2 * ((n - 3 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 3 * Real.exp (-(Real.log (n : ℝ)) ^ 4 / 2) :=
          mul_le_mul hcard_triples (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_nonneg _) (by positivity)
      _ = Real.exp ((3 : ℝ) * Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ 4 / 2) := by
          rw [nat_pow_eq_exp_mul_log hn0 3, Nat.cast_ofNat, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
          apply Real.exp_le_exp.mpr
          set L := Real.log (n : ℝ)
          nlinarith [show 16 ≤ L ^ 2 by nlinarith]
  exact probReal_ge_one_sub_of_compl_le hcompl_le

/-- High-probability common-neighbor estimate for `G(Fin n, p)`: for all sufficiently large `n` and
every edge probability `p` satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, every pair of
distinct vertices in `G(Fin n, p)` shares at least one common neighbor with probability at least
`1 - exp (-(log n)^2)`. -/
theorem commonNeighborEvent_prob_ge :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
        (G(Fin n, p)).real (commonNeighborEvent (Fin n)) := by
  obtain ⟨n₀, hn₀⟩ := twoCommonNeighborsEvent_prob_ge
  exact ⟨n₀, fun n hn p hplo hphi ↦ (hn₀ hn p hplo hphi).trans
    (measureReal_mono (twoCommonNeighborsEvent_subset_commonNeighborEvent (Fin n))
      (measure_ne_top _ _))⟩

/-- Simultaneous common-neighbor high-probability estimate for `G(Fin n, p)` and its complement:
for all sufficiently large `n` and every `p` with `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`,
both `H` and `Hᶜ` satisfy `commonNeighborEvent (Fin n)` with probability at least
`1 - 2 * exp (-(log n)^2)`. -/
theorem commonNeighborEvent_inter_compl_prob_ge :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
        (G(Fin n, p)).real
          (commonNeighborEvent (Fin n) ∩ (Compl.compl ⁻¹' commonNeighborEvent (Fin n))) :=
  inter_compl_prob_ge_of_symm_bound commonNeighborEvent_prob_ge

end CommonNeighbors

/-! ### 5. Clique-number high-probability bounds -/

section CliqueBound

private def cliqueGraph {V : Type*} (S : Finset V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

private lemma edgeSet_cliqueGraph_ncard {V : Type*} (S : Finset V) :
    (cliqueGraph S).edgeSet.ncard = (#S).choose 2 := by
  classical
  have heq : (cliqueGraph S).edgeSet =
      ((S.offDiag.image Sym2.mk.uncurry : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, cliqueGraph, Finset.mem_coe, Finset.mem_image,
      Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
    refine ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨ha, hb, hab⟩, ⟨hb, ha, hab.symm⟩]
  rw [heq, Set.ncard_coe_finset, Sym2.card_image_offDiag]

private lemma isClique_iff_cliqueGraph_le {V : Type*} {H : SimpleGraph V} {S : Finset V} :
    H.IsClique (S : Set V) ↔ cliqueGraph S ≤ H := by
  rw [isClique_iff]
  exact ⟨fun h u v huv ↦ h huv.1 huv.2.1 huv.2.2,
    fun h u hu v hv huv ↦ h ⟨hu, hv, huv⟩⟩

private lemma clique_exp_inner_bound {n : ℕ} (hn16 : 16 ≤ n) (hlog4 : 4 ≤ Real.log (n : ℝ)) :
    let B : ℝ := 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
    let t : ℕ := Nat.floor B + 1
    (t : ℝ) * Real.log (n : ℝ) -
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) * (t.choose 2 : ℝ) ≤
      -(Real.log (n : ℝ)) ^ 2 := by
  intro B t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  have hchoose2_real : (t.choose 2 : ℝ) = (t : ℝ) * ((t - 1 : ℕ) : ℝ) / 2 := by
    have h2 : 2 * t.choose 2 = t * (t - 1) := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self t).two_dvd
    have hcast : (2 : ℝ) * (t.choose 2 : ℝ) = (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  rw [hchoose2_real]
  have ht1_half : Real.sqrt (n : ℝ) * Real.log (n : ℝ) - 1 / 2 ≤ ((t - 1 : ℕ) : ℝ) / 2 := by
    have ht_sub : t - 1 = Nat.floor B := Nat.add_sub_cancel _ _
    rw [ht_sub]
    have hlt := Nat.lt_floor_add_one B
    dsimp only [B] at hlt
    linarith
  have hmul1 : ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) *
        (Real.sqrt (n : ℝ) * Real.log (n : ℝ) - 1 / 2) ≤
      ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) * (((t - 1 : ℕ) : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left ht1_half (by positivity)
  have hsimp : ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) *
      (Real.sqrt (n : ℝ) * Real.log (n : ℝ) - 1 / 2) =
      (Real.log (n : ℝ)) ^ 3 - (Real.log (n : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) := by
    field_simp [hsqrt_pos.ne']
  rw [hsimp] at hmul1
  have hfrac_le : (Real.log (n : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 / 8 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have hcoeff : 2 * Real.log (n : ℝ) ≤
      ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) * (((t - 1 : ℕ) : ℝ) / 2) := by
    set L := Real.log (n : ℝ)
    have hL2 : 4 * L ≤ L ^ 2 := by nlinarith
    have hL3 : 4 * L ^ 2 ≤ L ^ 3 := by nlinarith
    linarith
  have hmul_t := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg t)
  rw [show (t : ℝ) * (((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) * (((t - 1 : ℕ) : ℝ) / 2)) =
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) * ((t : ℝ) * ((t - 1 : ℕ) : ℝ) / 2) by ring]
    at hmul_t
  have ht_log : (Real.log (n : ℝ)) ^ 2 ≤ (t : ℝ) * Real.log (n : ℝ) := by
    have ht_ge_B : B ≤ (t : ℝ) := by dsimp only [t]; push_cast; exact (Nat.lt_floor_add_one B).le
    have hB_ge_log : Real.log (n : ℝ) ≤ B := by dsimp only [B]; nlinarith
    simpa only [sq] using mul_le_mul_of_nonneg_right (hB_ge_log.trans ht_ge_B) (by linarith)
  linarith

/-- High-probability clique-number estimate for `G(Fin n, p)`: for all sufficiently large `n` and
every edge probability `p` satisfying `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`, the maximum size
of a clique in `G(Fin n, p)` is at most `2 * √n * log n` with probability at least
`1 - exp (-(log n)^2)`. -/
theorem cliqueBoundEvent_prob_ge :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
        (G(Fin n, p)).real (cliqueBoundEvent (Fin n)) := by
  have hev := (eventually_log_ge 4).and (eventually_ge_atTop (16 : ℕ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨n₀, fun n hn p _ hphi ↦ ?_⟩
  obtain ⟨hlog4, hn16⟩ := hn₀ n hn
  have hn0 : 0 < n := by omega
  let B : ℝ := 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)
  have hB_nonneg : 0 ≤ B := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    positivity
  let t : ℕ := Nat.floor B + 1
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard t
  let bad : Finset (Fin n) → Set (SimpleGraph (Fin n)) :=
    fun S ↦ {H : SimpleGraph (Fin n) | cliqueGraph S ≤ H}
  have hsub : (cliqueBoundEvent (Fin n))ᶜ ⊆ ⋃ S ∈ K, bad S := by
    intro H hH
    rw [Set.mem_compl_iff, mem_cliqueBoundEvent_iff, Fintype.card_fin] at hH
    push Not at hH
    have ht_le : t ≤ H.cliqueNum := by
      have hfloor : Nat.floor B < H.cliqueNum := (Nat.floor_lt hB_nonneg).mpr hH
      omega
    obtain ⟨S₀, hS₀⟩ := H.exists_isNClique_cliqueNum
    obtain ⟨S, hSS₀, hScard⟩ := Finset.exists_subset_card_eq (hS₀.card_eq.symm ▸ ht_le)
    have hS_clique : H.IsClique (S : Set (Fin n)) :=
      hS₀.isClique.subset (Finset.coe_subset.mpr hSS₀)
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩)
      (isClique_iff_cliqueGraph_le.mp hS_clique)
  have hbad_prob : ∀ S ∈ K, (G(Fin n, p)).real (bad S) = (p : ℝ) ^ t.choose 2 := fun S hSK ↦ by
    rw [binomialRandom_real_le p (Set.toFinite _), edgeSet_cliqueGraph_ncard,
      (Finset.mem_powersetCard.mp hSK).2]
  have hp_pow_le : (p : ℝ) ^ t.choose 2 ≤
      Real.exp (-((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) * (t.choose 2 : ℝ))) := by
    have hp_le_exp : (p : ℝ) ≤ Real.exp (-((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)))]
    calc
      (p : ℝ) ^ t.choose 2
        ≤ (Real.exp (-((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)))) ^ t.choose 2 :=
          pow_le_pow_left₀ p.2.1 hp_le_exp _
      _ = Real.exp (-((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) * (t.choose 2 : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hcompl_le : (G(Fin n, p)).real (cliqueBoundEvent (Fin n))ᶜ ≤
      Real.exp (-(Real.log (n : ℝ)) ^ 2) := by
    calc
      (G(Fin n, p)).real (cliqueBoundEvent (Fin n))ᶜ
        ≤ (G(Fin n, p)).real (⋃ S ∈ K, bad S) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ S ∈ K, (G(Fin n, p)).real (bad S) := measureReal_biUnion_finset_le _ _
      _ = ∑ _S ∈ K, (p : ℝ) ^ t.choose 2 := Finset.sum_congr rfl hbad_prob
      _ = (n.choose t : ℝ) * (p : ℝ) ^ t.choose 2 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ t *
          Real.exp (-((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) * (t.choose 2 : ℝ))) :=
          mul_le_mul (choose_le_pow n t) hp_pow_le (pow_nonneg p.2.1 _) (by positivity)
      _ = Real.exp ((t : ℝ) * Real.log (n : ℝ) -
            (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) * (t.choose 2 : ℝ)) := by
          rw [nat_pow_eq_exp_mul_log hn0 t, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-(Real.log (n : ℝ)) ^ 2) :=
          Real.exp_le_exp.mpr (clique_exp_inner_bound hn16 hlog4)
  exact probReal_ge_one_sub_of_compl_le hcompl_le

/-- Simultaneous clique-number high-probability estimate for `G(Fin n, p)` and its complement:
for all sufficiently large `n` and every `p` with `(log n)^2 / √n ≤ p ≤ 1 - (log n)^2 / √n`,
both `H` and `Hᶜ` have maximum clique size at most `2 * √n * log n` with probability at least
`1 - 2 * exp (-(log n)^2)`. -/
theorem cliqueBoundEvent_inter_compl_prob_ge :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
      (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) →
      1 - 2 * Real.exp (-(Real.log (n : ℝ)) ^ 2) ≤
        (G(Fin n, p)).real
          (cliqueBoundEvent (Fin n) ∩ (Compl.compl ⁻¹' cliqueBoundEvent (Fin n))) :=
  inter_compl_prob_ge_of_symm_bound cliqueBoundEvent_prob_ge

end CliqueBound

end Papers.arxiv_2103_00770

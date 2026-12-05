module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Joona Karjalainen,
   Lasse Leskelä, "Normal and stable approximation to subgraph counts in superpositions of
   Bernoulli random graphs", arXiv:2107.02683, https://arxiv.org/abs/2107.02683, DOI:
   https://doi.org/10.1017/jpr.2023.48. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphVariance
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Superposition of Bernoulli Random Graphs: Model and Single-Layer Coupling

Model definitions, graph invariants (`copyConst`), single-layer Bernoulli random graph coupling,
conditional expectation formulas, coupled superposition space, and tail coupling bounds, stated
using canonical `SimpleGraph.IsDensityBalanced` from
`PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphVariance`.

## Main declarations

- `copyConst`, `copyConst_pos`, `copyConst_mul_card_aut`,
  `copyCount_top_eq_choose_mul_copyConst`, `card_le_ncard_edgeSet_of_isTwoConnected`
- `unitLebesgue`, `unitLebesgue_real_Iio`, `LayerSample`, `layerMeasure`, `bernoulliGraphAt`,
  `map_infinitePi_bernoulliGraphAt`, `integral_copyCount_binomialRandom_eq`,
  `singleCopyCount`, `condExpCopyCount`, `integral_singleCopyCount_eq_integral_condExpCopyCount`
- `SuperpositionSpace`, `superpositionMeasure`, `layerEmb`, `layerGraph`, `superpositionGraph`,
  `layerCopyCount`, `layerCondExpCopyCount`, `sumLayerCopyCount`, `sumCondExpCopyCount`,
  `truncatedLayerCopyCount`, `sumTruncatedLayerCopyCount`
- `measureReal_sumTruncatedLayerCopyCount_ne_le`,
  `tendsto_measureReal_sumTruncatedLayerCopyCount_ne_of_le`,
  `tendsto_measureReal_sumTruncatedLayerCopyCount_ne_of_isBigO`,
  `tendsto_measureReal_sumTruncatedLayerCopyCount_ne_of_div`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Sections 1.1–1.2
and Section 2.1.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Copy Constants and 2-Connectivity Bounds -/

section GraphInvariants

variable {W : Type*}

/-- The number `a_F` of distinct unlabeled copies of `F` in the complete graph on `W`. -/
@[expose]
noncomputable def copyConst [Fintype W] (F : SimpleGraph W) : ℕ :=
  (⊤ : SimpleGraph W).copyCount F

theorem copyConst_def [Fintype W] (F : SimpleGraph W) :
    copyConst F = (⊤ : SimpleGraph W).copyCount F :=
  rfl

/-- Every finite graph `F` has at least one copy in the complete graph on its vertex type. -/
theorem copyConst_pos [Fintype W] (F : SimpleGraph W) : 0 < copyConst F := by
  rw [copyConst_def, SimpleGraph.copyCount_pos]
  exact SimpleGraph.IsContained.of_le le_top

/-- Orbit-stabilizer identity `a_F * |Aut(F)| = v_F!`. -/
theorem copyConst_mul_card_aut [Fintype W] (F : SimpleGraph W) :
    copyConst F * Nat.card (F ≃g F) = (Fintype.card W).factorial := by
  rw [copyConst_def, SimpleGraph.copyCount_mul_card_aut,
    ← SimpleGraph.card_injective_hom_eq_labelledCopyCount,
    SimpleGraph.card_injective_hom_top, Nat.card_eq_fintype_card, Nat.descFactorial_self]

/-- Unlabeled copy count of `F` in the complete graph on `Fin x` in `ℕ`. -/
theorem copyCount_top_eq_choose_mul_copyConst_nat [Fintype W] (x : ℕ) (F : SimpleGraph W) :
    (⊤ : SimpleGraph (Fin x)).copyCount F = x.choose (Fintype.card W) * copyConst F := by
  have hfin : Finite (F ≃g F) :=
    Finite.of_injective (fun e : F ≃g F ↦ (e : W → W)) DFunLike.coe_injective
  have hpos : 0 < Nat.card (F ≃g F) := Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩, hfin⟩
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [SimpleGraph.copyCount_mul_card_aut, ← SimpleGraph.card_injective_hom_eq_labelledCopyCount,
    SimpleGraph.card_injective_hom_top, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, mul_assoc, copyConst_mul_card_aut, mul_comm (x.choose _),
    ← Nat.descFactorial_eq_factorial_mul_choose]

/-- Unlabeled copy count of `F` in the complete graph on `Fin x` in `ℝ`:
`a_F * C(x, v_F)`. -/
theorem copyCount_top_eq_choose_mul_copyConst [Fintype W] (x : ℕ) (F : SimpleGraph W) :
    ((⊤ : SimpleGraph (Fin x)).copyCount F : ℝ) =
      (x.choose (Fintype.card W) : ℝ) * (copyConst F : ℝ) := by
  exact_mod_cast copyCount_top_eq_choose_mul_copyConst_nat x F

/-- Every vertex of a `2`-vertex-connected finite simple graph has degree at least `2`. -/
theorem two_le_degree_of_isTwoConnected [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj]
    (hF : F.IsVertexConnected 2) (v : W) : 2 ≤ F.degree v := by
  have hcard : 3 ≤ Fintype.card W := by
    have := hF.add_one_le_natCard; rwa [Nat.card_eq_fintype_card] at this
  have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmin : 2 ≤ F.minDegree := by exact_mod_cast hF.isEdgeConnected.le_minDegree
  exact hmin.trans (F.minDegree_le_degree v)

/-- In a `2`-vertex-connected finite simple graph, `v_F ≤ e_F`. -/
theorem card_le_ncard_edgeSet_of_isTwoConnected [Fintype W] {F : SimpleGraph W}
    (hF : F.IsVertexConnected 2) : Fintype.card W ≤ F.edgeSet.ncard := by
  classical
  have hsum : 2 * Fintype.card W ≤ ∑ v : W, F.degree v := by
    calc 2 * Fintype.card W = ∑ _v : W, 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v : W, F.degree v := Finset.sum_le_sum fun v _ ↦ two_le_degree_of_isTwoConnected hF v
  rw [F.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, F.coe_edgeFinset] at hsum
  omega

/-- Every `2`-vertex-connected finite simple graph has at least `3` edges. -/
theorem three_le_ncard_edgeSet_of_isTwoConnected [Finite W] {F : SimpleGraph W}
    (hF : F.IsVertexConnected 2) : 3 ≤ F.edgeSet.ncard := by
  let _ : Fintype W := Fintype.ofFinite W
  have hcard : 3 ≤ Fintype.card W := by
    have := hF.add_one_le_natCard; rwa [Nat.card_eq_fintype_card] at this
  exact hcard.trans (card_le_ncard_edgeSet_of_isTwoConnected hF)

end GraphInvariants

/-! ### 2. Single-Layer Bernoulli Random Graph and Conditional Expectation -/

section SingleLayer

/-- Uniform probability measure on `[0, 1] ⊆ ℝ`. -/
@[expose]
noncomputable def unitLebesgue : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitLebesgue_def : unitLebesgue = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- `unitLebesgue` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitLebesgue : IsProbabilityMeasure unitLebesgue where
  measure_univ := by simp [unitLebesgue, Real.volume_Icc]

@[simp]
theorem unitLebesgue_Iio (q : unitInterval) :
    unitLebesgue (Set.Iio (q : ℝ)) = ENNReal.ofReal (q : ℝ) := by
  have hI : Set.Iio (q : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (q : ℝ) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨hxq, h0, _⟩ ↦ ⟨h0, hxq⟩, fun ⟨h0, hxq⟩ ↦ ⟨hxq, h0, hxq.le.trans q.2.2⟩⟩
  rw [unitLebesgue_def, Measure.restrict_apply measurableSet_Iio, hI, Real.volume_Ico, sub_zero]

@[simp]
theorem unitLebesgue_real_Iio (q : unitInterval) :
    unitLebesgue.real (Set.Iio (q : ℝ)) = (q : ℝ) := by
  rw [measureReal_def, unitLebesgue_Iio, ENNReal.toReal_ofReal q.2.1]

/-- Sample space of a single random community layer: base parameters in `Ω₀` paired with i.i.d.
uniform `[0, 1]` edge thresholds on `Sym2 ℕ`. -/
abbrev LayerSample (Ω₀ : Type*) := Ω₀ × (Sym2 ℕ → ℝ)

/-- Joint product probability measure `P₀ ⊗ unitLebesgue^{⊗ Sym2 ℕ}` on `LayerSample Ω₀`. -/
@[expose]
noncomputable def layerMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) :
    Measure (LayerSample Ω₀) :=
  P₀.prod (Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue)

theorem layerMeasure_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) :
    layerMeasure P₀ = P₀.prod (Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue) :=
  rfl

instance instIsProbabilityMeasureLayerMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] : IsProbabilityMeasure (layerMeasure P₀) := by
  rw [layerMeasure_def]; infer_instance

/-- Coupled Bernoulli random graph `G(x, q)` on `Fin x` realized from threshold family
`u : Sym2 ℕ → ℝ`. -/
@[expose]
def bernoulliGraphAt (x : ℕ) (q : unitInterval) (u : Sym2 ℕ → ℝ) : SimpleGraph (Fin x) where
  Adj a b := a ≠ b ∧ u s(a.val, b.val) < (q : ℝ)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem bernoulliGraphAt_adj (x : ℕ) (q : unitInterval) (u : Sym2 ℕ → ℝ) (a b : Fin x) :
    (bernoulliGraphAt x q u).Adj a b ↔ a ≠ b ∧ u s(a.val, b.val) < (q : ℝ) :=
  Iff.rfl

private lemma measurable_prop_lt_const {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (c : ℝ) : Measurable (fun a ↦ f a < c) :=
  measurable_to_prop (by
    have : (fun a ↦ f a < c) ⁻¹' {True} = {a | f a < c} := by ext; simp
    rw [this]; exact measurableSet_lt hf measurable_const)

@[fun_prop]
theorem measurable_bernoulliGraphAt (x : ℕ) (q : unitInterval) :
    Measurable (bernoulliGraphAt x q) := by
  rw [SimpleGraph.measurable_iff_adj]; intro a b
  exact Measurable.and measurable_const
    (measurable_prop_lt_const (fun u : Sym2 ℕ → ℝ ↦ u s(a.val, b.val))
      (measurable_pi_apply s(a.val, b.val)) (q : ℝ))

private lemma map_unitLebesgue_lt {x : ℕ} (e : Sym2 (Fin x)) (q : unitInterval) :
    unitLebesgue.map (fun r : ℝ ↦ (¬ e.IsDiag ∧ r < (q : ℝ) : Prop)) =
      Ber(e ∈ Sym2.diagSetᶜ, False, q) := by
  have hm : Measurable (fun r : ℝ ↦ (¬ e.IsDiag ∧ r < (q : ℝ) : Prop)) :=
    Measurable.and measurable_const (measurable_prop_lt_const id measurable_id (q : ℝ))
  have hdiag_mem : e ∈ Sym2.diagSetᶜ ↔ ¬ e.IsDiag := by simp [Sym2.mem_diagSet]
  rw [hdiag_mem]
  by_cases hdiag : e.IsDiag
  · have hconst : (fun r : ℝ ↦ (¬ e.IsDiag ∧ r < (q : ℝ) : Prop)) = fun _ ↦ False := by
      ext r; simp [hdiag]
    rw [hconst, Measure.map_const, measure_univ, one_smul]; simp [hdiag]
  · have hfun : (fun r : ℝ ↦ (¬ e.IsDiag ∧ r < (q : ℝ) : Prop)) = fun r ↦ r < (q : ℝ) := by
      ext r; simp [hdiag]
    have hm' : Measurable (fun r : ℝ ↦ r < (q : ℝ)) :=
      measurable_prop_lt_const id measurable_id (q : ℝ)
    rw [hfun, eq_true hdiag]
    refine eq_bernoulliMeasure ?_ ?_ ?_ ?_ <;> intro s hs hT hF <;> rw [Measure.map_apply hm' hs]
    · have : (fun r : ℝ ↦ r < (q : ℝ)) ⁻¹' s = Set.univ := by
        ext r; by_cases hr : r < (q : ℝ) <;> simp [hr, hT, hF]
      rw [this, measure_univ]
    · have : (fun r : ℝ ↦ r < (q : ℝ)) ⁻¹' s = Set.Iio (q : ℝ) := by
        ext r; by_cases hr : r < (q : ℝ) <;> simp [hr, hT, hF]
      rw [this, unitLebesgue_Iio]; exact ENNReal.ofReal_eq_coe_nnreal q.2.1
    · have : (fun r : ℝ ↦ r < (q : ℝ)) ⁻¹' s = (Set.Iio (q : ℝ))ᶜ := by
        ext r; by_cases hr : r < (q : ℝ) <;> simp [hr, hT, hF, le_of_not_gt]
      rw [this, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ,
        unitLebesgue_Iio, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 q.2.1,
        ← unitInterval.coe_symm_eq]
      exact ENNReal.ofReal_eq_coe_nnreal (σ q).2.1
    · have : (fun r : ℝ ↦ r < (q : ℝ)) ⁻¹' s = ∅ := by
        ext r; by_cases hr : r < (q : ℝ) <;> simp [hr, hT, hF]
      rw [this, measure_empty]

/-- Pushing forward the i.i.d. uniform `[0, 1]` edge measure by `bernoulliGraphAt x q` gives
the binomial random graph law `G(Fin x, q)`. -/
theorem map_infinitePi_bernoulliGraphAt (x : ℕ) (q : unitInterval) :
    (Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue).map (bernoulliGraphAt x q) =
      G(Fin x, q) := by
  let φ₁ : (Sym2 ℕ → ℝ) → (Sym2 (Fin x) → ℝ) := fun u e ↦ u (e.map Fin.val)
  let φ₂ : (Sym2 (Fin x) → ℝ) → (Sym2 (Fin x) → Prop) :=
    fun w e ↦ ¬ e.IsDiag ∧ w e < (q : ℝ)
  let φ₃ : (Sym2 (Fin x) → Prop) → Set (Sym2 (Fin x)) := fun p ↦ {e | p e}
  have hm₁ : Measurable φ₁ := by fun_prop
  have hm₂ : Measurable φ₂ := Measurable.of_eval fun e ↦ Measurable.and measurable_const
    (measurable_prop_lt_const (fun w : Sym2 (Fin x) → ℝ ↦ w e) (measurable_pi_apply e) (q : ℝ))
  have hm₃ : Measurable φ₃ := MeasurableEquiv.setOfPred.measurable
  have hcomp : bernoulliGraphAt x q = SimpleGraph.fromEdgeSet ∘ φ₃ ∘ φ₂ ∘ φ₁ := by
    ext u a b; simp [φ₁, φ₂, φ₃, SimpleGraph.fromEdgeSet_adj, Sym2.mk_isDiag_iff]; tauto
  rw [hcomp, ← Measure.map_map SimpleGraph.measurable_fromEdgeSet (hm₃.comp (hm₂.comp hm₁)),
    ← Measure.map_map hm₃ (hm₂.comp hm₁), ← Measure.map_map hm₂ hm₁,
    Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective Fin.val_injective)]
  have h2 : (Measure.infinitePi fun _ : Sym2 (Fin x) ↦ unitLebesgue).map φ₂ =
      Measure.infinitePi fun e : Sym2 (Fin x) ↦ Ber(e ∈ Sym2.diagSetᶜ, False, q) := by
    change (Measure.infinitePi fun _ : Sym2 (Fin x) ↦ unitLebesgue).map
      (fun (w : Sym2 (Fin x) → ℝ) (e : Sym2 (Fin x)) ↦
        (fun r : ℝ ↦ (¬ e.IsDiag ∧ r < (q : ℝ) : Prop)) (w e)) = _
    rw [Measure.infinitePi_map_pi _ (f := fun (e : Sym2 (Fin x)) (r : ℝ) ↦
        (¬ e.IsDiag ∧ r < (q : ℝ) : Prop)) fun e ↦
      Measurable.and measurable_const (measurable_prop_lt_const id measurable_id (q : ℝ))]
    congr 1; funext e; exact map_unitLebesgue_lt e q
  rw [h2, ← setBernoulli_eq_map, ← SimpleGraph.binomialRandom_eq_map]

/-- `bernoulliGraphAt x q` has law `G(Fin x, q)` under
`Measure.infinitePi (fun _ ↦ unitLebesgue)`. -/
theorem hasLaw_bernoulliGraphAt (x : ℕ) (q : unitInterval) :
    HasLaw (bernoulliGraphAt x q) G(Fin x, q)
      (Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue) where
  aemeasurable := (measurable_bernoulliGraphAt x q).aemeasurable
  map_eq := map_infinitePi_bernoulliGraphAt x q

lemma copyCount_eq_card_top_subgraphs {V W : Type*} [Fintype V]
    [Fintype (⊤ : SimpleGraph V).Subgraph] (G : SimpleGraph V) (F : SimpleGraph W)
    [DecidablePred fun H : (⊤ : SimpleGraph V).Subgraph ↦
      Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ G.edgeSet] :
    G.copyCount F =
      #{H : (⊤ : SimpleGraph V).Subgraph | Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ G.edgeSet} := by
  classical
  rw [SimpleGraph.copyCount]
  refine Finset.card_nbij' (fun G' ↦ G'.map (SimpleGraph.Hom.ofLE le_top))
    (fun H ↦ if h : H.edgeSet ⊆ G.edgeSet then
      { verts := H.verts, Adj := H.Adj,
        adj_sub := fun hadj ↦ by simpa using h (SimpleGraph.Subgraph.mem_edgeSet.mpr hadj),
        edge_vert := H.edge_vert, symm := H.symm } else ⊥) ?_ ?_ ?_ ?_
  · intro G' hG'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hG' ⊢
    refine ⟨⟨hG'.some.trans
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v, v, hv, rfl⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v, by rcases hv with ⟨w, hw, rfl⟩; exact hw⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by simp }⟩, fun e he ↦ ?_⟩
    rw [SimpleGraph.Subgraph.edgeSet_map] at he; obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with | _ a b => simpa using G'.adj_sub he'
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    rw [dite_eq_left hH.2]; exact ⟨hH.1.some⟩
  · intro G' _
    have hsub : (G'.map (SimpleGraph.Hom.ofLE le_top)).edgeSet ⊆ G.edgeSet := by
      intro e he; rw [SimpleGraph.Subgraph.edgeSet_map] at he; obtain ⟨e', he', rfl⟩ := he
      induction e' using Sym2.ind with | _ a b => simpa using G'.adj_sub he'
    dsimp only; split_ifs
    · ext a b <;> simp
    · contradiction
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH
    dsimp only; split_ifs with h
    · ext a b <;> simp
    · exact absurd hH.2 h

lemma subgraph_edgeSet_ncard_eq {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W}
    (H : G.Subgraph) (hH : Nonempty (F ≃g H.coe)) : H.edgeSet.ncard = F.edgeSet.ncard := by
  obtain ⟨e⟩ := hH
  rw [← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨Sym2.map e.symm x.1, by
        rcases x with ⟨x, hx⟩; induction x using Sym2.ind with | _ a b =>
        exact e.symm.map_adj_iff.mpr hx⟩
      invFun := fun y ↦ ⟨Sym2.map e y.1, by
        rcases y with ⟨y, hy⟩; induction y using Sym2.ind with | _ a b =>
        exact e.map_adj_iff.mpr hy⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by induction x using Sym2.ind; simp)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by induction y using Sym2.ind; simp) }

private lemma bernoulliGraphAt_edgeSet_subset_eq_pi (x : ℕ) (q : unitInterval)
    (H : (⊤ : SimpleGraph (Fin x)).Subgraph) :
    {u : Sym2 ℕ → ℝ | H.edgeSet ⊆ (bernoulliGraphAt x q u).edgeSet} =
      Set.pi (Sym2.map Fin.val '' H.edgeSet) (fun _ ↦ Set.Iio (q : ℝ)) := by
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_image]
  exact ⟨fun h _ ⟨e', he', heq⟩ ↦ by
      subst heq; induction e' using Sym2.ind with | _ a b =>
      exact ((bernoulliGraphAt_adj x q u a b).mp (h he')).2,
    fun h e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      exact (bernoulliGraphAt_adj x q u a b).mpr
        ⟨(H.adj_sub he).ne, h s(a.val, b.val) ⟨s(a, b), he, rfl⟩⟩⟩

private lemma measurableSet_bernoulliGraphAt_edgeSet_subset (x : ℕ) (q : unitInterval)
    (H : (⊤ : SimpleGraph (Fin x)).Subgraph) :
    MeasurableSet {u | H.edgeSet ⊆ (bernoulliGraphAt x q u).edgeSet} := by
  rw [bernoulliGraphAt_edgeSet_subset_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Iio

private lemma lintegral_copyCount_bernoulliGraphAt {W : Type*} [Fintype W]
    (x : ℕ) (q : unitInterval) (F : SimpleGraph W) :
    ∫⁻ u, ((bernoulliGraphAt x q u).copyCount F : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue) =
      ENNReal.ofReal ((copyConst F : ℝ) * (x.choose (Fintype.card W) : ℝ) *
        (q : ℝ) ^ F.edgeSet.ncard) := by
  classical
  let μ := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue
  let T := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin x)).Subgraph ↦ Nonempty (F ≃g H.coe)
  have hfn : (fun u : Sym2 ℕ → ℝ ↦ ((bernoulliGraphAt x q u).copyCount F : ℝ≥0∞)) =
      fun u ↦ ∑ H ∈ T,
        {u | H.edgeSet ⊆ (bernoulliGraphAt x q u).edgeSet}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
    ext u; rw [copyCount_eq_card_top_subgraphs, ← Finset.filter_filter, Finset.card_filter,
      Nat.cast_sum]
    simp [Set.indicator_apply, T]
  rw [hfn, lintegral_finsetSum _ fun H _ ↦
    measurable_const.indicator (measurableSet_bernoulliGraphAt_edgeSet_subset x q H)]
  simp_rw [lintegral_indicator (measurableSet_bernoulliGraphAt_edgeSet_subset x q _),
    setLIntegral_const, one_mul]
  have hterm : ∀ H ∈ T, μ {u | H.edgeSet ⊆ (bernoulliGraphAt x q u).edgeSet} =
      ENNReal.ofReal ((q : ℝ) ^ F.edgeSet.ncard) := by
    intro H hH
    let S : Finset (Sym2 ℕ) := (Sym2.map Fin.val '' H.edgeSet).toFinset
    have hS : (S : Set (Sym2 ℕ)) = Sym2.map Fin.val '' H.edgeSet := Set.coe_toFinset _
    rw [bernoulliGraphAt_edgeSet_subset_eq_pi, ← hS,
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Iio), Finset.prod_const, unitLebesgue_Iio,
      Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective),
      subgraph_edgeSet_ncard_eq H (Finset.mem_filter.mp hH).2, ENNReal.ofReal_pow q.2.1]
  have hcardT : #T = (⊤ : SimpleGraph (Fin x)).copyCount F := by
    simp only [SimpleGraph.copyCount, T]; convert rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcardT,
    copyCount_top_eq_choose_mul_copyConst_nat, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; push_cast; ring

/-- Expected copy count of `F` in the binomial random graph `G(Fin x, q)`:
`a_F * C(x, v_F) * q^{e_F}`. -/
theorem integral_copyCount_binomialRandom_eq {W : Type*} [Fintype W]
    (x : ℕ) (q : unitInterval) (F : SimpleGraph W) :
    ∫ G, (G.copyCount F : ℝ) ∂G(Fin x, q) =
      (copyConst F : ℝ) * (x.choose (Fintype.card W) : ℝ) * (q : ℝ) ^ F.edgeSet.ncard := by
  classical
  let μ := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue
  rw [← map_infinitePi_bernoulliGraphAt x q,
    integral_map (measurable_bernoulliGraphAt x q).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  have hint : Integrable (fun u ↦ ((bernoulliGraphAt x q u).copyCount F : ℝ)) μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      ((⊤ : SimpleGraph (Fin x)).copyCount F : ℝ) (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; refine Nat.cast_le.mpr ?_
        rw [copyCount_eq_card_top_subgraphs, copyCount_eq_card_top_subgraphs]
        exact Finset.card_le_card fun H hH ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
          exact ⟨hH.1, hH.2.trans (by simp)⟩)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    hint.aestronglyMeasurable,
    show (fun u ↦ ENNReal.ofReal ((bernoulliGraphAt x q u).copyCount F : ℝ)) =
      fun u ↦ ((bernoulliGraphAt x q u).copyCount F : ℝ≥0∞) from
        funext fun _ ↦ ENNReal.ofReal_natCast _,
    lintegral_copyCount_bernoulliGraphAt]
  exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg q.2.1 _))

/-- Single-layer subgraph copy count `N_F` on `LayerSample Ω₀`. -/
@[expose]
noncomputable def singleCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω : LayerSample Ω₀) : ℕ :=
  (bernoulliGraphAt (X ω.1) (Q ω.1) ω.2).copyCount F

theorem singleCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω : LayerSample Ω₀) :
    singleCopyCount F X Q ω = (bernoulliGraphAt (X ω.1) (Q ω.1) ω.2).copyCount F :=
  rfl

/-- Upper bound `N_F ≤ C(X, v_F) * a_F`. -/
theorem singleCopyCount_le_choose_mul_copyConst {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω : LayerSample Ω₀) :
    singleCopyCount F X Q ω ≤ (X ω.1).choose (Fintype.card W) * copyConst F := by
  classical
  rw [singleCopyCount_def, ← copyCount_top_eq_choose_mul_copyConst_nat,
    copyCount_eq_card_top_subgraphs, copyCount_eq_card_top_subgraphs]
  exact Finset.card_le_card fun H hH ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    exact ⟨hH.1, hH.2.trans (by simp)⟩

@[fun_prop]
theorem measurable_singleCopyCount {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    Measurable (singleCopyCount F X Q) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  refine measurable_to_countable' fun k ↦ ?_
  have heq : singleCopyCount F X Q ⁻¹' {k} =
      ⋃ x : ℕ, (Prod.fst ⁻¹' (X ⁻¹' {x})) ∩
        {ω : LayerSample Ω₀ | (bernoulliGraphAt x (Q ω.1) ω.2).copyCount F = k} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, singleCopyCount_def]
    exact ⟨fun hk ↦ ⟨X ω.1, rfl, hk⟩, fun ⟨x, hx, hk⟩ ↦ hx ▸ hk⟩
  rw [heq]
  refine MeasurableSet.iUnion fun x ↦
    MeasurableSet.inter (measurable_fst (hX (measurableSet_singleton x))) ?_
  have hmG : Measurable (fun ω : LayerSample Ω₀ ↦ bernoulliGraphAt x (Q ω.1) ω.2) := by
    rw [SimpleGraph.measurable_iff_adj]; intro a b
    refine measurable_to_prop ?_
    have heq2 : (fun ω : LayerSample Ω₀ ↦ (bernoulliGraphAt x (Q ω.1) ω.2).Adj a b) ⁻¹' {True} =
        {ω : LayerSample Ω₀ | a ≠ b ∧ ω.2 s(a.val, b.val) < (Q ω.1 : ℝ)} := by
      ext ω; simp
    rw [heq2]
    exact MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_lt (measurable_pi_apply s(a.val, b.val) |>.comp measurable_snd)
        (measurable_subtype_coe.comp (hQ.comp measurable_fst)))
  exact (measurable_of_countable (fun G : SimpleGraph (Fin x) ↦ G.copyCount F) |>.comp hmG)
    (measurableSet_singleton k)

/-- Conditional expectation `N_F^* := a_F * C(X, v_F) * Q^{e_F}` given `(X, Q)`. -/
@[expose]
noncomputable def condExpCopyCount {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) : ℝ :=
  (copyConst F : ℝ) * ((X ω₀).choose (Fintype.card W) : ℝ) * (Q ω₀ : ℝ) ^ F.edgeSet.ncard

theorem condExpCopyCount_def {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) :
    condExpCopyCount F X Q ω₀ =
      (copyConst F : ℝ) * ((X ω₀).choose (Fintype.card W) : ℝ) * (Q ω₀ : ℝ) ^ F.edgeSet.ncard :=
  rfl

@[fun_prop]
theorem measurable_condExpCopyCount {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    Measurable (condExpCopyCount F X Q) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  unfold condExpCopyCount; fun_prop

private lemma lintegral_singleCopyCount_restrict {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {A : Set Ω₀} :
    ∫⁻ ω in A ×ˢ Set.univ, (singleCopyCount F X Q ω : ℝ≥0∞) ∂(layerMeasure P₀) =
      ∫⁻ ω₀ in A, ENNReal.ofReal (condExpCopyCount F X Q ω₀) ∂P₀ := by
  have hm : AEMeasurable (fun ω : LayerSample Ω₀ ↦ (singleCopyCount F X Q ω : ℝ≥0∞))
      ((P₀.restrict A).prod (Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue)) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_singleCopyCount F hXQ)).aemeasurable
  rw [layerMeasure_def, ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ hm]
  simp only [singleCopyCount_def]
  congr 1 with ω₀; exact lintegral_copyCount_bernoulliGraphAt (X ω₀) (Q ω₀) F

/-- Unconditional integrability equivalence between `N_F` and `N_F^*`. -/
theorem integrable_singleCopyCount_iff {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀) ↔
      Integrable (condExpCopyCount F X Q) P₀ := by
  have h1 : AEStronglyMeasurable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_singleCopyCount F hXQ)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (condExpCopyCount F X Q) P₀ :=
    (measurable_condExpCopyCount F hXQ).aestronglyMeasurable
  have hlin := lintegral_singleCopyCount_restrict P₀ F hXQ (A := Set.univ)
  simp only [Set.univ_prod_univ, Measure.restrict_univ] at hlin
  have he1 : (∫⁻ ω, ‖(singleCopyCount F X Q ω : ℝ)‖ₑ ∂(layerMeasure P₀)) =
      ∫⁻ ω, (singleCopyCount F X Q ω : ℝ≥0∞) ∂(layerMeasure P₀) := by
    congr 1 with ω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have he2 : (∫⁻ ω₀, ‖condExpCopyCount F X Q ω₀‖ₑ ∂P₀) =
      ∫⁻ ω₀, ENNReal.ofReal (condExpCopyCount F X Q ω₀) ∂P₀ := by
    congr 1 with ω₀; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by
      rw [condExpCopyCount_def]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (Q ω₀).2.1 _))]
  simp only [Integrable, HasFiniteIntegral, h1, h2, true_and, he1, he2, hlin]

/-- Set-restricted expectation identity:
`E[N_F 1_{A}] = E[N_F^* 1_{A}]` for every measurable `A : Set Ω₀`. -/
theorem setIntegral_singleCopyCount_eq_setIntegral_condExpCopyCount
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {A : Set Ω₀} :
    ∫ ω in A ×ˢ Set.univ, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) =
      ∫ ω₀ in A, condExpCopyCount F X Q ω₀ ∂P₀ := by
  have hm1 : AEStronglyMeasurable (fun ω ↦ (singleCopyCount F X Q ω : ℝ))
      ((layerMeasure P₀).restrict (A ×ˢ Set.univ)) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_singleCopyCount F hXQ)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (condExpCopyCount F X Q) (P₀.restrict A) :=
    (measurable_condExpCopyCount F hXQ).aestronglyMeasurable
  have hnn2 : 0 ≤ᵐ[P₀.restrict A] condExpCopyCount F X Q := ae_of_all _ fun ω₀ ↦ by
    rw [condExpCopyCount_def]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (Q ω₀).2.1 _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) hm1,
    integral_eq_lintegral_of_nonneg_ae hnn2 hm2,
    show (fun ω ↦ ENNReal.ofReal (singleCopyCount F X Q ω : ℝ)) =
      fun ω ↦ (singleCopyCount F X Q ω : ℝ≥0∞) from funext fun _ ↦ ENNReal.ofReal_natCast _,
    lintegral_singleCopyCount_restrict P₀ F hXQ]

/-- Unconditional expectation identity `E[N_F] = E[N_F^*]`. -/
theorem integral_singleCopyCount_eq_integral_condExpCopyCount
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) =
      ∫ ω₀, condExpCopyCount F X Q ω₀ ∂P₀ := by
  simpa [Set.univ_prod_univ] using
    setIntegral_singleCopyCount_eq_setIntegral_condExpCopyCount P₀ F hXQ (A := Set.univ)

/-- Conditional expectation identity `E[N_F | Ω₀] = N_F^*` a.e. under `layerMeasure P₀`. -/
theorem condExp_singleCopyCount_eq {W Ω₀ : Type*} [Fintype W] [mΩ₀ : MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hint : Integrable (condExpCopyCount F X Q) P₀) :
    (layerMeasure P₀)[fun ω ↦ (singleCopyCount F X Q ω : ℝ) | mΩ₀.comap Prod.fst]
      =ᵐ[layerMeasure P₀] fun ω ↦ condExpCopyCount F X Q ω.1 := by
  have hint1 := (integrable_singleCopyCount_iff P₀ F hXQ).mpr hint
  have hint2 : Integrable (fun ω : LayerSample Ω₀ ↦ condExpCopyCount F X Q ω.1)
      (layerMeasure P₀) := by
    rw [layerMeasure_def]
    exact (memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hint).comp_measurePreserving measurePreserving_fst))
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hint1
    (fun _ _ _ ↦ hint2.integrableOn) ?_
    ((measurable_condExpCopyCount F hXQ).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
    ).symm
  rintro s ⟨A, hA, rfl⟩ _
  rw [show (Prod.fst ⁻¹' A : Set (LayerSample Ω₀)) = A ×ˢ Set.univ by ext; simp]
  change ∫ ω in A ×ˢ Set.univ, condExpCopyCount F X Q ω.1 ∂(layerMeasure P₀) =
    ∫ ω in A ×ˢ Set.univ, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)
  have hintA : Integrable (fun ω : LayerSample Ω₀ ↦ condExpCopyCount F X Q ω.1)
      ((P₀.restrict A).prod (Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue)) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← layerMeasure_def]; exact hint2.restrict
  rw [setIntegral_singleCopyCount_eq_setIntegral_condExpCopyCount P₀ F hXQ,
    layerMeasure_def, ← Measure.restrict_prod_eq_prod_univ, integral_prod _ hintA]
  simp [integral_const]

end SingleLayer

/-! ### 3. Superposition Space, Coupled Layers, and Tail Coupling -/

section Superposition

/-- Discrete measurable space on the finite permutation group `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

scoped instance instDiscreteMeasurableSpacePerm (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) :=
  ⟨fun _ ↦ trivial⟩

/-- Sample space for the coupled superposition model `G_{[n, m]}`: a countable sequence of
layer samples `(X_i, Q_i, u_i)` paired with independent uniform random permutations `π_i ∈ S_n`. -/
abbrev SuperpositionSpace (Ω₀ : Type*) (n : ℕ) :=
  (ℕ → LayerSample Ω₀) × (ℕ → Equiv.Perm (Fin n))

/-- Product probability measure on `SuperpositionSpace Ω₀ n`. -/
@[expose]
noncomputable def superpositionMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (n : ℕ) : Measure (SuperpositionSpace Ω₀ n) :=
  (Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀).prod
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))

theorem superpositionMeasure_def {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (n : ℕ) :
    superpositionMeasure P₀ n =
      (Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀).prod
        (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) :=
  rfl

instance instIsProbabilityMeasureSuperpositionMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (n : ℕ) :
    IsProbabilityMeasure (superpositionMeasure P₀ n) := by
  rw [superpositionMeasure_def]; infer_instance

/-- Coordinate projection of the `i`-th layer sample is measure-preserving. -/
theorem measurePreserving_layerSample {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (n i : ℕ) :
    MeasurePreserving (fun ω : SuperpositionSpace Ω₀ n ↦ ω.1 i)
      (superpositionMeasure P₀ n) (layerMeasure P₀) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ layerMeasure P₀) i).comp measurePreserving_fst

/-- Coordinate projection of the `i`-th base sample in `Ω₀` is measure-preserving. -/
theorem measurePreserving_layerBase {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (n i : ℕ) :
    MeasurePreserving (fun ω : SuperpositionSpace Ω₀ n ↦ (ω.1 i).1)
      (superpositionMeasure P₀ n) P₀ :=
  measurePreserving_fst.comp (measurePreserving_layerSample P₀ n i)

/-- Coordinate projection of the `i`-th pair `(layerSample, perm)` is measure-preserving. -/
theorem measurePreserving_layerPair {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (n i : ℕ) :
    MeasurePreserving (fun ω : SuperpositionSpace Ω₀ n ↦ (ω.1 i, ω.2 i))
      (superpositionMeasure P₀ n)
      ((layerMeasure P₀).prod (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ layerMeasure P₀) i).prod
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) i)

/-- The layer pairs `(ω.1 i, ω.2 i)` are mutually independent under `superpositionMeasure`. -/
theorem iIndepFun_layerPair {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (n : ℕ) :
    iIndepFun (fun i (ω : SuperpositionSpace Ω₀ n) ↦ (ω.1 i, ω.2 i))
      (superpositionMeasure P₀ n) := by
  rw [iIndepFun_iff_finset]; intro s
  let ν := (layerMeasure P₀).prod (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
  have hres1 : MeasurePreserving (s.restrict : (ℕ → LayerSample Ω₀) → (s → LayerSample Ω₀))
      (Measure.infinitePi fun _ ↦ layerMeasure P₀) (Measure.pi fun _ : s ↦ layerMeasure P₀) :=
    ⟨Finset.measurable_restrict s, infinitePi_map_restrict _⟩
  have hres2 : MeasurePreserving
      (s.restrict : (ℕ → Equiv.Perm (Fin n)) → (s → Equiv.Perm (Fin n)))
      (Measure.infinitePi fun _ ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))
      (Measure.pi fun _ : s ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) :=
    ⟨Finset.measurable_restrict s, infinitePi_map_restrict _⟩
  have harr := (measurePreserving_arrowProdEquivProdArrow (LayerSample Ω₀) (Equiv.Perm (Fin n)) s
    (fun _ ↦ layerMeasure P₀)
    (fun _ ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))).symm
  have hmp : MeasurePreserving (fun (ω : SuperpositionSpace Ω₀ n) (i : s) ↦ (ω.1 i.1, ω.2 i.1))
      (superpositionMeasure P₀ n) (Measure.pi fun _ : s ↦ ν) :=
    harr.comp (hres1.prod hres2)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦
    (measurable_pi_apply i.1 |>.comp measurable_fst).prodMk
      (measurable_pi_apply i.1 |>.comp measurable_snd) |>.aemeasurable)]
  have hmap_i (i : s) :
      (superpositionMeasure P₀ n).map
        (Finset.restrict s (fun j (ω : SuperpositionSpace Ω₀ n) ↦ (ω.1 j, ω.2 j)) i) = ν :=
    (measurePreserving_layerPair P₀ n i.1).map_eq
  rw [show (fun (ω : SuperpositionSpace Ω₀ n) (i : s) ↦
      Finset.restrict s (fun j ω ↦ (ω.1 j, ω.2 j)) i ω) =
      fun ω (i : s) ↦ (ω.1 i.1, ω.2 i.1) from rfl]
  simp_rw [hmap_i]
  exact hmp.map_eq

/-- Vertex embedding of `Fin (min (X_i) n)` into `Fin n` via random permutation `ω.2 i`. -/
@[expose]
def layerEmb {Ω₀ : Type*} (X : Ω₀ → ℕ) (n i : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    Fin (min (X (ω.1 i).1) n) ↪ Fin n :=
  (Fin.castLEEmb (Nat.min_le_right (X (ω.1 i).1) n)).trans (ω.2 i).toEmbedding

theorem layerEmb_def {Ω₀ : Type*} (X : Ω₀ → ℕ) (n i : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    layerEmb X n i ω =
      (Fin.castLEEmb (Nat.min_le_right (X (ω.1 i).1) n)).trans (ω.2 i).toEmbedding :=
  rfl

/-- Single coupled layer graph `G_{n, i}` on `Fin n` constructed from a pair `(s, π)`. -/
@[expose]
def layerGraphOfPair {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n : ℕ)
    (p : LayerSample Ω₀ × Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  (bernoulliGraphAt (min (X p.1.1) n) (Q p.1.1) p.1.2).map
    ((Fin.castLEEmb (Nat.min_le_right (X p.1.1) n)).trans p.2.toEmbedding)

theorem layerGraphOfPair_def {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n : ℕ)
    (p : LayerSample Ω₀ × Equiv.Perm (Fin n)) :
    layerGraphOfPair X Q n p =
      (bernoulliGraphAt (min (X p.1.1) n) (Q p.1.1) p.1.2).map
        ((Fin.castLEEmb (Nat.min_le_right (X p.1.1) n)).trans p.2.toEmbedding) :=
  rfl

/-- Single coupled layer graph `G_{n, i}` on `Fin n` inside the superposition space. -/
@[expose]
def layerGraph {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n i : ℕ)
    (ω : SuperpositionSpace Ω₀ n) : SimpleGraph (Fin n) :=
  layerGraphOfPair X Q n (ω.1 i, ω.2 i)

theorem layerGraph_def {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n i : ℕ)
    (ω : SuperpositionSpace Ω₀ n) :
    layerGraph X Q n i ω =
      (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).map
        (layerEmb X n i ω) :=
  rfl

private lemma layerGraphOfPair_adj {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n : ℕ)
    (p : LayerSample Ω₀ × Equiv.Perm (Fin n)) (u v : Fin n) :
    (layerGraphOfPair X Q n p).Adj u v ↔
      u ≠ v ∧ (p.2.symm u).val < min (X p.1.1) n ∧ (p.2.symm v).val < min (X p.1.1) n ∧
        p.1.2 s((p.2.symm u).val, (p.2.symm v).val) < (Q p.1.1 : ℝ) := by
  rw [layerGraphOfPair_def, SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hadj, rfl, rfl⟩; rw [bernoulliGraphAt_adj] at hadj
    exact ⟨by simp [hadj.1], by simp [a.isLt], by simp [b.isLt], by simpa using hadj.2⟩
  · rintro ⟨huv, hu, hv, hlt⟩
    refine ⟨⟨(p.2.symm u).val, hu⟩, ⟨(p.2.symm v).val, hv⟩, ?_, by simp, by simp⟩
    exact (bernoulliGraphAt_adj _ _ _ _ _).mpr
      ⟨fun heq ↦ huv (p.2.symm.injective
        (Fin.ext (congrArg (Fin.val : Fin (min (X p.1.1) n) → ℕ) heq))), hlt⟩

@[fun_prop]
theorem measurable_layerGraphOfPair {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (n : ℕ) :
    Measurable (layerGraphOfPair X Q n) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  rw [SimpleGraph.measurable_iff_adj]; intro u v
  refine measurable_to_prop ?_
  have heq : (fun p : LayerSample Ω₀ × Equiv.Perm (Fin n) ↦
      (layerGraphOfPair X Q n p).Adj u v) ⁻¹' {True} =
      ⋃ π : Equiv.Perm (Fin n),
        ({s : LayerSample Ω₀ | u ≠ v ∧ (π.symm u).val < min (X s.1) n ∧
          (π.symm v).val < min (X s.1) n ∧
          s.2 s((π.symm u).val, (π.symm v).val) < (Q s.1 : ℝ)} ×ˢ {π}) := by
    ext ⟨s, π⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_prod, Set.mem_ofPred_eq, layerGraphOfPair_adj]
    exact ⟨fun h ↦ ⟨π, by simpa using h, rfl⟩, fun ⟨_, h, rfl⟩ ↦ by simpa using h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun π ↦ MeasurableSet.prod ?_ (measurableSet_singleton π)
  exact MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.inter
      (measurableSet_lt measurable_const (hX.min measurable_const |>.comp measurable_fst))
      (MeasurableSet.inter
        (measurableSet_lt measurable_const (hX.min measurable_const |>.comp measurable_fst))
        (measurableSet_lt (measurable_pi_apply _ |>.comp measurable_snd)
          ((hQ.comp measurable_fst).subtype_coe))))

@[fun_prop]
theorem measurable_layerGraph {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (n i : ℕ) :
    Measurable (layerGraph X Q n i) :=
  (measurable_layerGraphOfPair hXQ n).comp
    ((measurable_pi_apply i |>.comp measurable_fst).prodMk
      (measurable_pi_apply i |>.comp measurable_snd))

/-- Superposition graph `G_{[n, m]} := ⋃_{i < m} G_{n, i}` on `Fin n`. -/
@[expose]
def superpositionGraph {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (ω : SuperpositionSpace Ω₀ n) : SimpleGraph (Fin n) :=
  ⨆ i ∈ Finset.range m, layerGraph X Q n i ω

theorem superpositionGraph_def {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (ω : SuperpositionSpace Ω₀ n) :
    superpositionGraph X Q n m ω = ⨆ i ∈ Finset.range m, layerGraph X Q n i ω :=
  rfl

@[simp]
theorem superpositionGraph_adj {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (ω : SuperpositionSpace Ω₀ n) (u v : Fin n) :
    (superpositionGraph X Q n m ω).Adj u v ↔
      ∃ i ∈ Finset.range m, (layerGraph X Q n i ω).Adj u v := by
  simp [superpositionGraph, SimpleGraph.iSup_adj]

@[fun_prop]
theorem measurable_superpositionGraph {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (n m : ℕ) :
    Measurable (superpositionGraph X Q n m) := by
  rw [SimpleGraph.measurable_iff_adj]; intro u v
  refine measurable_to_prop ?_
  have heq : (fun ω : SuperpositionSpace Ω₀ n ↦
      (superpositionGraph X Q n m ω).Adj u v) ⁻¹' {True} =
      ⋃ i ∈ Finset.range m,
        (fun ω : SuperpositionSpace Ω₀ n ↦ (layerGraph X Q n i ω).Adj u v) ⁻¹' {True} := by
    ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun i _ ↦
    (SimpleGraph.measurable_iff_adj.mp (measurable_layerGraph hXQ n i) u v)
      (measurableSet_singleton True)

/-- Uncoupled layer subgraph copy count `N_{F, i}` on `SuperpositionSpace Ω₀ n`. -/
@[expose]
noncomputable def layerCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (i : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ :=
  singleCopyCount F X Q (ω.1 i)

theorem layerCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (i : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    layerCopyCount F X Q i ω = singleCopyCount F X Q (ω.1 i) :=
  rfl

/-- Conditional expectation `N_{F, i}^*` on `SuperpositionSpace Ω₀ n`. -/
@[expose]
noncomputable def layerCondExpCopyCount {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (i : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℝ :=
  condExpCopyCount F X Q (ω.1 i).1

theorem layerCondExpCopyCount_def {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (i : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    layerCondExpCopyCount F X Q i ω = condExpCopyCount F X Q (ω.1 i).1 :=
  rfl

/-- Sum `S_F = ∑_{i < m} N_{F, i}` of uncoupled layer copy counts. -/
@[expose]
noncomputable def sumLayerCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (m : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ :=
  ∑ i ∈ Finset.range m, layerCopyCount F X Q i ω

theorem sumLayerCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    sumLayerCopyCount F X Q m ω = ∑ i ∈ Finset.range m, layerCopyCount F X Q i ω :=
  rfl

/-- Sum `S_F^* = ∑_{i < m} N_{F, i}^*` of conditional expectations. -/
@[expose]
noncomputable def sumCondExpCopyCount {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (m : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℝ :=
  ∑ i ∈ Finset.range m, layerCondExpCopyCount F X Q i ω

theorem sumCondExpCopyCount_def {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    sumCondExpCopyCount F X Q m ω = ∑ i ∈ Finset.range m, layerCondExpCopyCount F X Q i ω :=
  rfl

/-- Coupled truncated layer subgraph copy count `Ñ_i` in `G_{n, i}`. -/
@[expose]
noncomputable def truncatedLayerCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n i : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ :=
  (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).copyCount F

theorem truncatedLayerCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n i : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    truncatedLayerCopyCount F X Q n i ω =
      (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).copyCount F :=
  rfl

/-- Sum `S̃_F = ∑_{i < m} Ñ_i` of truncated layer copy counts. -/
@[expose]
noncomputable def sumTruncatedLayerCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ :=
  ∑ i ∈ Finset.range m, truncatedLayerCopyCount F X Q n i ω

theorem sumTruncatedLayerCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    sumTruncatedLayerCopyCount F X Q n m ω =
      ∑ i ∈ Finset.range m, truncatedLayerCopyCount F X Q n i ω :=
  rfl

/-- Each `N_{F, i}` has the single-layer copy-count distribution under `superpositionMeasure`. -/
theorem hasLaw_layerCopyCount {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (n i : ℕ) :
    HasLaw (layerCopyCount F X Q (n := n) i) ((layerMeasure P₀).map (singleCopyCount F X Q))
      (superpositionMeasure P₀ n) where
  aemeasurable := ((measurable_singleCopyCount F hXQ).comp
    (measurePreserving_layerSample P₀ n i).measurable).aemeasurable
  map_eq := by
    change (superpositionMeasure P₀ n).map
      ((singleCopyCount F X Q) ∘ fun ω : SuperpositionSpace Ω₀ n ↦ ω.1 i) = _
    rw [← Measure.map_map (measurable_singleCopyCount F hXQ)
      (measurePreserving_layerSample P₀ n i).measurable,
      (measurePreserving_layerSample P₀ n i).map_eq]

/-- The layer copy counts `(N_{F, i})_{i ∈ ℕ}` are mutually independent under
`superpositionMeasure`. -/
theorem iIndepFun_layerCopyCount {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (n : ℕ) :
    iIndepFun (fun i ↦ layerCopyCount F X Q (n := n) i) (superpositionMeasure P₀ n) := by
  have hm : ∀ i : ℕ, Measurable (layerCopyCount F X Q (n := n) i) :=
    fun i ↦ (measurable_singleCopyCount F hXQ).comp (measurable_pi_apply i |>.comp measurable_fst)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hpi := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ layerMeasure P₀)
    (fun _ ↦ measurable_singleCopyCount F hXQ)).map_fun_eq_infinitePi_map
      (fun i ↦ (measurable_singleCopyCount F hXQ).comp (measurable_pi_apply i))
  have hmp : (superpositionMeasure P₀ n).map Prod.fst =
      Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀ := measurePreserving_fst.map_eq
  have h1 (i : ℕ) :
      (Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀).map
        (fun x : ℕ → LayerSample Ω₀ ↦ singleCopyCount F X Q (x i)) =
      (superpositionMeasure P₀ n).map (layerCopyCount F X Q i) := by
    rw [← hmp]
    exact Measure.map_map
      ((measurable_singleCopyCount F hXQ).comp (measurable_pi_apply i)) measurable_fst
  calc (superpositionMeasure P₀ n).map (fun ω i ↦ layerCopyCount F X Q i ω)
      = ((superpositionMeasure P₀ n).map Prod.fst).map
          (fun (x : ℕ → LayerSample Ω₀) i ↦ singleCopyCount F X Q (x i)) := by
          rw [Measure.map_map (by fun_prop) measurable_fst]; rfl
    _ = (Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀).map
          (fun x i ↦ singleCopyCount F X Q (x i)) := by rw [hmp]
    _ = Measure.infinitePi fun i ↦ (Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀).map
          (fun x ↦ singleCopyCount F X Q (x i)) := hpi
    _ = Measure.infinitePi fun i ↦ (superpositionMeasure P₀ n).map (layerCopyCount F X Q i) := by
          congr 1; funext i; exact h1 i

/-- The conditional copy counts `(N_{F, i}^*)_{i ∈ ℕ}` are mutually independent under
`superpositionMeasure`. -/
theorem iIndepFun_layerCondExpCopyCount {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (n : ℕ) :
    iIndepFun (fun i ↦ layerCondExpCopyCount F X Q (n := n) i) (superpositionMeasure P₀ n) := by
  have hm0 : Measurable (fun s : LayerSample Ω₀ ↦ condExpCopyCount F X Q s.1) :=
    (measurable_condExpCopyCount F hXQ).comp measurable_fst
  have hm : ∀ i : ℕ, Measurable (layerCondExpCopyCount F X Q (n := n) i) :=
    fun i ↦ hm0.comp (measurable_pi_apply i |>.comp measurable_fst)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hpi := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ layerMeasure P₀)
    (fun _ ↦ hm0)).map_fun_eq_infinitePi_map (fun i ↦ hm0.comp (measurable_pi_apply i))
  have hmp : (superpositionMeasure P₀ n).map Prod.fst =
      Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀ := measurePreserving_fst.map_eq
  have h1 (i : ℕ) :
      (Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀).map
        (fun x : ℕ → LayerSample Ω₀ ↦ condExpCopyCount F X Q (x i).1) =
      (superpositionMeasure P₀ n).map (layerCondExpCopyCount F X Q i) := by
    rw [← hmp]
    exact Measure.map_map (hm0.comp (measurable_pi_apply i)) measurable_fst
  calc (superpositionMeasure P₀ n).map (fun ω i ↦ layerCondExpCopyCount F X Q i ω)
      = ((superpositionMeasure P₀ n).map Prod.fst).map
          (fun (x : ℕ → LayerSample Ω₀) i ↦ condExpCopyCount F X Q (x i).1) := by
          rw [Measure.map_map (by fun_prop) measurable_fst]; rfl
    _ = (Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀).map
          (fun x i ↦ condExpCopyCount F X Q (x i).1) := by rw [hmp]
    _ = Measure.infinitePi fun i ↦ (Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀).map
          (fun x ↦ condExpCopyCount F X Q (x i).1) := hpi
    _ = Measure.infinitePi fun i ↦
          (superpositionMeasure P₀ n).map (layerCondExpCopyCount F X Q i) := by
          congr 1; funext i; exact h1 i

lemma copyCount_le_of_embedding {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ↪g G₂) (F : SimpleGraph W) :
    G₁.copyCount F ≤ G₂.copyCount F := by
  classical
  rw [SimpleGraph.copyCount, SimpleGraph.copyCount]
  refine Finset.card_le_card_of_injOn (fun H ↦ H.map f.toHom) ?_ ?_
  · intro H hH; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    exact ⟨hH.some.trans (SimpleGraph.Copy.isoSubgraphMap f.toCopy H)⟩
  · intro H₁ _ H₂ _ heq; dsimp only at heq; ext a b
    · constructor <;> intro ha
      · have hm : f a ∈ (H₁.map f.toHom).verts := ⟨a, ha, rfl⟩
        rw [heq] at hm; obtain ⟨_, ha', heqa⟩ := hm; exact f.injective heqa ▸ ha'
      · have hm : f a ∈ (H₂.map f.toHom).verts := ⟨a, ha, rfl⟩
        rw [← heq] at hm; obtain ⟨_, ha', heqa⟩ := hm; exact f.injective heqa ▸ ha'
    · constructor <;> intro hab
      · have ha : (H₁.map f.toHom).Adj (f a) (f b) := ⟨a, b, hab, rfl, rfl⟩
        rw [heq] at ha; obtain ⟨_, _, hab', ha', hb'⟩ := ha
        exact f.injective ha' ▸ f.injective hb' ▸ hab'
      · have ha : (H₂.map f.toHom).Adj (f a) (f b) := ⟨a, b, hab, rfl, rfl⟩
        rw [← heq] at ha; obtain ⟨_, _, hab', ha', hb'⟩ := ha
        exact f.injective ha' ▸ f.injective hb' ▸ hab'

/-- Coupling monotonicity: `Ñ_i ≤ N_i`. -/
theorem truncatedLayerCopyCount_le_layerCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n i : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    truncatedLayerCopyCount F X Q n i ω ≤ layerCopyCount F X Q i ω :=
  copyCount_le_of_embedding
    { toEmbedding := Fin.castLEEmb (Nat.min_le_left (X (ω.1 i).1) n)
      map_rel_iff' := by simp [bernoulliGraphAt_adj, Fin.ext_iff] } F

/-- Coupling agreement below truncation: `X_i ≤ n → Ñ_i = N_i`. -/
theorem truncatedLayerCopyCount_eq_of_le {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n i : ℕ} {ω : SuperpositionSpace Ω₀ n}
    (hle : X (ω.1 i).1 ≤ n) :
    truncatedLayerCopyCount F X Q n i ω = layerCopyCount F X Q i ω := by
  have hm : min (X (ω.1 i).1) n = X (ω.1 i).1 := Nat.min_eq_left hle
  exact le_antisymm
    (copyCount_le_of_embedding
      { toEmbedding := (Fin.castOrderIso hm).toEquiv.toEmbedding
        map_rel_iff' := by simp [bernoulliGraphAt_adj, Fin.ext_iff] } F)
    (copyCount_le_of_embedding
      { toEmbedding := (Fin.castOrderIso hm).symm.toEquiv.toEmbedding
        map_rel_iff' := by simp [bernoulliGraphAt_adj, Fin.ext_iff] } F)

/-- Truncation error tail bound:
`P(S̃_F ≠ S_F) ≤ (m / n) ∫_{X > n} X dP₀`. -/
theorem measureReal_sumTruncatedLayerCopyCount_ne_le {W Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (superpositionMeasure P₀ n).real
        {ω | sumTruncatedLayerCopyCount F X Q n m ω ≠ sumLayerCopyCount F X Q m ω} ≤
      (m : ℝ) / (n : ℝ) * ∫ ω₀ in {ω₀ | n < X ω₀}, (X ω₀ : ℝ) ∂P₀ := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hsub : {ω : SuperpositionSpace Ω₀ n |
      sumTruncatedLayerCopyCount F X Q n m ω ≠ sumLayerCopyCount F X Q m ω} ⊆
      ⋃ i ∈ Finset.range m, {ω | n < X (ω.1 i).1} := by
    intro ω hne; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hne (Finset.sum_congr rfl fun i hi ↦ truncatedLayerCopyCount_eq_of_le F X Q (hnot i hi))
  have hmset : MeasurableSet {ω₀ : Ω₀ | n < X ω₀} := hX measurableSet_Ioi
  have heach (i : ℕ) :
      (superpositionMeasure P₀ n).real {ω | n < X (ω.1 i).1} = P₀.real {ω₀ | n < X ω₀} :=
    (measurePreserving_layerBase P₀ n i).measureReal_preimage hmset.nullMeasurableSet
  have hmarkov : P₀.real {ω₀ | n < X ω₀} ≤
      (n : ℝ)⁻¹ * ∫ ω₀ in {ω₀ | n < X ω₀}, (X ω₀ : ℝ) ∂P₀ := by
    have hle_int : ∫ _ in {ω₀ | n < X ω₀}, (n : ℝ) ∂P₀ ≤
        ∫ ω₀ in {ω₀ | n < X ω₀}, (X ω₀ : ℝ) ∂P₀ :=
      setIntegral_mono_on integrableOn_const hXint.integrableOn hmset
        fun _ hω₀ ↦ Nat.cast_le.mpr (Nat.le_of_lt hω₀)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle_int
    rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
    exact hle_int
  calc
    (superpositionMeasure P₀ n).real
        {ω | sumTruncatedLayerCopyCount F X Q n m ω ≠ sumLayerCopyCount F X Q m ω}
      ≤ (superpositionMeasure P₀ n).real (⋃ i ∈ Finset.range m, {ω | n < X (ω.1 i).1}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ Finset.range m, (superpositionMeasure P₀ n).real {ω | n < X (ω.1 i).1} :=
        measureReal_biUnion_finset_le _ _
    _ = (m : ℝ) * P₀.real {ω₀ | n < X ω₀} := by simp [heach, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * ((n : ℝ)⁻¹ * ∫ ω₀ in {ω₀ | n < X ω₀}, (X ω₀ : ℝ) ∂P₀) :=
        mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg m)
    _ = (m : ℝ) / (n : ℝ) * ∫ ω₀ in {ω₀ | n < X ω₀}, (X ω₀ : ℝ) ∂P₀ := by
        rw [div_eq_mul_inv, mul_assoc]

private lemma tendsto_setIntegral_gt_zero {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {X : Ω₀ → ℕ} (hX : Measurable X) (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀) atTop (𝓝 0) := by
  let f : ℕ → Ω₀ → ℝ := fun k ↦ {ω₀ | n k < X ω₀}.indicator (fun ω₀ ↦ (X ω₀ : ℝ))
  have hconv : (fun k ↦ ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀) = fun k ↦ ∫ ω₀, f k ω₀ ∂P₀ := by
    ext k; exact (integral_indicator (hX measurableSet_Ioi)).symm
  rw [hconv, show (0 : ℝ) = ∫ _ : Ω₀, (0 : ℝ) ∂P₀ by simp]
  refine tendsto_integral_of_dominated_convergence (fun ω₀ ↦ (X ω₀ : ℝ))
    (fun k ↦ (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hX).indicator
      (hX measurableSet_Ioi)).aestronglyMeasurable) hXint
    (fun k ↦ ae_of_all _ fun ω₀ ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _)]
      rw [Set.indicator_apply]; split_ifs <;> simp)
    (ae_of_all _ fun ω₀ ↦ tendsto_const_nhds.congr' (by
      filter_upwards [hn.eventually_ge_atTop (X ω₀)] with k hk; simp [f, hk.not_gt]))

/-- When `m_k ≤ A n_k` and `n_k → ∞` with `E[X] < ∞`, `P(S̃_F ≠ S_F) → 0`. -/
theorem tendsto_measureReal_sumTruncatedLayerCopyCount_ne_of_le {W Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀) {m n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {A : ℝ}
    (hmn : ∀ k, (m k : ℝ) ≤ A * (n k : ℝ)) :
    Tendsto (fun k ↦ (superpositionMeasure P₀ (n k)).real
      {ω | sumTruncatedLayerCopyCount F X Q (n k) (m k) ω ≠
        sumLayerCopyCount F X Q (m k) ω}) atTop (𝓝 0) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := A)).mul (tendsto_setIntegral_gt_zero P₀ hX hXint hn))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  exact (measureReal_sumTruncatedLayerCopyCount_ne_le P₀ F hXQ hXint hk (m k)).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr (hmn k))
      (setIntegral_nonneg (hX measurableSet_Ioi) fun _ _ ↦ Nat.cast_nonneg _))

/-- When `m_k = O(n_k)` and `n_k → ∞` with `E[X] < ∞`, `P(S̃_F ≠ S_F) → 0`. -/
theorem tendsto_measureReal_sumTruncatedLayerCopyCount_ne_of_isBigO {W Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀) {m n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hmn : Asymptotics.IsBigO atTop (fun k ↦ (m k : ℝ)) (fun k ↦ (n k : ℝ))) :
    Tendsto (fun k ↦ (superpositionMeasure P₀ (n k)).real
      {ω | sumTruncatedLayerCopyCount F X Q (n k) (m k) ω ≠
        sumLayerCopyCount F X Q (m k) ω}) atTop (𝓝 0) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hmn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := c)).mul (tendsto_setIntegral_gt_zero P₀ hX hXint hn))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_gt_atTop 0, hc] with k hk hkc
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hkc
  exact (measureReal_sumTruncatedLayerCopyCount_ne_le P₀ F hXQ hXint hk (m k)).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr hkc)
      (setIntegral_nonneg (hX measurableSet_Ioi) fun _ _ ↦ Nat.cast_nonneg _))

/-- When `m_k / n_k → ν` and `n_k → ∞` with `E[X] < ∞`, `P(S̃_F ≠ S_F) → 0`. -/
theorem tendsto_measureReal_sumTruncatedLayerCopyCount_ne_of_div {W Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀) {m n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {ν : ℝ}
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν)) :
    Tendsto (fun k ↦ (superpositionMeasure P₀ (n k)).real
      {ω | sumTruncatedLayerCopyCount F X Q (n k) (m k) ω ≠
        sumLayerCopyCount F X Q (m k) ω}) atTop (𝓝 0) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hdiv.mul (tendsto_setIntegral_gt_zero P₀ hX hXint hn))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  exact measureReal_sumTruncatedLayerCopyCount_ne_le P₀ F hXQ hXint hk (m k)

end Superposition

end Papers.arxiv_2107_02683

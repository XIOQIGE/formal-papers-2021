module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ferguson and Francois G. Meyer,
   "On the Number of Edges of the Frechet Mean and Median Graphs", arXiv:2105.14397,
   https://arxiv.org/abs/2105.14397. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Papers.arxiv_2105_14397.Distances

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Population Fréchet Mean and Median of Inhomogeneous Random Graphs

This module formalizes the population Fréchet mean and median theory on the inhomogeneous
independent-edge random graph probability space `SimpleGraph.inhomogeneousRandomMeasure V p`
equipped with the graph Hamming distance from Daniel Ferguson and François G. Meyer,
*On the Number of Edges of the Fréchet Mean and Median Graphs* (`arXiv:2105.14397`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2105_14397`:

- **Population Fréchet objectives, minimizers, and majority-rule graph**:
  `popFrechet1`, `popFrechet1_def`, `popFrechet1_nonneg`, `popFrechet2`, `popFrechet2_def`,
  `popFrechet2_nonneg`, `IsPopHammingFrechetMean`, `isPopHammingFrechetMean_def`,
  `isPopHammingFrechetMean_iff`, `IsPopHammingFrechetMedian`, `isPopHammingFrechetMedian_def`,
  `isPopHammingFrechetMedian_iff`, `popMajorityRuleGraph`, `popMajorityRuleGraph_def`,
  `popMajorityRuleGraph_adj_iff`, `mem_edgeSet_popMajorityRuleGraph_iff`,
  `mem_edgeFinset_popMajorityRuleGraph_iff`.
- **Population edge-count expectation and variance**:
  `ierExpectationEdgeCount`, `ierExpectationEdgeCount_def`, `ierExpectationEdgeCount_nonneg`,
  `ierVarianceEdgeCount`, `ierVarianceEdgeCount_def`, `ierVarianceEdgeCount_nonneg`,
  `integral_card_edgeFinset_inhomogeneousRandomMeasure`,
  `variance_card_edgeFinset_inhomogeneousRandomMeasure`.
- **Exact population Fréchet identities and coincidence of mean and median**:
  `popFrechet1_eq`, `popFrechet1_bot`, `popFrechet2_eq_sq_add_var`, `popFrechet2_eq`,
  `popFrechet2_bot`, `isPopHammingFrechetMean_iff_isPopHammingFrechetMedian`,
  `isPopHammingFrechetMedian_iff_edgeSet`, `isPopHammingFrechetMean_iff_edgeSet`,
  `isPopHammingFrechetMedian_popMajorityRuleGraph`,
  `isPopHammingFrechetMean_popMajorityRuleGraph`,
  `eq_popMajorityRuleGraph_of_isPopHammingFrechetMedian`,
  `eq_popMajorityRuleGraph_of_isPopHammingFrechetMean`.
- **Majority-rule edge-sum bounds, population Fréchet upper bound, and edge-count bounds**:
  `sum_two_mul_prob_sub_one_le_card_edgeFinset`,
  `sum_two_mul_prob_sub_one_lt_card_edgeFinset`,
  `sum_two_mul_prob_sub_one_nonneg_of_isPopHammingFrechetMedian`,
  `sum_two_mul_prob_sub_one_pos_of_isPopHammingFrechetMedian`,
  `sum_two_mul_prob_sub_one_popMajorityRuleGraph_nonneg`,
  `sum_two_mul_prob_sub_one_popMajorityRuleGraph_pos`,
  `popFrechet2_le_sq_expectation_add_var`,
  `popFrechet2_le_sq_expectation_add_var_of_mean`,
  `popFrechet2_popMajorityRuleGraph_le_sq_expectation_add_var`,
  `popFrechet2_lt_sq_expectation_add_var`,
  `card_edgeFinset_le_two_mul_ierExpectationEdgeCount`,
  `card_edgeFinset_le_two_mul_ierExpectationEdgeCount_of_mean`,
  `card_edgeFinset_popMajorityRuleGraph_lt_two_mul`,
  `exists_popMajorityRuleGraph_strict_bounds_fin_three`.

## Source correspondence

Corresponds to `arXiv:2105.14397` (`sparsity.tex`, §3, §4.2):
- §3 inhomogeneous random graph tightness remark:
  `isPopHammingFrechetMean_iff_isPopHammingFrechetMedian`,
  `card_edgeFinset_le_two_mul_ierExpectationEdgeCount`,
  `card_edgeFinset_le_two_mul_ierExpectationEdgeCount_of_mean`,
  `card_edgeFinset_popMajorityRuleGraph_lt_two_mul`.
- `\label{F2-IER}`, `\label{frechet-population}`, `\label{F2-term1}`:
  `popFrechet1`, `popFrechet2`, `IsPopHammingFrechetMean`, `IsPopHammingFrechetMedian`,
  `popMajorityRuleGraph`, `popFrechet1_eq`, `popFrechet2_eq_sq_add_var`, `popFrechet2_eq`,
  `isPopHammingFrechetMedian_popMajorityRuleGraph`, `isPopHammingFrechetMean_popMajorityRuleGraph`,
  `sum_two_mul_prob_sub_one_nonneg_of_isPopHammingFrechetMedian`,
  `sum_two_mul_prob_sub_one_pos_of_isPopHammingFrechetMedian`,
  `sum_two_mul_prob_sub_one_le_card_edgeFinset`, `sum_two_mul_prob_sub_one_lt_card_edgeFinset`.
- `\label{remark-lemma4}`, `\label{F2-population-bound}`:
  `ierExpectationEdgeCount`, `ierVarianceEdgeCount`,
  `integral_card_edgeFinset_inhomogeneousRandomMeasure`,
  `variance_card_edgeFinset_inhomogeneousRandomMeasure`,
  `popFrechet2_le_sq_expectation_add_var`,
  `popFrechet2_popMajorityRuleGraph_le_sq_expectation_add_var`,
  `popFrechet2_lt_sq_expectation_add_var`.
-/

public section

namespace Papers.arxiv_2105_14397

open MeasureTheory unitInterval SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Population Fréchet Dispersion Functions, Minimizers, and Majority-Rule Graph -/

section Definitions

/-- The population Fréchet dispersion function of order `1` (population median objective)
`∫ G, graphHammingDistReal B G ∂(inhomogeneousRandomMeasure V p)` at `B : SimpleGraph V` under the
inhomogeneous independent-edge random graph law `inhomogeneousRandomMeasure V p`. -/
noncomputable def popFrechet1 {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) : ℝ :=
  ∫ G, graphHammingDistReal B G ∂(inhomogeneousRandomMeasure V p)

/-- Definitional expansion of `popFrechet1`. -/
theorem popFrechet1_def {V : Type*} [Fintype V] (p : Sym2 V → unitInterval) (B : SimpleGraph V) :
    popFrechet1 p B = ∫ G, graphHammingDistReal B G ∂(inhomogeneousRandomMeasure V p) := by
  rfl

/-- `popFrechet1 p B` is nonnegative for every edge-probability assignment `p` and graph `B`. -/
theorem popFrechet1_nonneg {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) :
    0 ≤ popFrechet1 p B := by
  rw [popFrechet1_def]
  exact integral_nonneg fun G ↦ graphHammingDistReal_nonneg B G

/-- The population Fréchet dispersion function of order `2` (population mean objective)
`∫ G, graphHammingDistReal B G ^ 2 ∂(inhomogeneousRandomMeasure V p)` at `B : SimpleGraph V` under
the inhomogeneous independent-edge random graph law `inhomogeneousRandomMeasure V p`. -/
noncomputable def popFrechet2 {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) : ℝ :=
  ∫ G, graphHammingDistReal B G ^ 2 ∂(inhomogeneousRandomMeasure V p)

/-- Definitional expansion of `popFrechet2`. -/
theorem popFrechet2_def {V : Type*} [Fintype V] (p : Sym2 V → unitInterval) (B : SimpleGraph V) :
    popFrechet2 p B = ∫ G, graphHammingDistReal B G ^ 2 ∂(inhomogeneousRandomMeasure V p) := by
  rfl

/-- `popFrechet2 p B` is nonnegative for every edge-probability assignment `p` and graph `B`. -/
theorem popFrechet2_nonneg {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) :
    0 ≤ popFrechet2 p B := by
  rw [popFrechet2_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- A graph `B : SimpleGraph V` is a **population Hamming Fréchet mean** under
`inhomogeneousRandomMeasure V p` if `popFrechet2 p B ≤ popFrechet2 p C` for every
`C : SimpleGraph V`. -/
def IsPopHammingFrechetMean {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) : Prop :=
  ∀ C : SimpleGraph V, popFrechet2 p B ≤ popFrechet2 p C

/-- Definitional expansion of `IsPopHammingFrechetMean`. -/
theorem isPopHammingFrechetMean_def {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) :
    IsPopHammingFrechetMean p B = ∀ C : SimpleGraph V, popFrechet2 p B ≤ popFrechet2 p C := by
  rfl

@[simp, grind =]
theorem isPopHammingFrechetMean_iff {V : Type*} [Fintype V] {p : Sym2 V → unitInterval}
    {B : SimpleGraph V} :
    IsPopHammingFrechetMean p B ↔ ∀ C : SimpleGraph V, popFrechet2 p B ≤ popFrechet2 p C := by
  exact Iff.rfl

/-- A graph `B : SimpleGraph V` is a **population Hamming Fréchet median** under
`inhomogeneousRandomMeasure V p` if `popFrechet1 p B ≤ popFrechet1 p C` for every
`C : SimpleGraph V`. -/
def IsPopHammingFrechetMedian {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) : Prop :=
  ∀ C : SimpleGraph V, popFrechet1 p B ≤ popFrechet1 p C

/-- Definitional expansion of `IsPopHammingFrechetMedian`. -/
theorem isPopHammingFrechetMedian_def {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) :
    IsPopHammingFrechetMedian p B = ∀ C : SimpleGraph V, popFrechet1 p B ≤ popFrechet1 p C := by
  rfl

@[simp, grind =]
theorem isPopHammingFrechetMedian_iff {V : Type*} [Fintype V] {p : Sym2 V → unitInterval}
    {B : SimpleGraph V} :
    IsPopHammingFrechetMedian p B ↔ ∀ C : SimpleGraph V, popFrechet1 p B ≤ popFrechet1 p C := by
  exact Iff.rfl

/-- The population majority-rule graph on `V` associated with edge probabilities
`p : Sym2 V → unitInterval`, containing those non-diagonal pairs `e` with `(1 / 2 : ℝ) < p e`. -/
def popMajorityRuleGraph {V : Type*} (p : Sym2 V → unitInterval) : SimpleGraph V :=
  fromEdgeSet {e : Sym2 V | ¬ e.IsDiag ∧ (1 / 2 : ℝ) < (p e : ℝ)}

/-- Definitional expansion of `popMajorityRuleGraph`. -/
theorem popMajorityRuleGraph_def {V : Type*} (p : Sym2 V → unitInterval) :
    popMajorityRuleGraph p =
      fromEdgeSet {e : Sym2 V | ¬ e.IsDiag ∧ (1 / 2 : ℝ) < (p e : ℝ)} := by
  rfl

@[simp, grind =]
theorem popMajorityRuleGraph_adj_iff {V : Type*} {p : Sym2 V → unitInterval} {u v : V} :
    (popMajorityRuleGraph p).Adj u v ↔ u ≠ v ∧ (1 / 2 : ℝ) < (p s(u, v) : ℝ) := by
  rw [popMajorityRuleGraph_def, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
  tauto

/-- Characterization of membership in `(popMajorityRuleGraph p).edgeSet`. -/
theorem mem_edgeSet_popMajorityRuleGraph_iff {V : Type*} {p : Sym2 V → unitInterval}
    {e : Sym2 V} :
    e ∈ (popMajorityRuleGraph p).edgeSet ↔ ¬ e.IsDiag ∧ (1 / 2 : ℝ) < (p e : ℝ) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, popMajorityRuleGraph_adj_iff, Sym2.mk_isDiag_iff]

/-- Characterization of membership in `(popMajorityRuleGraph p).edgeFinset`. -/
theorem mem_edgeFinset_popMajorityRuleGraph_iff {V : Type*} {p : Sym2 V → unitInterval}
    [Fintype (popMajorityRuleGraph p).edgeSet] {e : Sym2 V} :
    e ∈ (popMajorityRuleGraph p).edgeFinset ↔ ¬ e.IsDiag ∧ (1 / 2 : ℝ) < (p e : ℝ) := by
  rw [mem_edgeFinset, mem_edgeSet_popMajorityRuleGraph_iff]

end Definitions

/-! ### 2. Population Edge-Count Expectation and Variance, and Exact Fréchet Identities -/

section MomentsAndIdentities

/-- The expected number of edges `∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)` of a random graph sampled
from `inhomogeneousRandomMeasure V p`. -/
noncomputable def ierExpectationEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : ℝ :=
  ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)

/-- Definitional expansion of `ierExpectationEdgeCount`. -/
theorem ierExpectationEdgeCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    ierExpectationEdgeCount p = ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) := by
  rfl

/-- `ierExpectationEdgeCount p` is always nonnegative. -/
theorem ierExpectationEdgeCount_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    0 ≤ ierExpectationEdgeCount p := by
  rw [ierExpectationEdgeCount_def]
  exact Finset.sum_nonneg fun e _ ↦ (p e).2.1

/-- The variance `∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) * (1 - (p e : ℝ))` of the number of edges of
a random graph sampled from `inhomogeneousRandomMeasure V p`. -/
noncomputable def ierVarianceEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) : ℝ :=
  ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) * (1 - (p e : ℝ))

/-- Definitional expansion of `ierVarianceEdgeCount`. -/
theorem ierVarianceEdgeCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    ierVarianceEdgeCount p = ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) * (1 - (p e : ℝ)) := by
  rfl

/-- `ierVarianceEdgeCount p` is always nonnegative. -/
theorem ierVarianceEdgeCount_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    0 ≤ ierVarianceEdgeCount p := by
  rw [ierVarianceEdgeCount_def]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (p e).2.1 (sub_nonneg.mpr (p e).2.2)

/-- The expected edge count `∫ G, (G.edgeFinset.card : ℝ) ∂(inhomogeneousRandomMeasure V p)` equals
`ierExpectationEdgeCount p`. -/
theorem integral_card_edgeFinset_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V] [∀ G : SimpleGraph V, Fintype G.edgeSet]
    (p : Sym2 V → unitInterval) :
    ∫ G, (G.edgeFinset.card : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ierExpectationEdgeCount p := by
  have hcard : ∀ G : SimpleGraph V, (G.edgeFinset.card : ℝ) = (G.edgeSet.ncard : ℝ) :=
    fun G ↦ by rw [← Set.ncard_coe_finset, coe_edgeFinset]
  simp_rw [hcard]
  rw [integral_ncard_edgeSet_inhomogeneousRandomMeasure, ierExpectationEdgeCount_def]

private lemma filter_nonDiagSym2Finset_mem_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [Fintype G.edgeSet] :
    (nonDiagSym2Finset V).filter (· ∈ G.edgeSet) = G.edgeFinset := by
  ext e
  simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩

private def mismatchEvent {V : Type*} (B : SimpleGraph V) (e : Sym2 V) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | ¬ (e ∈ B.edgeSet ↔ e ∈ G.edgeSet)}

private noncomputable def mismatchInd {V : Type*} (B : SimpleGraph V) (e : Sym2 V)
    (G : SimpleGraph V) : ℝ :=
  (mismatchEvent B e).indicator 1 G

private noncomputable def mismatchProb {V : Type*} (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) (e : Sym2 V) : ℝ :=
  @ite ℝ (e ∈ B.edgeSet) (Classical.propDecidable _) (1 - (p e : ℝ)) (p e : ℝ)

private lemma mismatchProb_eq_ite {V : Type*} (p : Sym2 V → unitInterval) (B : SimpleGraph V)
    [DecidablePred (· ∈ B.edgeSet)] (e : Sym2 V) :
    mismatchProb p B e = if e ∈ B.edgeSet then 1 - (p e : ℝ) else (p e : ℝ) := by
  dsimp only [mismatchProb]
  by_cases h : e ∈ B.edgeSet <;> simp [h]

private lemma mismatchProb_nonneg {V : Type*} (p : Sym2 V → unitInterval) (B : SimpleGraph V)
    (e : Sym2 V) :
    0 ≤ mismatchProb p B e := by
  classical
  rw [mismatchProb_eq_ite]
  split_ifs
  · exact sub_nonneg.mpr (p e).2.2
  · exact (p e).2.1

private lemma mismatchProb_mul_one_sub {V : Type*} (p : Sym2 V → unitInterval) (B : SimpleGraph V)
    (e : Sym2 V) :
    mismatchProb p B e * (1 - mismatchProb p B e) = (p e : ℝ) * (1 - (p e : ℝ)) := by
  classical
  rw [mismatchProb_eq_ite]
  split_ifs <;> ring

private lemma mismatchInd_mul_self {V : Type*} (B : SimpleGraph V) (e : Sym2 V)
    (G : SimpleGraph V) :
    mismatchInd B e G * mismatchInd B e G = mismatchInd B e G := by
  dsimp only [mismatchInd]
  by_cases h : G ∈ mismatchEvent B e <;> simp [h]

private lemma mismatchInd_mul {V : Type*} (B : SimpleGraph V) (e₁ e₂ : Sym2 V)
    (G : SimpleGraph V) :
    mismatchInd B e₁ G * mismatchInd B e₂ G =
      (mismatchEvent B e₁ ∩ mismatchEvent B e₂).indicator 1 G := by
  dsimp only [mismatchInd]
  by_cases h₁ : G ∈ mismatchEvent B e₁ <;> by_cases h₂ : G ∈ mismatchEvent B e₂ <;> simp [h₁, h₂]

private lemma graphHammingDistReal_eq_sum_mismatchInd {V : Type*} [Fintype V] [DecidableEq V]
    (B G : SimpleGraph V) :
    graphHammingDistReal B G = ∑ e ∈ nonDiagSym2Finset V, mismatchInd B e G := by
  classical
  rw [graphHammingDistReal_def, graphHammingDist_def]
  have hfilter :
      symmDiff B.edgeFinset G.edgeFinset =
        (nonDiagSym2Finset V).filter (fun e ↦ G ∈ mismatchEvent B e) := by
    ext e
    rw [Finset.mem_symmDiff, Finset.mem_filter, mem_nonDiagSym2Finset_iff]
    simp only [mem_edgeFinset, mismatchEvent, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hB, hG⟩ | ⟨hG, hB⟩)
      · exact ⟨B.not_isDiag_of_mem_edgeSet hB, fun h ↦ hG (h.mp hB)⟩
      · exact ⟨G.not_isDiag_of_mem_edgeSet hG, fun h ↦ hB (h.mpr hG)⟩
    · rintro ⟨_, hne⟩
      by_cases hB : e ∈ B.edgeSet
      · exact Or.inl ⟨hB, fun hG ↦ hne ⟨fun _ ↦ hG, fun _ ↦ hB⟩⟩
      · exact Or.inr
          ⟨by by_contra hG; exact hne ⟨fun h ↦ (hB h).elim, fun h ↦ (hG h).elim⟩, hB⟩
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [mismatchInd]
  by_cases h : G ∈ mismatchEvent B e <;> simp [h]

private lemma inhomogeneousRandomMeasure_real_mismatchEvent_finset {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (B : SimpleGraph V) {S : Finset (Sym2 V)}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | ∀ e ∈ S, G ∈ mismatchEvent B e} =
      ∏ e ∈ S, mismatchProb p B e := by
  classical
  let A : Finset (Sym2 V) := S.filter (· ∉ B.edgeSet)
  let C : Finset (Sym2 V) := S.filter (· ∈ B.edgeSet)
  have hA : ∀ e ∈ A, ¬ e.IsDiag := fun e he ↦ hS e (Finset.mem_filter.mp he).1
  have hC : ∀ e ∈ C, ¬ e.IsDiag := fun e he ↦ hS e (Finset.mem_filter.mp he).1
  have hdisj : Disjoint A C :=
    Finset.disjoint_left.mpr fun e heA heC ↦
      (Finset.mem_filter.mp heA).2 (Finset.mem_filter.mp heC).2
  have hset :
      {G : SimpleGraph V | ∀ e ∈ S, G ∈ mismatchEvent B e} =
        {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ C, e ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_ofPred_eq, mismatchEvent, A, C, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun e ⟨heS, heB⟩ ↦ ?_, fun e ⟨heS, heB⟩ heG ↦ ?_⟩
      · by_contra heG
        exact h e heS ⟨fun h' ↦ (heB h').elim, fun h' ↦ (heG h').elim⟩
      · exact h e heS ⟨fun _ ↦ heG, fun _ ↦ heB⟩
    · rintro ⟨hA', hC'⟩ e heS hiff
      by_cases heB : e ∈ B.edgeSet
      · exact hC' e ⟨heS, heB⟩ (hiff.mp heB)
      · exact heB (hiff.mpr (hA' e ⟨heS, heB⟩))
  have hprod :
      (∏ e ∈ A, (p e : ℝ)) * (∏ e ∈ C, (1 - (p e : ℝ))) = ∏ e ∈ S, mismatchProb p B e := by
    simp_rw [mismatchProb_eq_ite]
    rw [Finset.prod_ite, mul_comm]
  have hnn : 0 ≤ ∏ e ∈ S, mismatchProb p B e :=
    Finset.prod_nonneg fun e _ ↦ mismatchProb_nonneg p B e
  rw [measureReal_def, hset, inhomogeneousRandomMeasure_cylinder p hA hC hdisj, hprod,
    ENNReal.toReal_ofReal hnn]

private lemma integral_mismatchInd {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) {e : Sym2 V} (he : ¬ e.IsDiag) :
    ∫ G, mismatchInd B e G ∂(inhomogeneousRandomMeasure V p) = mismatchProb p B e := by
  classical
  dsimp only [mismatchInd]
  rw [integral_indicator_one (Set.toFinite _).measurableSet]
  by_cases heB : e ∈ B.edgeSet
  · have hset :
        mismatchEvent B e =
          {G : SimpleGraph V | ∀ e' ∈ ({e} : Finset (Sym2 V)), G ∈ mismatchEvent B e'} := by
      ext G; simp
    rw [hset, inhomogeneousRandomMeasure_real_mismatchEvent_finset p B
      (fun e' he' ↦ (Finset.mem_singleton.mp he') ▸ he), Finset.prod_singleton]
  · have hset : mismatchEvent B e = {G : SimpleGraph V | e ∈ G.edgeSet} := by
      ext G
      simp [mismatchEvent, heB]
    rw [hset, inhomogeneousRandomMeasure_real_edge_mem p he, mismatchProb_eq_ite, ite_eq_right heB]

private lemma integral_mismatchInd_mul {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (B : SimpleGraph V) {e₁ e₂ : Sym2 V} (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag)
    [Decidable (e₁ = e₂)] :
    ∫ G, mismatchInd B e₁ G * mismatchInd B e₂ G ∂(inhomogeneousRandomMeasure V p) =
      mismatchProb p B e₁ * mismatchProb p B e₂ +
        if e₁ = e₂ then mismatchProb p B e₁ * (1 - mismatchProb p B e₁) else 0 := by
  by_cases h : e₁ = e₂
  · subst h
    simp_rw [mismatchInd_mul_self]
    rw [integral_mismatchInd p B he₁]
    simp only [↓reduceIte]
    ring
  · simp_rw [mismatchInd_mul]
    rw [integral_indicator_one (Set.toFinite _).measurableSet, ite_eq_right h, add_zero]
    classical
    have hset :
        mismatchEvent B e₁ ∩ mismatchEvent B e₂ =
          {G : SimpleGraph V | ∀ e' ∈ ({e₁, e₂} : Finset (Sym2 V)), G ∈ mismatchEvent B e'} := by
      ext G
      simp
    rw [hset, inhomogeneousRandomMeasure_real_mismatchEvent_finset p B (fun e' he' ↦ by
      rcases Finset.mem_insert.mp he' with rfl | he'
      · exact he₁
      · exact (Finset.mem_singleton.mp he') ▸ he₂), Finset.prod_pair h]

private lemma popFrechet1_eq_sum_mismatchProb {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (B : SimpleGraph V) :
    popFrechet1 p B = ∑ e ∈ nonDiagSym2Finset V, mismatchProb p B e := by
  rw [popFrechet1_def]
  simp_rw [graphHammingDistReal_eq_sum_mismatchInd]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun e he ↦
    integral_mismatchInd p B (mem_nonDiagSym2Finset_iff.mp he)

/-- Exact closed-form evaluation of `popFrechet1 p B` in terms of `ierExpectationEdgeCount p` and
`∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1)`. -/
theorem popFrechet1_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (B : SimpleGraph V) [iB : Fintype B.edgeSet] :
    popFrechet1 p B = ierExpectationEdgeCount p - ∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1) := by
  let _instPred : DecidablePred (· ∈ B.edgeSet) := Classical.decPred (· ∈ B.edgeSet)
  rw [popFrechet1_eq_sum_mismatchProb, ierExpectationEdgeCount_def]
  have hterm : ∀ e ∈ nonDiagSym2Finset V,
      mismatchProb p B e = (p e : ℝ) - if e ∈ B.edgeSet then 2 * (p e : ℝ) - 1 else 0 := by
    intro e _
    rw [mismatchProb_eq_ite]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    @filter_nonDiagSym2Finset_mem_edgeSet V _ _ B _instPred iB]

/-- At the edgeless graph `⊥`, `popFrechet1 p ⊥` equals `ierExpectationEdgeCount p`. -/
@[simp]
theorem popFrechet1_bot {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval) :
    popFrechet1 p ⊥ = ierExpectationEdgeCount p := by
  rw [popFrechet1_eq]
  simp

/-- Exact bias-variance decomposition of `popFrechet2 p B` into `popFrechet1 p B ^ 2` plus
`ierVarianceEdgeCount p`. -/
theorem popFrechet2_eq_sq_add_var {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (B : SimpleGraph V) :
    popFrechet2 p B = popFrechet1 p B ^ 2 + ierVarianceEdgeCount p := by
  have hsq : ∀ G : SimpleGraph V,
      graphHammingDistReal B G ^ 2 =
        ∑ e₁ ∈ nonDiagSym2Finset V, ∑ e₂ ∈ nonDiagSym2Finset V,
          mismatchInd B e₁ G * mismatchInd B e₂ G := by
    intro G
    rw [graphHammingDistReal_eq_sum_mismatchInd, sq, Finset.sum_mul_sum]
  rw [popFrechet2_def]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hrow : ∀ e₁ ∈ nonDiagSym2Finset V,
      ∫ G, (∑ e₂ ∈ nonDiagSym2Finset V, mismatchInd B e₁ G * mismatchInd B e₂ G)
          ∂(inhomogeneousRandomMeasure V p) =
        (∑ e₂ ∈ nonDiagSym2Finset V, mismatchProb p B e₁ * mismatchProb p B e₂) +
          (p e₁ : ℝ) * (1 - (p e₁ : ℝ)) := by
    intro e₁ he₁
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hinter : ∀ e₂ ∈ nonDiagSym2Finset V,
        ∫ G, mismatchInd B e₁ G * mismatchInd B e₂ G ∂(inhomogeneousRandomMeasure V p) =
          mismatchProb p B e₁ * mismatchProb p B e₂ +
            if e₁ = e₂ then mismatchProb p B e₁ * (1 - mismatchProb p B e₁) else 0 :=
      fun e₂ he₂ ↦ integral_mismatchInd_mul p B
        (mem_nonDiagSym2Finset_iff.mp he₁) (mem_nonDiagSym2Finset_iff.mp he₂)
    rw [Finset.sum_congr rfl hinter, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left he₁,
      mismatchProb_mul_one_sub]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.sum_mul_sum, ← sq,
    ← popFrechet1_eq_sum_mismatchProb, ierVarianceEdgeCount_def]

/-- Explicit closed-form formula for `popFrechet2 p B` in terms of `ierExpectationEdgeCount p`,
`∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1)`, and `ierVarianceEdgeCount p`. -/
theorem popFrechet2_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (B : SimpleGraph V) [Fintype B.edgeSet] :
    popFrechet2 p B =
      (ierExpectationEdgeCount p - ∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1)) ^ 2 +
        ierVarianceEdgeCount p := by
  rw [popFrechet2_eq_sq_add_var, popFrechet1_eq]

/-- At the edgeless graph `⊥`, `popFrechet2 p ⊥` equals
`ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p`. -/
@[simp]
theorem popFrechet2_bot {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval) :
    popFrechet2 p ⊥ = ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p := by
  rw [popFrechet2_eq_sq_add_var, popFrechet1_bot]

/-- The variance of `(G.edgeFinset.card : ℝ)` under `inhomogeneousRandomMeasure V p` equals
`ierVarianceEdgeCount p`. -/
theorem variance_card_edgeFinset_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V] [∀ G : SimpleGraph V, Fintype G.edgeSet]
    (p : Sym2 V → unitInterval) :
    ∫ G, ((G.edgeFinset.card : ℝ) - ierExpectationEdgeCount p) ^ 2
        ∂(inhomogeneousRandomMeasure V p) =
      ierVarianceEdgeCount p := by
  set μ := inhomogeneousRandomMeasure V p
  set m := ierExpectationEdgeCount p
  have hexp : ∀ G : SimpleGraph V,
      ((G.edgeFinset.card : ℝ) - m) ^ 2 =
        ((G.edgeFinset.card : ℝ) ^ 2 - 2 * m * (G.edgeFinset.card : ℝ)) + m ^ 2 := by
    intro G
    ring
  have hsq : ∫ G, (G.edgeFinset.card : ℝ) ^ 2 ∂μ = m ^ 2 + ierVarianceEdgeCount p := by
    have hbot : ∀ G : SimpleGraph V, (G.edgeFinset.card : ℝ) ^ 2 = graphHammingDistReal ⊥ G ^ 2 :=
      fun G ↦ by rw [graphHammingDistReal_def, graphHammingDist_bot_left]
    simp_rw [hbot]
    rw [← popFrechet2_def, popFrechet2_bot]
  simp_rw [hexp]
  rw [integral_add Integrable.of_finite (integrable_const _),
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hsq,
    integral_card_edgeFinset_inhomogeneousRandomMeasure]
  ring

end MomentsAndIdentities

/-! ### 3. Coincidence of Population Mean and Median and Majority-Rule Characterization -/

section MeanMedianAndMajorityRule

/-- Under `inhomogeneousRandomMeasure V p` equipped with the graph Hamming distance, the population
Fréchet mean and population Fréchet median predicates coincide. -/
theorem isPopHammingFrechetMean_iff_isPopHammingFrechetMedian {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} {B : SimpleGraph V} :
    IsPopHammingFrechetMean p B ↔ IsPopHammingFrechetMedian p B := by
  classical
  rw [isPopHammingFrechetMean_iff, isPopHammingFrechetMedian_iff]
  refine forall_congr' fun C ↦ ?_
  rw [popFrechet2_eq_sq_add_var, popFrechet2_eq_sq_add_var, add_le_add_iff_right,
    sq_le_sq₀ (popFrechet1_nonneg p B) (popFrechet1_nonneg p C)]

private lemma sum_two_mul_prob_sub_one_eq_sum_nonDiag {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (B : SimpleGraph V) [DecidablePred (· ∈ B.edgeSet)]
    [Fintype B.edgeSet] :
    ∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1) =
      ∑ e ∈ nonDiagSym2Finset V, if e ∈ B.edgeSet then 2 * (p e : ℝ) - 1 else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, filter_nonDiagSym2Finset_mem_edgeSet]

private lemma term_le_popMajorityRuleGraph {V : Type*} (p : Sym2 V → unitInterval)
    (C : SimpleGraph V) [DecidablePred (· ∈ C.edgeSet)]
    [DecidablePred (· ∈ (popMajorityRuleGraph p).edgeSet)] {e : Sym2 V} (he : ¬ e.IsDiag) :
    (if e ∈ C.edgeSet then 2 * (p e : ℝ) - 1 else 0) ≤
      if e ∈ (popMajorityRuleGraph p).edgeSet then 2 * (p e : ℝ) - 1 else 0 := by
  by_cases hM : e ∈ (popMajorityRuleGraph p).edgeSet
  · have hgt : (1 / 2 : ℝ) < (p e : ℝ) := (mem_edgeSet_popMajorityRuleGraph_iff.mp hM).2
    rw [ite_eq_left hM]
    split_ifs <;> linarith
  · have hle : (p e : ℝ) ≤ 1 / 2 := by
      by_contra hlt
      exact hM (mem_edgeSet_popMajorityRuleGraph_iff.mpr ⟨he, not_le.mp hlt⟩)
    rw [ite_eq_right hM]
    split_ifs <;> linarith

/-- `popMajorityRuleGraph p` is a population Hamming Fréchet median under
`inhomogeneousRandomMeasure V p`. -/
theorem isPopHammingFrechetMedian_popMajorityRuleGraph {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    IsPopHammingFrechetMedian p (popMajorityRuleGraph p) := by
  classical
  rw [isPopHammingFrechetMedian_iff]
  intro C
  rw [popFrechet1_eq, popFrechet1_eq, sub_le_sub_iff_left, sum_two_mul_prob_sub_one_eq_sum_nonDiag,
    sum_two_mul_prob_sub_one_eq_sum_nonDiag]
  exact Finset.sum_le_sum fun e he ↦
    term_le_popMajorityRuleGraph p C (mem_nonDiagSym2Finset_iff.mp he)

/-- `popMajorityRuleGraph p` is a population Hamming Fréchet mean under
`inhomogeneousRandomMeasure V p`. -/
theorem isPopHammingFrechetMean_popMajorityRuleGraph {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    IsPopHammingFrechetMean p (popMajorityRuleGraph p) :=
  isPopHammingFrechetMean_iff_isPopHammingFrechetMedian.mpr
    (isPopHammingFrechetMedian_popMajorityRuleGraph p)

/-- Exact edge-level characterization of population Hamming Fréchet medians: `M` minimizes
`popFrechet1 p` if and only if every edge of `M` has probability at least `1 / 2` and `M` contains
every non-diagonal pair of probability strictly greater than `1 / 2`. -/
theorem isPopHammingFrechetMedian_iff_edgeSet {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} {M : SimpleGraph V} :
    IsPopHammingFrechetMedian p M ↔
      (∀ e ∈ M.edgeSet, (1 / 2 : ℝ) ≤ (p e : ℝ)) ∧
        (∀ e, ¬ e.IsDiag → (1 / 2 : ℝ) < (p e : ℝ) → e ∈ M.edgeSet) := by
  classical
  let M₀ := popMajorityRuleGraph p
  have hM₀ : IsPopHammingFrechetMedian p M₀ := isPopHammingFrechetMedian_popMajorityRuleGraph p
  constructor
  · intro hM
    have hle₁ : popFrechet1 p M ≤ popFrechet1 p M₀ := isPopHammingFrechetMedian_iff.mp hM M₀
    have hle₂ : popFrechet1 p M₀ ≤ popFrechet1 p M := isPopHammingFrechetMedian_iff.mp hM₀ M
    have heq_pop : popFrechet1 p M = popFrechet1 p M₀ := le_antisymm hle₁ hle₂
    rw [popFrechet1_eq, popFrechet1_eq, sub_right_inj, sum_two_mul_prob_sub_one_eq_sum_nonDiag,
      sum_two_mul_prob_sub_one_eq_sum_nonDiag] at heq_pop
    have hterm_eq : ∀ e ∈ nonDiagSym2Finset V,
        (if e ∈ M.edgeSet then 2 * (p e : ℝ) - 1 else 0) =
          if e ∈ M₀.edgeSet then 2 * (p e : ℝ) - 1 else 0 :=
      (Finset.sum_eq_sum_iff_of_le fun e he ↦
        term_le_popMajorityRuleGraph p M (mem_nonDiagSym2Finset_iff.mp he)).mp heq_pop
    refine ⟨fun e heM ↦ ?_, fun e hnd hgt ↦ ?_⟩
    · have hnd : ¬ e.IsDiag := M.not_isDiag_of_mem_edgeSet heM
      have heq := hterm_eq e (mem_nonDiagSym2Finset_iff.mpr hnd)
      rw [ite_eq_left heM] at heq
      by_cases heM₀ : e ∈ M₀.edgeSet
      · exact (mem_edgeSet_popMajorityRuleGraph_iff.mp heM₀).2.le
      · rw [ite_eq_right heM₀] at heq
        linarith
    · have heM₀ : e ∈ M₀.edgeSet := mem_edgeSet_popMajorityRuleGraph_iff.mpr ⟨hnd, hgt⟩
      have heq := hterm_eq e (mem_nonDiagSym2Finset_iff.mpr hnd)
      rw [ite_eq_left heM₀] at heq
      by_contra heM
      rw [ite_eq_right heM] at heq
      linarith
  · rintro ⟨hge, hgt_mem⟩
    have heq : popFrechet1 p M = popFrechet1 p M₀ := by
      rw [popFrechet1_eq, popFrechet1_eq, sub_right_inj, sum_two_mul_prob_sub_one_eq_sum_nonDiag,
        sum_two_mul_prob_sub_one_eq_sum_nonDiag]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnd : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp he
      by_cases heM₀ : e ∈ M₀.edgeSet
      · have hgt : (1 / 2 : ℝ) < (p e : ℝ) := (mem_edgeSet_popMajorityRuleGraph_iff.mp heM₀).2
        rw [ite_eq_left (hgt_mem e hnd hgt), ite_eq_left heM₀]
      · rw [ite_eq_right heM₀]
        by_cases heM : e ∈ M.edgeSet
        · have hle : (p e : ℝ) ≤ 1 / 2 := by
            by_contra hlt
            exact heM₀ (mem_edgeSet_popMajorityRuleGraph_iff.mpr ⟨hnd, not_le.mp hlt⟩)
          rw [ite_eq_left heM]
          linarith [hge e heM]
        · rw [ite_eq_right heM]
    rw [isPopHammingFrechetMedian_iff]
    intro C
    rw [heq]
    exact isPopHammingFrechetMedian_iff.mp hM₀ C

/-- Exact edge-level characterization of population Hamming Fréchet means. -/
theorem isPopHammingFrechetMean_iff_edgeSet {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} {M : SimpleGraph V} :
    IsPopHammingFrechetMean p M ↔
      (∀ e ∈ M.edgeSet, (1 / 2 : ℝ) ≤ (p e : ℝ)) ∧
        (∀ e, ¬ e.IsDiag → (1 / 2 : ℝ) < (p e : ℝ) → e ∈ M.edgeSet) :=
  isPopHammingFrechetMean_iff_isPopHammingFrechetMedian.trans isPopHammingFrechetMedian_iff_edgeSet

/-- When no non-diagonal edge probability equals `1 / 2`, `popMajorityRuleGraph p` is the unique
population Hamming Fréchet median. -/
theorem eq_popMajorityRuleGraph_of_isPopHammingFrechetMedian {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} (htie : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≠ 1 / 2)
    {M : SimpleGraph V} (hM : IsPopHammingFrechetMedian p M) :
    M = popMajorityRuleGraph p := by
  obtain ⟨hge, hgt_mem⟩ := isPopHammingFrechetMedian_iff_edgeSet.mp hM
  rw [← edgeSet_inj]
  ext e
  rw [mem_edgeSet_popMajorityRuleGraph_iff]
  refine ⟨fun heM ↦ ?_, fun ⟨hnd, hgt⟩ ↦ hgt_mem e hnd hgt⟩
  have hnd : ¬ e.IsDiag := M.not_isDiag_of_mem_edgeSet heM
  exact ⟨hnd, lt_of_le_of_ne (hge e heM) (htie e hnd).symm⟩

/-- When no non-diagonal edge probability equals `1 / 2`, `popMajorityRuleGraph p` is the unique
population Hamming Fréchet mean. -/
theorem eq_popMajorityRuleGraph_of_isPopHammingFrechetMean {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} (htie : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≠ 1 / 2)
    {M : SimpleGraph V} (hM : IsPopHammingFrechetMean p M) :
    M = popMajorityRuleGraph p :=
  eq_popMajorityRuleGraph_of_isPopHammingFrechetMedian htie
    (isPopHammingFrechetMean_iff_isPopHammingFrechetMedian.mp hM)

end MeanMedianAndMajorityRule

/-! ### 4. Majority-Rule Edge-Sum Bounds, Population Fréchet Bound, and Edge-Count Bounds -/

section PopulationBounds

/-- For any finite simple graph `B`, `∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1)` is bounded above by
`(B.edgeFinset.card : ℝ)`. -/
theorem sum_two_mul_prob_sub_one_le_card_edgeFinset {V : Type*}
    (p : Sym2 V → unitInterval) (B : SimpleGraph V) [Fintype B.edgeSet] :
    ∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1) ≤ (B.edgeFinset.card : ℝ) := by
  calc
    ∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1)
        ≤ ∑ _e ∈ B.edgeFinset, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ by linarith [(p e).2.2]
    _ = (B.edgeFinset.card : ℝ) := by simp

/-- If `B` has at least one edge and every edge of `B` has probability strictly less than `1`, then
`∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1) < (B.edgeFinset.card : ℝ)`. -/
theorem sum_two_mul_prob_sub_one_lt_card_edgeFinset {V : Type*}
    (p : Sym2 V → unitInterval) (B : SimpleGraph V) [Fintype B.edgeSet]
    (hne : B.edgeFinset.Nonempty) (hlt : ∀ e ∈ B.edgeSet, (p e : ℝ) < 1) :
    ∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1) < (B.edgeFinset.card : ℝ) := by
  calc
    ∑ e ∈ B.edgeFinset, (2 * (p e : ℝ) - 1)
        < ∑ _e ∈ B.edgeFinset, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun e he ↦ by
            linarith [hlt e (mem_edgeFinset.mp he)]
    _ = (B.edgeFinset.card : ℝ) := by simp

/-- For any population Hamming Fréchet median `M`, `0 ≤ ∑ e ∈ M.edgeFinset, (2 * (p e : ℝ) - 1)`. -/
theorem sum_two_mul_prob_sub_one_nonneg_of_isPopHammingFrechetMedian {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} {M : SimpleGraph V} [Fintype M.edgeSet]
    (hM : IsPopHammingFrechetMedian p M) :
    0 ≤ ∑ e ∈ M.edgeFinset, (2 * (p e : ℝ) - 1) := by
  obtain ⟨hge, -⟩ := isPopHammingFrechetMedian_iff_edgeSet.mp hM
  exact Finset.sum_nonneg fun e he ↦ by linarith [hge e (mem_edgeFinset.mp he)]

/-- For `popMajorityRuleGraph p`, `0 ≤ ∑ e ∈ (popMajorityRuleGraph p).edgeFinset, (2 * p e - 1)`.
-/
theorem sum_two_mul_prob_sub_one_popMajorityRuleGraph_nonneg {V : Type*}
    (p : Sym2 V → unitInterval) [Fintype (popMajorityRuleGraph p).edgeSet] :
    0 ≤ ∑ e ∈ (popMajorityRuleGraph p).edgeFinset, (2 * (p e : ℝ) - 1) :=
  Finset.sum_nonneg fun e he ↦ by
    linarith [(mem_edgeFinset_popMajorityRuleGraph_iff.mp he).2]

/-- Whenever at least one non-diagonal pair has probability strictly greater than `1 / 2`, every
population Hamming Fréchet median `M` satisfies `0 < ∑ e ∈ M.edgeFinset, (2 * (p e : ℝ) - 1)`. -/
theorem sum_two_mul_prob_sub_one_pos_of_isPopHammingFrechetMedian {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} {M : SimpleGraph V} [Fintype M.edgeSet]
    (hM : IsPopHammingFrechetMedian p M) (hne : ∃ e, ¬ e.IsDiag ∧ (1 / 2 : ℝ) < (p e : ℝ)) :
    0 < ∑ e ∈ M.edgeFinset, (2 * (p e : ℝ) - 1) := by
  obtain ⟨hge, hgt_mem⟩ := isPopHammingFrechetMedian_iff_edgeSet.mp hM
  obtain ⟨e₀, hnd₀, hgt₀⟩ := hne
  refine Finset.sum_pos' (fun e he ↦ by linarith [hge e (mem_edgeFinset.mp he)])
    ⟨e₀, mem_edgeFinset.mpr (hgt_mem e₀ hnd₀ hgt₀), by linarith⟩

/-- When `(popMajorityRuleGraph p).edgeFinset` is nonempty,
`0 < ∑ e ∈ (popMajorityRuleGraph p).edgeFinset, (2 * (p e : ℝ) - 1)`. -/
theorem sum_two_mul_prob_sub_one_popMajorityRuleGraph_pos {V : Type*}
    (p : Sym2 V → unitInterval) [Fintype (popMajorityRuleGraph p).edgeSet]
    (hne : (popMajorityRuleGraph p).edgeFinset.Nonempty) :
    0 < ∑ e ∈ (popMajorityRuleGraph p).edgeFinset, (2 * (p e : ℝ) - 1) :=
  Finset.sum_pos (fun e he ↦ by
    linarith [(mem_edgeFinset_popMajorityRuleGraph_iff.mp he).2]) hne

/-- Upper bound on `popFrechet2 p M` at any population Hamming Fréchet median `M`:
`popFrechet2 p M ≤ ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p`. -/
theorem popFrechet2_le_sq_expectation_add_var {V : Type*} [Fintype V] [DecidableEq V]
    {p : Sym2 V → unitInterval} {M : SimpleGraph V} (hM : IsPopHammingFrechetMedian p M) :
    popFrechet2 p M ≤ ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p := by
  have hle : popFrechet1 p M ≤ ierExpectationEdgeCount p := by
    simpa only [popFrechet1_bot] using isPopHammingFrechetMedian_iff.mp hM ⊥
  rw [popFrechet2_eq_sq_add_var]
  gcongr
  exact popFrechet1_nonneg p M

/-- Upper bound on `popFrechet2 p M` at any population Hamming Fréchet mean `M`. -/
theorem popFrechet2_le_sq_expectation_add_var_of_mean {V : Type*} [Fintype V] [DecidableEq V]
    {p : Sym2 V → unitInterval} {M : SimpleGraph V} (hM : IsPopHammingFrechetMean p M) :
    popFrechet2 p M ≤ ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p :=
  popFrechet2_le_sq_expectation_add_var
    (isPopHammingFrechetMean_iff_isPopHammingFrechetMedian.mp hM)

/-- Specialization of `popFrechet2_le_sq_expectation_add_var` to `popMajorityRuleGraph p`. -/
theorem popFrechet2_popMajorityRuleGraph_le_sq_expectation_add_var {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) :
    popFrechet2 p (popMajorityRuleGraph p) ≤
      ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p :=
  popFrechet2_le_sq_expectation_add_var (isPopHammingFrechetMedian_popMajorityRuleGraph p)

/-- Whenever at least one non-diagonal pair has probability strictly greater than `1 / 2`, every
population Hamming Fréchet median `M` satisfies the strict upper bound
`popFrechet2 p M < ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p`. -/
theorem popFrechet2_lt_sq_expectation_add_var {V : Type*} [Fintype V] [DecidableEq V]
    {p : Sym2 V → unitInterval} {M : SimpleGraph V} (hM : IsPopHammingFrechetMedian p M)
    (hne : ∃ e, ¬ e.IsDiag ∧ (1 / 2 : ℝ) < (p e : ℝ)) :
    popFrechet2 p M < ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p := by
  classical
  have hpos : 0 < ∑ e ∈ M.edgeFinset, (2 * (p e : ℝ) - 1) :=
    sum_two_mul_prob_sub_one_pos_of_isPopHammingFrechetMedian hM hne
  have hlt : popFrechet1 p M < ierExpectationEdgeCount p := by
    rw [popFrechet1_eq]
    linarith
  rw [popFrechet2_eq_sq_add_var]
  gcongr
  exact popFrechet1_nonneg p M

/-- Every population Hamming Fréchet median `M` has at most `2 * ierExpectationEdgeCount p` edges.
-/
theorem card_edgeFinset_le_two_mul_ierExpectationEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    {p : Sym2 V → unitInterval} {M : SimpleGraph V} [Fintype M.edgeSet]
    (hM : IsPopHammingFrechetMedian p M) :
    (M.edgeFinset.card : ℝ) ≤ 2 * ierExpectationEdgeCount p := by
  obtain ⟨hge, -⟩ := isPopHammingFrechetMedian_iff_edgeSet.mp hM
  have hsub : M.edgeFinset ⊆ nonDiagSym2Finset V := fun e he ↦
    mem_nonDiagSym2Finset_iff.mpr (M.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
  have hsum_le :
      (M.edgeFinset.card : ℝ) * (1 / 2) ≤ ierExpectationEdgeCount p := by
    calc
      (M.edgeFinset.card : ℝ) * (1 / 2)
          = ∑ _e ∈ M.edgeFinset, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ e ∈ M.edgeFinset, (p e : ℝ) :=
            Finset.sum_le_sum fun e he ↦ hge e (mem_edgeFinset.mp he)
      _ ≤ ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ (p e).2.1
      _ = ierExpectationEdgeCount p := (ierExpectationEdgeCount_def p).symm
  linarith

/-- Every population Hamming Fréchet mean `M` has at most `2 * ierExpectationEdgeCount p` edges,
without any variance or standard-deviation penalty term. -/
theorem card_edgeFinset_le_two_mul_ierExpectationEdgeCount_of_mean {V : Type*} [Fintype V]
    [DecidableEq V] {p : Sym2 V → unitInterval} {M : SimpleGraph V} [Fintype M.edgeSet]
    (hM : IsPopHammingFrechetMean p M) :
    (M.edgeFinset.card : ℝ) ≤ 2 * ierExpectationEdgeCount p :=
  card_edgeFinset_le_two_mul_ierExpectationEdgeCount
    (isPopHammingFrechetMean_iff_isPopHammingFrechetMedian.mp hM)

/-- When `(popMajorityRuleGraph p).edgeFinset` is nonempty, its edge count is strictly bounded by
`2 * ierExpectationEdgeCount p`. -/
theorem card_edgeFinset_popMajorityRuleGraph_lt_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) [Fintype (popMajorityRuleGraph p).edgeSet]
    (hne : (popMajorityRuleGraph p).edgeFinset.Nonempty) :
    ((popMajorityRuleGraph p).edgeFinset.card : ℝ) < 2 * ierExpectationEdgeCount p := by
  have hsub : (popMajorityRuleGraph p).edgeFinset ⊆ nonDiagSym2Finset V := fun e he ↦
    mem_nonDiagSym2Finset_iff.mpr (mem_edgeFinset_popMajorityRuleGraph_iff.mp he).1
  have hsum_lt :
      ((popMajorityRuleGraph p).edgeFinset.card : ℝ) * (1 / 2) < ierExpectationEdgeCount p := by
    calc
      ((popMajorityRuleGraph p).edgeFinset.card : ℝ) * (1 / 2)
          = ∑ _e ∈ (popMajorityRuleGraph p).edgeFinset, (1 / 2 : ℝ) := by simp
      _ < ∑ e ∈ (popMajorityRuleGraph p).edgeFinset, (p e : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne fun e he ↦
              (mem_edgeFinset_popMajorityRuleGraph_iff.mp he).2
      _ ≤ ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ (p e).2.1
      _ = ierExpectationEdgeCount p := (ierExpectationEdgeCount_def p).symm
  linarith

/-- Non-vacuity witness on `Fin 3`: there exists an inhomogeneous edge-probability assignment
`p : Sym2 (Fin 3) → unitInterval` with `(popMajorityRuleGraph p).edgeFinset` nonempty, unique
population Hamming Fréchet mean and median equal to `popMajorityRuleGraph p`, and all strict
population inequalities holding simultaneously. -/
theorem exists_popMajorityRuleGraph_strict_bounds_fin_three :
    ∃ p : Sym2 (Fin 3) → unitInterval,
      (∀ M : SimpleGraph (Fin 3),
        IsPopHammingFrechetMean p M ↔ M = popMajorityRuleGraph p) ∧
        popFrechet2 p (popMajorityRuleGraph p) <
          ierExpectationEdgeCount p ^ 2 + ierVarianceEdgeCount p ∧
        0 < ierVarianceEdgeCount p := by
  let p₁ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p : Sym2 (Fin 3) → unitInterval := fun e ↦ if e = s((0 : Fin 3), 1) then p₁ else p₂
  have htie : ∀ e : Sym2 (Fin 3), ¬ e.IsDiag → (p e : ℝ) ≠ 1 / 2 := by
    intro e _
    dsimp only [p, p₁, p₂]
    split_ifs <;> norm_num
  have h01 : ¬ (s((0 : Fin 3), 1)).IsDiag := by decide
  have hgt01 : (1 / 2 : ℝ) < (p s((0 : Fin 3), 1) : ℝ) := by
    simp only [p, ↓reduceIte, p₁]
    norm_num
  refine ⟨p, fun M ↦ ⟨eq_popMajorityRuleGraph_of_isPopHammingFrechetMean htie,
    fun h ↦ h ▸ isPopHammingFrechetMean_popMajorityRuleGraph p⟩,
    popFrechet2_lt_sq_expectation_add_var (isPopHammingFrechetMedian_popMajorityRuleGraph p)
      ⟨s((0 : Fin 3), 1), h01, hgt01⟩, ?_⟩
  rw [ierVarianceEdgeCount_def]
  refine Finset.sum_pos' (fun e _ ↦ mul_nonneg (p e).2.1 (sub_nonneg.mpr (p e).2.2))
    ⟨s((0 : Fin 3), 1), mem_nonDiagSym2Finset_iff.mpr h01, ?_⟩
  simp only [p, ↓reduceIte, p₁]
  norm_num

end PopulationBounds

end Papers.arxiv_2105_14397

module

/- Source paper attribution (adapted work):
   Adapted from: Ghurumuruhan Ganesan, "Strong Identification Codes for Graphs",
   arXiv:2108.06733 (v1), https://arxiv.org/abs/2108.06733
   (Discrete Mathematics, DOI: https://doi.org/10.1016/j.disc.2021.112475).
   Copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the source preprint; no endorsement by the original author is
   implied.
-/

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2108_06733.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Probabilistic Existence of Connected Strong-Neighborhood Graphs

This module formalizes the two-sided Bernoulli sum concentration inequality (Eq. (3.1),
citing Alon & Spencer Corollary A.1.14) and the binomial random graph existence theorem (Lemma 3)
from Section 3 of Ghurumuruhan Ganesan, *"Strong Identification Codes for Graphs"*
(`arXiv:2108.06733v1`), proved under standard Lean axioms.

Sampling $G \sim G(V, p)$ on $n = |V| \geq \max(10^{40}, 160 y^2 + 1)$ vertices ($y \geq 3$) at edge
probability $p = \max(6 \log n, 4 y) / (n - 1) \in (0, 1)$ simultaneously concentrates all vertex
degrees inside $(\mu / 3, 5 \mu / 3)$ (so $\Delta(G) \leq \max(10 \log n, 8 y)$), bounds all
off-diagonal codegrees $|N_G(v) \cap N_G(u)| \leq \mu / 12$ (giving $|N_G[v] \setminus N_G[u]| \geq
y - 1$ for every $v \neq u$), and ensures connectivity above the logarithmic threshold, establishing
both the strengthened $10 \log n$ degree bound needed for Theorem 2 and Lemma 3's $32 \log n$
bound.

## Main declarations

- **Two-sided independent sum & Bernoulli concentration**:
  `Papers.arxiv_2108_06733.measureReal_abs_sum_sub_ge_le_two_mul_exp`,
  `Papers.arxiv_2108_06733.measureReal_abs_sum_sub_ge_le_two_mul_exp_of_hasLaw_bernoulli`.
- **Random-graph degree concentration & explicit base constant**:
  `Papers.arxiv_2108_06733.binomialRandom_real_abs_ncard_neighborSet_sub_ge_le`,
  `Papers.arxiv_2108_06733.strongNeighborhoodBaseConst`,
  `Papers.arxiv_2108_06733.strongNeighborhoodBaseConst_def`,
  `Papers.arxiv_2108_06733.strongNeighborhoodBaseConst_pos`.
- **Probabilistic existence of connected $(y - 1)$-strong-neighborhood graphs**:
  `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_maxDegree_le_ten_log`,
  `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_maxDegree_le`.

## Source correspondence

- `main.tex` (`arXiv:2108.06733v1`), Section 3:
  - Lines 448–452 (Eq. (3.1), Alon & Spencer Corollary A.1.14):
    `Papers.arxiv_2108_06733.measureReal_abs_sum_sub_ge_le_two_mul_exp`,
    `Papers.arxiv_2108_06733.measureReal_abs_sum_sub_ge_le_two_mul_exp_of_hasLaw_bernoulli`.
  - Lines 462–471 (Eqs. (3.3)–(3.4)):
    `Papers.arxiv_2108_06733.binomialRandom_real_abs_ncard_neighborSet_sub_ge_le`.
  - Lemma 3 (lines 444–446 & 454–514):
    `Papers.arxiv_2108_06733.strongNeighborhoodBaseConst`,
    `Papers.arxiv_2108_06733.strongNeighborhoodBaseConst_pos`,
    `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_maxDegree_le_ten_log`,
    `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_maxDegree_le`.
-/

@[expose] public section

universe u

open MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory

namespace Papers.arxiv_2108_06733

open ProbabilityTheory SimpleGraph

/-! ### 1. Two-Sided Multiplicative Chernoff Concentration for Independent `[0, 1]` and Bernoulli
Sums -/

section Concentration

private lemma measureReal_abs_sum_sub_ge_le_two_mul_exp_div
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {ε : ℝ}
    (hX : ∀ j ∈ s, AEMeasurable (X j) μ)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) :
    μ.real {ω | (∑ j ∈ s, ∫ ω', X j ω' ∂μ) * ε ≤
        |(∑ j ∈ s, X j ω) - ∑ j ∈ s, ∫ ω', X j ω' ∂μ|} ≤
      2 * Real.exp (-(∑ j ∈ s, ∫ ω', X j ω' ∂μ) * ε ^ 2 / (2 + 2 * ε / 3)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set θ : ℝ := ∑ j ∈ s, ∫ ω', X j ω' ∂μ
  have hθ : 0 ≤ θ :=
    Finset.sum_nonneg fun j hj ↦ integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1)
  have hsub : {ω | θ * ε ≤ |(∑ j ∈ s, X j ω) - θ|} ⊆
      {ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} ∪ {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω with hhi | hlo
    · exact Or.inl (by simp only [Set.mem_ofPred_eq]; linarith)
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
  have hup : μ.real {ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} ≤
      Real.exp (-θ * ε ^ 2 / (2 + 2 * ε / 3)) :=
    h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hε
  have hdn : μ.real {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ} ≤
      Real.exp (-θ * ε ^ 2 / (2 + 2 * ε / 3)) := by
    refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hε).trans
      (Real.exp_le_exp.mpr ?_)
    have hdiv : θ * ε ^ 2 / (2 + 2 * ε / 3) ≤ θ * ε ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h1 : -(θ * ε ^ 2 / (2 + 2 * ε / 3)) = -θ * ε ^ 2 / (2 + 2 * ε / 3) := by ring
    have h2 : -(θ * ε ^ 2 / 2) = -θ * ε ^ 2 / 2 := by ring
    linarith
  calc μ.real {ω | θ * ε ≤ |(∑ j ∈ s, X j ω) - θ|}
      ≤ μ.real ({ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} ∪
          {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real {ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} +
          μ.real {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-θ * ε ^ 2 / (2 + 2 * ε / 3)) +
          Real.exp (-θ * ε ^ 2 / (2 + 2 * ε / 3)) := add_le_add hup hdn
    _ = 2 * Real.exp (-θ * ε ^ 2 / (2 + 2 * ε / 3)) := (two_mul _).symm

/-- **Two-sided multiplicative Chernoff concentration for independent `[0, 1]` sums**: for
mutually independent a.e. measurable `[0, 1]`-valued random variables `(X j)` over `s : Finset ι`
on `(Ω, μ)` with total expectation `θ = ∑ j ∈ s, ∫ ω', X j ω' ∂μ` and any relative deviation
`ε ∈ [0, 1]`, `μ.real {ω | θ * ε ≤ |(∑ j ∈ s, X j ω) - θ|} ≤ 2 * exp (-(ε ^ 2 / 4) * θ)`. -/
theorem measureReal_abs_sum_sub_ge_le_two_mul_exp
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {ε : ℝ}
    (hX : ∀ j ∈ s, AEMeasurable (X j) μ)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | (∑ j ∈ s, ∫ ω', X j ω' ∂μ) * ε ≤
        |(∑ j ∈ s, X j ω) - ∑ j ∈ s, ∫ ω', X j ω' ∂μ|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * ∑ j ∈ s, ∫ ω', X j ω' ∂μ) := by
  refine (measureReal_abs_sum_sub_ge_le_two_mul_exp_div h_indep hX h01 hε.1).trans ?_
  set θ : ℝ := ∑ j ∈ s, ∫ ω', X j ω' ∂μ
  have hθ : 0 ≤ θ :=
    Finset.sum_nonneg fun j hj ↦ integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1)
  have hexp : -θ * ε ^ 2 / (2 + 2 * ε / 3) ≤ -(ε ^ 2 / 4) * θ := by
    have hdiv : θ * ε ^ 2 / 4 ≤ θ * ε ^ 2 / (2 + 2 * ε / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith [hε.1]) (by linarith [hε.2])
    have h1 : -(θ * ε ^ 2 / (2 + 2 * ε / 3)) = -θ * ε ^ 2 / (2 + 2 * ε / 3) := by ring
    have h2 : -(θ * ε ^ 2 / 4) = -(ε ^ 2 / 4) * θ := by ring
    linarith
  gcongr

/-- **Two-sided concentration for heterogeneous independent Bernoulli `{0, 1}` variables**: direct
specialization of `measureReal_abs_sum_sub_ge_le_two_mul_exp` to mutually independent `ℕ`-valued
Bernoulli random variables `X j ~ Ber(1, 0, p j)` (`j ∈ s`, unconditional in `p j ∈ [0, 1]`) and
`ε ∈ [0, 1]`. -/
theorem measureReal_abs_sum_sub_ge_le_two_mul_exp_of_hasLaw_bernoulli
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℕ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {p : ι → unitInterval} {ε : ℝ}
    (hp : ∀ j ∈ s, HasLaw (X j) Ber((1 : ℕ), 0, p j) μ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | (∑ j ∈ s, (p j : ℝ)) * ε ≤
        |((∑ j ∈ s, X j ω : ℕ) : ℝ) - ∑ j ∈ s, (p j : ℝ)|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * ∑ j ∈ s, (p j : ℝ)) := by
  have hind_real : iIndepFun (fun j ω ↦ (X j ω : ℝ)) μ := by
    simpa [Function.comp_def] using
      h_indep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw_real : ∀ j ∈ s, HasLaw (fun ω ↦ (X j ω : ℝ)) Ber((1 : ℝ), 0, p j) μ :=
    fun j hj ↦ (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure (p j)).fun_comp (hp j hj)
  have hX : ∀ j ∈ s, AEMeasurable (fun ω ↦ (X j ω : ℝ)) μ :=
    fun j hj ↦ (hlaw_real j hj).aemeasurable
  have h01 : ∀ j ∈ s, ∀ᵐ ω ∂μ, (X j ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦ by
    have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
      measurableSet_setOfPred.mp isClosed_Icc.measurableSet
    rw [(hlaw_real j hj).ae_iff hm, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem (p j) isClosed_Icc.measurableSet.compl
      (by simp) (by simp)
  have hint : (∑ j ∈ s, ∫ ω', (X j ω' : ℝ) ∂μ) = ∑ j ∈ s, (p j : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_real j hj)
  have hmain := measureReal_abs_sum_sub_ge_le_two_mul_exp hind_real hX h01 hε
  simpa only [hint, Nat.cast_sum] using hmain

end Concentration

/-! ### 2. Vertex-Degree Concentration and Connected Strong-Neighborhood Graphs in `G(V, p)` -/

section DegreeConcentration

private lemma iIndepSet_adj_binomialRandom {V : Type*} [Countable V] (v : V) (p : unitInterval) :
    iIndepSet (fun w : {w : V // w ≠ v} ↦ {G : SimpleGraph V | G.Adj v w.1}) G(V, p) := by
  classical
  have hm : ∀ w : {w : V // w ≠ v}, MeasurableSet {G : SimpleGraph V | G.Adj v w.1} :=
    fun w ↦ measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id v w.1)
  have hbiInter : ∀ F : Finset {w : V // w ≠ v},
      G(V, p) (⋂ w ∈ F, {G : SimpleGraph V | G.Adj v w.1}) =
        (unitInterval.toNNReal p : ℝ≥0∞) ^ #F := by
    intro F
    let E : Finset (Sym2 V) := F.image fun w ↦ s(v, w.1)
    let H : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))
    have hdisj_diag : Disjoint (E : Set (Sym2 V)) Sym2.diagSet := by
      rw [Set.disjoint_left]
      intro e he
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact Sym2.mk_isDiag_iff.not.mpr w.2.symm
    have hedge : H.edgeSet = (E : Set (Sym2 V)) := by
      rw [edgeSet_fromEdgeSet, hdisj_diag.sdiff_eq_left]
    have hinj : Set.InjOn (fun w : {w : V // w ≠ v} ↦ s(v, w.1)) (F : Set {w : V // w ≠ v}) := by
      intro w₁ _ w₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨hv, _⟩
      · exact Subtype.ext hw
      · exact False.elim (w₂.2 hv.symm)
    have hncard : H.edgeSet.ncard = #F := by
      rw [hedge, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
    have heq : (⋂ w ∈ F, {G : SimpleGraph V | G.Adj v w.1}) = {G : SimpleGraph V | H ≤ G} := by
      ext G
      rw [Set.mem_iInter₂]
      simp only [Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet, hedge, Set.subset_def,
        Finset.mem_coe, Finset.mem_image, E]
      constructor
      · rintro hG e ⟨w, hwF, rfl⟩
        rw [mem_edgeSet]
        exact hG w hwF
      · intro hG w hwF
        have hmem := hG s(v, w.1) ⟨w, hwF, rfl⟩
        rwa [mem_edgeSet] at hmem
    rw [heq, binomialRandom_le p (hedge ▸ E.finite_toSet), hncard]
  refine (iIndepSet_iff_meas_biInter hm).mpr fun F ↦ ?_
  rw [hbiInter F]
  have hsingle : ∀ w : {w : V // w ≠ v},
      G(V, p) {G : SimpleGraph V | G.Adj v w.1} = (unitInterval.toNNReal p : ℝ≥0∞) := fun w ↦ by
    simpa using hbiInter {w}
  simp_rw [hsingle, Finset.prod_const]

private lemma hasLaw_indicator_adj_binomialRandom {V : Type*} [Countable V] (v : V)
    (p : unitInterval) (w : {w : V // w ≠ v}) :
    HasLaw (({G : SimpleGraph V | G.Adj v w.1}).indicator (fun _ ↦ (1 : ℕ)))
      Ber((1 : ℕ), 0, p) G(V, p) := by
  let A : Set (SimpleGraph V) := {G | G.Adj v w.1}
  have hmA : MeasurableSet A :=
    measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id v w.1)
  have hm : Measurable (A.indicator fun _ : SimpleGraph V ↦ (1 : ℕ)) :=
    measurable_const.indicator hmA
  have hrealA : (G(V, p)).real A = (p : ℝ) := by
    let H : SimpleGraph V := fromEdgeSet {s(v, w.1)}
    have hdisj : Disjoint ({s(v, w.1)} : Set (Sym2 V)) Sym2.diagSet := by
      rw [Set.disjoint_singleton_left]
      exact Sym2.mk_isDiag_iff.not.mpr w.2.symm
    have hedge : H.edgeSet = {s(v, w.1)} := by
      rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    have heq : A = {G : SimpleGraph V | H ≤ G} := by
      ext G
      simp [A, ← edgeSet_subset_edgeSet, hedge]
    rw [heq, binomialRandom_real_le p (hedge ▸ Set.finite_singleton _), hedge,
      Set.ncard_singleton, pow_one]
  refine ⟨hm.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply hm (measurableSet_singleton k)]
  rcases eq_or_ne k 0 with rfl | hk0
  · have hpre : A.indicator (fun _ : SimpleGraph V ↦ (1 : ℕ)) ⁻¹' {0} = Aᶜ := by
      ext G; by_cases hG : G ∈ A <;> simp [hG]
    rw [hpre, probReal_compl_eq_one_sub hmA, hrealA]
    exact (bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
      (by simp) rfl).symm
  · rcases eq_or_ne k 1 with rfl | hk1
    · have hpre : A.indicator (fun _ : SimpleGraph V ↦ (1 : ℕ)) ⁻¹' {1} = A := by
        ext G; by_cases hG : G ∈ A <;> simp [hG]
      rw [hpre, hrealA]
      exact (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
        rfl (by simp)).symm
    · have hpre : A.indicator (fun _ : SimpleGraph V ↦ (1 : ℕ)) ⁻¹' {k} = ∅ := by
        ext G; by_cases hG : G ∈ A <;> simp [hG, Ne.symm hk0, Ne.symm hk1]
      rw [hpre, measureReal_empty]
      exact (bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton k)
        (by simpa using Ne.symm hk1) (by simpa using Ne.symm hk0)).symm

private lemma binomialRandom_real_abs_ncard_neighborSet_sub_ge_le_div {V : Type*} [Fintype V]
    (v : V) (p : unitInterval) {ε : ℝ} (hε : 0 ≤ ε) :
    (G(V, p)).real {G : SimpleGraph V |
        (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * ε ≤
          |((G.neighborSet v).ncard : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-(((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * ε ^ 2 / (2 + 2 * ε / 3)) := by
  classical
  let W := {w : V // w ≠ v}
  have hcardW : Fintype.card W = Fintype.card V - 1 := by
    let e : W ≃ Finset.univ.erase v :=
      { toFun := fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩⟩
        invFun := fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  have hind : iIndepFun
      (fun w : W ↦ ({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ)))
      G(V, p) :=
    (iIndepSet_adj_binomialRandom v p).iIndepFun_indicator
  have hlaw_real : ∀ w ∈ (Finset.univ : Finset W),
      HasLaw (({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ)))
        Ber((1 : ℝ), 0, p) G(V, p) := fun w _ ↦ by
    have hnat := (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).fun_comp
      (hasLaw_indicator_adj_binomialRandom v p w)
    have hfn : (fun G : SimpleGraph V ↦
          Nat.cast (({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℕ)) G)) =
        ({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext G; by_cases hG : G.Adj v w.1 <;> simp [Set.indicator, hG]
    rwa [hfn] at hnat
  have hX : ∀ w ∈ (Finset.univ : Finset W),
      AEMeasurable (({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ))) G(V, p) :=
    fun w hw ↦ (hlaw_real w hw).aemeasurable
  have h01 : ∀ w ∈ (Finset.univ : Finset W),
      ∀ᵐ G ∂G(V, p),
        (({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ)) G) ∈
          Set.Icc (0 : ℝ) 1 := fun w _ ↦
    Filter.Eventually.of_forall fun G ↦ by
      by_cases hG : G.Adj v w.1 <;> simp [Set.indicator, hG]
  have hsum_p : (∑ w ∈ (Finset.univ : Finset W),
      ∫ G, ({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ)) G ∂G(V, p)) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) := by
    have hcoord : ∀ w ∈ (Finset.univ : Finset W),
        ∫ G, ({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ)) G ∂G(V, p) =
          (p : ℝ) := fun w hw ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_real w hw)
    rw [Finset.sum_congr rfl hcoord, Finset.sum_const, Finset.card_univ, hcardW, nsmul_eq_mul]
  have hsum_deg : ∀ G : SimpleGraph V,
      (∑ w ∈ (Finset.univ : Finset W),
        ({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ)) G) =
        ((G.neighborSet v).ncard : ℝ) := fun G ↦ by
    let S : Finset V := (G.neighborSet v).toFinset
    rw [Set.ncard_eq_toFinset_card' (G.neighborSet v)]
    have hsum_eq : (∑ w ∈ (Finset.univ : Finset W),
        ({G' : SimpleGraph V | G'.Adj v w.1}).indicator (fun _ ↦ (1 : ℝ)) G) =
        (#(Finset.univ.filter fun w : W ↦ w.1 ∈ S) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : G.Adj v w.1
      · have hwG : G ∈ {G' : SimpleGraph V | G'.Adj v w.1} := hw
        have hwS : w.1 ∈ S := Set.mem_toFinset.mpr hw
        rw [Set.indicator_of_mem hwG]
        simp only [hwS, ↓reduceIte, Nat.cast_one]
      · have hwG : G ∉ {G' : SimpleGraph V | G'.Adj v w.1} := hw
        have hwS : w.1 ∉ S := mt Set.mem_toFinset.mp hw
        rw [Set.indicator_of_notMem hwG]
        simp only [hwS, ↓reduceIte, Nat.cast_zero]
    rw [hsum_eq]
    exact_mod_cast Finset.card_bij (fun (w : W) _ ↦ w.1)
      (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦
        have hx' : G.Adj v x := Set.mem_toFinset.mp hx
        ⟨⟨x, (G.ne_of_adj hx').symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hmain := measureReal_abs_sum_sub_ge_le_two_mul_exp_div
    hind hX h01 hε
  simpa only [hsum_p, hsum_deg] using hmain

/-- **Two-sided vertex-degree concentration in `G(V, p)`**: on any finite vertex type `V`, for any
vertex `v : V`, edge probability `p : unitInterval`, and `ε ∈ [0, 1]`, with
`μ = (|V| - 1) * p`,
`(G(V, p)).real {G | μ * ε ≤ |(G.neighborSet v).ncard - μ|} ≤ 2 * exp (-(ε ^ 2 / 4) * μ)`. -/
theorem binomialRandom_real_abs_ncard_neighborSet_sub_ge_le {V : Type*} [Fintype V] (v : V)
    (p : unitInterval) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (G(V, p)).real {G : SimpleGraph V |
        (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) * ε ≤
          |((G.neighborSet v).ncard : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * (((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ))) := by
  refine (binomialRandom_real_abs_ncard_neighborSet_sub_ge_le_div v p hε.1).trans ?_
  set μ : ℝ := ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)
  have hμ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) p.2.1
  have hexp : -μ * ε ^ 2 / (2 + 2 * ε / 3) ≤ -(ε ^ 2 / 4) * μ := by
    have hdiv : μ * ε ^ 2 / 4 ≤ μ * ε ^ 2 / (2 + 2 * ε / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith [hε.1]) (by linarith [hε.2])
    have h1 : -(μ * ε ^ 2 / (2 + 2 * ε / 3)) = -μ * ε ^ 2 / (2 + 2 * ε / 3) := by ring
    have h2 : -(μ * ε ^ 2 / 4) = -(ε ^ 2 / 4) * μ := by ring
    linarith
  gcongr

end DegreeConcentration

section Existence

/-- Explicit absolute threshold constant `10 ^ 40` for probabilistic existence of connected
strong-neighborhood graphs, above which `360 * (log n) ^ 2 + 1 ≤ n` and the union bound over bad
degree, codegree, and disconnection events in `G(V, p)` is strictly less than `1`. -/
def strongNeighborhoodBaseConst : ℕ := 10 ^ 40

/-- Definitional unfolding of `SimpleGraph.strongNeighborhoodBaseConst`. -/
theorem strongNeighborhoodBaseConst_def : strongNeighborhoodBaseConst = 10 ^ 40 := rfl

/-- `SimpleGraph.strongNeighborhoodBaseConst` is strictly positive. -/
theorem strongNeighborhoodBaseConst_pos : 0 < strongNeighborhoodBaseConst := by
  rw [strongNeighborhoodBaseConst_def]
  positivity

private lemma eighty_lt_log_of_baseConst_le {x : ℝ}
    (hx : (strongNeighborhoodBaseConst : ℝ) ≤ x) : 80 < Real.log x := by
  rw [strongNeighborhoodBaseConst_def, Nat.cast_pow, Nat.cast_ofNat] at hx
  have hlog10 : 2 < Real.log 10 := by
    have he2 : Real.exp 2 < 10 := by
      have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      linarith
    have h := Real.log_lt_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at h
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ 40 := by positivity
  have hle : Real.log ((10 : ℝ) ^ 40) ≤ Real.log x := Real.log_le_log hpow_pos hx
  rw [Real.log_pow] at hle
  push_cast at hle
  linarith

private lemma three_hundred_sixty_mul_sq_log_add_one_le {x : ℝ}
    (hx : (strongNeighborhoodBaseConst : ℝ) ≤ x) : 360 * (Real.log x) ^ 2 + 1 ≤ x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by rw [strongNeighborhoodBaseConst_def]; positivity) hx
  set L : ℝ := Real.log x
  have hL : 80 < L := eighty_lt_log_of_baseConst_le hx
  have hexp : (L / 6) ^ 6 ≤ x := by
    have h1 : L / 6 ≤ Real.exp (L / 6) := by linarith [Real.add_one_le_exp (L / 6)]
    have hpow : (L / 6) ^ 6 ≤ (Real.exp (L / 6)) ^ 6 :=
      pow_le_pow_left₀ (by positivity) h1 6
    have hexpL : (Real.exp (L / 6)) ^ 6 = x := by
      rw [← Real.exp_nat_mul, show (6 : ℕ) * (L / 6) = L by ring, Real.exp_log hx_pos]
    exact hpow.trans_eq hexpL
  have hL4 : 361 * (6 : ℝ) ^ 6 < L ^ 4 := by
    have h80 : (80 : ℝ) ^ 4 < L ^ 4 := pow_lt_pow_left₀ hL (by norm_num) (by norm_num)
    linarith [show (361 : ℝ) * (6 : ℝ) ^ 6 < (80 : ℝ) ^ 4 by norm_num]
  have hL2 : (1 : ℝ) < L ^ 2 := by nlinarith
  have hpoly : (360 * L ^ 2 + 1) * (6 : ℝ) ^ 6 < L ^ 6 :=
    calc (360 * L ^ 2 + 1) * (6 : ℝ) ^ 6
        < (361 * L ^ 2) * (6 : ℝ) ^ 6 := by nlinarith
      _ = (361 * (6 : ℝ) ^ 6) * L ^ 2 := by ring
      _ < L ^ 4 * L ^ 2 := mul_lt_mul_of_pos_right hL4 (by positivity)
      _ = L ^ 6 := by ring
  have hdiv : 360 * L ^ 2 + 1 < (L / 6) ^ 6 := by
    rw [div_pow]
    exact (lt_div_iff₀ (by positivity)).mpr hpoly
  exact hdiv.le.trans hexp

private lemma exp_neg_three_lt_inv_eight : Real.exp (-3) < 1 / 8 := by
  have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (8 : ℝ) < Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    exact hpow
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) he3

private lemma choose_two_cast_le_sq_div_two (n : ℕ) :
    (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : 2 * n.choose 2 ≤ n ^ 2 :=
    calc 2 * n.choose 2
        = (2 : ℕ).factorial * n.choose 2 := rfl
      _ = n.descFactorial 2 := (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
      _ ≤ n ^ 2 := Nat.descFactorial_le_pow n 2
  have hreal : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

private lemma binomialRandom_real_exists_abs_ncard_neighborSet_sub_ge_lt
    {V : Type*} [Fintype V] (p : unitInterval) {μ : ℝ}
    (hcard : 0 < Fintype.card V)
    (hmp : ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) = μ)
    (hμL : 6 * Real.log (Fintype.card V : ℝ) ≤ μ) (hμ : 480 < μ) :
    (G(V, p)).real
        {G | ∃ v : V, μ * (2 / 3) ≤ |((G.neighborSet v).ncard : ℝ) - μ|} < 1 / 4 := by
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  let B₁ : Set (SimpleGraph V) :=
    {G | ∃ v : V, μ * (2 / 3) ≤ |((G.neighborSet v).ncard : ℝ) - μ|}
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hcard
  have hsub₁ : B₁ ⊆ ⋃ v ∈ (Finset.univ : Finset V),
      {G : SimpleGraph V | μ * (2 / 3) ≤ |((G.neighborSet v).ncard : ℝ) - μ|} :=
    fun _ ⟨v, hv⟩ ↦ Set.mem_biUnion (Finset.mem_univ v) hv
  have hv_le : ∀ v : V,
      (G(V, p)).real {G : SimpleGraph V | μ * (2 / 3) ≤ |((G.neighborSet v).ncard : ℝ) - μ|} ≤
        2 * Real.exp (-(2 / 11 : ℝ) * μ) := fun v ↦ by
    have hdiv := binomialRandom_real_abs_ncard_neighborSet_sub_ge_le_div v p
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    simpa only [n, hmp, show -μ * (2 / 3 : ℝ) ^ 2 / (2 + 2 * (2 / 3 : ℝ) / 3) =
      -(2 / 11 : ℝ) * μ by ring] using hdiv
  have hunion : (G(V, p)).real B₁ ≤ (n : ℝ) * (2 * Real.exp (-(2 / 11 : ℝ) * μ)) :=
    calc (G(V, p)).real B₁
        ≤ (G(V, p)).real (⋃ v ∈ (Finset.univ : Finset V),
            {G : SimpleGraph V | μ * (2 / 3) ≤ |((G.neighborSet v).ncard : ℝ) - μ|}) :=
          measureReal_mono hsub₁ (measure_ne_top _ _)
      _ ≤ ∑ v ∈ (Finset.univ : Finset V),
            (G(V, p)).real {G : SimpleGraph V |
              μ * (2 / 3) ≤ |((G.neighborSet v).ncard : ℝ) - μ|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset V), 2 * Real.exp (-(2 / 11 : ℝ) * μ) :=
          Finset.sum_le_sum fun v _ ↦ hv_le v
      _ = (n : ℝ) * (2 * Real.exp (-(2 / 11 : ℝ) * μ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hexp_combine : (n : ℝ) * (2 * Real.exp (-(2 / 11 : ℝ) * μ)) =
      2 * Real.exp (L - (2 / 11 : ℝ) * μ) := by
    have hn_exp : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
    calc (n : ℝ) * (2 * Real.exp (-(2 / 11 : ℝ) * μ))
        = 2 * (Real.exp L * Real.exp (-(2 / 11 : ℝ) * μ)) := by
          rw [hn_exp]; ring
      _ = 2 * Real.exp (L - (2 / 11 : ℝ) * μ) := by
          rw [← Real.exp_add]; congr 2; ring
  have hexp_lt : Real.exp (L - (2 / 11 : ℝ) * μ) < Real.exp (-3) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith [exp_neg_three_lt_inv_eight]

private lemma binomialRandom_real_exists_ncard_inter_neighborSet_gt_lt
    {V : Type*} [Fintype V] (p : unitInterval) {μ : ℝ}
    (hcard : 0 < Fintype.card V)
    (hL80 : 80 < Real.log (Fintype.card V : ℝ))
    (hμL : 6 * Real.log (Fintype.card V : ℝ) ≤ μ)
    (hp_sq : ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ 1 / 10) :
    (G(V, p)).real {G | ∃ u v : V,
        u ≠ v ∧ (1 / 12 : ℝ) * μ < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)} <
      1 / 4 := by
  set n : ℕ := Fintype.card V
  set L : ℝ := Real.log (n : ℝ)
  let B₂ : Set (SimpleGraph V) :=
    {G | ∃ u v : V, u ≠ v ∧ (1 / 12 : ℝ) * μ < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)}
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hcard
  have hc := binomialRandom_real_exists_ncard_inter_neighborSet_gt_le (V := V) p
    (s := 6) (t := (1 / 12 : ℝ) * μ) (by norm_num)
  have he6 : Real.exp 6 - 1 ≤ 729 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 6 < (3 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hterm_exp : (Real.exp 6 - 1) * ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 -
      6 * ((1 / 12 : ℝ) * μ) ≤ 73 - 3 * L := by
    have hes_pos : 0 ≤ Real.exp 6 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    have hmul : (Real.exp 6 - 1) * (((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) ≤ 729 * (1 / 10 : ℝ) :=
      mul_le_mul he6 hp_sq (by positivity) (by norm_num)
    linarith
  have hchoose : (n.choose 2 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (2 * L) := by
    refine (choose_two_cast_le_sq_div_two n).trans_eq ?_
    have hn_exp : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
    calc (n : ℝ) ^ 2 / 2
        = (Real.exp L) ^ 2 / 2 := by rw [hn_exp]
      _ = Real.exp ((2 : ℕ) * L) / 2 := by rw [← Real.exp_nat_mul]
      _ = (1 / 2 : ℝ) * Real.exp (2 * L) := by push_cast; ring
  have hB₂_le : (G(V, p)).real B₂ ≤ (1 / 2 : ℝ) * Real.exp (73 - L) :=
    calc (G(V, p)).real B₂
        ≤ (n.choose 2 : ℝ) *
            Real.exp ((Real.exp 6 - 1) * ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 -
              6 * ((1 / 12 : ℝ) * μ)) := hc
      _ ≤ ((1 / 2 : ℝ) * Real.exp (2 * L)) * Real.exp (73 - 3 * L) :=
          mul_le_mul hchoose (Real.exp_le_exp.mpr hterm_exp) (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (73 - L) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp_lt : Real.exp (73 - L) < Real.exp (-3) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith [exp_neg_three_lt_inv_eight]

/-- **Strengthened `10 log |V|` probabilistic existence of connected strong-neighborhood graphs**:
for any `3 ≤ y` and any finite vertex type `V` with
`max (strongNeighborhoodBaseConst : ℝ) (160 * y ^ 2 + 1) ≤ |V|`, there exists a connected graph
`G : SimpleGraph V` satisfying the `(y - 1)`-strong neighborhood property whose maximum degree is
at most `max (10 * log |V|) (8 * y)`. -/
theorem exists_connected_hasStrongNeighborhood_maxDegree_le_ten_log
    {V : Type*} [Fintype V] {y : ℕ} (hy : 3 ≤ y)
    (hn : max (strongNeighborhoodBaseConst : ℝ) (160 * (y : ℝ) ^ 2 + 1) ≤
      (Fintype.card V : ℝ)) :
    ∃ G : SimpleGraph V, G.Connected ∧ HasStrongNeighborhood G (y - 1) ∧
      ∀ [DecidableRel G.Adj],
        (G.maxDegree : ℝ) ≤ max (10 * Real.log (Fintype.card V : ℝ)) (8 * (y : ℝ)) := by
  set n : ℕ := Fintype.card V
  have hn_base : (strongNeighborhoodBaseConst : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn_y : 160 * (y : ℝ) ^ 2 + 1 ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have hy_real : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hn_ge_1441 : (1441 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn_nat_ge : 1441 ≤ n := by exact_mod_cast hn_ge_1441
  have hcard_pos : 0 < n := by omega
  have hcard2 : 2 ≤ n := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  set L : ℝ := Real.log (n : ℝ)
  have hL80 : 80 < L := eighty_lt_log_of_baseConst_le hn_base
  have hn_sub1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm_pos : 0 < ((n - 1 : ℕ) : ℝ) := by linarith
  have hL_sq_le : 360 * L ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    linarith [three_hundred_sixty_mul_sq_log_add_one_le hn_base]
  have hy_sq_le : 160 * (y : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by linarith
  set μ : ℝ := max (6 * L) (4 * (y : ℝ))
  have hμ_ge_6L : 6 * L ≤ μ := le_max_left _ _
  have hμ_ge_4y : 4 * (y : ℝ) ≤ μ := le_max_right _ _
  have hμ_gt_480 : 480 < μ := by linarith
  have h10μ_sq : 10 * μ ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rcases max_choice (6 * L) (4 * (y : ℝ)) with hmax | hmax <;>
    · rw [show μ = _ from hmax]; nlinarith
  have hμ_le_m : μ ≤ ((n - 1 : ℕ) : ℝ) := by nlinarith
  let p : unitInterval :=
    ⟨μ / ((n - 1 : ℕ) : ℝ), div_nonneg (by positivity) hm_pos.le,
      (div_le_one hm_pos).mpr hμ_le_m⟩
  have hmp : ((n - 1 : ℕ) : ℝ) * (p : ℝ) = μ := mul_div_cancel₀ μ hm_pos.ne'
  have hp_sq_bound : ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ 1 / 10 := by
    have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 2 ≤ n - 1)
    have h1 : ((n - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 = μ ^ 2 / ((n - 1 : ℕ) : ℝ) := by
      change ((n - 1 : ℕ) : ℝ) * (μ / ((n - 1 : ℕ) : ℝ)) ^ 2 = μ ^ 2 / ((n - 1 : ℕ) : ℝ)
      field_simp [hm_pos.ne']
    calc ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2
        ≤ ((n - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn2_le (sq_nonneg _)
      _ = μ ^ 2 / ((n - 1 : ℕ) : ℝ) := h1
      _ ≤ 1 / 10 := (div_le_iff₀ hm_pos).mpr (by linarith)
  let B₁ : Set (SimpleGraph V) :=
    {G | ∃ v : V, μ * (2 / 3) ≤ |((G.neighborSet v).ncard : ℝ) - μ|}
  let B₂ : Set (SimpleGraph V) :=
    {G | ∃ u v : V, u ≠ v ∧ (1 / 12 : ℝ) * μ < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)}
  let B₃ : Set (SimpleGraph V) := {G | ¬ G.Connected}
  have hB₁ : (G(V, p)).real B₁ < 1 / 4 :=
    binomialRandom_real_exists_abs_ncard_neighborSet_sub_ge_lt p hcard_pos hmp hμ_ge_6L hμ_gt_480
  have hB₂ : (G(V, p)).real B₂ < 1 / 4 :=
    binomialRandom_real_exists_ncard_inter_neighborSet_gt_lt p hcard_pos hL80 hμ_ge_6L hp_sq_bound
  have hB₃ : (G(V, p)).real B₃ < 1 / 4 := by
    have hp_conn : 6 * Real.log (Fintype.card V : ℝ) ≤
        ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) := by
      simpa only [n, L, hmp] using hμ_ge_6L
    have hle := binomialRandom_real_not_connected_le_inv hcard2 (c := 6) (by norm_num) hp_conn
    have hinv_lt : (n : ℝ)⁻¹ < 1 / 4 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    exact hle.trans_lt hinv_lt
  have hbad_lt_one : (G(V, p)).real (B₁ ∪ B₂ ∪ B₃) < 1 :=
    calc (G(V, p)).real (B₁ ∪ B₂ ∪ B₃)
        ≤ (G(V, p)).real (B₁ ∪ B₂) + (G(V, p)).real B₃ := measureReal_union_le _ _
      _ ≤ (G(V, p)).real B₁ + (G(V, p)).real B₂ + (G(V, p)).real B₃ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ < 1 / 4 + 1 / 4 + 1 / 4 := add_lt_add (add_lt_add hB₁ hB₂) hB₃
      _ < 1 := by norm_num
  have hgood_ne : ((B₁ ∪ B₂ ∪ B₃)ᶜ : Set (SimpleGraph V)).Nonempty := by
    by_contra hempty
    have huniv : B₁ ∪ B₂ ∪ B₃ = Set.univ := by
      ext G
      simp only [Set.mem_univ, iff_true]
      by_contra hG
      exact hempty ⟨G, hG⟩
    rw [huniv, probReal_univ] at hbad_lt_one
    exact lt_irrefl 1 hbad_lt_one
  obtain ⟨G, hG⟩ := hgood_ne
  rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union] at hG
  push Not at hG
  obtain ⟨⟨hnotB₁, hnotB₂⟩, hnotB₃⟩ := hG
  have hconn : G.Connected := of_not_not hnotB₃
  have hdeg_bounds : ∀ v : V,
      (1 / 3 : ℝ) * μ < ((G.neighborSet v).ncard : ℝ) ∧
        ((G.neighborSet v).ncard : ℝ) < (5 / 3 : ℝ) * μ := fun v ↦ by
    have hv : ¬ (μ * (2 / 3) ≤ |((G.neighborSet v).ncard : ℝ) - μ|) := fun h ↦ hnotB₁ ⟨v, h⟩
    have hv_lt : |((G.neighborSet v).ncard : ℝ) - μ| < μ * (2 / 3) := not_le.mp hv
    rw [abs_lt] at hv_lt
    constructor <;> linarith
  have hsn : HasStrongNeighborhood G (y - 1) := by
    intro v u hvu
    have hv_lo : (1 / 3 : ℝ) * μ < ((G.neighborSet v).ncard : ℝ) := (hdeg_bounds v).1
    have hvu_hi : ((G.neighborSet v ∩ G.neighborSet u).ncard : ℝ) ≤ (1 / 12 : ℝ) * μ :=
      not_lt.mp fun hgt ↦ hnotB₂ ⟨v, u, hvu, hgt⟩
    have hreal_lt : ((y + (G.neighborSet v ∩ G.neighborSet u).ncard : ℕ) : ℝ) <
        ((G.neighborSet v).ncard : ℝ) := by
      push_cast
      linarith
    have hnat_lt : y + (G.neighborSet v ∩ G.neighborSet u).ncard < (G.neighborSet v).ncard := by
      exact_mod_cast hreal_lt
    exact (by omega : y - 1 ≤
      (G.neighborSet v).ncard - (G.neighborSet v ∩ G.neighborSet u).ncard - 1).trans
      (ncard_closedNeighborSet_sdiff_ge G hvu)
  refine ⟨G, hconn, hsn, fun [DecidableRel G.Adj] ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hv₀_eq : (G.maxDegree : ℝ) = ((G.neighborSet v₀).ncard : ℝ) := by
    rw [hv₀, ncard_neighborSet]
  have hv₀_hi : ((G.neighborSet v₀).ncard : ℝ) < (5 / 3 : ℝ) * μ := (hdeg_bounds v₀).2
  have h53_le : (5 / 3 : ℝ) * μ ≤ max (10 * L) (8 * (y : ℝ)) := by
    rcases max_choice (6 * L) (4 * (y : ℝ)) with hmax | hmax
    · rw [show μ = 6 * L from hmax]
      exact (by linarith : (5 / 3 : ℝ) * (6 * L) ≤ 10 * L).trans (le_max_left _ _)
    · rw [show μ = 4 * (y : ℝ) from hmax]
      exact (by linarith : (5 / 3 : ℝ) * (4 * (y : ℝ)) ≤ 8 * (y : ℝ)).trans (le_max_right _ _)
  linarith

/-- **Probabilistic existence of connected logarithmic-degree strong-neighborhood graphs**: there
exists an absolute constant `C > 0` independent of `y` and `V` such that for every integer `y ≥ 3`
and every finite vertex type `V` with `max C (160 * y ^ 2 + 1) ≤ |V|`, there exists a connected
simple graph `G` on `V` satisfying the `(y - 1)`-strong neighborhood property with maximum vertex
degree at most `max (32 * log |V|) (8 * y)`. -/
theorem exists_connected_hasStrongNeighborhood_maxDegree_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃y : ℕ⦄, 3 ≤ y → ∀ (V : Type u) [Fintype V],
      max C (160 * (y : ℝ) ^ 2 + 1) ≤ (Fintype.card V : ℝ) →
        ∃ G : SimpleGraph V, G.Connected ∧ HasStrongNeighborhood G (y - 1) ∧
          ∀ [DecidableRel G.Adj],
            (G.maxDegree : ℝ) ≤ max (32 * Real.log (Fintype.card V : ℝ)) (8 * (y : ℝ)) := by
  refine ⟨(strongNeighborhoodBaseConst : ℝ), Nat.cast_pos.mpr strongNeighborhoodBaseConst_pos,
    fun {y} hy V _ hn ↦ ?_⟩
  obtain ⟨G, hconn, hsn, hdeg⟩ := exists_connected_hasStrongNeighborhood_maxDegree_le_ten_log hy hn
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card V : ℝ) := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ 160 * (y : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (y : ℝ)]
    exact h1.trans ((le_max_right _ _).trans hn)
  refine ⟨G, hconn, hsn, fun [DecidableRel G.Adj] ↦ (hdeg).trans ?_⟩
  exact max_le_max_right _ (by linarith)

end Existence

end Papers.arxiv_2108_06733

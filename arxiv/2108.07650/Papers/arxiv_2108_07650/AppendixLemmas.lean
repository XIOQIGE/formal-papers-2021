module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Strong and Weighted
   Matchings in Inhomogenous Random Graphs", arXiv:2108.07650 (v1),
   https://arxiv.org/abs/2108.07650, DOI: https://doi.org/10.1214/21-ecp408. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Bounds
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2108_07650.Defs

/-!
# Appendix Lemmas for Strong and Weighted Matchings (`arXiv:2108.07650v1`)

Formalizes the deterministic and probabilistic appendix lemmas and Figure 1 of
Ghurumuruhan Ganesan (*"Strong and Weighted Matchings in Inhomogenous Random Graphs"*,
`arXiv:2108.07650v1`):

1. **Lemma 1 (`prop_one`, eqs. `nu_g_low` & `nu_g_up`)**:
   - Maximum-degree lower bound `|E(H)| / (8 * Δ(H) ^ (k + 1)) ≤ ν_k(H)`.
   - Repaired simple-path average-degree lower bound
     `|E(H)| ^ 2 / (4 * ∑ u, d(u) * (p_{k+1}(u) - 1)) ≤ ν_k(H)` and degree-moment corollary
     `|E(H)| ^ 2 / (4 * ∑ s ∈ Icc 2 (k + 2), ∑ v, d(v) ^ s) ≤ ν_k(H)`.
   - Ball-packing upper bound `ν_k(H) ≤ |V| / min_u |B_{k₁}(u)|` (and punctured-ball variant).
2. **Figure 1 illustration (`figSquaresGraph`)**:
   An illustrative 6-vertex, 5-edge tree `figSquaresGraph` (`e₁ = {0, 1}`, `e₂ = {0, 3}`,
   `e₃ = {1, 2}`, `e₄ = {1, 4}`, `e₅ = {4, 5}`) and its 5-vertex, 5-edge line graph, verifying
   the matching/independent-set duality (`{e₁, e₅}` is a `0`-strong matching in `H` whose
   corresponding vertices `{1, 5}` form an independent set in `L(H)`, while failing the
   `1`-strong condition because `e₄ = {1, 4}` connects their endpoints; note that `line_graph.eps`
   in Figure 1 depicts the 4-vertex, 5-edge diamond graph `K_4 - e`).
3. **Lemma 2 (Eq. (A.4))**:
   Two-sided multiplicative Chernoff concentration inequality for sums of independent Bernoulli
   (and more generally `[0, 1]`-valued) random variables, together with bounded-expectation tail
   corollaries used in the proofs of the weighted matching and random-graph theorems.

## Main declarations

- `Papers.arxiv_2108_07650.strongMatching_maxDegree_lower_bound`
- `Papers.arxiv_2108_07650.strongMatching_simplePath_lower_bound`
- `Papers.arxiv_2108_07650.strongMatching_degreeMoment_lower_bound`
- `Papers.arxiv_2108_07650.strongMatching_ballPacking_upper_bound`
- `Papers.arxiv_2108_07650.strongMatching_puncturedBallPacking_upper_bound`
- `Papers.arxiv_2108_07650.figSquaresGraph`
- `Papers.arxiv_2108_07650.figSquaresGraph_edgeSet_ncard`
- `Papers.arxiv_2108_07650.figSquaresGraph_lineGraph_edgeSet_ncard`
- `Papers.arxiv_2108_07650.figSquaresGraph_matching_and_lineGraph_indepSet`
- `Papers.arxiv_2108_07650.unitSum_abs_sub_ge_le`
- `Papers.arxiv_2108_07650.bernSum_abs_sub_ge_le`

## Source correspondence

Corresponds to `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`):
- Appendix Lemma 1, Eqs. (A.1) and (A.2) (lines 527--565)
- Appendix Figure 1 (`line_graph.eps`, lines 543--552)
- Appendix Lemma 2, Eq. (A.4) (lines 569--575)

## Formalization notes

In Appendix Lemma 1 (Eq. (A.1)), the first lower bound is written with vertex-ball
cardinalities `d_{k+1}(u) - 1`, which fails for `k ≥ 1` on `K₂₀`; the sharp valid bound replaces
`d_{k+1}(u)` with the bounded-length simple-path count `p_{k+1}(u)` (`SimpleGraph.simplePathCount`).
In Appendix Lemma 1 line 535, `"if k₁ is odd"` means `"if k is odd"`, captured via `kHalf`.
-/

public section

namespace Papers.arxiv_2108_07650

open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Appendix Lemma 1 (`prop_one`) and Figure 1 (`fig_squares`) -/

section AppendixLemmaOne

variable {V : Type*} [Fintype V]

/-- **Maximum-degree lower bound (`prop_one`, second inequality in `nu_g_low`)**:
for any finite graph `H` with `E(H).Nonempty` and any `k : ℕ`,
`|E(H)| / (8 * Δ(H) ^ (k + 1)) ≤ ν_k(H)`. -/
theorem strongMatching_maxDegree_lower_bound (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeSet.Nonempty) (k : ℕ) :
    (H.edgeSet.ncard : ℝ) / (8 * (H.maxDegree : ℝ) ^ (k + 1)) ≤
      (H.strongMatchingNum k : ℝ) :=
  H.ncard_edgeSet_div_eight_mul_maxDegree_pow_le_strongMatchingNum hE k

/-- **Repaired average-degree / simple-path lower bound (`prop_one`, first inequality in
`nu_g_low`)**: for any finite graph `H` with `E(H).Nonempty` and no isolated edges,
`|E(H)| ^ 2 / (4 * ∑ u, d(u) * (p_{k+1}(u) - 1)) ≤ ν_k(H)`. -/
theorem strongMatching_simplePath_lower_bound (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeSet.Nonempty) (hno : H.NoIsolatedEdges) (k : ℕ) :
    (H.edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ u : V, (H.degree u : ℝ) * ((H.simplePathCount u (k + 1) : ℝ) - 1)) ≤
      (H.strongMatchingNum k : ℝ) :=
  H.sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum hE hno k

/-- **Degree-moment lower bound (`prop_one` corollary)**: for any finite graph `H` with
`E(H).Nonempty` and no isolated edges,
`|E(H)| ^ 2 / (4 * ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v, d(v) ^ s) ≤ ν_k(H)`. -/
theorem strongMatching_degreeMoment_lower_bound (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeSet.Nonempty) (hno : H.NoIsolatedEdges) (k : ℕ) :
    (H.edgeSet.ncard : ℝ) ^ 2 /
        (4 * ∑ s ∈ Finset.Icc 2 (k + 2), ∑ v : V, (H.degree v : ℝ) ^ s) ≤
      (H.strongMatchingNum k : ℝ) :=
  H.sq_ncard_edgeSet_div_four_mul_sum_degree_pow_le_strongMatchingNum hE hno k

/-- **Ball-packing upper bound (`prop_one`, `nu_g_up`)**: on a nonempty finite graph `H`, for
every `k : ℕ` (in particular `k ≥ 3` as in `prop_one`), setting `k₁ = kHalf k`,
`ν_k(H) ≤ |V| / min_u |B_{k₁}(u)|`. -/
theorem strongMatching_ballPacking_upper_bound [Nonempty V] (H : SimpleGraph V) (k : ℕ) :
    (H.strongMatchingNum k : ℝ) ≤
      (Fintype.card V : ℝ) /
        ((Finset.univ.image (fun u : V ↦ (H.closedBallFinset u (kHalf k)).card)).min'
          (Finset.univ_nonempty.image _) : ℝ) :=
  H.strongMatchingNum_le_card_div_min_card_closedBallFinset (two_mul_kHalf_le (k := k))

/-- **Punctured ball-packing upper bound (`prop_one`, `nu_g_up` when punctured balls are
nonempty)**: whenever `0 < |B_{kHalf k}^\circ(u)|` for all `u`,
`ν_k(H) ≤ |V| / min_u |B_{kHalf k}^\circ(u)|`. -/
theorem strongMatching_puncturedBallPacking_upper_bound [Nonempty V] (H : SimpleGraph V) (k : ℕ)
    (hpos : ∀ u : V, 0 < (H.puncturedBallFinset u (kHalf k)).card) :
    (H.strongMatchingNum k : ℝ) ≤
      (Fintype.card V : ℝ) /
        ((Finset.univ.image (fun u : V ↦ (H.puncturedBallFinset u (kHalf k)).card)).min'
          (Finset.univ_nonempty.image _) : ℝ) :=
  H.strongMatchingNum_le_card_div_min_card_puncturedBallFinset (two_mul_kHalf_le (k := k)) hpos

/-- An illustrative 6-vertex, 5-edge tree `H` on the `2 × 3` grid (`0 = top-left`,
`1 = top-middle`, `2 = top-right`, `3 = bottom-left`, `4 = bottom-middle`, `5 = bottom-right`)
with edges `e₁ = {0, 1}`, `e₂ = {0, 3}`, `e₃ = {1, 2}`, `e₄ = {1, 4}`, and `e₅ = {4, 5}`,
demonstrating the line-graph duality of Appendix Figure 1 (where `line_graph.eps` depicts
`K_4 - e`). -/
@[expose] def figSquaresGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `figSquaresGraph`. -/
instance : DecidableRel figSquaresGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)))

/-- The illustrative graph `figSquaresGraph` has `5` edges. -/
theorem figSquaresGraph_edgeSet_ncard : figSquaresGraph.edgeSet.ncard = 5 := by
  have hfin : figSquaresGraph.edgeFinset.card = 5 := by decide
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hfin]

private lemma figSquaresGraph_edgeFinset_eq :
    figSquaresGraph.edgeFinset =
      ({s((0 : Fin 6), 1), s(0, 3), s(1, 2), s(1, 4), s(4, 5)} : Finset (Sym2 (Fin 6))) := by
  decide

private def figSquaresEdgeEquiv : figSquaresGraph.edgeSet ≃ Fin 5 where
  toFun e :=
    if e.1 = s(0, 1) then 0
    else if e.1 = s(0, 3) then 1
    else if e.1 = s(1, 2) then 2
    else if e.1 = s(1, 4) then 3
    else 4
  invFun i :=
    match i with
    | ⟨0, _⟩ => ⟨s(0, 1), by decide⟩
    | ⟨1, _⟩ => ⟨s(0, 3), by decide⟩
    | ⟨2, _⟩ => ⟨s(1, 2), by decide⟩
    | ⟨3, _⟩ => ⟨s(1, 4), by decide⟩
    | ⟨4, _⟩ => ⟨s(4, 5), by decide⟩
  left_inv := by
    rintro ⟨e, he⟩
    apply Subtype.ext
    have hx : e ∈ figSquaresGraph.edgeFinset := by simp [he]
    rw [figSquaresGraph_edgeFinset_eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  right_inv i := by
    fin_cases i <;> decide

private def figSquaresLineModel : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelFigSquaresLineModel :
    DecidableRel figSquaresLineModel.Adj := fun i j ↦
  inferInstanceAs (Decidable (
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)))

private def figSquaresLineGraphIso : figSquaresGraph.lineGraph ≃g figSquaresLineModel where
  toEquiv := figSquaresEdgeEquiv
  map_rel_iff' {a b} := by
    rw [← figSquaresEdgeEquiv.symm_apply_apply a, ← figSquaresEdgeEquiv.symm_apply_apply b]
    generalize figSquaresEdgeEquiv a = i, figSquaresEdgeEquiv b = j
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    fin_cases i <;> fin_cases j <;>
      simp [figSquaresEdgeEquiv, figSquaresLineModel, Subtype.ext_iff]

/-- The line graph of `figSquaresGraph` has `5` edges (`{e₁, e₂}`, `{e₁, e₃}`,
`{e₁, e₄}`, `{e₃, e₄}`, and `{e₄, e₅}`). -/
theorem figSquaresGraph_lineGraph_edgeSet_ncard :
    figSquaresGraph.lineGraph.edgeSet.ncard = 5 := by
  have hmodel : figSquaresLineModel.edgeSet.ncard = 5 := by
    have hfin : figSquaresLineModel.edgeFinset.card = 5 := by decide
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hfin]
  have hbij : figSquaresGraph.lineGraph.edgeSet.ncard = figSquaresLineModel.edgeSet.ncard := by
    refine Set.ncard_congr (fun e _ ↦ e.map figSquaresLineGraphIso) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b => exact figSquaresLineGraphIso.map_adj_iff.mpr he
    · intro e₁ e₂ _ _ heq
      exact Sym2.map.injective figSquaresLineGraphIso.injective heq
    · intro f hf
      refine ⟨f.map figSquaresLineGraphIso.symm, ?_, ?_⟩
      · induction f using Sym2.ind with
        | _ i j => exact figSquaresLineGraphIso.symm.map_adj_iff.mpr hf
      · simp [Sym2.map_map]
  exact hbij.trans hmodel

/-- **Line-graph duality verification (Appendix Figure 1)**: in `figSquaresGraph`, the edges
`e₁ = {0, 1}` and `e₅ = {4, 5}` form a `0`-strong matching, the corresponding vertices `{1, 5}`
form an independent set in `figSquaresGraph.lineGraph`, and `{e₁, e₅}` is not `1`-strong because
`e₄ = {1, 4}` connects their endpoints at distance `1`. -/
theorem figSquaresGraph_matching_and_lineGraph_indepSet :
    figSquaresGraph.IsStrongMatching 0 ({s(0, 1), s(4, 5)} : Set (Sym2 (Fin 6))) ∧
      figSquaresGraph.lineGraph.IsIndepSet
        ({⟨s(0, 1), by decide⟩, ⟨s(4, 5), by decide⟩} : Set figSquaresGraph.edgeSet) ∧
      ¬ figSquaresGraph.IsStrongMatching 1 ({s(0, 1), s(4, 5)} : Set (Sym2 (Fin 6))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.isStrongMatching_zero_iff]
    refine ⟨?_, ?_⟩
    · rintro e (rfl | rfl) <;> decide
    · rintro e₁ (rfl | rfl) e₂ (rfl | rfl) hne <;> simp at hne
      · rw [Set.disjoint_left]; intro u hu₁ hu₂; simp at hu₁ hu₂; omega
      · rw [Set.disjoint_left]; intro u hu₁ hu₂; simp at hu₁ hu₂; omega
  · rintro e₁ (rfl | rfl) e₂ (rfl | rfl) hne hadj <;> simp at hne
    · obtain ⟨w, hw₁, hw₂⟩ := hadj.2; simp at hw₁ hw₂; omega
    · obtain ⟨w, hw₁, hw₂⟩ := hadj.2; simp at hw₁ hw₂; omega
  · intro hsm
    have hdist := hsm.lt_edist
      (by simp : s((0 : Fin 6), 1) ∈ ({s(0, 1), s(4, 5)} : Set (Sym2 (Fin 6))))
      (by simp : s((4 : Fin 6), 5) ∈ ({s(0, 1), s(4, 5)} : Set (Sym2 (Fin 6))))
      (by decide)
      (by simp : (1 : Fin 6) ∈ s((0 : Fin 6), 1))
      (by simp : (4 : Fin 6) ∈ s((4 : Fin 6), 5))
    have hadj : figSquaresGraph.Adj 1 4 := by decide
    have hle : figSquaresGraph.edist 1 4 ≤ 1 :=
      (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).edist_le
    exact not_lt_of_ge hle hdist

end AppendixLemmaOne

/-! ### 2. Appendix Lemma 2 (`lem_one`, `conc_est_f`) -/

section AppendixLemmaTwo

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Two-sided multiplicative Chernoff inequality (`lem_one`, eq. `conc_est_f`) for mutually
independent `[0, 1]`-valued random variables: for `0 ≤ ε ≤ 1 / 2` (and `0 < ε ≤ 1 / 2` in
particular), `P.real {ω | |∑ j ∈ s, X j ω - θ| ≥ θ * ε} ≤ 2 * exp (-(ε ^ 2 / 4) * θ)` where
`θ = ∑ j ∈ s, P[X j]`. -/
theorem unitSum_abs_sub_ge_le {X : ι → Ω → ℝ} (hindep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    P.real {ω | (∑ j ∈ s, P[X j]) * ε ≤ |∑ j ∈ s, X j ω - ∑ j ∈ s, P[X j]|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * ∑ j ∈ s, P[X j]) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let θ : ℝ := ∑ j ∈ s, P[X j]
  have hθ_nn : 0 ≤ θ :=
    Finset.sum_nonneg fun j hj ↦ integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1)
  have hε1' : ε ≤ 1 := hε1.trans (by norm_num)
  have hup := hindep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX h01 hε0 hε1'
  have hlo := hindep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hε0
  have hup_exp : Real.exp (-θ * ε ^ 2 / 3) ≤ Real.exp (-(ε ^ 2 / 4) * θ) := by
    refine Real.exp_le_exp.mpr ?_
    have hnonneg : 0 ≤ θ * ε ^ 2 := mul_nonneg hθ_nn (sq_nonneg ε)
    linarith
  have hlo_exp : Real.exp (-θ * ε ^ 2 / 2) ≤ Real.exp (-(ε ^ 2 / 4) * θ) := by
    refine Real.exp_le_exp.mpr ?_
    have hnonneg : 0 ≤ θ * ε ^ 2 := mul_nonneg hθ_nn (sq_nonneg ε)
    linarith
  have hsub : {ω | θ * ε ≤ |∑ j ∈ s, X j ω - θ|} ⊆
      {ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} ∪ {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total θ (∑ j ∈ s, X j ω) with hle | hle
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hω
      linarith
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hω
      linarith
  have hunion : P.real ({ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} ∪
        {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ}) ≤
      P.real {ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} +
        P.real {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ} :=
    measureReal_union_le _ _
  have hm : P.real {ω | θ * ε ≤ |∑ j ∈ s, X j ω - θ|} ≤
      P.real ({ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} ∪
        {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ}) :=
    measureReal_mono hsub
  calc P.real {ω | θ * ε ≤ |∑ j ∈ s, X j ω - θ|}
      ≤ P.real {ω | (1 + ε) * θ ≤ ∑ j ∈ s, X j ω} +
          P.real {ω | ∑ j ∈ s, X j ω ≤ (1 - ε) * θ} := hm.trans hunion
    _ ≤ Real.exp (-θ * ε ^ 2 / 3) + Real.exp (-θ * ε ^ 2 / 2) := add_le_add hup hlo
    _ ≤ Real.exp (-(ε ^ 2 / 4) * θ) + Real.exp (-(ε ^ 2 / 4) * θ) := add_le_add hup_exp hlo_exp
    _ = 2 * Real.exp (-(ε ^ 2 / 4) * θ) := (two_mul _).symm

/-- **Appendix Lemma 2 (`lem_one`, eq. `conc_est_f`)**:
if `{X_j}_{j ∈ s}` are independent `{0, 1}`-valued Bernoulli random variables with
`0 ≤ ε ≤ 1 / 2` (in particular for `0 < P(X_j = 1)` and `0 < ε ≤ 1 / 2`),
`T = ∑ j ∈ s, (X j ω : ℝ)`, and `θ = ∑ j ∈ s, P[fun ω ↦ (X j ω : ℝ)]`, then
`P.real {ω | |T - θ| ≥ θ * ε} ≤ 2 * exp (-(ε ^ 2 / 4) * θ)`. -/
theorem bernSum_abs_sub_ge_le {X : ι → Ω → ℕ} (hindep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (h01 : ∀ j ∈ s, ∀ ω, X j ω = 0 ∨ X j ω = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    P.real {ω | (∑ j ∈ s, P[fun ω' ↦ (X j ω' : ℝ)]) * ε ≤
        |∑ j ∈ s, (X j ω : ℝ) - ∑ j ∈ s, P[fun ω' ↦ (X j ω' : ℝ)]|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * ∑ j ∈ s, P[fun ω' ↦ (X j ω' : ℝ)]) := by
  have hindepR : iIndepFun (fun j ω ↦ (X j ω : ℝ)) P :=
    hindep.comp (fun _ n ↦ (n : ℝ)) fun _ ↦ measurable_from_top
  have hXR : ∀ j ∈ s, AEMeasurable (fun ω ↦ (X j ω : ℝ)) P := fun j hj ↦
    measurable_from_top.comp_aemeasurable (hX j hj)
  have h01R : ∀ j ∈ s, ∀ᵐ ω ∂P, (X j ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rcases h01 j hj ω with h0 | h1
      · simp [h0]
      · simp [h1]
  exact unitSum_abs_sub_ge_le hindepR hXR h01R hε0 hε1

/-- Bounded-expectation upper-tail helper (`δ ∈ [0, 1]`): if `m_lo ≤ ∑ j ∈ s, P[X j] ≤ m_hi`,
then `P.real {ω | (1 + δ) * m_hi ≤ ∑ j ∈ s, X j ω} ≤ exp (-m_lo * δ ^ 2 / 3)`. -/
theorem unitSum_ge_one_add_mul_le_of_le {X : ι → Ω → ℝ} (hindep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1)
    {m_lo m_hi δ : ℝ} (hlo : m_lo ≤ ∑ j ∈ s, P[X j]) (hhi : ∑ j ∈ s, P[X j] ≤ m_hi)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * m_hi ≤ ∑ j ∈ s, X j ω} ≤ Real.exp (-m_lo * δ ^ 2 / 3) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmono : {ω | (1 + δ) * m_hi ≤ ∑ j ∈ s, X j ω} ⊆
      {ω | (1 + δ) * (∑ j ∈ s, P[X j]) ≤ ∑ j ∈ s, X j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1d : 0 ≤ 1 + δ := by linarith
    exact (mul_le_mul_of_nonneg_left hhi h1d).trans hω
  have hchernoff := hindep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX h01 hδ0 hδ1
  have hexp : Real.exp (-(∑ j ∈ s, P[X j]) * δ ^ 2 / 3) ≤ Real.exp (-m_lo * δ ^ 2 / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith
  exact (measureReal_mono hmono).trans (hchernoff.trans hexp)

/-- Bounded-expectation lower-tail helper (`δ ∈ [0, 1]`): if `m_lo ≤ ∑ j ∈ s, P[X j]`, then
`P.real {ω | ∑ j ∈ s, X j ω ≤ (1 - δ) * m_lo} ≤ exp (-m_lo * δ ^ 2 / 2)`. -/
theorem unitSum_le_one_sub_mul_le_of_le {X : ι → Ω → ℝ} (hindep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1)
    {m_lo δ : ℝ} (hlo : m_lo ≤ ∑ j ∈ s, P[X j]) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∑ j ∈ s, X j ω ≤ (1 - δ) * m_lo} ≤ Real.exp (-m_lo * δ ^ 2 / 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmono : {ω | ∑ j ∈ s, X j ω ≤ (1 - δ) * m_lo} ⊆
      {ω | ∑ j ∈ s, X j ω ≤ (1 - δ) * (∑ j ∈ s, P[X j])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1d : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    exact hω.trans (mul_le_mul_of_nonneg_left hlo h1d)
  have hchernoff := hindep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ0
  have hexp : Real.exp (-(∑ j ∈ s, P[X j]) * δ ^ 2 / 2) ≤ Real.exp (-m_lo * δ ^ 2 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith
  exact (measureReal_mono hmono).trans (hchernoff.trans hexp)

end AppendixLemmaTwo

end Papers.arxiv_2108_07650

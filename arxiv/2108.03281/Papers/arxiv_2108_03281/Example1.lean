module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Lorna Treffert, James
   Ostrowski, Phillip C. Lotshaw, Travis S. Humble, George Siopsis, "Globally optimizing QAOA
   circuit depth for constrained optimization problems", arXiv:2108.03281,
   https://arxiv.org/abs/2108.03281. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03281.IntegerProgram

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Example 1 (`3satexample`): Linear, Product, and Optimal GVS Derived Graphs & Exact Depths

Formalization of the derived graphs, Table 2 sets, vertex degrees, ancillary counts, and exact
QAOA circuit depths for the running 4-clause, 5-variable 3-SAT example (`3satexample`,
`main.tex:238-329, 412-494, 549-628`, Figs. 1–3, Table 2) of `arXiv:2108.03281`:

- **Linear formulation (Sec. 2.4.1, Fig. 1)**: exact vertex degrees `(13, 13, 9, 10, 9)` for
  `x₁..x₅` and `5` for all 12 ancillas, `Δ = 13`, `χ' ∈ {13, 14}`, QAOA depth `∈ {14, 15}`.
- **Product 3-uniform hypergraph (Sec. 2.4.2, Fig. 2)**: all 4 hyperedges pairwise intersect,
  giving `χ'(H) = 4` and exact QAOA depth `5` (assuming 3-qubit gates, `0` ancillas).
- **Table 2 and sets `S`, `P`, `‖P‖` (`main.tex:560-587`)**: `|S| = 9`, `|P| = 7`, and
  `‖P‖ = (3, 4, 3, 3, 1)`.
- **Optimal GVS plan and derived graph (Sec. 3.2.1 & 4.1.1, Fig. 3)**: substituting `u₁₃ = x₁x₃`
  and `u₂₅ = x₂x₅` yields `8` ancillas (`< 12`), exact vertex degrees `(7, 8, 6, 5, 4)` for
  `x₁..x₅`, `7` for `u₁₃, u₂₅`, `3` for `δ₁₁, δ₂₁`, `2` for the 4 remaining slacks, `Δ = 8`, and
  an explicit proper 8-edge-coloring proving `χ'(G_GVS) = 8` and exact QAOA depth `9` (reconciling
  `main.tex:433, 492` "9 or 10" and `main.tex:628` "at most nine").
-/

public section

namespace Papers.arxiv_2108_03281

open Finset SimpleGraph
open scoped Hypergraph

section Example1Definition

/-- The running 4-clause, 5-variable 3-SAT instance of Example 1 (`3satexample`,
`main.tex:238-247`):
- `c0`: `x₁ ∨ x₂ ∨ ¬x₃` (`0, 1, ¬2`),
- `c1`: `x₁ ∨ x₃ ∨ x₄` (`0, 2, 3`),
- `c2`: `¬x₂ ∨ x₄ ∨ x₅` (`¬1, 3, 4`),
- `c3`: `x₁ ∨ ¬x₂ ∨ x₅` (`0, ¬1, 4`). -/
def example1 : Fin 4 → ThreeClause (Fin 5) :=
  ![⟨(0, true), (1, true), (2, false), by decide, by decide, by decide⟩,
    ⟨(0, true), (2, true), (3, true), by decide, by decide, by decide⟩,
    ⟨(1, false), (3, true), (4, true), by decide, by decide, by decide⟩,
    ⟨(0, true), (1, false), (4, true), by decide, by decide, by decide⟩]

/-- Exact variable sets of the four clauses of `example1`. -/
theorem example1_vars_eq :
    (example1 0).vars = {0, 1, 2} ∧
    (example1 1).vars = {0, 2, 3} ∧
    (example1 2).vars = {1, 3, 4} ∧
    (example1 3).vars = {0, 1, 4} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext v; rw [ThreeClause.mem_vars_iff]; revert v; decide)

private theorem example1_vars_vec (c : Fin 4) :
    (example1 c).vars =
      ![({0, 1, 2} : Finset (Fin 5)), {0, 2, 3}, {1, 3, 4}, {0, 1, 4}] c := by
  obtain ⟨h0, h1, h2, h3⟩ := example1_vars_eq
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The four clauses of Example 1 have pairwise distinct 3-variable monomials. -/
theorem example1_vars_injective : Function.Injective fun c : Fin 4 ↦ (example1 c).vars := by
  intro a b hab
  dsimp only at hab
  rw [example1_vars_vec a, example1_vars_vec b] at hab
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

/-- Exact candidate pair sets for each clause of Example 1 (Table 2, `main.tex:565-575`). -/
theorem example1_clausePairs_eq :
    clausePairs (example1 0) = {{0, 1}, {0, 2}, {1, 2}} ∧
    clausePairs (example1 1) = {{0, 2}, {0, 3}, {2, 3}} ∧
    clausePairs (example1 2) = {{1, 3}, {1, 4}, {3, 4}} ∧
    clausePairs (example1 3) = {{0, 1}, {0, 4}, {1, 4}} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext s; rw [mem_clausePairs_iff]; simp [example1])

/-- Exact expansion pair sets `P_c` for each clause of Example 1 (Table 2, `main.tex:565-575`). -/
theorem example1_clauseExpPairSets_eq :
    clauseExpPairSets (example1 0) = {{1, 2}, {0, 2}} ∧
    clauseExpPairSets (example1 1) = {{2, 3}, {0, 3}, {0, 2}} ∧
    clauseExpPairSets (example1 2) = {{1, 4}, {1, 3}} ∧
    clauseExpPairSets (example1 3) = {{1, 4}, {0, 1}} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext s; rw [mem_clauseExpPairSets_iff]; simp [example1])

private theorem exists_fin4_iff {P : Fin 4 → Prop} :
    (∃ c : Fin 4, P c) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨c, hc⟩
    fin_cases c
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

/-- Exact candidate pair set `S` (`main.tex:584`): 9 pairs (all pairs of `Fin 5` except `{2, 4}`).
-/
theorem example1_allCandidatePairs_eq :
    allCandidatePairs example1 =
      {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {3, 4}} := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := example1_clausePairs_eq
  ext s
  rw [mem_allCandidatePairs_iff, exists_fin4_iff, hc0, hc1, hc2, hc3]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Exact expansion pair set `P` (`main.tex:585`): 7 pairs (all of `S` except `{0, 4}` and
`{3, 4}`). -/
theorem example1_allExpansionPairs_eq :
    allExpansionPairs example1 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {1, 4}, {2, 3}} := by
  obtain ⟨he0, he1, he2, he3⟩ := example1_clauseExpPairSets_eq
  ext s
  rw [mem_allExpansionPairs_iff, exists_fin4_iff, he0, he1, he2, he3]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **Table 2 and sets `S`, `P`, `‖P‖` (`main.tex:584-586`)**: `|S| = 9`, `|P| = 7`, and the vector
of expansion-pair incidences is `‖P‖ = (3, 4, 3, 3, 1)`. -/
theorem example1_sets_and_table2 :
    (allCandidatePairs example1).card = 9 ∧
    (allExpansionPairs example1).card = 7 ∧
    ((allExpansionPairs example1).filter fun s ↦ (0 : Fin 5) ∈ s).card = 3 ∧
    ((allExpansionPairs example1).filter fun s ↦ (1 : Fin 5) ∈ s).card = 4 ∧
    ((allExpansionPairs example1).filter fun s ↦ (2 : Fin 5) ∈ s).card = 3 ∧
    ((allExpansionPairs example1).filter fun s ↦ (3 : Fin 5) ∈ s).card = 3 ∧
    ((allExpansionPairs example1).filter fun s ↦ (4 : Fin 5) ∈ s).card = 1 := by
  rw [example1_allCandidatePairs_eq, example1_allExpansionPairs_eq]
  decide

end Example1Definition

section Example1LinearAndProduct

private theorem example1_clausesContaining_eq :
    clausesContaining example1 0 = {0, 1, 3} ∧
    clausesContaining example1 1 = {0, 2, 3} ∧
    clausesContaining example1 2 = {0, 1} ∧
    clausesContaining example1 3 = {1, 2} ∧
    clausesContaining example1 4 = {2, 3} := by
  obtain ⟨h0, h1, h2, h3⟩ := example1_vars_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext c
    rw [mem_clausesContaining_iff]
    fin_cases c <;> simp [h0, h1, h2, h3]

/-- **Example 1 linear formulation (`main.tex:266-287`, Fig. 1)**: the dualized linear derived graph
uses `12` ancillary qubits, has exact variable degrees `(13, 13, 9, 10, 9)`, degree `5` on all
clause-indicator and slack vertices, maximum degree `13`, chromatic index in `{13, 14}`, and
QAOA circuit depth in `{14, 15}`. -/
theorem example1_linear_summary :
    Fintype.card {w : LinearVertex (Fin 5) (Fin 4) // w.isVar = false} = 12 ∧
    (linearDerivedGraph example1).degree (.var 0) = 13 ∧
    (linearDerivedGraph example1).degree (.var 1) = 13 ∧
    (linearDerivedGraph example1).degree (.var 2) = 9 ∧
    (linearDerivedGraph example1).degree (.var 3) = 10 ∧
    (linearDerivedGraph example1).degree (.var 4) = 9 ∧
    (∀ c : Fin 4, (linearDerivedGraph example1).degree (.clauseZ c) = 5) ∧
    (∀ (c : Fin 4) (k : Fin 2), (linearDerivedGraph example1).degree (.slack c k) = 5) ∧
    (linearDerivedGraph example1).maxDegree = 13 ∧
    ((linearDerivedGraph example1).chromaticIndex = 13 ∨
      (linearDerivedGraph example1).chromaticIndex = 14) ∧
    (hypergraphChromaticIndex (linearDerivedGraph example1).toHypergraph + 1 = 14 ∨
      hypergraphChromaticIndex (linearDerivedGraph example1).toHypergraph + 1 = 15) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := example1_clausesContaining_eq
  have hco_eq : ∀ u v : Fin 5,
      coClauses example1 u v = clausesContaining example1 u ∩ clausesContaining example1 v := by
    intro u v; ext c; simp [mem_coClauses_iff, mem_clausesContaining_iff]
  have hd0 : (linearDerivedGraph example1).degree (.var 0) = 13 := by
    rw [linearDerivedGraph_degree_var_eq_add]
    have hnb : (((Finset.univ : Finset (Fin 5)).erase 0).filter
        fun j : Fin 5 ↦ (coClauses example1 0 j).Nonempty) = {1, 2, 3, 4} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hco_eq,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4]
    rw [hc0, hnb]; decide
  have hd1 : (linearDerivedGraph example1).degree (.var 1) = 13 := by
    rw [linearDerivedGraph_degree_var_eq_add]
    have hnb : (((Finset.univ : Finset (Fin 5)).erase 1).filter
        fun j : Fin 5 ↦ (coClauses example1 1 j).Nonempty) = {0, 2, 3, 4} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hco_eq,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4]
    rw [hc1, hnb]; decide
  have hd2 : (linearDerivedGraph example1).degree (.var 2) = 9 := by
    rw [linearDerivedGraph_degree_var_eq_add]
    have hnb : (((Finset.univ : Finset (Fin 5)).erase 2).filter
        fun j : Fin 5 ↦ (coClauses example1 2 j).Nonempty) = {0, 1, 3} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hco_eq,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4]
    rw [hc2, hnb]; decide
  have hd3 : (linearDerivedGraph example1).degree (.var 3) = 10 := by
    rw [linearDerivedGraph_degree_var_eq_add]
    have hnb : (((Finset.univ : Finset (Fin 5)).erase 3).filter
        fun j : Fin 5 ↦ (coClauses example1 3 j).Nonempty) = {0, 1, 2, 4} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hco_eq,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4]
    rw [hc3, hnb]; decide
  have hd4 : (linearDerivedGraph example1).degree (.var 4) = 9 := by
    rw [linearDerivedGraph_degree_var_eq_add]
    have hnb : (((Finset.univ : Finset (Fin 5)).erase 4).filter
        fun j : Fin 5 ↦ (coClauses example1 4 j).Nonempty) = {0, 1, 3} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hco_eq,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4]
    rw [hc4, hnb]; decide
  have hmax : (linearDerivedGraph example1).maxDegree = 13 := by
    rw [linearDerivedGraph_maxDegree]
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      fin_cases i
      · exact hd0.le
      · exact hd1.le
      · exact hd2.le.trans (by decide)
      · exact hd3.le.trans (by decide)
      · exact hd4.le.trans (by decide)
    · exact hd0.ge.trans (Finset.le_sup (f := fun i : Fin 5 ↦
        (linearDerivedGraph example1).degree (.var i)) (Finset.mem_univ 0))
  have hchi : (linearDerivedGraph example1).chromaticIndex = 13 ∨
      (linearDerivedGraph example1).chromaticIndex = 14 := by
    have hv := chromaticIndex_eq_maxDegree_or_succ (linearDerivedGraph example1)
    rw [hmax] at hv
    exact hv
  have hdep : hypergraphChromaticIndex (linearDerivedGraph example1).toHypergraph + 1 = 14 ∨
      hypergraphChromaticIndex (linearDerivedGraph example1).toHypergraph + 1 = 15 := by
    rw [toHypergraph_chromaticIndex_eq]
    rcases hchi with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  refine ⟨by rw [card_linearAncillas]; decide, hd0, hd1, hd2, hd3, hd4,
    fun c ↦ linearDerivedGraph_degree_clauseZ example1 c,
    fun c k ↦ linearDerivedGraph_degree_slack example1 c k,
    hmax, hchi, hdep⟩

/-- **Example 1 product 3-uniform hypergraph (`main.tex:289-329`, Fig. 2)**: the four 3-variable
hyperedges pairwise intersect, so the line graph is `K₄`, the hypergraph chromatic index is `4`,
and the exact one-iteration QAOA circuit depth (with 3-qubit gates and `0` ancillas) is `5`. -/
theorem example1_product_depth :
    hypergraphChromaticIndex (productDerivedHypergraph example1) = 4 ∧
    minQAOADepth (productDerivedHypergraph example1) = 5 := by
  classical
  let H := productDerivedHypergraph example1
  have hchi : hypergraphChromaticIndex H = 4 := by
    apply le_antisymm
    · change H.lineGraph.chromaticNumber ≤ (4 : ℕ)
      rw [SimpleGraph.chromaticNumber_le_iff_colorable]
      let f : E(H) → Fin 4 := fun e ↦
        Classical.choose (mem_productDerivedHypergraph_edgeSet_iff.1 e.2)
      refine ⟨SimpleGraph.Coloring.mk f ?_⟩
      intro e₁ e₂ hadj hEq
      have h1 : ((example1 (f e₁)).vars : Set (Fin 5)) = e₁.1 :=
        Classical.choose_spec (mem_productDerivedHypergraph_edgeSet_iff.1 e₁.2)
      have h2 : ((example1 (f e₂)).vars : Set (Fin 5)) = e₂.1 :=
        Classical.choose_spec (mem_productDerivedHypergraph_edgeSet_iff.1 e₂.2)
      have hval : e₁.1 = e₂.1 :=
        h1.symm.trans ((congrArg (fun c ↦ ((example1 c).vars : Set (Fin 5))) hEq).trans h2)
      exact hadj.1 (Subtype.ext hval)
    · by_contra hlt
      push Not at hlt
      have hntop : hypergraphChromaticIndex H ≠ ⊤ :=
        ne_top_of_lt (lt_of_lt_of_le hlt le_rfl)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hntop
      have hm_lt : m < 4 := by
        rw [← hm] at hlt
        exact_mod_cast hlt
      have hle3 : H.lineGraph.chromaticNumber ≤ (3 : ℕ) := by
        change hypergraphChromaticIndex H ≤ (3 : ℕ)
        rw [← hm]
        exact_mod_cast Nat.le_of_lt_succ hm_lt
      obtain ⟨col⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.1 hle3
      let edgeOf : Fin 4 → E(H) := fun c ↦
        ⟨((example1 c).vars : Set (Fin 5)), mem_productDerivedHypergraph_edgeSet_iff.2 ⟨c, rfl⟩⟩
      have hadj : ∀ a b : Fin 4, a ≠ b → H.lineGraph.Adj (edgeOf a) (edgeOf b) := by
        intro a b hab
        refine ⟨fun hEq ↦ hab (example1_vars_injective
          (Finset.coe_injective (congrArg Subtype.val hEq))), ?_⟩
        fin_cases a <;> fin_cases b
        all_goals first
          | exact (hab rfl).elim
          | (refine ⟨0, ?_⟩; simp [edgeOf, example1_vars_vec]; done)
          | (refine ⟨1, ?_⟩; simp [edgeOf, example1_vars_vec]; done)
          | (refine ⟨3, ?_⟩; simp [edgeOf, example1_vars_vec])
      have hinj : Function.Injective (fun c : Fin 4 ↦ col (edgeOf c)) := by
        intro a b hEq
        by_contra hne
        exact col.valid (hadj a b hne) hEq
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
  refine ⟨hchi, ?_⟩
  rw [minQAOADepth_eq_chromaticIndex_add_one, hchi]
  norm_num

end Example1LinearAndProduct

section Example1OptimalGVS

/-- The optimal GVS plan for Example 1 (`main.tex:415, 613-618`): global substitutions
`u₁₃ = x₁x₃` (`{0, 2}`) covering `c0, c1` and `u₂₅ = x₂x₅` (`{1, 4}`) covering `c2, c3`. -/
def example1OptimalPlan : ThreeSATGVSPlan example1 where
  cover := ![({0, 2} : Finset (Fin 5)), {0, 2}, {1, 4}, {1, 4}]
  cover_mem c := by
    obtain ⟨hc0, hc1, hc2, hc3⟩ := example1_clausePairs_eq
    fin_cases c <;> simp [hc0, hc1, hc2, hc3]
  usedSubs := {{0, 2}, {1, 4}}
  cover_mem_used c := by fin_cases c <;> simp
  used_subset := by
    rw [example1_allCandidatePairs_eq]
    decide

/-- Active substitutions of `example1OptimalPlan`. -/
@[simp] theorem example1OptimalPlan_usedSubs :
    example1OptimalPlan.usedSubs = {{0, 2}, {1, 4}} := by
  simp [example1OptimalPlan]

/-- Clause-covering assignment of `example1OptimalPlan`. -/
@[simp] theorem example1OptimalPlan_cover :
    example1OptimalPlan.cover = ![({0, 2} : Finset (Fin 5)), {0, 2}, {1, 4}, {1, 4}] := by
  simp [example1OptimalPlan]

/-- **Example 1 optimal GVS degrees and ancillas (`main.tex:412-494, 618-628`, Fig. 3)**:
the optimal GVS derived graph uses `8` ancillas (fewer than linear's `12`), has exact degrees
`deg(x₁..x₅) = (7, 8, 6, 5, 4)`, `deg(u₁₃) = deg(u₂₅) = 7`, `deg(δ₁₁) = deg(δ₂₁) = 3`,
`deg(δ^{(2)}) = 2`, and maximum degree `Δ = 8`. -/
theorem example1_gvs_degrees :
    let D := example1OptimalPlan.toGVSDecomposition
    let G := D.fullGraph (allExpansionPairs example1)
    Fintype.card {w : D.Vertex // w.isVar = false} = 8 ∧
    G.degree (.var 0) = 7 ∧
    G.degree (.var 1) = 8 ∧
    G.degree (.var 2) = 6 ∧
    G.degree (.var 3) = 5 ∧
    G.degree (.var 4) = 4 ∧
    (∀ u : D.subs, G.degree (.sub u) = 7) ∧
    (∀ (u : D.subs) (k : Fin (D.slackCount u.1)), G.degree (.slack1 u k) = 3) ∧
    (∀ (u : D.subs) (i : u.1), G.degree (.slack2 u i) = 2) ∧
    G.maxDegree = 8 := by
  let D := example1OptimalPlan.toGVSDecomposition
  let G := D.fullGraph (allExpansionPairs example1)
  have hdeg := example1OptimalPlan.fullGraph_degrees example1_vars_injective
  dsimp only at hdeg
  obtain ⟨hv0, hv1, hv2, hv3⟩ := example1_vars_eq
  have hP := example1_allExpansionPairs_eq
  have hpair : ∀ u ∈ D.subs, u.card = 2 := by
    intro u hu
    rw [ThreeSATGVSPlan.toGVSDecomposition_subs] at hu
    simp only [example1OptimalPlan, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> decide
  have hm1 : ∀ u ∈ D.subs, D.slackCount u = 1 := fun u _ ↦
    ThreeSATGVSPlan.toGVSDecomposition_slackCount example1OptimalPlan u
  have hanc : Fintype.card {w : D.Vertex // w.isVar = false} = 8 := by
    rw [D.card_gvsAncillas_threeSAT hpair hm1, ThreeSATGVSPlan.toGVSDecomposition_subs]
    decide
  have hunsub : ∀ a : Fin 5,
      (Finset.univ.filter fun c : Fin 4 ↦
        a ∈ (example1 c).vars ∧ a ∉ example1OptimalPlan.cover c).card =
      (Finset.univ.filter fun c : Fin 4 ↦
        a ∈ (![({0, 1, 2} : Finset (Fin 5)), {0, 2, 3}, {1, 3, 4}, {0, 1, 4}] c) ∧
        a ∉ example1OptimalPlan.cover c).card := by
    intro a
    congr 1
    ext c
    fin_cases c <;> simp [hv0, hv1, hv2, hv3]
  have hd0 : G.degree (.var 0) = 7 := by
    have h := hdeg.2.2.1 0
    change G.degree (.var 0) = _ at h
    rw [h, hP, hunsub 0]; decide
  have hd1 : G.degree (.var 1) = 8 := by
    have h := hdeg.2.2.1 1
    change G.degree (.var 1) = _ at h
    rw [h, hP, hunsub 1]; decide
  have hd2 : G.degree (.var 2) = 6 := by
    have h := hdeg.2.2.1 2
    change G.degree (.var 2) = _ at h
    rw [h, hP, hunsub 2]; decide
  have hd3 : G.degree (.var 3) = 5 := by
    have h := hdeg.2.2.1 3
    change G.degree (.var 3) = _ at h
    rw [h, hP, hunsub 3]; decide
  have hd4 : G.degree (.var 4) = 4 := by
    have h := hdeg.2.2.1 4
    change G.degree (.var 4) = _ at h
    rw [h, hP, hunsub 4]; decide
  have hsub : ∀ u : D.subs, G.degree (.sub u) = 7 := by
    intro u
    have h : G.degree (.sub u) =
        5 + (Finset.univ.filter fun c : Fin 4 ↦ example1OptimalPlan.cover c = u.1).card :=
      hdeg.2.2.2 u
    rw [h]
    have hu : u.1 ∈ example1OptimalPlan.usedSubs := by
      simpa only [D, ThreeSATGVSPlan.toGVSDecomposition_subs] using u.2
    simp only [example1OptimalPlan, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with huEq | huEq
    · rw [huEq]; decide
    · rw [huEq]; decide
  have hsl1 : ∀ (u : D.subs) (k : Fin (D.slackCount u.1)), G.degree (.slack1 u k) = 3 := by
    intro u k
    have hnbr : G.neighborFinset (.slack1 u k) = D.subGraph.neighborFinset (.slack1 u k) := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
        GVSDecomposition.fullGraph_adj_iff]
      simp
    rw [← G.card_neighborFinset_eq_degree, hnbr, D.subGraph.card_neighborFinset_eq_degree,
      D.subGraph_degree_slack1 u k, hpair u.1 u.2, hm1 u.1 u.2]
  have hsl2 : ∀ (u : D.subs) (i : u.1), G.degree (.slack2 u i) = 2 := by
    intro u i
    have hnbr : G.neighborFinset (.slack2 u i) = D.subGraph.neighborFinset (.slack2 u i) := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
        GVSDecomposition.fullGraph_adj_iff]
      simp
    rw [← G.card_neighborFinset_eq_degree, hnbr, D.subGraph.card_neighborFinset_eq_degree,
      D.subGraph_degree_slack2 u i]
  have hmax : G.maxDegree = 8 := by
    apply le_antisymm
    · refine SimpleGraph.maxDegree_le_of_forall_degree_le G 8 fun w ↦ ?_
      cases w with
      | var a =>
        fin_cases a
        · exact hd0.le.trans (by decide)
        · exact hd1.le
        · exact hd2.le.trans (by decide)
        · exact hd3.le.trans (by decide)
        · exact hd4.le.trans (by decide)
      | sub u => rw [hsub u]; decide
      | slack1 u k => rw [hsl1 u k]; decide
      | slack2 u i => rw [hsl2 u i]; decide
    · exact hd1.ge.trans (G.degree_le_maxDegree (.var 1))
  exact ⟨hanc, hd0, hd1, hd2, hd3, hd4, hsub, hsl1, hsl2, hmax⟩

/-! ### Explicit Proper 8-Edge-Coloring of Example 1's GVS Derived Graph (`χ' = 8`, depth `9`) -/

private def ex1Idx : example1OptimalPlan.toGVSDecomposition.Vertex → Fin 13
  | .var i => ⟨i.1, by omega⟩
  | .sub u => if u.1 = ({0, 2} : Finset (Fin 5)) then 5 else 6
  | .slack1 u _ => if u.1 = ({0, 2} : Finset (Fin 5)) then 7 else 10
  | .slack2 u i =>
      if u.1 = ({0, 2} : Finset (Fin 5)) then
        if i.1 = 0 then 8 else 9
      else
        if i.1 = 1 then 11 else 12

private theorem ex1Idx_injective : Function.Injective ex1Idx := by
  intro w₁ w₂ hEq
  have hne14 : ({1, 4} : Finset (Fin 5)) ≠ {0, 2} := by decide
  have hsubs : ∀ u : example1OptimalPlan.toGVSDecomposition.subs,
      u.1 = ({0, 2} : Finset (Fin 5)) ∨ u.1 = ({1, 4} : Finset (Fin 5)) := by
    intro u
    have hu : u.1 ∈ example1OptimalPlan.usedSubs := by
      simpa only [ThreeSATGVSPlan.toGVSDecomposition_subs] using u.2
    simpa [example1OptimalPlan] using hu
  have hval := congrArg Fin.val hEq
  cases w₁ with
  | var i =>
    cases w₂ with
    | var j =>
      have : i.1 = j.1 := by simpa [ex1Idx] using hval
      exact congrArg GVSDecomposition.Vertex.var (Fin.ext this)
    | sub u =>
      rcases hsubs u with hu | hu <;> simp [ex1Idx, hu, hne14] at hval <;> omega
    | slack1 u k =>
      rcases hsubs u with hu | hu <;> simp [ex1Idx, hu, hne14] at hval <;> omega
    | slack2 u j =>
      rcases hsubs u with hu | hu
      · have hj : j.1 = 0 ∨ j.1 = 2 := by simpa [hu] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu, hj] at hval <;> omega
      · have hj : j.1 = 1 ∨ j.1 = 4 := by simpa [hu] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu, hj, hne14] at hval <;> omega
  | sub u₁ =>
    cases w₂ with
    | var j =>
      rcases hsubs u₁ with hu | hu <;> simp [ex1Idx, hu, hne14] at hval <;> omega
    | sub u₂ =>
      rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2
      · exact congrArg GVSDecomposition.Vertex.sub (Subtype.ext (hu1.trans hu2.symm))
      · simp [ex1Idx, hu1, hu2, hne14] at hval
      · simp [ex1Idx, hu1, hu2, hne14] at hval
      · exact congrArg GVSDecomposition.Vertex.sub (Subtype.ext (hu1.trans hu2.symm))
    | slack1 u₂ k =>
      rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2 <;>
        simp [ex1Idx, hu1, hu2, hne14] at hval
    | slack2 u₂ j =>
      rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2
      · have hj : j.1 = 0 ∨ j.1 = 2 := by simpa [hu2] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu1, hu2, hj] at hval
      · have hj : j.1 = 1 ∨ j.1 = 4 := by simpa [hu2] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu1, hu2, hj, hne14] at hval
      · have hj : j.1 = 0 ∨ j.1 = 2 := by simpa [hu2] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu1, hu2, hj, hne14] at hval
      · have hj : j.1 = 1 ∨ j.1 = 4 := by simpa [hu2] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu1, hu2, hj, hne14] at hval
  | slack1 u₁ k₁ =>
    cases w₂ with
    | var j =>
      rcases hsubs u₁ with hu | hu <;> simp [ex1Idx, hu, hne14] at hval <;> omega
    | sub u₂ =>
      rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2 <;>
        simp [ex1Idx, hu1, hu2, hne14] at hval
    | slack1 u₂ k₂ =>
      have huEq : u₁ = u₂ := by
        rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2
        · exact Subtype.ext (hu1.trans hu2.symm)
        · simp [ex1Idx, hu1, hu2, hne14] at hval
        · simp [ex1Idx, hu1, hu2, hne14] at hval
        · exact Subtype.ext (hu1.trans hu2.symm)
      subst huEq
      have hk1 : k₁.1 < 1 := by
        simpa only [ThreeSATGVSPlan.toGVSDecomposition_slackCount] using k₁.2
      have hk2 : k₂.1 < 1 := by
        simpa only [ThreeSATGVSPlan.toGVSDecomposition_slackCount] using k₂.2
      exact congrArg (GVSDecomposition.Vertex.slack1 u₁) (Fin.ext (by omega))
    | slack2 u₂ j =>
      rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2
      · have hj : j.1 = 0 ∨ j.1 = 2 := by simpa [hu2] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu1, hu2, hj] at hval
      · have hj : j.1 = 1 ∨ j.1 = 4 := by simpa [hu2] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu1, hu2, hj, hne14] at hval
      · have hj : j.1 = 0 ∨ j.1 = 2 := by simpa [hu2] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu1, hu2, hj, hne14] at hval
      · have hj : j.1 = 1 ∨ j.1 = 4 := by simpa [hu2] using j.2
        rcases hj with hj | hj <;> simp [ex1Idx, hu1, hu2, hj, hne14] at hval
  | slack2 u₁ i₁ =>
    cases w₂ with
    | var j =>
      rcases hsubs u₁ with hu1 | hu1
      · have hi : i₁.1 = 0 ∨ i₁.1 = 2 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hi] at hval <;> omega
      · have hi : i₁.1 = 1 ∨ i₁.1 = 4 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hi, hne14] at hval <;> omega
    | sub u₂ =>
      rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2
      · have hi : i₁.1 = 0 ∨ i₁.1 = 2 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hu2, hi] at hval
      · have hi : i₁.1 = 0 ∨ i₁.1 = 2 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hu2, hi, hne14] at hval
      · have hi : i₁.1 = 1 ∨ i₁.1 = 4 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hu2, hi, hne14] at hval
      · have hi : i₁.1 = 1 ∨ i₁.1 = 4 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hu2, hi, hne14] at hval
    | slack1 u₂ k₂ =>
      rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2
      · have hi : i₁.1 = 0 ∨ i₁.1 = 2 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hu2, hi] at hval
      · have hi : i₁.1 = 0 ∨ i₁.1 = 2 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hu2, hi, hne14] at hval
      · have hi : i₁.1 = 1 ∨ i₁.1 = 4 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hu2, hi, hne14] at hval
      · have hi : i₁.1 = 1 ∨ i₁.1 = 4 := by simpa [hu1] using i₁.2
        rcases hi with hi | hi <;> simp [ex1Idx, hu1, hu2, hi, hne14] at hval
    | slack2 u₂ i₂ =>
      rcases hsubs u₁ with hu1 | hu1 <;> rcases hsubs u₂ with hu2 | hu2
      · have huEq : u₁ = u₂ := Subtype.ext (hu1.trans hu2.symm)
        subst huEq
        have hi1 : i₁.1 = 0 ∨ i₁.1 = 2 := by simpa [hu1] using i₁.2
        have hi2 : i₂.1 = 0 ∨ i₂.1 = 2 := by simpa [hu1] using i₂.2
        rcases hi1 with hi1 | hi1 <;> rcases hi2 with hi2 | hi2
        · exact congrArg (GVSDecomposition.Vertex.slack2 u₁) (Subtype.ext (hi1.trans hi2.symm))
        · simp [ex1Idx, hu1, hi1, hi2] at hval
        · simp [ex1Idx, hu1, hi1, hi2] at hval
        · exact congrArg (GVSDecomposition.Vertex.slack2 u₁) (Subtype.ext (hi1.trans hi2.symm))
      · have hi1 : i₁.1 = 0 ∨ i₁.1 = 2 := by simpa [hu1] using i₁.2
        have hi2 : i₂.1 = 1 ∨ i₂.1 = 4 := by simpa [hu2] using i₂.2
        rcases hi1 with hi1 | hi1 <;> rcases hi2 with hi2 | hi2 <;>
          simp [ex1Idx, hu1, hu2, hi1, hi2, hne14] at hval
      · have hi1 : i₁.1 = 1 ∨ i₁.1 = 4 := by simpa [hu1] using i₁.2
        have hi2 : i₂.1 = 0 ∨ i₂.1 = 2 := by simpa [hu2] using i₂.2
        rcases hi1 with hi1 | hi1 <;> rcases hi2 with hi2 | hi2 <;>
          simp [ex1Idx, hu1, hu2, hi1, hi2, hne14] at hval
      · have huEq : u₁ = u₂ := Subtype.ext (hu1.trans hu2.symm)
        subst huEq
        have hi1 : i₁.1 = 1 ∨ i₁.1 = 4 := by simpa [hu1] using i₁.2
        have hi2 : i₂.1 = 1 ∨ i₂.1 = 4 := by simpa [hu1] using i₂.2
        rcases hi1 with hi1 | hi1 <;> rcases hi2 with hi2 | hi2
        · exact congrArg (GVSDecomposition.Vertex.slack2 u₁) (Subtype.ext (hi1.trans hi2.symm))
        · simp [ex1Idx, hu1, hi1, hi2, hne14] at hval
        · simp [ex1Idx, hu1, hi1, hi2, hne14] at hval
        · exact congrArg (GVSDecomposition.Vertex.slack2 u₁) (Subtype.ext (hi1.trans hi2.symm))

private def ex1ColorUpper (a b : Fin 13) : Option (Fin 8) :=
  match a.1, b.1 with
  | 0, 1 => some 0 | 0, 2 => some 2 | 0, 3 => some 3 | 0, 5 => some 1
  | 0, 6 => some 6 | 0, 7 => some 4 | 0, 8 => some 5
  | 1, 2 => some 1 | 1, 3 => some 2 | 1, 4 => some 3 | 1, 5 => some 4
  | 1, 6 => some 5 | 1, 10 => some 6 | 1, 11 => some 7
  | 2, 3 => some 0 | 2, 5 => some 3 | 2, 7 => some 5 | 2, 9 => some 6
  | 3, 5 => some 5 | 3, 6 => some 1
  | 4, 6 => some 0 | 4, 10 => some 1 | 4, 12 => some 2
  | 5, 7 => some 0 | 5, 8 => some 2 | 5, 9 => some 7
  | 6, 10 => some 2 | 6, 11 => some 3 | 6, 12 => some 4
  | _, _ => none

private def ex1ColorOpt (a b : Fin 13) : Option (Fin 8) :=
  if a.1 < b.1 then ex1ColorUpper a b else ex1ColorUpper b a

private theorem ex1ColorOpt_symm (a b : Fin 13) : ex1ColorOpt a b = ex1ColorOpt b a := by
  revert a b; decide

private theorem ex1ColorOpt_proper :
    ∀ a b c : Fin 13, ∀ col : Fin 8,
      ex1ColorOpt a b = some col → ex1ColorOpt a c = some col → b = c := by
  decide

private theorem ex1_adj_isSome {w₁ w₂ : example1OptimalPlan.toGVSDecomposition.Vertex}
    (hadj : (example1OptimalPlan.toGVSDecomposition.fullGraph
      (allExpansionPairs example1)).Adj w₁ w₂) :
    (ex1ColorOpt (ex1Idx w₁) (ex1Idx w₂)).isSome = true := by
  let D := example1OptimalPlan.toGVSDecomposition
  have hne14 : ({1, 4} : Finset (Fin 5)) ≠ {0, 2} := by decide
  have hsubs : ∀ u : D.subs, u.1 = ({0, 2} : Finset (Fin 5)) ∨ u.1 = ({1, 4} : Finset (Fin 5)) := by
    intro u
    have hu : u.1 ∈ example1OptimalPlan.usedSubs := by
      simpa only [D, ThreeSATGVSPlan.toGVSDecomposition_subs] using u.2
    simpa [example1OptimalPlan] using hu
  have hmem_c1 : ∀ (u : D.subs) (w : D.Vertex), D.inConstraint1 u w →
      (u.1 = ({0, 2} : Finset (Fin 5)) → ex1Idx w ∈ ({0, 2, 5, 7} : Finset (Fin 13))) ∧
      (u.1 = ({1, 4} : Finset (Fin 5)) → ex1Idx w ∈ ({1, 4, 6, 10} : Finset (Fin 13))) := by
    intro u w hw
    constructor <;> intro hu
    · cases w with
      | var i =>
        have hi : i = 0 ∨ i = 2 := by simpa [hu] using hw
        rcases hi with rfl | rfl <;> decide
      | sub u' =>
        have hEq : u' = u := by simpa using hw
        subst hEq; simp [ex1Idx, hu]
      | slack1 u' _ =>
        have hEq : u' = u := by simpa using hw
        subst hEq; simp [ex1Idx, hu]
      | slack2 _ _ => simp at hw
    · cases w with
      | var i =>
        have hi : i = 1 ∨ i = 4 := by simpa [hu] using hw
        rcases hi with rfl | rfl <;> decide
      | sub u' =>
        have hEq : u' = u := by simpa using hw
        subst hEq; simp [ex1Idx, hu, hne14]
      | slack1 u' _ =>
        have hEq : u' = u := by simpa using hw
        subst hEq; simp [ex1Idx, hu, hne14]
      | slack2 _ _ => simp at hw
  have hmem_c2 : ∀ (u : D.subs) (i : u.1) (w : D.Vertex), D.inConstraint2 u i w →
      (u.1 = ({0, 2} : Finset (Fin 5)) → i.1 = 0 → ex1Idx w ∈ ({0, 5, 8} : Finset (Fin 13))) ∧
      (u.1 = ({0, 2} : Finset (Fin 5)) → i.1 = 2 → ex1Idx w ∈ ({2, 5, 9} : Finset (Fin 13))) ∧
      (u.1 = ({1, 4} : Finset (Fin 5)) → i.1 = 1 → ex1Idx w ∈ ({1, 6, 11} : Finset (Fin 13))) ∧
      (u.1 = ({1, 4} : Finset (Fin 5)) → i.1 = 4 → ex1Idx w ∈ ({4, 6, 12} : Finset (Fin 13))) := by
    intro u i w hw
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hu hi
    all_goals
      cases w with
      | var j =>
        have hj : j = i.1 := by simpa using hw
        rw [hj, hi]; decide
      | sub u' =>
        have hEq : u' = u := by simpa using hw
        subst hEq; simp [ex1Idx, hu, hne14]
      | slack1 _ _ => simp at hw
      | slack2 u' j =>
        obtain ⟨hEq, hj⟩ := (D.inConstraint2_slack2_iff u u' i j).1 hw
        subst hEq
        simp [ex1Idx, hu, hj, hi, hne14]
  have hrep_idx : ∀ (A : Finset (Fin 5)) (w : D.Vertex), D.factorRepresents A w →
      (A = {0, 2} → ex1Idx w = 5) ∧ (A = {1, 4} → ex1Idx w = 6) ∧
      (A = {0} → ex1Idx w = 0) ∧ (A = {1} → ex1Idx w = 1) ∧ (A = {3} → ex1Idx w = 3) := by
    intro A w hw
    have hcard_u : ∀ u : D.subs, u.1.card = 2 := fun u ↦ by
      rcases hsubs u with hu | hu <;> (rw [hu]; decide)
    cases w with
    | var j =>
      have hA : A = {j} := by simpa using hw
      refine ⟨fun h ↦ by exfalso; rw [h] at hA; have := congrArg Finset.card hA; simp at this,
        fun h ↦ by exfalso; rw [h] at hA; have := congrArg Finset.card hA; simp at this,
        fun h ↦ by
          have hj : j = 0 := Finset.singleton_injective (hA.symm.trans h)
          rw [hj]; rfl,
        fun h ↦ by
          have hj : j = 1 := Finset.singleton_injective (hA.symm.trans h)
          rw [hj]; rfl,
        fun h ↦ by
          have hj : j = 3 := Finset.singleton_injective (hA.symm.trans h)
          rw [hj]; rfl⟩
    | sub u =>
      have hA : A = u.1 := by simpa using hw
      refine ⟨fun h ↦ by simp [ex1Idx, ← hA, h],
        fun h ↦ by simp [ex1Idx, ← hA, h, hne14],
        fun h ↦ by exfalso; have := hcard_u u; rw [← hA, h] at this; simp at this,
        fun h ↦ by exfalso; have := hcard_u u; rw [← hA, h] at this; simp at this,
        fun h ↦ by exfalso; have := hcard_u u; rw [← hA, h] at this; simp at this⟩
    | slack1 _ _ => simp at hw
    | slack2 _ _ => simp at hw
  have hcl_c1_a : ∀ a b : Fin 13, a ≠ b → a ∈ ({0, 2, 5, 7} : Finset (Fin 13)) →
      b ∈ ({0, 2, 5, 7} : Finset (Fin 13)) → (ex1ColorOpt a b).isSome = true := by decide
  have hcl_c1_b : ∀ a b : Fin 13, a ≠ b → a ∈ ({1, 4, 6, 10} : Finset (Fin 13)) →
      b ∈ ({1, 4, 6, 10} : Finset (Fin 13)) → (ex1ColorOpt a b).isSome = true := by decide
  have hcl_c2_1 : ∀ a b : Fin 13, a ≠ b → a ∈ ({0, 5, 8} : Finset (Fin 13)) →
      b ∈ ({0, 5, 8} : Finset (Fin 13)) → (ex1ColorOpt a b).isSome = true := by decide
  have hcl_c2_2 : ∀ a b : Fin 13, a ≠ b → a ∈ ({2, 5, 9} : Finset (Fin 13)) →
      b ∈ ({2, 5, 9} : Finset (Fin 13)) → (ex1ColorOpt a b).isSome = true := by decide
  have hcl_c2_3 : ∀ a b : Fin 13, a ≠ b → a ∈ ({1, 6, 11} : Finset (Fin 13)) →
      b ∈ ({1, 6, 11} : Finset (Fin 13)) → (ex1ColorOpt a b).isSome = true := by decide
  have hcl_c2_4 : ∀ a b : Fin 13, a ≠ b → a ∈ ({4, 6, 12} : Finset (Fin 13)) →
      b ∈ ({4, 6, 12} : Finset (Fin 13)) → (ex1ColorOpt a b).isSome = true := by decide
  have hne : ex1Idx w₁ ≠ ex1Idx w₂ := fun h ↦
    hadj.ne (ex1Idx_injective h)
  rw [GVSDecomposition.fullGraph_adj_iff] at hadj
  rcases hadj with hsub | ⟨i, j, _, hP, rfl, rfl⟩
  · rw [GVSDecomposition.subGraph_adj_iff] at hsub
    rcases hsub.2 with ⟨u, h1, h2⟩ | ⟨u, i, h1, h2⟩ | ⟨m, hm, hmon⟩
    · rcases hsubs u with hu | hu
      · exact hcl_c1_a _ _ hne ((hmem_c1 u w₁ h1).1 hu) ((hmem_c1 u w₂ h2).1 hu)
      · exact hcl_c1_b _ _ hne ((hmem_c1 u w₁ h1).2 hu) ((hmem_c1 u w₂ h2).2 hu)
    · rcases hsubs u with hu | hu
      · have hi : i.1 = 0 ∨ i.1 = 2 := by simpa [hu] using i.2
        rcases hi with hi | hi
        · exact hcl_c2_1 _ _ hne ((hmem_c2 u i w₁ h1).1 hu hi) ((hmem_c2 u i w₂ h2).1 hu hi)
        · exact hcl_c2_2 _ _ hne ((hmem_c2 u i w₁ h1).2.1 hu hi) ((hmem_c2 u i w₂ h2).2.1 hu hi)
      · have hi : i.1 = 1 ∨ i.1 = 4 := by simpa [hu] using i.2
        rcases hi with hi | hi
        · exact hcl_c2_3 _ _ hne ((hmem_c2 u i w₁ h1).2.2.1 hu hi)
            ((hmem_c2 u i w₂ h2).2.2.1 hu hi)
        · exact hcl_c2_4 _ _ hne ((hmem_c2 u i w₁ h1).2.2.2 hu hi)
            ((hmem_c2 u i w₂ h2).2.2.2 hu hi)
    · rw [ThreeSATGVSPlan.toGVSDecomposition_monomials, mem_expansionThreeSet_iff] at hm
      obtain ⟨c, rfl⟩ := hm
      have hfac := example1OptimalPlan.toGVSDecomposition_factors example1_vars_injective c
      rcases hmon with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · rw [hfac.1] at hA; rw [hfac.2] at hB
        fin_cases c
        · have h1 := (hrep_idx _ w₁ hA).1 rfl
          have h2 := (hrep_idx _ w₂ hB).2.2.2.1 (by rw [example1_vars_vec]; decide)
          rw [h1, h2]; decide
        · have h1 := (hrep_idx _ w₁ hA).1 rfl
          have h2 := (hrep_idx _ w₂ hB).2.2.2.2 (by rw [example1_vars_vec]; decide)
          rw [h1, h2]; decide
        · have h1 := (hrep_idx _ w₁ hA).2.1 rfl
          have h2 := (hrep_idx _ w₂ hB).2.2.2.2 (by rw [example1_vars_vec]; decide)
          rw [h1, h2]; decide
        · have h1 := (hrep_idx _ w₁ hA).2.1 rfl
          have h2 := (hrep_idx _ w₂ hB).2.2.1 (by rw [example1_vars_vec]; decide)
          rw [h1, h2]; decide
      · rw [hfac.1] at hA; rw [hfac.2] at hB
        fin_cases c
        · have h1 := (hrep_idx _ w₂ hA).1 rfl
          have h2 := (hrep_idx _ w₁ hB).2.2.2.1 (by rw [example1_vars_vec]; decide)
          rw [h1, h2]; decide
        · have h1 := (hrep_idx _ w₂ hA).1 rfl
          have h2 := (hrep_idx _ w₁ hB).2.2.2.2 (by rw [example1_vars_vec]; decide)
          rw [h1, h2]; decide
        · have h1 := (hrep_idx _ w₂ hA).2.1 rfl
          have h2 := (hrep_idx _ w₁ hB).2.2.2.2 (by rw [example1_vars_vec]; decide)
          rw [h1, h2]; decide
        · have h1 := (hrep_idx _ w₂ hA).2.1 rfl
          have h2 := (hrep_idx _ w₁ hB).2.2.1 (by rw [example1_vars_vec]; decide)
          rw [h1, h2]; decide
  · rw [example1_allExpansionPairs_eq] at hP
    fin_cases i <;> fin_cases j <;> (try exact (by exfalso; revert hP; decide)) <;> decide

/-- **Exact chromatic index and QAOA circuit depth for Example 1's optimal GVS derived graph**
(`main.tex:433, 492, 628`): `G_GVS` admits a proper 8-edge-coloring (class 1 graph with `Δ = 8`),
so `χ'(G_GVS) = 8` and the exact one-iteration QAOA circuit depth is `9` — strictly shallower than
the linear formulation's depth `∈ {14, 15}` and using `8 < 12` ancillary qubits. -/
theorem example1_gvs_exact_depth :
    let G := example1OptimalPlan.toGVSDecomposition.fullGraph (allExpansionPairs example1)
    G.EdgeColorable 8 ∧
    G.chromaticIndex = 8 ∧
    hypergraphChromaticIndex G.toHypergraph + 1 = 9 := by
  classical
  let G := example1OptimalPlan.toGVSDecomposition.fullGraph (allExpansionPairs example1)
  have hcol8 : G.EdgeColorable 8 := by
    let colorSym : Sym2 example1OptimalPlan.toGVSDecomposition.Vertex → Fin 8 :=
      Sym2.lift ⟨fun w₁ w₂ ↦ (ex1ColorOpt (ex1Idx w₁) (ex1Idx w₂)).getD 0,
        fun w₁ w₂ ↦ by dsimp only; rw [ex1ColorOpt_symm]⟩
    refine ⟨SimpleGraph.EdgeColoring.mk (fun e ↦ colorSym e.1) ?_⟩
    intro e₁ e₂ w hne hw₁ hw₂ hEq
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.1 hw₁
    obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.1 hw₂
    have hs₁ : (ex1ColorOpt (ex1Idx w) (ex1Idx w₁)).isSome = true := ex1_adj_isSome he₁
    have hs₂ : (ex1ColorOpt (ex1Idx w) (ex1Idx w₂)).isSome = true := ex1_adj_isSome he₂
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.1 hs₁
    obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.1 hs₂
    have hval1 : colorSym s(w, w₁) = c₁ := by simp [colorSym, hc₁]
    have hval2 : colorSym s(w, w₂) = c₂ := by simp [colorSym, hc₂]
    have hcEq : c₁ = c₂ := hval1.symm.trans (hEq.trans hval2)
    subst hcEq
    have hidxEq : ex1Idx w₁ = ex1Idx w₂ := ex1ColorOpt_proper _ _ _ c₁ hc₁ hc₂
    have hwEq : w₁ = w₂ := ex1Idx_injective hidxEq
    subst hwEq
    exact hne rfl
  have hmax : G.maxDegree = 8 := (example1_gvs_degrees).2.2.2.2.2.2.2.2.2
  have hchi : G.chromaticIndex = 8 := by
    apply le_antisymm
    · exact (SimpleGraph.chromaticIndex_le_iff_edgeColorable G).2 hcol8
    · have hlo := maxDegree_le_chromaticIndex G
      rw [hmax] at hlo
      exact hlo
  refine ⟨hcol8, hchi, ?_⟩
  rw [toHypergraph_chromaticIndex_eq, hchi]
  norm_num

end Example1OptimalGVS


end Papers.arxiv_2108_03281

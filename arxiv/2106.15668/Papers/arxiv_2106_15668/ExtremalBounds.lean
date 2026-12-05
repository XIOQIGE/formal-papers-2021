module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristina Dedndreaj, "Two extremal problems
   in the light of Lex graphs", arXiv:2106.15668, https://arxiv.org/abs/2106.15668. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15668.ArithmeticDecomp
public import Papers.arxiv_2106_15668.ColexCliqueBound
public import Papers.arxiv_2106_15668.LexGraph

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Independence-Number and Fixed-Size Independent-Set Bounds

This module formalizes the extremal upper bounds and sharpness results for the independence number
and the number of fixed-size independent sets of `G(n, m)` graphs in Dedndreaj's study of extremal
problems via Lex graphs (`arXiv:2106.15668v2`), proved under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2106_15668`)

- `maxIndepNum`, `maxIndepNum_def`, `isGreatest_maxIndepNum`, `indepNum_le_maxIndepNum`,
  `exists_graph_indepNum_eq_maxIndepNum`, `maxIndepNum_eq_indepNum_compl_colexGraph`: the sharp
  upper-bound parameter `α_u(n, m)` on the independence number of simple graphs of order `n` and
  size `m`, together with existence of extremal graphs attaining `maxIndepNum n m` whenever
  `m ≤ n.choose 2`.
- `cliqueNum_colexGraph_sub`, `indepNum_compl_colexGraph_sub`, `maxIndepNum_eq_sub_sdsDepth`,
  `indepNum_le_sub_sdsDepth`: evaluation `maxIndepNum n m = n - sdsDepth m n` for
  `1 ≤ m ≤ n.choose 2` and the upper bound `G.indepNum ≤ n - sdsDepth m n`.
- `indepNum_le_floor_sqrt`, `indepNum_le_int_floor_sqrt`, `maxIndepNum_eq_floor_sqrt`,
  `maxIndepNum_eq_int_floor_sqrt`, `exists_graph_indepNum_eq_floor_sqrt`,
  `exists_graph_indepNum_eq_floor_sqrt_of_pos`: the Hansen–Zheng closed-form upper bound
  `G.indepNum ≤ ⌊1 / 2 + √(1 / 4 + n^2 - n - 2 * m)⌋` for all finite simple graphs on `n` vertices
  and `m` edges, and its sharpness across all `1 ≤ n` and `m ≤ n.choose 2`.
- `eq_maxIndepNum_of_choose_two_sub_decomp`, `intCast_eq_maxIndepNum_of_choose_two_sub_decomp`,
  `eq_maxIndepNum_of_graph_decomp`, `indepS_eq_maxIndepNum_via_sds`: exact relationship between
  the Erdős–Hanani parameter `s` of `n.choose 2 - m = s.choose 2 + t` (`0 < t ≤ s`) and
  `maxIndepNum n m`, proved both via floor/ceiling reflection and directly via `sds(m, n)`.
- `card_indepSetFinset_compl_colexGraph_sub`, `card_indepSetFinset_le_sds_choose_of_two_le`,
  `card_indepSetFinset_le_sds_choose`, `exists_graph_card_indepSetFinset_eq_sds_choose`,
  `counterexample_corollary_one_r_eq_one`, `card_indepSetFinset_one_le_sds_iff`: the sharp upper
  bound `#(G.indepSetFinset r) ≤ (n - k - p_k).choose (r - 1) + (n - k).choose r` for `1 ≤ m` and
  `2 ≤ r`, its sharpness on `(colexGraph n (n.choose 2 - m))ᶜ`, and the `r = 1` boundary analysis.
- `eq_sum_range_sdsDepth_iff_sdsLastTerm_eq`, `card_indepSetFinset_le_of_sds_boundary`,
  `choose_sub_sdsDepth_eq_add`, `sds_bound_eq_erdos_bound`,
  `card_indepSetFinset_le_erdos_via_sds`: boundary specialization when `p_k = n - k` and direct
  derivation of the Erdős–Hanani independent-set bound from the `sds(m, n)` bound.
- `joint_benchmark_interior_5_6`, `joint_benchmark_boundary_5_7`: joint intended-domain
  verification across both the interior (`t < s`, `p_k < n - k`) and boundary (`t = s`,
  `p_k = n - k`) regimes.

## Source correspondence

From `Main.tex`:

- Definition of `α_u` (Section 1, line 106): `maxIndepNum`, `isGreatest_maxIndepNum`,
  `indepNum_le_maxIndepNum`, `exists_graph_indepNum_eq_maxIndepNum`.
- Theorem 3 (``, Section 1, lines 107–116, and Section 2, lines 323–328):
  `eq_maxIndepNum_of_choose_two_sub_decomp`, `intCast_eq_maxIndepNum_of_choose_two_sub_decomp`,
  `eq_maxIndepNum_of_graph_decomp`, `indepS_eq_maxIndepNum_via_sds`.
- Independence-number bound via `n - k` and Theorem 5 (Hansen–Zheng bound, Section 2,
  lines 251–281): `indepNum_le_sub_sdsDepth`, `maxIndepNum_eq_sub_sdsDepth`,
  `indepNum_le_floor_sqrt`, `indepNum_le_int_floor_sqrt`, `maxIndepNum_eq_floor_sqrt`,
  `exists_graph_indepNum_eq_floor_sqrt`.
- Corollary 1 (``, Eq. `\eqref{lexbound}`, Section 2, lines 304–313):
  `card_indepSetFinset_le_sds_choose_of_two_le` (`2 ≤ r`),
  `card_indepSetFinset_le_sds_choose` (`3 ≤ r`),
  `exists_graph_card_indepSetFinset_eq_sds_choose`.
- Remark 3 (Eq. (17), Section 2, lines 316–321) and derivation of Theorem 2 (``)
  from Corollary 1 (lines 323–328): `card_indepSetFinset_le_of_sds_boundary`,
  `choose_sub_sdsDepth_eq_add`, `sds_bound_eq_erdos_bound`,
  `card_indepSetFinset_le_erdos_via_sds`.

## Formalization Notes

- In `arXiv:2106.15668v2`, Corollary 1 (``, lines 306–313) is deduced from
  Theorem 6 (``, line 284, which assumes `r > 2`) and Remark 2
  (``, which assumes `1 ≤ m`), without repeating a lower bound on `r` in the
  displayed statement of Corollary 1 (or in Remark 3 on lines 316–321). The inequality and its
  sharpness hold for all `r ≥ 2` (with `1 ≤ m`), formalized in
  `card_indepSetFinset_le_sds_choose_of_two_le`, `card_edgeFinset_and_indepSetFinset_lexGraph`, and
  `exists_graph_card_indepSetFinset_eq_sds_choose`. At `r = 1`, every `n`-vertex graph has `i_1 = n`
  singleton independent sets while `(n - k - p_k).choose 0 + (n - k).choose 1 = 1 + n - k`, which is
  strictly less than `n` whenever `k ≥ 2` (for instance on `L(5, 6)` with `n = 5, m = 6`, where
  `5 > 4`; see `counterexample_corollary_one_lexGraph_five_six`,
  `counterexample_corollary_one_r_eq_one`, and `card_indepSetFinset_one_le_sds_iff`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2106_15668

/-! ### 1. Finite-graph helpers and the sharp upper bound parameter `maxIndepNum` -/

/-- For a finite edge set, `Nat.card G.edgeSet` agrees with `#G.edgeFinset`. -/
private lemma natCard_edgeSet_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Nat.card G.edgeSet = #G.edgeFinset := by
  rw [Nat.card_eq_fintype_card, G.card_edgeSet]

/-- Mapping a simple graph along an equivalence commutes with graph complementation. -/
private lemma compl_map_of_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (G.map e.toEmbedding)ᶜ = Gᶜ.map e.toEmbedding := by
  ext x y
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  change (G.map e.toEmbedding)ᶜ.Adj (e.toEmbedding u) (e.toEmbedding v) ↔
    (Gᶜ.map e.toEmbedding).Adj (e.toEmbedding u) (e.toEmbedding v)
  rw [SimpleGraph.compl_adj, SimpleGraph.map_adj_apply, SimpleGraph.map_adj_apply,
    SimpleGraph.compl_adj, e.toEmbedding.injective.ne_iff]

/-- Clique number is invariant under mapping along a vertex equivalence. -/
private lemma cliqueNum_map_of_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (G.map e.toEmbedding).cliqueNum = G.cliqueNum := by
  unfold SimpleGraph.cliqueNum
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht⟩
    have hmem : t ∈ (G.map e).cliqueSet r := ht
    rw [SimpleGraph.cliqueSet_map_of_equiv] at hmem
    rcases hmem with ⟨s, hs, _⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s.map e.toEmbedding, hs.map⟩

/-- Independence number is invariant under mapping along a vertex equivalence. -/
private lemma indepNum_map_of_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (G.map e.toEmbedding).indepNum = G.indepNum := by
  rw [← SimpleGraph.cliqueNum_compl, compl_map_of_equiv, cliqueNum_map_of_equiv,
    SimpleGraph.cliqueNum_compl]

/-- In any finite simple graph `G`, `G.indepSetFinset r` is nonempty if and only if
`r ≤ G.indepNum`. -/
theorem nonempty_indepSetFinset_iff_le_indepNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} :
    (G.indepSetFinset r).Nonempty ↔ r ≤ G.indepNum := by
  constructor
  · rintro ⟨s, hs⟩
    have hns : G.IsNIndepSet r s := SimpleGraph.mem_indepSetFinset_iff.mp hs
    exact hns.card_eq ▸ hns.isIndepSet.card_le_indepNum
  · intro hr
    obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨s, hsS, hscard⟩ := Finset.exists_subset_card_eq (hr.trans_eq hS.card_eq.symm)
    exact ⟨s, SimpleGraph.mem_indepSetFinset_iff.mpr
      ⟨hS.isIndepSet.mono (Finset.coe_subset.mpr hsS), hscard⟩⟩

/-- In any finite simple graph `G`, `G.indepNum` never exceeds `Fintype.card V`. -/
theorem indepNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ Fintype.card V := by
  rw [← SimpleGraph.cliqueNum_compl, ← Nat.card_eq_fintype_card]
  exact Gᶜ.cliqueNum_le_natCard

/-- Extremality of `(colexGraph n (n.choose 2 - m))ᶜ` for the independence number: every finite
simple graph `G` on `n` vertices with at least `m` edges satisfies
`G.indepNum ≤ ((colexGraph n (n.choose 2 - m))ᶜ).indepNum`. -/
theorem indepNum_le_indepNum_compl_colexGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : m ≤ #G.edgeFinset) :
    G.indepNum ≤ ((colexGraph n (n.choose 2 - m))ᶜ).indepNum := by
  classical
  rw [← nonempty_indepSetFinset_iff_le_indepNum, ← Finset.card_pos]
  have hnonempty : (G.indepSetFinset G.indepNum).Nonempty :=
    (nonempty_indepSetFinset_iff_le_indepNum G).mpr le_rfl
  have hpos : 0 < #(G.indepSetFinset G.indepNum) := Finset.card_pos.mpr hnonempty
  have hle := card_indepSetFinset_le_colexGraph_sub G hn hm G.indepNum
  rw [← indepSetFinset_compl] at hle
  exact hpos.trans_le hle

/-- The sharp upper bound `α_u(n, m)` for the independence number of simple graphs on `n` vertices
and `m` edges, defined as the supremum of `G.indepNum` over all `G : SimpleGraph (Fin n)` with
`Nat.card G.edgeSet = m`. -/
noncomputable def maxIndepNum (n m : ℕ) : ℕ :=
  sSup {a : ℕ | ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧ G.indepNum = a}

/-- Definitional unfolding of `maxIndepNum`. -/
theorem maxIndepNum_def (n m : ℕ) :
    maxIndepNum n m =
      sSup {a : ℕ | ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧ G.indepNum = a} :=
  rfl

/-- Equivalence between the `Nat.card G.edgeSet` and `#G.edgeFinset` descriptions of the set of
realizable independence numbers on `Fin n` with `m` edges. -/
theorem setOf_exists_graph_indepNum_eq (n m : ℕ) :
    {a : ℕ | ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧ G.indepNum = a} =
      {a : ℕ | ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
        #G.edgeFinset = m ∧ G.indepNum = a} := by
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, hcard, hind⟩
    classical
    exact ⟨G, inferInstance, (natCard_edgeSet_eq_card_edgeFinset G).symm.trans hcard, hind⟩
  · rintro ⟨G, _, hcard, hind⟩
    exact ⟨G, (natCard_edgeSet_eq_card_edgeFinset G).trans hcard, hind⟩

/-- Outside the feasible edge range `m ≤ n.choose 2`, no simple graph on `Fin n` has `m` edges, so
`maxIndepNum n m` takes the totalized supremum value `0`. -/
theorem maxIndepNum_of_choose_two_lt {n m : ℕ} (hm : n.choose 2 < m) :
    maxIndepNum n m = 0 := by
  rw [maxIndepNum_def]
  have hempty :
      {a : ℕ | ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧ G.indepNum = a} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨G, hcard, _⟩
    classical
    rw [natCard_edgeSet_eq_card_edgeFinset] at hcard
    have hle : #G.edgeFinset ≤ n.choose 2 := by
      simpa [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
    omega
  rw [hempty, csSup_empty]
  rfl

/-- The set of independence numbers of `m`-edge simple graphs on `Fin n` is bounded above by `n`. -/
theorem bddAbove_indepNum_set (n m : ℕ) :
    BddAbove {a : ℕ | ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧ G.indepNum = a} := by
  refine ⟨n, ?_⟩
  rintro a ⟨G, _, rfl⟩
  simpa [Fintype.card_fin] using indepNum_le_card G

/-- When `m ≤ n.choose 2`, the complement colexicographic graph `(colexGraph n (n.choose 2 - m))ᶜ`
on `Fin n` has `m` edges and achieves the greatest independence number among all `m`-edge simple
graphs on `Fin n`. -/
theorem isGreatest_indepNum_compl_colexGraph {n m : ℕ} (hm : m ≤ n.choose 2) :
    IsGreatest {a : ℕ | ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧ G.indepNum = a}
      (((colexGraph n (n.choose 2 - m))ᶜ).indepNum) := by
  have hsub_le : n.choose 2 - m ≤ n.choose 2 := Nat.sub_le _ _
  have hedges : #((colexGraph n (n.choose 2 - m))ᶜ).edgeFinset = m := by
    rw [card_edgeFinset_compl, Fintype.card_fin, card_edgeFinset_colexGraph_of_le hsub_le]
    omega
  refine ⟨⟨(colexGraph n (n.choose 2 - m))ᶜ,
    (natCard_edgeSet_eq_card_edgeFinset _).trans hedges, rfl⟩, ?_⟩
  rintro a ⟨G, hcard, rfl⟩
  classical
  rw [natCard_edgeSet_eq_card_edgeFinset] at hcard
  exact indepNum_le_indepNum_compl_colexGraph G (Fintype.card_fin n) hcard.ge

/-- When `m ≤ n.choose 2`, `maxIndepNum n m` equals
`((colexGraph n (n.choose 2 - m))ᶜ).indepNum`. -/
theorem maxIndepNum_eq_indepNum_compl_colexGraph {n m : ℕ} (hm : m ≤ n.choose 2) :
    maxIndepNum n m = ((colexGraph n (n.choose 2 - m))ᶜ).indepNum :=
  (isGreatest_indepNum_compl_colexGraph hm).csSup_eq

/-- When `m ≤ n.choose 2`, `maxIndepNum n m` is the greatest element of the set of independence
numbers of `m`-edge simple graphs on `Fin n`. -/
theorem isGreatest_maxIndepNum {n m : ℕ} (hm : m ≤ n.choose 2) :
    IsGreatest {a : ℕ | ∃ G : SimpleGraph (Fin n), Nat.card G.edgeSet = m ∧ G.indepNum = a}
      (maxIndepNum n m) := by
  rw [maxIndepNum_eq_indepNum_compl_colexGraph hm]
  exact isGreatest_indepNum_compl_colexGraph hm

/-- Every finite simple graph `G` on `n` vertices and `m` edges satisfies `m ≤ n.choose 2` and
`G.indepNum ≤ maxIndepNum n m`. -/
theorem indepNum_le_maxIndepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) :
    G.indepNum ≤ maxIndepNum n m := by
  have hmn : m ≤ n.choose 2 := by
    rw [← hm, ← hn]
    exact G.card_edgeFinset_le_card_choose_two
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  have hm_map : Nat.card (G.map e.toEmbedding).edgeSet = m := by
    classical
    rw [natCard_edgeSet_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_map, hm]
  have hmem : G.indepNum ∈
      {a : ℕ | ∃ H : SimpleGraph (Fin n), Nat.card H.edgeSet = m ∧ H.indepNum = a} :=
    ⟨G.map e.toEmbedding, hm_map, indepNum_map_of_equiv G e⟩
  exact (isGreatest_maxIndepNum hmn).2 hmem

/-- Attainment of `maxIndepNum n m`: whenever `m ≤ n.choose 2`, there exists a decidable simple
graph on `Fin n` with `m` edges whose independence number equals `maxIndepNum n m`. -/
theorem exists_graph_indepNum_eq_maxIndepNum {n m : ℕ} (hm : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      #G.edgeFinset = m ∧ G.indepNum = maxIndepNum n m := by
  have hmem := (isGreatest_maxIndepNum hm).1
  rw [setOf_exists_graph_indepNum_eq] at hmem
  exact hmem

/-- At `m = 0`, the unique `0`-edge graph `⊥` on `Fin n` has independence number `n`, so
`maxIndepNum n 0 = n` for all `n : ℕ`. -/
@[simp]
theorem maxIndepNum_zero_right (n : ℕ) : maxIndepNum n 0 = n := by
  rw [maxIndepNum_eq_indepNum_compl_colexGraph (Nat.zero_le _), SimpleGraph.indepNum_compl,
    Nat.sub_zero, colexGraph_of_choose_two_le le_rfl, SimpleGraph.cliqueNum_top,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Whenever `m < n.choose 2`, any `m`-edge graph on `Fin n` has at least one non-edge, so
`2 ≤ maxIndepNum n m`. -/
theorem two_le_maxIndepNum_of_lt_choose_two {n m : ℕ} (hm : m < n.choose 2) :
    2 ≤ maxIndepNum n m := by
  rw [maxIndepNum_eq_indepNum_compl_colexGraph hm.le, SimpleGraph.indepNum_compl]
  have hpos : 0 < n.choose 2 - m := Nat.sub_pos_of_lt hm
  have hne : ((colexGraph n (n.choose 2 - m)).cliqueFinset 2).Nonempty := by
    rw [ ← Finset.card_pos, cliqueFinset_two_colexGraph, card_colexInitSeg_of_le (Nat.sub_le _ _)]
    exact hpos
  obtain ⟨S, hS⟩ := hne
  have hcl : (colexGraph n (n.choose 2 - m)).IsNClique 2 S :=
    SimpleGraph.mem_cliqueFinset_iff.mp hS
  exact hcl.card_eq ▸ hcl.isClique.card_le_cliqueNum

/-! ### 2. Exact evaluation via `sdsDepth` and the Hansen–Zheng closed-form bound -/

/-- For `1 ≤ m ≤ n.choose 2`, the clique number of `colexGraph n (n.choose 2 - m)` equals
`n - sdsDepth m n`. -/
theorem cliqueNum_colexGraph_sub {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (colexGraph n (n.choose 2 - m)).cliqueNum = n - sdsDepth m n := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  have hlast := sdsLastTerm_bounds hm1 hmn
  set k := sdsDepth m n
  set pk := sdsLastTerm m n
  have hnk_pos : 1 ≤ n - k := by omega
  have hnk_le : n - k ≤ n := Nat.sub_le n k
  have hdecomp : n.choose 2 - m = (n - k).choose 2 + (n - k - pk) := by
    rw [← complEdges_def]
    exact complEdges_eq_sds_decomp hm1 hmn
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (colexGraph n (n.choose 2 - m)).exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    rcases le_or_gt #S 1 with hS1 | hS2
    · omega
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      set v := S.max' hSne
      have hvS : v ∈ S := S.max'_mem hSne
      have her_ne : (S.erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hvS]
        omega
      obtain ⟨w₀, hw₀_er⟩ := her_ne
      have hw₀S : w₀ ∈ S := Finset.mem_of_mem_erase hw₀_er
      have hw₀_ne : w₀ ≠ v := Finset.ne_of_mem_erase hw₀_er
      have hw₀_lt : w₀ < v := lt_of_le_of_ne (S.le_max' w₀ hw₀S) hw₀_ne
      have hadj₀ : (colexGraph n ((n - k).choose 2 + (n - k - pk))).Adj w₀ v := by
        rw [← hdecomp]
        exact hS.isClique hw₀S hvS hw₀_ne
      rcases (colexGraph_adj_iff_of_decomp (Nat.sub_le (n - k) pk) hw₀_lt).mp hadj₀ with
          hv_lt | ⟨hv_eq, _⟩
      · have hsub : S ⊆ Finset.finInitialSegment n (n - k) := by
          intro z hz
          rw [Finset.mem_finInitialSegment]
          exact (Fin.le_iff_val_le_val.mp (S.le_max' z hz)).trans_lt hv_lt
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_finInitialSegment_of_le hnk_le)
      · have hsub_er : S.erase v ⊆ Finset.finInitialSegment n (n - k - pk) := by
          intro u hu_er
          rw [Finset.mem_finInitialSegment]
          have huS : u ∈ S := Finset.mem_of_mem_erase hu_er
          have hu_ne : u ≠ v := Finset.ne_of_mem_erase hu_er
          have hu_lt : u < v := lt_of_le_of_ne (S.le_max' u huS) hu_ne
          have hadj : (colexGraph n ((n - k).choose 2 + (n - k - pk))).Adj u v := by
            rw [← hdecomp]
            exact hS.isClique huS hvS hu_ne
          rcases (colexGraph_adj_iff_of_decomp (Nat.sub_le (n - k) pk) hu_lt).mp hadj with
              hv_lt | ⟨_, hu_lt_t⟩
          · omega
          · exact hu_lt_t
        have hcard_er : #(S.erase v) ≤ n - k - pk :=
          (Finset.card_le_card hsub_er).trans_eq
            (Finset.card_finInitialSegment_of_le ((Nat.sub_le _ _).trans hnk_le))
        have hcard_S : #(S.erase v) + 1 = #S := Finset.card_erase_add_one hvS
        omega
  · set C₀ := Finset.finInitialSegment n (n - k)
    have hC₀_card : #C₀ = n - k := Finset.card_finInitialSegment_of_le hnk_le
    have hC₀_cl : (colexGraph n (n.choose 2 - m)).IsClique C₀ := by
      intro u hu v hv huv
      wlog huv_lt : u < v generalizing u v
      · exact (this hv hu huv.symm (lt_of_le_of_ne (le_of_not_gt huv_lt) huv.symm)).symm
      rw [hdecomp]
      exact (colexGraph_adj_iff_of_decomp (Nat.sub_le (n - k) pk) huv_lt).mpr
        (Or.inl (Finset.mem_finInitialSegment.mp hv))
    rw [← hC₀_card]
    exact hC₀_cl.card_le_cliqueNum

/-- For `1 ≤ m ≤ n.choose 2`, the complement colexicographic graph
`(colexGraph n (n.choose 2 - m))ᶜ` has independence number `n - sdsDepth m n`. -/
theorem indepNum_compl_colexGraph_sub {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    ((colexGraph n (n.choose 2 - m))ᶜ).indepNum = n - sdsDepth m n := by
  rw [SimpleGraph.indepNum_compl, cliqueNum_colexGraph_sub hm1 hmn]

/-- Exact `sdsDepth` formula for `maxIndepNum`: for `1 ≤ m ≤ n.choose 2`,
`maxIndepNum n m = n - sdsDepth m n`. -/
theorem maxIndepNum_eq_sub_sdsDepth {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    maxIndepNum n m = n - sdsDepth m n := by
  rw [maxIndepNum_eq_indepNum_compl_colexGraph hmn, indepNum_compl_colexGraph_sub hm1 hmn]

/-- Every finite simple graph `G` on `n` vertices and `m ≥ 1` edges has independence number at most
`n - sdsDepth m n`. -/
theorem indepNum_le_sub_sdsDepth {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hm_pos : 1 ≤ m) :
    G.indepNum ≤ n - sdsDepth m n := by
  have hmn : m ≤ n.choose 2 := by
    rw [← hm, ← hn]
    exact G.card_edgeFinset_le_card_choose_two
  rw [← maxIndepNum_eq_sub_sdsDepth hm_pos hmn]
  exact indepNum_le_maxIndepNum G hn hm

/-- Sharpness of the Hansen–Zheng closed-form formula in `ℕ`: for every `1 ≤ n` and
`m ≤ n.choose 2`, `maxIndepNum n m = ⌊1 / 2 + √(1 / 4 + n^2 - n - 2 * m)⌋₊`. -/
theorem maxIndepNum_eq_floor_sqrt {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    maxIndepNum n m =
      Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))) := by
  rw [← indepRadicand_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [maxIndepNum_zero_right, indepRadicand_def]
    have hsq : 1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * ((0 : ℕ) : ℝ) = ((n : ℝ) - 1 / 2) ^ 2 := by
      push_cast
      ring
    have hn_nonneg : 0 ≤ (n : ℝ) - 1 / 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hsq, Real.sqrt_sq hn_nonneg]
    have hadd : (1 / 2 : ℝ) + ((n : ℝ) - 1 / 2) = (n : ℝ) := by ring
    rw [hadd, Nat.floor_natCast]
  · rw [maxIndepNum_eq_sub_sdsDepth hm_pos hm, nat_sub_sdsDepth_eq_floor hm_pos hm]

/-- Sharpness of the Hansen–Zheng closed-form formula in `ℤ`: for every `1 ≤ n` and
`m ≤ n.choose 2`, `(maxIndepNum n m : ℤ) = ⌊1 / 2 + √(1 / 4 + n^2 - n - 2 * m)⌋`. -/
theorem maxIndepNum_eq_int_floor_sqrt {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    (maxIndepNum n m : ℤ) =
      ⌊1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))⌋ := by
  rw [maxIndepNum_eq_floor_sqrt hn hm]
  exact Int.natCast_floor_eq_floor (by positivity)

/-- Hansen–Zheng upper bound on the independence number in `ℕ`: for every finite simple graph `G`
with `n` vertices and `m` edges,
`G.indepNum ≤ Nat.floor (1 / 2 + √(1 / 4 + n^2 - n - 2 * m))`. -/
theorem indepNum_le_floor_sqrt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) :
    G.indepNum ≤
      Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    rw [← SimpleGraph.cliqueNum_compl, SimpleGraph.cliqueNum_of_isEmpty]
    exact Nat.zero_le _
  · have hmn : m ≤ n.choose 2 := by
      rw [← hm, ← hn]
      exact G.card_edgeFinset_le_card_choose_two
    rw [← maxIndepNum_eq_floor_sqrt hn_pos hmn]
    exact indepNum_le_maxIndepNum G hn hm

/-- Hansen–Zheng upper bound on the independence number in `ℤ`: for every finite simple graph `G`
with `n` vertices and `m` edges,
`(G.indepNum : ℤ) ≤ ⌊1 / 2 + √(1 / 4 + n^2 - n - 2 * m)⌋`. -/
theorem indepNum_le_int_floor_sqrt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) :
    (G.indepNum : ℤ) ≤
      ⌊1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))⌋ := by
  have hnat := indepNum_le_floor_sqrt G hn hm
  have hcast : (Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))) : ℤ) =
      ⌊1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  rw [← hcast]
  exact Nat.cast_le.mpr hnat

/-- For every `m ≤ n.choose 2`, the lexicographic graph `lexGraph n m` achieves the sharp upper
bound `maxIndepNum n m` on the independence number. -/
theorem indepNum_lexGraph_eq_maxIndepNum {n m : ℕ} (hm : m ≤ n.choose 2) :
    (lexGraph n m).indepNum = maxIndepNum n m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [lexGraph_zero, maxIndepNum_zero_right, ← SimpleGraph.cliqueNum_compl, compl_bot,
      SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [indepNum_lexGraph hm_pos hm, maxIndepNum_eq_sub_sdsDepth hm_pos hm]

/-- Direct sharpness of the Hansen–Zheng bound on `lexGraph n m`: for every `1 ≤ n` and
`m ≤ n.choose 2`, `lexGraph n m` has `m` edges and independence number
`Nat.floor (1 / 2 + √(1 / 4 + n^2 - n - 2 * m))`. -/
theorem indepNum_lexGraph_eq_floor_sqrt {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    #(lexGraph n m).edgeFinset = m ∧
      (lexGraph n m).indepNum =
        Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))) :=
  ⟨card_edgeFinset_lexGraph_of_le hm,
    (indepNum_lexGraph_eq_maxIndepNum hm).trans (maxIndepNum_eq_floor_sqrt hn hm)⟩

/-- Existential sharpness of the Hansen–Zheng bound: for every `1 ≤ n` and `m ≤ n.choose 2`, there
exists a simple graph on `Fin n` with `m` edges whose independence number equals
`Nat.floor (1 / 2 + √(1 / 4 + n^2 - n - 2 * m))`. -/
theorem exists_graph_indepNum_eq_floor_sqrt {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      #G.edgeFinset = m ∧
        G.indepNum =
          Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))) := by
  rw [← maxIndepNum_eq_floor_sqrt hn hm]
  exact exists_graph_indepNum_eq_maxIndepNum hm

/-- When `1 ≤ m ≤ n.choose 2`, `2 ≤ n` holds automatically, so the Hansen–Zheng bound is sharp
without needing a separate `1 ≤ n` hypothesis. -/
theorem exists_graph_indepNum_eq_floor_sqrt_of_pos {n m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      #G.edgeFinset = m ∧
        G.indepNum =
          Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (n : ℝ) ^ 2 - (n : ℝ) - 2 * (m : ℝ))) := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  exact exists_graph_indepNum_eq_floor_sqrt (by omega) hmn

/-! ### 3. Relationship between the Erdős–Hanani parameter `s` and `maxIndepNum` -/

/-- Direct `sds(m, n)` proof relating `indepS n m` to `maxIndepNum n m` when `1 ≤ m < n.choose 2`:
`indepS n m = maxIndepNum n m - 1` when `complEdges n m = (indepS n m).choose 2 + indepS n m`, and
`indepS n m = maxIndepNum n m` otherwise. -/
theorem indepS_eq_maxIndepNum_via_sds {n m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2) :
    indepS n m =
      if complEdges n m = (indepS n m).choose 2 + indepS n m then
        maxIndepNum n m - 1
      else
        maxIndepNum n m := by
  rw [maxIndepNum_eq_sub_sdsDepth hm1 hm_lt.le]
  have hlast := sdsLastTerm_bounds hm1 hm_lt.le
  split_ifs with hboundary
  · have hpk : sdsLastTerm m n = n - sdsDepth m n :=
      (sdsLastTerm_eq_iff_complEdges_eq_choose_add hm1 hm_lt).mpr hboundary
    exact (indepS_indepT_of_eq hm1 hm_lt hpk).2.1
  · have hpk_ne : sdsLastTerm m n ≠ n - sdsDepth m n :=
      mt (sdsLastTerm_eq_iff_complEdges_eq_choose_add hm1 hm_lt).mp hboundary
    have hpk_lt : sdsLastTerm m n < n - sdsDepth m n := lt_of_le_of_ne hlast.2.2 hpk_ne
    exact (indepS_indepT_of_lt hm1 hm_lt hpk_lt).1

/-- Exact integer-cast relationship between the Erdős–Hanani parameter `s` in
`n.choose 2 - m = s.choose 2 + t` (`0 < t ≤ s`) and `maxIndepNum n m`, proved via floor/ceiling
reflection across all `m ≤ n.choose 2`:
`(s : ℤ) = (maxIndepNum n m : ℤ) - 1` if `n.choose 2 - m = s.choose 2 + s`, and
`(s : ℤ) = (maxIndepNum n m : ℤ)` otherwise. -/
theorem intCast_eq_maxIndepNum_of_choose_two_sub_decomp {n m s t : ℕ} (hm : m ≤ n.choose 2)
    (hdecomp : n.choose 2 - m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) :
    (s : ℤ) =
      if n.choose 2 - m = s.choose 2 + s then
        (maxIndepNum n m : ℤ) - 1
      else
        (maxIndepNum n m : ℤ) := by
  have hm_lt : m < n.choose 2 := by omega
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;> simp at hm_lt
  have hcomp_decomp : complEdges n m = s.choose 2 + t := by
    rw [complEdges_def]
    exact hdecomp
  have hid := eq_erdosS_erdosT_of_decomp hcomp_decomp ht_pos hts
  have hs_eq : s = indepS n m := by
    rw [indepS_def]
    exact hid.2.1
  set x := Real.sqrt (indepRadicand n m)
  have hs_ceil : (s : ℤ) = ⌈x - 1 / 2⌉ := by
    rw [hs_eq, indepS_eq_int_ceil hm]
    congr 1
    ring
  have hmax_floor : (maxIndepNum n m : ℤ) = ⌊x + 1 / 2⌋ := by
    rw [maxIndepNum_eq_int_floor_sqrt (by omega) hm, ← indepRadicand_def]
    congr 1
    ring
  have hfract_iff : Int.fract x = 1 / 2 ↔ n.choose 2 - m = s.choose 2 + s := by
    rw [obs_two_indepS hm_lt, complEdges_def, ← hs_eq]
  rw [hs_ceil, hmax_floor, ceil_sub_half_eq x]
  split_ifs with hfr hbd hbd
  · rfl
  · exact absurd (hfract_iff.mp hfr) hbd
  · exact absurd (hfract_iff.mpr hbd) hfr
  · rfl

/-- Exact `ℕ` relationship between the Erdős–Hanani parameter `s` in
`n.choose 2 - m = s.choose 2 + t` (`0 < t ≤ s`) and `maxIndepNum n m`:
`s = maxIndepNum n m - 1` if `n.choose 2 - m = s.choose 2 + s`, and `s = maxIndepNum n m`
otherwise (with `2 ≤ maxIndepNum n m`, so subtraction never truncates). -/
theorem eq_maxIndepNum_of_choose_two_sub_decomp {n m s t : ℕ} (hm : m ≤ n.choose 2)
    (hdecomp : n.choose 2 - m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) :
    s =
      if n.choose 2 - m = s.choose 2 + s then
        maxIndepNum n m - 1
      else
        maxIndepNum n m := by
  have hm_lt : m < n.choose 2 := by omega
  have h2 : 2 ≤ maxIndepNum n m := two_le_maxIndepNum_of_lt_choose_two hm_lt
  have hz := intCast_eq_maxIndepNum_of_choose_two_sub_decomp hm hdecomp ht_pos hts
  split_ifs at hz ⊢ with hbd
  · have hsub : ((maxIndepNum n m - 1 : ℕ) : ℤ) = (maxIndepNum n m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ maxIndepNum n m), Nat.cast_one]
    exact Int.ofNat.inj (hz.trans hsub.symm)
  · exact Int.ofNat.inj hz

/-- Graph-parameterized formulation: for any finite simple graph `G` on `n` vertices and `m` edges
and natural numbers `s, t` satisfying `n.choose 2 - m = s.choose 2 + t` with `0 < t ≤ s`,
`s = maxIndepNum n m - 1` when `n.choose 2 - m = s.choose 2 + s` and `s = maxIndepNum n m`
otherwise. -/
theorem eq_maxIndepNum_of_graph_decomp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m s t : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hdecomp : n.choose 2 - m = s.choose 2 + t)
    (ht_pos : 0 < t) (hts : t ≤ s) :
    s =
      if n.choose 2 - m = s.choose 2 + s then
        maxIndepNum n m - 1
      else
        maxIndepNum n m := by
  have hmn : m ≤ n.choose 2 := by
    rw [← hm, ← hn]
    exact G.card_edgeFinset_le_card_choose_two
  exact eq_maxIndepNum_of_choose_two_sub_decomp hmn hdecomp ht_pos hts

/-! ### 4. Fixed-size independent-set bound via `sds(m, n)`, sharpness, and `r = 1` analysis -/

/-- Exact count of `r`-independent sets (`2 ≤ r`) in `(colexGraph n (n.choose 2 - m))ᶜ` when
`1 ≤ m ≤ n.choose 2`:
`#(((colexGraph n (n.choose 2 - m))ᶜ).indepSetFinset r) =`
`(n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r`. -/
theorem card_indepSetFinset_compl_colexGraph_sub {n m r : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ n.choose 2) (hr : 2 ≤ r) :
    #(((colexGraph n (n.choose 2 - m))ᶜ).indepSetFinset r) =
      (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r := by
  rw [indepSetFinset_compl]
  have hdecomp :
      n.choose 2 - m = (n - sdsDepth m n).choose 2 + (n - sdsDepth m n - sdsLastTerm m n) := by
    rw [← complEdges_def]
    exact complEdges_eq_sds_decomp hm1 hmn
  rcases Nat.eq_zero_or_pos (n - sdsDepth m n - sdsLastTerm m n) with h0 | hpos
  · have hdecomp0 : n.choose 2 - m = (n - sdsDepth m n).choose 2 := by omega
    rw [hdecomp0, card_cliqueFinset_colexGraph_choose_two hr (Nat.sub_le n _), h0,
      Nat.choose_eq_zero_of_lt (by omega : 0 < r - 1), zero_add]
  · rw [card_cliqueFinset_colexGraph_of_decomp hr hdecomp hpos (Nat.sub_le _ _) (Nat.sub_le _ _),
      add_comm]

/-- Sharp fixed-size independent-set upper bound in terms of `sds(m, n)` (`1 ≤ m`, `2 ≤ r`): every
finite simple graph `G` on `n` vertices and `m ≥ 1` edges has at most
`(n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r` independent
sets of size `r`. -/
theorem card_indepSetFinset_le_sds_choose_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m r : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hm_pos : 1 ≤ m) (hr : 2 ≤ r) :
    #(G.indepSetFinset r) ≤
      (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r := by
  have hmn : m ≤ n.choose 2 := by
    rw [← hm, ← hn]
    exact G.card_edgeFinset_le_card_choose_two
  calc
    #(G.indepSetFinset r) ≤ #((colexGraph n (n.choose 2 - m)).cliqueFinset r) :=
      card_indepSetFinset_le_colexGraph_sub G hn hm.ge r
    _ = #(((colexGraph n (n.choose 2 - m))ᶜ).indepSetFinset r) := by
      rw [indepSetFinset_compl]
    _ = (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r :=
      card_indepSetFinset_compl_colexGraph_sub hm_pos hmn hr

/-- Specialization of `card_indepSetFinset_le_sds_choose_of_two_le` to `3 ≤ r`. -/
theorem card_indepSetFinset_le_sds_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m r : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hm_pos : 1 ≤ m) (hr : 3 ≤ r) :
    #(G.indepSetFinset r) ≤
      (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r :=
  card_indepSetFinset_le_sds_choose_of_two_le G hn hm hm_pos (by omega)

/-- Direct sharpness of the `sds(m, n)` fixed-size independent-set upper bound on `lexGraph n m`:
for every `1 ≤ m`, `m ≤ n.choose 2`, and `2 ≤ r`, `lexGraph n m` has `m` edges and achieves
`#((lexGraph n m).indepSetFinset r) = (n - k - p_k).choose (r - 1) + (n - k).choose r`. -/
theorem card_edgeFinset_and_indepSetFinset_lexGraph {n m r : ℕ} (hm_pos : 1 ≤ m)
    (hmn : m ≤ n.choose 2) (hr : 2 ≤ r) :
    #(lexGraph n m).edgeFinset = m ∧
      #((lexGraph n m).indepSetFinset r) =
        (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r :=
  ⟨card_edgeFinset_lexGraph_of_le hmn, card_indepSetFinset_lexGraph_of_two_le hm_pos hmn hr⟩

/-- Sharpness of the `sds(m, n)` fixed-size independent-set upper bound: for every `1 ≤ m`,
`m ≤ n.choose 2`, and `2 ≤ r`, there exists a decidable simple graph on `Fin n` with `m` edges and
exactly `(n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r`
independent sets of size `r`. -/
theorem exists_graph_card_indepSetFinset_eq_sds_choose {n m r : ℕ} (hm_pos : 1 ≤ m)
    (hmn : m ≤ n.choose 2) (hr : 2 ≤ r) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      #G.edgeFinset = m ∧
        #(G.indepSetFinset r) =
          (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r :=
  ⟨lexGraph n m, inferInstance, card_edgeFinset_and_indepSetFinset_lexGraph hm_pos hmn hr⟩

/-- Every finite simple graph `G` on `n` vertices has exactly `n` independent sets of size `1`. -/
theorem card_indepSetFinset_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.indepSetFinset 1) = Fintype.card V := by
  have heq : G.indepSetFinset 1 = Finset.univ.image singleton := by
    ext s
    rw [indepSetFinset_eq_cliqueFinset_compl]
    simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- Exact characterization at `r = 1`: for any finite simple graph `G` on `n` vertices and `m ≥ 1`
edges, the `sds(m, n)` binomial expression `(n - k - p_k).choose 0 + (n - k).choose 1` upper-bounds
`#(G.indepSetFinset 1)` if and only if `sdsDepth m n = 1` (equivalently `m ≤ n - 1`). -/
theorem card_indepSetFinset_one_le_sds_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hm_pos : 1 ≤ m) :
    #(G.indepSetFinset 1) ≤
        (n - sdsDepth m n - sdsLastTerm m n).choose (1 - 1) + (n - sdsDepth m n).choose 1 ↔
      sdsDepth m n = 1 := by
  have hmn : m ≤ n.choose 2 := by
    rw [← hm, ← hn]
    exact G.card_edgeFinset_le_card_choose_two
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm_pos hmn
  have hb := sdsDepth_bounds hm_pos hmn
  rw [card_indepSetFinset_one, hn, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right]
  omega

/-- Concrete counterexample showing that the `sds(m, n)` fixed-size independent-set bound does not
extend to `r = 1` when `sdsDepth m n ≥ 2`: on `G = (colexGraph 5 (Nat.choose 5 2 - 6))ᶜ`
(`n = 5`, `m = 6`, `1 ≤ 6 ≤ 10`, `sdsDepth 6 5 = 2`, `sdsLastTerm 6 5 = 2`), `#(G.indepSetFinset 1)`
equals `5`, whereas `(5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose 0 + (5 - sdsDepth 6 5).choose 1`
equals `4`. -/
theorem counterexample_corollary_one_r_eq_one :
    let G : SimpleGraph (Fin 5) := (colexGraph 5 (Nat.choose 5 2 - 6))ᶜ
    Fintype.card (Fin 5) = 5 ∧
      #G.edgeFinset = 6 ∧
      1 ≤ 6 ∧ 6 ≤ Nat.choose 5 2 ∧
      #(G.indepSetFinset 1) = 5 ∧
      (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) + (5 - sdsDepth 6 5).choose 1 = 4 ∧
      ¬ (#(G.indepSetFinset 1) ≤
          (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) + (5 - sdsDepth 6 5).choose 1) := by
  intro G
  have hb := benchmark_5_6
  have hedges : #G.edgeFinset = 6 := by
    dsimp [G]
    rw [card_edgeFinset_compl, Fintype.card_fin, card_edgeFinset_colexGraph_of_le (Nat.sub_le _ _)]
    decide
  have hi1 : #(G.indepSetFinset 1) = 5 := by
    rw [card_indepSetFinset_one, Fintype.card_fin]
  have hrhs :
      (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) + (5 - sdsDepth 6 5).choose 1 = 4 := by
    rw [hb.1, hb.2.1]
    decide
  refine ⟨Fintype.card_fin 5, hedges, by decide, by decide, hi1, hrhs, ?_⟩
  rw [hi1, hrhs]
  decide

/-- Direct counterexample on the lexicographic graph `L(5, 6)` (`lexGraph 5 6`) showing that the
`sds(m, n)` fixed-size independent-set bound requires `2 ≤ r`: `lexGraph 5 6` has `5` vertices and
`6` edges (`1 ≤ 6 ≤ Nat.choose 5 2`), yet `#((lexGraph 5 6).indepSetFinset 1) = 5` exceeds
`(5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) + (5 - sdsDepth 6 5).choose 1 = 4`. -/
theorem counterexample_corollary_one_lexGraph_five_six :
    Fintype.card (Fin 5) = 5 ∧
      #(lexGraph 5 6).edgeFinset = 6 ∧
      1 ≤ 6 ∧ 6 ≤ Nat.choose 5 2 ∧
      #((lexGraph 5 6).indepSetFinset 1) = 5 ∧
      (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) + (5 - sdsDepth 6 5).choose 1 = 4 ∧
      ¬ (#((lexGraph 5 6).indepSetFinset 1) ≤
          (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) + (5 - sdsDepth 6 5).choose 1) := by
  rcases card_indepSetFinset_lexGraph_five_six_one with ⟨hi1, hrhs, hlt⟩
  exact ⟨Fintype.card_fin 5, card_edgeFinset_lexGraph_of_le (by decide), by decide, by decide,
    hi1, hrhs, not_le_of_gt hlt⟩

/-! ### 5. Boundary specialization (`p_k = n - k`) and derivation of the Erdős–Hanani bound -/

/-- For `1 ≤ m ≤ n.choose 2`, the edge count `m` equals the full `k`-term prefix sum
`∑_{i=0}^{k-1} (n - (i + 1))` (with `k = sdsDepth m n`) if and only if
`sdsLastTerm m n = n - sdsDepth m n`. -/
theorem eq_sum_range_sdsDepth_iff_sdsLastTerm_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    m = ∑ i ∈ Finset.range (sdsDepth m n), (n - (i + 1)) ↔
      sdsLastTerm m n = n - sdsDepth m n := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  have hlast := sdsLastTerm_bounds hm1 hmn
  set k := sdsDepth m n
  have hk_succ : k = (k - 1) + 1 := (Nat.sub_add_cancel hb.1).symm
  have hsum_k :
      ∑ i ∈ Finset.range k, (n - (i + 1)) =
        (k - 1) * (2 * n - k) / 2 + (n - k) := by
    conv_lhs => rw [hk_succ, Finset.sum_range_succ]
    rw [sum_range_sub_succ_pred hb.1 (by omega), ← hk_succ]
  rw [hsum_k, sdsLastTerm_def]
  change m = (k - 1) * (2 * n - k) / 2 + (n - k) ↔
    m - (k - 1) * (2 * n - k) / 2 = n - k
  have hlt := hlast.1
  omega

/-- When `m = ∑ i ∈ Finset.range (sdsDepth m n), (n - (i + 1))` (`1 ≤ m ≤ n.choose 2`), we have
`n - sdsDepth m n - sdsLastTerm m n = 0`. -/
theorem sub_sdsLastTerm_eq_zero_of_eq_sum_range {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    (hsum : m = ∑ i ∈ Finset.range (sdsDepth m n), (n - (i + 1))) :
    n - sdsDepth m n - sdsLastTerm m n = 0 := by
  have hpk := (eq_sum_range_sdsDepth_iff_sdsLastTerm_eq hm1 hmn).mp hsum
  omega

/-- Pascal decomposition of `(n - sdsDepth m n).choose r` for `1 ≤ m ≤ n.choose 2` and `1 ≤ r`:
`(n - sdsDepth m n).choose r =`
`(n - sdsDepth m n - 1).choose r + (n - sdsDepth m n - 1).choose (r - 1)`. -/
theorem choose_sub_sdsDepth_eq_add {n m r : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    (hr : 1 ≤ r) :
    (n - sdsDepth m n).choose r =
      (n - sdsDepth m n - 1).choose r + (n - sdsDepth m n - 1).choose (r - 1) := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := sdsDepth_bounds hm1 hmn
  have hnk : n - sdsDepth m n = (n - sdsDepth m n - 1) + 1 := by omega
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  have hr_succ : (r - 1).succ = r := Nat.sub_add_cancel hr
  conv_lhs => rw [hnk, hr_eq]
  rw [Nat.choose_succ_succ, hr_succ, add_comm]

/-- Boundary specialization of the `sds(m, n)` independent-set bound: when `Fintype.card V = n`,
`#G.edgeFinset = m`, `1 ≤ m`, `2 ≤ r`, and `m = ∑ i ∈ Finset.range (sdsDepth m n), (n - (i + 1))`,
we have `n - sdsDepth m n - sdsLastTerm m n = 0`,
`#(G.indepSetFinset r) ≤ (n - sdsDepth m n).choose r`, and
`(n - sdsDepth m n).choose r =`
`(n - sdsDepth m n - 1).choose r + (n - sdsDepth m n - 1).choose (r - 1)`. -/
theorem card_indepSetFinset_le_of_sds_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m r : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hm_pos : 1 ≤ m) (hr : 2 ≤ r)
    (hsum : m = ∑ i ∈ Finset.range (sdsDepth m n), (n - (i + 1))) :
    n - sdsDepth m n - sdsLastTerm m n = 0 ∧
      #(G.indepSetFinset r) ≤ (n - sdsDepth m n).choose r ∧
      (n - sdsDepth m n).choose r =
        (n - sdsDepth m n - 1).choose r + (n - sdsDepth m n - 1).choose (r - 1) := by
  have hmn : m ≤ n.choose 2 := by
    rw [← hm, ← hn]
    exact G.card_edgeFinset_le_card_choose_two
  have h0 := sub_sdsLastTerm_eq_zero_of_eq_sum_range hm_pos hmn hsum
  have hbound := card_indepSetFinset_le_sds_choose_of_two_le G hn hm hm_pos hr
  rw [h0, Nat.choose_eq_zero_of_lt (by omega : 0 < r - 1), zero_add] at hbound
  exact ⟨h0, hbound, choose_sub_sdsDepth_eq_add hm_pos hmn (by omega)⟩

/-- Exact identity between the `sds(m, n)` binomial upper bound and the Erdős–Hanani binomial upper
bound whenever `1 ≤ m`, `2 ≤ r`, and `n.choose 2 - m = s.choose 2 + t` with `0 < t ≤ s`. -/
theorem sds_bound_eq_erdos_bound {n m r s t : ℕ} (hm_pos : 1 ≤ m) (hr : 2 ≤ r)
    (hdecomp : n.choose 2 - m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) :
    (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r =
      s.choose r + t.choose (r - 1) := by
  have hm_lt : m < n.choose 2 := by omega
  have hcomp : complEdges n m = s.choose 2 + t := by
    rw [complEdges_def]
    exact hdecomp
  have hid := eq_erdosS_erdosT_of_decomp hcomp ht_pos hts
  have hs_eq : s = indepS n m := by
    rw [indepS_def]
    exact hid.2.1
  have ht_eq : t = indepT n m := by
    rw [indepT_def]
    exact hid.2.2
  rw [hs_eq, ht_eq, add_comm ((indepS n m).choose r)]
  have hlast := sdsLastTerm_bounds hm_pos hm_lt.le
  rcases eq_or_lt_of_le hlast.2.2 with heq | hlt
  · exact sds_choose_eq_erdos_of_eq_two_le hm_pos hm_lt heq hr
  · exact sds_choose_eq_erdos_of_lt hm_pos hm_lt hlt r

/-- Direct derivation of the Erdős–Hanani fixed-size independent-set bound from the `sds(m, n)`
bound (`1 ≤ m`, `2 ≤ r`, `n.choose 2 - m = s.choose 2 + t` with `0 < t ≤ s`). -/
theorem card_indepSetFinset_le_erdos_via_sds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m r s t : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hm_pos : 1 ≤ m) (hr : 2 ≤ r)
    (hdecomp : n.choose 2 - m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) :
    #(G.indepSetFinset r) ≤ s.choose r + t.choose (r - 1) := by
  rw [← sds_bound_eq_erdos_bound hm_pos hr hdecomp ht_pos hts]
  exact card_indepSetFinset_le_sds_choose_of_two_le G hn hm hm_pos hr

/-! ### 6. Joint intended-domain non-vacuity benchmarks -/

/-- Joint intended-domain benchmark in the interior regime (`(n, m) = (5, 6)`, `r = 3`, where
`s = 3, t = 1` with `t < s` and `k = 2, p_k = 2` with `p_k < n - k`): verifies the edges,
independence number, `maxIndepNum`, Hansen–Zheng floor formula, parameter `s = maxIndepNum 5 6`,
and sharp `3`-independent-set counts simultaneously on `(colexGraph 5 (Nat.choose 5 2 - 6))ᶜ`. -/
theorem joint_benchmark_interior_5_6 :
    let G : SimpleGraph (Fin 5) := (colexGraph 5 (Nat.choose 5 2 - 6))ᶜ
    Fintype.card (Fin 5) = 5 ∧
      #G.edgeFinset = 6 ∧
      Nat.choose 5 2 - 6 = Nat.choose 3 2 + 1 ∧
      Nat.choose 5 2 - 6 ≠ Nat.choose 3 2 + 3 ∧
      sdsDepth 6 5 = 2 ∧
      sdsLastTerm 6 5 = 2 ∧
      G.indepNum = 3 ∧
      maxIndepNum 5 6 = 3 ∧
      Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (5 : ℝ) ^ 2 - (5 : ℝ) - 2 * (6 : ℝ))) = 3 ∧
      (3 : ℕ) =
        (if Nat.choose 5 2 - 6 = Nat.choose 3 2 + 3 then maxIndepNum 5 6 - 1
         else maxIndepNum 5 6) ∧
      #(G.indepSetFinset 3) = 1 ∧
      (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (3 - 1) + (5 - sdsDepth 6 5).choose 3 = 1 ∧
      Nat.choose 3 3 + Nat.choose 1 (3 - 1) = 1 := by
  intro G
  have hb := benchmark_5_6
  have hmn : 6 ≤ Nat.choose 5 2 := by decide
  have hedges : #G.edgeFinset = 6 := by
    dsimp [G]
    rw [card_edgeFinset_compl, Fintype.card_fin, card_edgeFinset_colexGraph_of_le (Nat.sub_le _ _)]
    decide
  have hind : G.indepNum = 3 := by
    dsimp [G]
    rw [indepNum_compl_colexGraph_sub (by decide) hmn, hb.1]
  have hmax : maxIndepNum 5 6 = 3 := by
    rw [maxIndepNum_eq_sub_sdsDepth (by decide) hmn, hb.1]
  have hfloor :
      Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (5 : ℝ) ^ 2 - (5 : ℝ) - 2 * (6 : ℝ))) = 3 := by
    have hf := maxIndepNum_eq_floor_sqrt (n := 5) (m := 6) (by decide) hmn
    norm_num at hf ⊢
    omega
  have hs_prop := eq_maxIndepNum_of_graph_decomp G (Fintype.card_fin 5) hedges
    (s := 3) (t := 1) (by decide) (by decide) (by decide)
  have hi3 : #(G.indepSetFinset 3) = 1 := by
    dsimp [G]
    rw [card_indepSetFinset_compl_colexGraph_sub (by decide) hmn (by decide), hb.1, hb.2.1]
    decide
  have hsds_rhs :
      (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (3 - 1) + (5 - sdsDepth 6 5).choose 3 = 1 := by
    rw [hb.1, hb.2.1]
    decide
  exact ⟨Fintype.card_fin 5, hedges, by decide, by decide, hb.1, hb.2.1, hind, hmax, hfloor,
    hs_prop, hi3, hsds_rhs, by decide⟩

/-- Joint intended-domain benchmark in the boundary regime (`(n, m) = (5, 7)`, `r = 3`, where
`s = 2, t = 2` with `t = s` and `k = 2, p_k = 3 = 5 - 2`): verifies the edges, prefix-sum boundary
condition, independence number, `maxIndepNum`, Hansen–Zheng floor formula, shifted parameter
`s = maxIndepNum 5 7 - 1`, and sharp `3`-independent-set counts simultaneously on
`(colexGraph 5 (Nat.choose 5 2 - 7))ᶜ`. -/
theorem joint_benchmark_boundary_5_7 :
    let G : SimpleGraph (Fin 5) := (colexGraph 5 (Nat.choose 5 2 - 7))ᶜ
    Fintype.card (Fin 5) = 5 ∧
      #G.edgeFinset = 7 ∧
      Nat.choose 5 2 - 7 = Nat.choose 2 2 + 2 ∧
      7 = ∑ i ∈ Finset.range (sdsDepth 7 5), (5 - (i + 1)) ∧
      sdsDepth 7 5 = 2 ∧
      sdsLastTerm 7 5 = 3 ∧
      G.indepNum = 3 ∧
      maxIndepNum 5 7 = 3 ∧
      Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (5 : ℝ) ^ 2 - (5 : ℝ) - 2 * (7 : ℝ))) = 3 ∧
      (2 : ℕ) =
        (if Nat.choose 5 2 - 7 = Nat.choose 2 2 + 2 then maxIndepNum 5 7 - 1
         else maxIndepNum 5 7) ∧
      #(G.indepSetFinset 3) = 1 ∧
      (5 - sdsDepth 7 5 - sdsLastTerm 7 5).choose (3 - 1) + (5 - sdsDepth 7 5).choose 3 = 1 ∧
      (5 - sdsDepth 7 5 - 1).choose 3 + (5 - sdsDepth 7 5 - 1).choose (3 - 1) = 1 ∧
      Nat.choose 2 3 + Nat.choose 2 (3 - 1) = 1 := by
  intro G
  have hb := benchmark_5_7
  have hmn : 7 ≤ Nat.choose 5 2 := by decide
  have hedges : #G.edgeFinset = 7 := by
    dsimp [G]
    rw [card_edgeFinset_compl, Fintype.card_fin, card_edgeFinset_colexGraph_of_le (Nat.sub_le _ _)]
    decide
  have hsum : 7 = ∑ i ∈ Finset.range (sdsDepth 7 5), (5 - (i + 1)) := by
    rw [hb.1]
    decide
  have hind : G.indepNum = 3 := by
    dsimp [G]
    rw [indepNum_compl_colexGraph_sub (by decide) hmn, hb.1]
  have hmax : maxIndepNum 5 7 = 3 := by
    rw [maxIndepNum_eq_sub_sdsDepth (by decide) hmn, hb.1]
  have hfloor :
      Nat.floor (1 / 2 + Real.sqrt (1 / 4 + (5 : ℝ) ^ 2 - (5 : ℝ) - 2 * (7 : ℝ))) = 3 := by
    have hf := maxIndepNum_eq_floor_sqrt (n := 5) (m := 7) (by decide) hmn
    norm_num at hf ⊢
    omega
  have hs_prop := eq_maxIndepNum_of_graph_decomp G (Fintype.card_fin 5) hedges
    (s := 2) (t := 2) (by decide) (by decide) (by decide)
  have hi3 : #(G.indepSetFinset 3) = 1 := by
    dsimp [G]
    rw [card_indepSetFinset_compl_colexGraph_sub (by decide) hmn (by decide), hb.1, hb.2.1]
    decide
  have hsds_rhs :
      (5 - sdsDepth 7 5 - sdsLastTerm 7 5).choose (3 - 1) + (5 - sdsDepth 7 5).choose 3 = 1 := by
    rw [hb.1, hb.2.1]
    decide
  have hpas_rhs :
      (5 - sdsDepth 7 5 - 1).choose 3 + (5 - sdsDepth 7 5 - 1).choose (3 - 1) = 1 := by
    rw [hb.1]
    decide
  exact ⟨Fintype.card_fin 5, hedges, by decide, hsum, hb.1, hb.2.1, hind, hmax, hfloor,
    hs_prop, hi3, hsds_rhs, hpas_rhs, by decide⟩

end Papers.arxiv_2106_15668

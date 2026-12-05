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

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SetFamily.LexInitialSegment
public import Papers.arxiv_2106_15668.ArithmeticDecomp
public import Papers.arxiv_2106_15668.ColexCliqueBound

import Mathlib.Tactic.FinCases

/-!
# Lexicographic Graphs, Neighborhood Decomposition, and Independent-Set Enumeration

This module develops lexicographic graphs `lexGraph n m` (`L(n, m)`) on `Fin n`, their
order-reversing complement isomorphism with colexicographic graphs `colexGraph n (n.choose 2 - m)`,
the Cutler–Radcliffe extremality theorems for fixed-size and total independent-set counts, the
explicit four-branch open-neighborhood decomposition in terms of the subsequent decreasing
summation depth `lexDepth n m = sdsDepth m n` and last term `sdsLastTerm m n`, the exact
independence number and characterization of maximum independent sets of `L(n, m)`, and the exact
enumeration of `r`-element independent sets in `L(n, m)` under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2106_15668`)

- `lexLt_image_add_one_iff`, `lexLt_map_add_one_iff`, `lexGraph`, `lexGraph_def`, `lexGraph_adj`,
  `lexGraph_adj_iff_pair_mem`, `instDecidableRelLexGraphAdj`, `lexGraph_zero`,
  `lexGraph_of_choose_two_le`, `lexGraph_mono`, `cliqueFinset_two_lexGraph`,
  `card_edgeFinset_lexGraph`, `card_edgeFinset_lexGraph_of_le`: 0-indexed to 1-indexed bridge for
  `Finset.lexLt`, definition of `L(n, m)` on `Fin n`, decidable adjacency, boundary cases,
  `2`-clique identification with `Finset.lexInitSeg n 2 m`, and exact edge counts.
- `lexGraphIsoComplColexGraph`, `card_indepSetFinset_lexGraph_eq_card_cliqueFinset_colexGraph`,
  `card_indepSetFinset_le_lexGraph`, `card_indepSetFinset_le_lexGraph_of_eq`,
  `card_indepFinsets_le_lexGraph`, `card_indepFinsets_finset_le_lexGraph`: explicit graph
  isomorphism `lexGraph n m ≃g (colexGraph n (n.choose 2 - m))ᶜ` via `Fin.rev` and Cutler–Radcliffe
  extremality of `lexGraph n m` for both fixed-size independent sets and total independent sets
  (`SimpleGraph.merrifieldSimmonsIndex`).
- `lexDepth`, `lexPrefix`, `lexMiddleBlock`, `lexGraph_adj_iff_of_lt`, `lexGraph_adj_iff_sds`,
  `lexGraph_five_six_adj_of_lt`, `lexGraph_five_six_adj`, `edgeFinset_lexGraph_five_six`,
  `neighborFinset_lexGraph_of_lt`, `neighborFinset_lexGraph_of_eq`,
  `neighborFinset_lexGraph_of_mem_middle`, `neighborFinset_lexGraph_of_ge`,
  `neighborFinset_lexGraph`: depth of `L(n, m)`, explicit adjacency via `(k, p_k)`, exact edge set
  of `L(5, 6)`, and the unified and branch-wise open-neighborhood formulas.
- `lexDepthVertex`, `lexDomApex`, `lexIndepWithK`, `lexIndepTail`,
  `lexDomApex_union_lexIndepWithK_union_lexIndepTail`,
  `compl_lexIndepWithK_inter_compl_lexIndepTail`,
  `disjoint_lexDomApex_of_isIndepSet_of_one_lt_card`,
  `isIndepSet_subset_lexIndepWithK_or_lexIndepTail`, `isIndepSet_lexIndepWithK`,
  `isIndepSet_lexIndepTail`, `isDominatingSet_lexIndepWithK`, `isDominatingSet_lexIndepTail`,
  `maximal_isIndepSet_lexIndepWithK`, `maximal_isIndepSet_lexIndepTail`, `indepNum_lexGraph`,
  `card_of_isMaximumIndepSet_lexGraph`, `isMaximumIndepSet_lexGraph_iff_of_one_lt_sdsLastTerm`,
  `isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one`: vertex decomposition `A, B, C`,
  domination and inclusion-maximality of `B` and `C`, exact independence number `n - k`, and full
  classification of maximum independent sets.
- `card_indepSetFinset_lexGraph_mem_depthVertex`,
  `card_indepSetFinset_lexGraph_notMem_depthVertex`, `card_indepSetFinset_lexGraph_of_two_le`,
  `card_indepSetFinset_lexGraph`, `card_indepSetFinset_lexGraph_zero_edges`,
  `card_indepSetFinset_lexGraph_five_six_one`, `merrifieldSimmonsIndex_lexGraph`: two-type partition
  and exact formula `(n - k - p_k).choose (r - 1) + (n - k).choose r` for `r`-independent sets
  (`2 ≤ r`), boundary evaluations, `r = 1` comparison on `L(5, 6)`, and closed-form total
  independent-set count.

## Source correspondence

From `Main.tex` (`arXiv:2106.15668v2`, Section 2, lines 120–250 and
283–303):

- Definition 1 and Lex graph construction (lines 121–129): `Finset.lexLt` (`Finset.lexLt_iff` in
  `PaperLib.Combinatorics.SetFamily.LexInitialSegment`), `lexLt_map_add_one_iff`, `lexGraph`,
  `cliqueFinset_two_lexGraph`, `card_edgeFinset_lexGraph`.
- Figure 1 (``, lines 130–153): `lexGraph_five_six_adj`,
  `edgeFinset_lexGraph_five_six`.
- Extremality of `L(n, m)` (`\cite{cutler2011extremal}`, line 156): `lexGraphIsoComplColexGraph`,
  `card_indepSetFinset_le_lexGraph`, `card_indepFinsets_le_lexGraph`.
- Depth of `L(n, m)` and open-neighborhood display (lines 217–227): `lexDepth`,
  `neighborFinset_lexGraph`, `neighborFinset_lexGraph_of_lt`, `neighborFinset_lexGraph_of_eq`,
  `neighborFinset_lexGraph_of_mem_middle`, `neighborFinset_lexGraph_of_ge`.
- Theorem 4 (``, lines 231–249): `indepNum_lexGraph`,
  `card_of_isMaximumIndepSet_lexGraph`, `isIndepSet_subset_lexIndepWithK_or_lexIndepTail`,
  `maximal_isIndepSet_lexIndepWithK`, `maximal_isIndepSet_lexIndepTail`,
  `isMaximumIndepSet_lexGraph_iff_of_one_lt_sdsLastTerm`,
  `isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one`.
- Theorem 6 (``, lines 283–303) and Eqs. (14)–(15):
  `card_indepSetFinset_lexGraph`, `card_indepSetFinset_lexGraph_of_two_le`,
  `card_indepSetFinset_lexGraph_mem_depthVertex`, `card_indepSetFinset_lexGraph_notMem_depthVertex`.

## Formalization Notes

- In the proof of Theorem 4 (`arXiv:2106.15668v2`, `Main.tex` line 237),
  `B = {k, p_k + 1, ..., n}` is a typographical shorthand for `B = {k, k + p_k + 1, ..., n}`, as
  confirmed by the open-neighborhood formula on lines 223–225 and `|B| = n - k - p_k + 1` on line
  248 (`lexIndepWithK`, `card_lexIndepWithK`; see `not_isIndepSet_printed_B_lexGraph_five_six` on
  `L(5, 6)`). In the concluding remark on line 248 ("If `p_k = 1` then `|B| = |C|` and the graph
  has two maximum independent sets, `B` and `C`"), at the complete-graph boundary `m = n.choose 2`
  with `n ≥ 3` (`k = n - 1`, `p_k = 1`, `n - k = 1`), singletons in `A` also have size `1 = n - k`
  (`exists_three_isMaximumIndepSet_lexGraph_three_three` on `L(3, 3)`), whereas for all
  `1 ≤ m < n.choose 2` (equivalently `2 ≤ n - k`) with `p_k = 1`, `B` and `C` are indeed the exact
  two maximum independent sets (`isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one`). The main
  statement of Theorem 4 (`indepNum_lexGraph`, `card_of_isMaximumIndepSet_lexGraph`) holds
  unconditionally for all `1 ≤ m ≤ n.choose 2`.
- Theorem 6 (``, `Main.tex` line 284, which assumes `r > 2`) holds as stated and
  extends to all `2 ≤ r` (`card_indepSetFinset_lexGraph_of_two_le`), whereas at `r = 1` singletons
  in `A` contribute additional `1`-element independent sets whenever `k ≥ 2`
  (`card_indepSetFinset_lexGraph_five_six_one` on `L(5, 6)`, witnessing why Corollary 1 on lines
  306–313 requires `2 ≤ r`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2106_15668

/-! ### 1. 1-indexed bridge for `Finset.lexLt` and lexicographic graphs `L(n, m)` -/

/-- Order-preserving shift `i ↦ i.val + 1` from 0-indexed `Fin n` to 1-indexed `{1, ..., n} ⊆ ℕ`
preserves strict lexicographic order `Finset.lexLt` under `Finset.image`. -/
theorem lexLt_image_add_one_iff {n : ℕ} {A B : Finset (Fin n)} :
    Finset.lexLt (A.image fun i : Fin n ↦ i.val + 1) (B.image fun i : Fin n ↦ i.val + 1) ↔
      Finset.lexLt A B := by
  rw [Finset.lexLt_iff_exists_mem_notMem_forall_lt, Finset.lexLt_iff_exists_mem_notMem_forall_lt]
  have hinj : Function.Injective (fun i : Fin n ↦ i.val + 1) :=
    fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)
  have hmem_img : ∀ (S : Finset (Fin n)) (x : Fin n),
      x.val + 1 ∈ S.image (fun i : Fin n ↦ i.val + 1) ↔ x ∈ S := fun S x ↦ by
    rw [Finset.mem_image]
    exact ⟨fun ⟨c, hc, hcx⟩ ↦ hinj hcx ▸ hc, fun hx ↦ ⟨x, hx, rfl⟩⟩
  constructor
  · rintro ⟨y, hyA, hyB, hpre⟩
    rcases Finset.mem_image.mp hyA with ⟨a, haA, rfl⟩
    refine ⟨a, haA, fun haB ↦ hyB ((hmem_img B a).mpr haB), fun b hba ↦ ?_⟩
    rw [← hmem_img A b, ← hmem_img B b]
    exact hpre (b.val + 1) (Nat.add_lt_add_right hba 1)
  · rintro ⟨a, haA, haB, hpre⟩
    refine ⟨a.val + 1, (hmem_img A a).mpr haA, mt (hmem_img B a).mp haB, fun z hza ↦ ?_⟩
    rcases z with _ | k
    · simp
    · have hka : k < a.val := Nat.lt_of_succ_lt_succ hza
      let b : Fin n := ⟨k, hka.trans a.isLt⟩
      change b.val + 1 ∈ A.image (fun i : Fin n ↦ i.val + 1) ↔
        b.val + 1 ∈ B.image (fun i : Fin n ↦ i.val + 1)
      rw [hmem_img A b, hmem_img B b]
      exact hpre b hka

/-- Embedding `Fin n` into `{1, ..., n} ⊆ ℕ` via `i ↦ i.val + 1` preserves `Finset.lexLt`. -/
theorem lexLt_map_add_one_iff {n : ℕ} {A B : Finset (Fin n)} :
    Finset.lexLt
      (A.map ⟨fun i : Fin n ↦ i.val + 1, fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)⟩)
      (B.map ⟨fun i : Fin n ↦ i.val + 1, fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)⟩) ↔
      Finset.lexLt A B := by
  rw [Finset.map_eq_image, Finset.map_eq_image]
  exact lexLt_image_add_one_iff

/-- The lexicographic graph `L(n, m)` on vertex set `Fin n`, whose edges are the first `m`
`2`-element subsets of `Fin n` under the lexicographic order `Finset.lexLt`. -/
def lexGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ Finset.lexInitSeg n 2 m
  symm := ⟨by rintro u v ⟨huv, hmem⟩; exact ⟨huv.symm, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

/-- Definitional unfolding of `lexGraph`. -/
theorem lexGraph_def (n m : ℕ) :
    lexGraph n m =
      { Adj := fun u v ↦ u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ Finset.lexInitSeg n 2 m
        symm := ⟨by rintro u v ⟨huv, hmem⟩; exact ⟨huv.symm, by rwa [Finset.pair_comm]⟩⟩
        loopless := ⟨by intro u h; exact h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `lexGraph n m`. -/
@[simp, grind =]
theorem lexGraph_adj (n m : ℕ) (u v : Fin n) :
    (lexGraph n m).Adj u v ↔ u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ Finset.lexInitSeg n 2 m :=
  Iff.rfl

/-- Two vertices `u, v : Fin n` are adjacent in `lexGraph n m` if and only if `{u, v}` belongs to
`Finset.lexInitSeg n 2 m` (which automatically forces `u ≠ v`). -/
theorem lexGraph_adj_iff_pair_mem {n m : ℕ} {u v : Fin n} :
    (lexGraph n m).Adj u v ↔ ({u, v} : Finset (Fin n)) ∈ Finset.lexInitSeg n 2 m := by
  rw [lexGraph_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  have hc := (Finset.mem_lexInitSeg.mp h).1
  simp at hc

/-- Decidability of adjacency in `lexGraph n m`. -/
instance instDecidableRelLexGraphAdj (n m : ℕ) : DecidableRel (lexGraph n m).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ Finset.lexInitSeg n 2 m) Iff.rfl

/-- The lexicographic graph with `0` edges is the empty graph `⊥`. -/
@[simp]
theorem lexGraph_zero (n : ℕ) : lexGraph n 0 = ⊥ := by
  ext u v
  simp

/-- When `n.choose 2 ≤ m`, `lexGraph n m` is the complete graph `⊤`. -/
theorem lexGraph_of_choose_two_le {n m : ℕ} (hm : n.choose 2 ≤ m) :
    lexGraph n m = ⊤ := by
  ext u v
  simp only [lexGraph_adj, SimpleGraph.top_adj, Finset.lexInitSeg_eq_powersetCard_of_le hm,
    Finset.mem_powersetCard_univ, and_iff_left_iff_imp]
  exact Finset.card_pair

/-- Monotonicity of `lexGraph n m` in the edge parameter `m`. -/
theorem lexGraph_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    lexGraph n m₁ ≤ lexGraph n m₂ :=
  fun _ _ huv ↦ ⟨huv.1, Finset.lexInitSeg_mono h huv.2⟩

/-- The `2`-cliques of `lexGraph n m` coincide with `Finset.lexInitSeg n 2 m`. -/
@[simp]
theorem cliqueFinset_two_lexGraph (n m : ℕ) :
    (lexGraph n m).cliqueFinset 2 = Finset.lexInitSeg n 2 m := by
  ext S
  simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨hcl, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.coe_pair, SimpleGraph.isClique_pair] at hcl
    exact (hcl huv).2
  · intro hS
    have hcard : #S = 2 := (Finset.mem_lexInitSeg.mp hS).1
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact ⟨fun _ ↦ ⟨huv, hS⟩, hcard⟩

/-- Exact edge count of `lexGraph n m`: `#(lexGraph n m).edgeFinset = min m (n.choose 2)`. -/
@[simp]
theorem card_edgeFinset_lexGraph (n m : ℕ) :
    #(lexGraph n m).edgeFinset = min m (n.choose 2) := by
  rw [← card_cliqueFinset_two, cliqueFinset_two_lexGraph, Finset.card_lexInitSeg]

/-- When `m ≤ n.choose 2`, `lexGraph n m` has exactly `m` edges. -/
theorem card_edgeFinset_lexGraph_of_le {n m : ℕ} (hm : m ≤ n.choose 2) :
    #(lexGraph n m).edgeFinset = m := by
  rw [card_edgeFinset_lexGraph, min_eq_left hm]

/-! ### 2. Duality with `colexGraph` and Cutler–Radcliffe extremality -/

/-- Explicit graph isomorphism `lexGraph n m ≃g (colexGraph n (n.choose 2 - m))ᶜ` given by the
order-reversing permutation `Fin.rev` on `Fin n`. -/
def lexGraphIsoComplColexGraph (n m : ℕ) :
    lexGraph n m ≃g (colexGraph n (n.choose 2 - m))ᶜ where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev
  map_rel_iff' := by
    intro u v
    change (colexGraph n (n.choose 2 - m))ᶜ.Adj u.rev v.rev ↔ (lexGraph n m).Adj u v
    rw [adj_compl_colexGraph_sub_iff_revSet_mem_lexInitSeg, lexGraph_adj]

@[simp]
theorem lexGraphIsoComplColexGraph_apply (n m : ℕ) (x : Fin n) :
    lexGraphIsoComplColexGraph n m x = x.rev := rfl

@[simp]
theorem lexGraphIsoComplColexGraph_symm_apply (n m : ℕ) (x : Fin n) :
    (lexGraphIsoComplColexGraph n m).symm x = x.rev := rfl

/-- Duality between `r`-independent sets of `lexGraph n m` and `r`-cliques of
`colexGraph n (n.choose 2 - m)`. -/
theorem card_indepSetFinset_lexGraph_eq_card_cliqueFinset_colexGraph (n m r : ℕ) :
    #((lexGraph n m).indepSetFinset r) = #((colexGraph n (n.choose 2 - m)).cliqueFinset r) := by
  rw [← SimpleGraph.indepSetCount_eq_card_indepSetFinset,
    (lexGraphIsoComplColexGraph n m).indepSetCount_eq r,
    SimpleGraph.indepSetCount_eq_card_indepSetFinset, indepSetFinset_compl]

/-- Cutler–Radcliffe fixed-size independent-set extremality: among all finite simple graphs `G` on
`n` vertices with at least `m` edges, `lexGraph n m` maximizes the number of independent sets of
every size `r : ℕ`. -/
theorem card_indepSetFinset_le_lexGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : m ≤ #G.edgeFinset) (r : ℕ) :
    #(G.indepSetFinset r) ≤ #((lexGraph n m).indepSetFinset r) := by
  rw [card_indepSetFinset_lexGraph_eq_card_cliqueFinset_colexGraph]
  exact card_indepSetFinset_le_colexGraph_sub G hn hm r

/-- Specialization of Cutler–Radcliffe fixed-size extremality to graphs with `#G.edgeFinset = m`. -/
theorem card_indepSetFinset_le_lexGraph_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (r : ℕ) :
    #(G.indepSetFinset r) ≤ #((lexGraph n m).indepSetFinset r) :=
  card_indepSetFinset_le_lexGraph G hn hm.ge r

/-- Cutler–Radcliffe total independent-set extremality: among all finite simple graphs `G` on `n`
vertices with at least `m` edges, `lexGraph n m` maximizes the Merrifield–Simmons index (total
number of independent sets). -/
theorem card_indepFinsets_le_lexGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : m ≤ #G.edgeFinset) :
    G.merrifieldSimmonsIndex ≤ (lexGraph n m).merrifieldSimmonsIndex := by
  classical
  rw [SimpleGraph.merrifieldSimmonsIndex_eq_sum_indepSetCount,
    SimpleGraph.merrifieldSimmonsIndex_eq_sum_indepSetCount, hn, Fintype.card_fin]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [SimpleGraph.indepSetCount_eq_card_indepSetFinset,
    SimpleGraph.indepSetCount_eq_card_indepSetFinset]
  exact card_indepSetFinset_le_lexGraph G hn hm r

/-- Specialization of Cutler–Radcliffe total independent-set extremality to `#G.edgeFinset = m`. -/
theorem card_indepFinsets_le_lexGraph_of_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) :
    G.merrifieldSimmonsIndex ≤ (lexGraph n m).merrifieldSimmonsIndex :=
  card_indepFinsets_le_lexGraph G hn hm.ge

/-- Finset-cardinality form of Cutler–Radcliffe total independent-set extremality:
`#G.indepFinsets ≤ #(lexGraph n m).indepFinsets`. -/
theorem card_indepFinsets_finset_le_lexGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : m ≤ #G.edgeFinset) :
    #G.indepFinsets ≤ #(lexGraph n m).indepFinsets := by
  rw [← SimpleGraph.merrifieldSimmonsIndex_def, ← SimpleGraph.merrifieldSimmonsIndex_def]
  exact card_indepFinsets_le_lexGraph G hn hm

/-- Specialization of `card_indepFinsets_finset_le_lexGraph` to `#G.edgeFinset = m`. -/
theorem card_indepFinsets_finset_le_lexGraph_of_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) :
    #G.indepFinsets ≤ #(lexGraph n m).indepFinsets :=
  card_indepFinsets_finset_le_lexGraph G hn hm.ge

/-! ### 3. Depth of `L(n, m)`, explicit adjacency, `L(5, 6)`, and open neighborhoods -/

/-- The depth of the lexicographic graph `L(n, m)`, defined as the depth `sdsDepth m n` of the
subsequent decreasing summation decomposition `sds(m, n)`. -/
noncomputable def lexDepth (n m : ℕ) : ℕ :=
  sdsDepth m n

/-- Definitional unfolding of `lexDepth`. -/
theorem lexDepth_def (n m : ℕ) : lexDepth n m = sdsDepth m n := rfl

/-- Bounds `1 ≤ lexDepth n m ≤ n - 1` when `1 ≤ m` and `m ≤ n.choose 2`. -/
theorem lexDepth_bounds {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    1 ≤ lexDepth n m ∧ lexDepth n m ≤ n - 1 :=
  sdsDepth_bounds hm1 hmn

/-- Prefix set `{u ∈ Fin n | u < v}` of vertices strictly preceding `v` in `Fin n`. -/
def lexPrefix (n : ℕ) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (· < v)

/-- Definitional unfolding of `lexPrefix`. -/
theorem lexPrefix_def (n : ℕ) (v : Fin n) :
    lexPrefix n v = Finset.univ.filter (· < v) := rfl

@[simp, grind =]
theorem mem_lexPrefix {n : ℕ} {v u : Fin n} :
    u ∈ lexPrefix n v ↔ u < v := by
  simp [lexPrefix_def]

@[simp]
theorem card_lexPrefix (n : ℕ) (v : Fin n) :
    #(lexPrefix n v) = v.val := by
  have heq : lexPrefix n v = Finset.finInitialSegment n v.val := by
    ext u
    rw [mem_lexPrefix, Finset.mem_finInitialSegment, Fin.lt_def]
  rw [heq, Finset.card_finInitialSegment_of_le v.isLt.le]

/-- Middle block `{u ∈ Fin n | k ≤ u.val ∧ u.val < k + pk}` corresponding in 1-indexed notation
to `{k + 1, ..., k + p_k}`. -/
def lexMiddleBlock (n k pk : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ k ≤ u.val ∧ u.val < k + pk

/-- Definitional unfolding of `lexMiddleBlock`. -/
theorem lexMiddleBlock_def (n k pk : ℕ) :
    lexMiddleBlock n k pk = Finset.univ.filter fun u : Fin n ↦ k ≤ u.val ∧ u.val < k + pk := rfl

@[simp, grind =]
theorem mem_lexMiddleBlock {n k pk : ℕ} {u : Fin n} :
    u ∈ lexMiddleBlock n k pk ↔ k ≤ u.val ∧ u.val < k + pk := by
  simp [lexMiddleBlock_def]

/-- When `k + pk ≤ n`, `lexMiddleBlock n k pk` has cardinality `pk`. -/
theorem card_lexMiddleBlock {n k pk : ℕ} (h : k + pk ≤ n) :
    #(lexMiddleBlock n k pk) = pk := by
  have hsub : Finset.finInitialSegment n k ⊆ Finset.finInitialSegment n (k + pk) := by
    intro u hu
    rw [Finset.mem_finInitialSegment] at hu ⊢
    omega
  have heq : lexMiddleBlock n k pk =
      Finset.finInitialSegment n (k + pk) \ Finset.finInitialSegment n k := by
    ext u
    simp only [mem_lexMiddleBlock, Finset.mem_sdiff, Finset.mem_finInitialSegment]
    omega
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_finInitialSegment_of_le h,
    Finset.card_finInitialSegment_of_le (by omega)]
  omega

/-- Explicit ordered adjacency criterion in `lexGraph n m` when `1 ≤ m` and `m ≤ n.choose 2`: for
`u < v` in `Fin n`, `u` and `v` are adjacent if and only if either `u.val < sdsDepth m n - 1` or
`u.val = sdsDepth m n - 1 ∧ v.val < sdsDepth m n + sdsLastTerm m n`. -/
theorem lexGraph_adj_iff_of_lt {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    {u v : Fin n} (huv : u < v) :
    (lexGraph n m).Adj u v ↔
      u.val < sdsDepth m n - 1 ∨
        (u.val = sdsDepth m n - 1 ∧ v.val < sdsDepth m n + sdsLastTerm m n) := by
  set k := sdsDepth m n
  set pk := sdsLastTerm m n
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hkb := sdsDepth_bounds hm1 hmn
  have hpkb := sdsLastTerm_bounds hm1 hmn
  have hdecomp : n.choose 2 - m = (n - k).choose 2 + (n - k - pk) := by
    rw [← complEdges_def]
    exact complEdges_eq_sds_decomp hm1 hmn
  have hrev_lt : v.rev < u.rev := by
    rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]
    have huv' : u.val < v.val := huv
    have hv_lt : v.val < n := v.isLt
    omega
  rw [lexGraph_adj, ← adj_compl_colexGraph_sub_iff_revSet_mem_lexInitSeg, SimpleGraph.compl_adj,
    SimpleGraph.adj_comm, hdecomp, colexGraph_adj_iff_of_decomp (Nat.sub_le _ _) hrev_lt]
  have hne : u.rev ≠ v.rev := Fin.rev_inj.ne.mpr huv.ne
  rw [and_iff_right hne]
  simp only [Fin.val_rev]
  have hu_lt : u.val < n := u.isLt
  have hv_lt : v.val < n := v.isLt
  have huv_val : u.val < v.val := huv
  change ¬ (n - (u.val + 1) < n - k ∨ (n - (u.val + 1) = n - k ∧ n - (v.val + 1) < n - k - pk)) ↔
    u.val < k - 1 ∨ (u.val = k - 1 ∧ v.val < k + pk)
  omega

/-- Symmetric adjacency characterization of `lexGraph n m` for arbitrary `u, v : Fin n` when
`1 ≤ m` and `m ≤ n.choose 2`. -/
theorem lexGraph_adj_iff_sds {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) (u v : Fin n) :
    (lexGraph n m).Adj u v ↔
      u ≠ v ∧
        (u.val < sdsDepth m n - 1 ∨ v.val < sdsDepth m n - 1 ∨
          (u.val = sdsDepth m n - 1 ∧ v.val < sdsDepth m n + sdsLastTerm m n) ∨
          (v.val = sdsDepth m n - 1 ∧ u.val < sdsDepth m n + sdsLastTerm m n)) := by
  by_cases huv : u = v
  · subst huv
    simp
  · rw [and_iff_right huv]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [lexGraph_adj_iff_of_lt hm1 hmn hlt]
      have hlt_val : u.val < v.val := hlt
      omega
    · rw [SimpleGraph.adj_comm, lexGraph_adj_iff_of_lt hm1 hmn hgt]
      have hgt_val : v.val < u.val := hgt
      omega

/-- Explicit ordered adjacency in `L(5, 6)`: for `u < v` in `Fin 5`, `(lexGraph 5 6).Adj u v` holds
if and only if `u = 0` or `u = 1 ∧ (v = 2 ∨ v = 3)`. -/
theorem lexGraph_five_six_adj_of_lt {u v : Fin 5} (huv : u < v) :
    (lexGraph 5 6).Adj u v ↔ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) := by
  have hb := benchmark_5_6
  rw [lexGraph_adj_iff_of_lt (by decide) (by decide) huv, hb.1, hb.2.1]
  have huv_val : u.val < v.val := huv
  have hv_lt : v.val < 5 := v.isLt
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (u.val < 2 - 1 ∨ (u.val = 2 - 1 ∧ v.val < 2 + 2)) ↔
    u.val = 0 ∨ (u.val = 1 ∧ (v.val = 2 ∨ v.val = 3))
  omega

/-- Full adjacency characterization of the 6-edge 5-vertex lexicographic graph `L(5, 6)`. -/
theorem lexGraph_five_six_adj (u v : Fin 5) :
    (lexGraph 5 6).Adj u v ↔
      u ≠ v ∧
        (u = 0 ∨ v = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (v = 1 ∧ (u = 2 ∨ u = 3))) := by
  by_cases huv : u = v
  · subst huv
    simp
  · rw [and_iff_right huv]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [lexGraph_five_six_adj_of_lt hlt]
      fin_cases u <;> fin_cases v <;> simp_all
    · rw [SimpleGraph.adj_comm, lexGraph_five_six_adj_of_lt hgt]
      fin_cases u <;> fin_cases v <;> simp_all

/-- Exact edge finset of `L(5, 6)` on `Fin 5`: vertex `0` is universal of degree `4`, vertex `1`
is additionally adjacent to `2` and `3`, and vertex `4` has sole neighbor `0`. -/
theorem edgeFinset_lexGraph_five_six :
    (lexGraph 5 6).edgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3)} := by
  ext e
  induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, lexGraph_five_six_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Open neighborhood of an apex vertex `v` (`v.val < sdsDepth m n - 1`) in `lexGraph n m`:
`v` is adjacent to every other vertex (`Finset.univ.erase v`). -/
theorem neighborFinset_lexGraph_of_lt {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    {v : Fin n} (hv : v.val < sdsDepth m n - 1) :
    (lexGraph n m).neighborFinset v = Finset.univ.erase v := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true, lexGraph_adj_iff_sds hm1 hmn]
  exact ⟨fun h ↦ h.1.symm, fun huv ↦ ⟨huv.symm, Or.inl hv⟩⟩

/-- Open neighborhood of the depth vertex `v` (`v.val = sdsDepth m n - 1`) in `lexGraph n m`:
`N(v) = lexPrefix n v ∪ lexMiddleBlock n (sdsDepth m n) (sdsLastTerm m n)`. -/
theorem neighborFinset_lexGraph_of_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    {v : Fin n} (hv : v.val = sdsDepth m n - 1) :
    (lexGraph n m).neighborFinset v =
      lexPrefix n v ∪ lexMiddleBlock n (sdsDepth m n) (sdsLastTerm m n) := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, mem_lexPrefix, mem_lexMiddleBlock,
    lexGraph_adj_iff_sds hm1 hmn, Fin.lt_def, hv]
  constructor
  · rintro ⟨hvu, hcases⟩
    have hne : u.val ≠ sdsDepth m n - 1 := fun heq ↦ hvu (Fin.ext (hv.trans heq.symm))
    omega
  · intro h
    have hne : v ≠ u := fun heq ↦ by
      have hval : v.val = u.val := congrArg Fin.val heq
      omega
    refine ⟨hne, ?_⟩
    omega

/-- Open neighborhood of a middle-block vertex `v`
(`sdsDepth m n ≤ v.val ∧ v.val < sdsDepth m n + sdsLastTerm m n`) in `lexGraph n m`:
`N(v) = {u : Fin n | u.val < sdsDepth m n}`. -/
theorem neighborFinset_lexGraph_of_mem_middle {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    {v : Fin n} (hv1 : sdsDepth m n ≤ v.val)
    (hv2 : v.val < sdsDepth m n + sdsLastTerm m n) :
    (lexGraph n m).neighborFinset v =
      Finset.univ.filter (fun u : Fin n ↦ u.val < sdsDepth m n) := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, lexGraph_adj_iff_sds hm1 hmn]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hcases⟩
    omega
  · intro hu
    have hne : v ≠ u := fun heq ↦ by
      have : v.val = u.val := congrArg Fin.val heq
      omega
    refine ⟨hne, ?_⟩
    omega

/-- Open neighborhood of an upper-tail vertex `v`
(`sdsDepth m n + sdsLastTerm m n ≤ v.val`) in `lexGraph n m`:
`N(v) = {u : Fin n | u.val < sdsDepth m n - 1}`. -/
theorem neighborFinset_lexGraph_of_ge {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    {v : Fin n} (hv : sdsDepth m n + sdsLastTerm m n ≤ v.val) :
    (lexGraph n m).neighborFinset v =
      Finset.univ.filter (fun u : Fin n ↦ u.val < sdsDepth m n - 1) := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  have hpk1 : 1 ≤ sdsLastTerm m n := (sdsLastTerm_bounds hm1 hmn).2.1
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, lexGraph_adj_iff_sds hm1 hmn]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hcases⟩
    omega
  · intro hu
    have hne : v ≠ u := fun heq ↦ by
      have : v.val = u.val := congrArg Fin.val heq
      omega
    exact ⟨hne, Or.inr (Or.inl hu)⟩

/-- Unified four-branch open-neighborhood formula for `lexGraph n m` (`1 ≤ m ≤ n.choose 2`). -/
theorem neighborFinset_lexGraph {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) (v : Fin n) :
    (lexGraph n m).neighborFinset v =
      if v.val < sdsDepth m n - 1 then
        Finset.univ.erase v
      else if v.val = sdsDepth m n - 1 then
        lexPrefix n v ∪ lexMiddleBlock n (sdsDepth m n) (sdsLastTerm m n)
      else if v.val < sdsDepth m n + sdsLastTerm m n then
        Finset.univ.filter (fun u : Fin n ↦ u.val < sdsDepth m n)
      else
        Finset.univ.filter (fun u : Fin n ↦ u.val < sdsDepth m n - 1) := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  split_ifs with h1 h2 h3
  · exact neighborFinset_lexGraph_of_lt hm1 hmn h1
  · exact neighborFinset_lexGraph_of_eq hm1 hmn h2
  · exact neighborFinset_lexGraph_of_mem_middle hm1 hmn (by omega) h3
  · exact neighborFinset_lexGraph_of_ge hm1 hmn (by omega)

/-! ### 4. Vertex decomposition `A, B, C`, dominating sets, and maximum independent sets -/

/-- Strict upper bound `lexDepth n m - 1 < n` when `1 ≤ m ≤ n.choose 2`. -/
theorem lexDepth_pred_lt {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    lexDepth n m - 1 < n := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hb := lexDepth_bounds hm1 hmn
  omega

/-- The depth vertex `⟨sdsDepth m n - 1, _⟩ : Fin n` (corresponding to 1-indexed vertex `k`). -/
noncomputable def lexDepthVertex {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) : Fin n :=
  ⟨sdsDepth m n - 1, lexDepth_pred_lt hm1 hmn⟩

/-- Definitional unfolding of `lexDepthVertex`. -/
theorem lexDepthVertex_def {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    lexDepthVertex hm1 hmn = ⟨sdsDepth m n - 1, lexDepth_pred_lt hm1 hmn⟩ := rfl

@[simp]
theorem val_lexDepthVertex {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexDepthVertex hm1 hmn).val = sdsDepth m n - 1 := rfl

/-- Apex vertex subset `A = {u : Fin n | u.val < sdsDepth m n - 1}` of universal vertices in
`lexGraph n m` (1-indexed `{1, ..., k - 1}`). -/
noncomputable def lexDomApex (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ u.val < sdsDepth m n - 1

/-- Definitional unfolding of `lexDomApex`. -/
theorem lexDomApex_def (n m : ℕ) :
    lexDomApex n m = Finset.univ.filter fun u : Fin n ↦ u.val < sdsDepth m n - 1 := rfl

@[simp, grind =]
theorem mem_lexDomApex {n m : ℕ} {u : Fin n} :
    u ∈ lexDomApex n m ↔ u.val < sdsDepth m n - 1 := by
  simp [lexDomApex_def]

/-- Exact cardinality `#(lexDomApex n m) = sdsDepth m n - 1` for `1 ≤ m ≤ n.choose 2`. -/
theorem card_lexDomApex {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    #(lexDomApex n m) = sdsDepth m n - 1 := by
  have hlt : sdsDepth m n - 1 < n := lexDepth_pred_lt hm1 hmn
  have heq : lexDomApex n m = Finset.finInitialSegment n (sdsDepth m n - 1) := by
    ext u
    simp [Finset.mem_finInitialSegment]
  rw [heq, Finset.card_finInitialSegment_of_le hlt.le]

/-- Maximal independent set
`B = {u : Fin n | u.val = sdsDepth m n - 1 ∨ sdsDepth m n + sdsLastTerm m n ≤ u.val}`
containing the depth vertex (1-indexed `{k, k + p_k + 1, ..., n}`). -/
noncomputable def lexIndepWithK (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦
    u.val = sdsDepth m n - 1 ∨ sdsDepth m n + sdsLastTerm m n ≤ u.val

/-- Definitional unfolding of `lexIndepWithK`. -/
theorem lexIndepWithK_def (n m : ℕ) :
    lexIndepWithK n m =
      Finset.univ.filter fun u : Fin n ↦
        u.val = sdsDepth m n - 1 ∨ sdsDepth m n + sdsLastTerm m n ≤ u.val := rfl

@[simp, grind =]
theorem mem_lexIndepWithK {n m : ℕ} {u : Fin n} :
    u ∈ lexIndepWithK n m ↔
      u.val = sdsDepth m n - 1 ∨ sdsDepth m n + sdsLastTerm m n ≤ u.val := by
  simp [lexIndepWithK_def]

/-- File-local helper collecting positivity and sum bounds for `sdsDepth` and `sdsLastTerm`. -/
private lemma sds_param_bounds {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    1 ≤ sdsDepth m n ∧ 1 ≤ sdsLastTerm m n ∧ sdsDepth m n + sdsLastTerm m n ≤ n := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hkb := sdsDepth_bounds hm1 hmn
  have hpkb := sdsLastTerm_bounds hm1 hmn
  omega

/-- Exact cardinality `#(lexIndepWithK n m) = n - sdsDepth m n - sdsLastTerm m n + 1` when
`1 ≤ m ≤ n.choose 2`. -/
theorem card_lexIndepWithK {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    #(lexIndepWithK n m) = n - sdsDepth m n - sdsLastTerm m n + 1 := by
  rcases sds_param_bounds hm1 hmn with ⟨hk1, hpk1, hkpk_le⟩
  set k := sdsDepth m n
  set pk := sdsLastTerm m n
  set v₀ := lexDepthVertex hm1 hmn
  have hv₀_val : v₀.val = k - 1 := rfl
  have heq : lexIndepWithK n m = insert v₀ (Finset.finInitialSegment n (k + pk))ᶜ := by
    ext u
    simp only [mem_lexIndepWithK, Finset.mem_insert, Finset.mem_compl,
      Finset.mem_finInitialSegment, Fin.ext_iff, hv₀_val, not_lt]
    rfl
  have hv₀_notMem : v₀ ∉ (Finset.finInitialSegment n (k + pk))ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_finInitialSegment, hv₀_val, not_not]
    omega
  rw [heq, Finset.card_insert_of_notMem hv₀_notMem, Finset.card_compl, Fintype.card_fin,
    Finset.card_finInitialSegment_of_le hkpk_le]
  omega

/-- Tail independent set `C = {u : Fin n | sdsDepth m n ≤ u.val}` (1-indexed `{k + 1, ..., n}`). -/
noncomputable def lexIndepTail (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ sdsDepth m n ≤ u.val

/-- Definitional unfolding of `lexIndepTail`. -/
theorem lexIndepTail_def (n m : ℕ) :
    lexIndepTail n m = Finset.univ.filter fun u : Fin n ↦ sdsDepth m n ≤ u.val := rfl

@[simp, grind =]
theorem mem_lexIndepTail {n m : ℕ} {u : Fin n} :
    u ∈ lexIndepTail n m ↔ sdsDepth m n ≤ u.val := by
  simp [lexIndepTail_def]

/-- Exact cardinality `#(lexIndepTail n m) = n - sdsDepth m n` when `1 ≤ m ≤ n.choose 2`. -/
theorem card_lexIndepTail {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    #(lexIndepTail n m) = n - sdsDepth m n := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hkb := sdsDepth_bounds hm1 hmn
  have heq : lexIndepTail n m = (Finset.finInitialSegment n (sdsDepth m n))ᶜ := by
    ext u
    simp [Finset.mem_finInitialSegment]
  rw [heq, Finset.card_compl, Fintype.card_fin,
    Finset.card_finInitialSegment_of_le (by omega)]

/-- The three vertex subsets `A`, `B`, `C` cover `Fin n` when `1 ≤ m ≤ n.choose 2`. -/
theorem lexDomApex_union_lexIndepWithK_union_lexIndepTail {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    lexDomApex n m ∪ lexIndepWithK n m ∪ lexIndepTail n m = Finset.univ := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  ext u
  simp only [Finset.mem_union, mem_lexDomApex, mem_lexIndepWithK, mem_lexIndepTail,
    Finset.mem_univ, iff_true]
  omega

/-- Complement intersection identity `(lexIndepWithK n m)ᶜ ∩ (lexIndepTail n m)ᶜ = lexDomApex n m`
when `1 ≤ m ≤ n.choose 2`. -/
theorem compl_lexIndepWithK_inter_compl_lexIndepTail {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexIndepWithK n m)ᶜ ∩ (lexIndepTail n m)ᶜ = lexDomApex n m := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  ext u
  simp only [Finset.mem_inter, Finset.mem_compl, mem_lexIndepWithK, mem_lexIndepTail,
    mem_lexDomApex]
  omega

/-- Every independent set `I` of `lexGraph n m` (`1 ≤ m ≤ n.choose 2`) with `1 < #I` is disjoint
from `lexDomApex n m`. -/
theorem disjoint_lexDomApex_of_isIndepSet_of_one_lt_card {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) {I : Finset (Fin n)}
    (hI : (lexGraph n m).IsIndepSet (I : Set (Fin n))) (hcard : 1 < #I) :
    Disjoint I (lexDomApex n m) := by
  rw [Finset.disjoint_left]
  intro u huI huA
  obtain ⟨v, hvI, hvu⟩ := Finset.exists_mem_ne hcard u
  have hv_mem : v ∈ (lexGraph n m).neighborFinset u := by
    rw [neighborFinset_lexGraph_of_lt hm1 hmn (mem_lexDomApex.mp huA)]
    exact Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
  rw [SimpleGraph.mem_neighborFinset] at hv_mem
  exact hI huI hvI hvu.symm hv_mem

/-- Every independent set `I` of `lexGraph n m` (`1 ≤ m ≤ n.choose 2`) with `1 < #I` is contained
either in `lexIndepWithK n m` or in `lexIndepTail n m`. -/
theorem isIndepSet_subset_lexIndepWithK_or_lexIndepTail {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) {I : Finset (Fin n)}
    (hI : (lexGraph n m).IsIndepSet (I : Set (Fin n))) (hcard : 1 < #I) :
    I ⊆ lexIndepWithK n m ∨ I ⊆ lexIndepTail n m := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  have hdisj := disjoint_lexDomApex_of_isIndepSet_of_one_lt_card hm1 hmn hI hcard
  set v₀ := lexDepthVertex hm1 hmn
  by_cases hv₀ : v₀ ∈ I
  · refine Or.inl fun u huI ↦ ?_
    rw [mem_lexIndepWithK]
    have hu_notA : ¬ u.val < sdsDepth m n - 1 :=
      mem_lexDomApex.not.mp (Finset.disjoint_left.mp hdisj huI)
    by_cases huv₀ : u = v₀
    · exact Or.inl (huv₀ ▸ val_lexDepthVertex hm1 hmn)
    · refine Or.inr ?_
      have hv₀u_lt : v₀ < u := by
        rw [Fin.lt_def, val_lexDepthVertex]
        have hne_val : u.val ≠ sdsDepth m n - 1 :=
          fun heq ↦ huv₀ (Fin.ext (heq.trans (val_lexDepthVertex hm1 hmn).symm))
        omega
      have hnot_adj : ¬ (lexGraph n m).Adj v₀ u := hI hv₀ huI (Ne.symm huv₀)
      rw [lexGraph_adj_iff_of_lt hm1 hmn hv₀u_lt, val_lexDepthVertex] at hnot_adj
      omega
  · refine Or.inr fun u huI ↦ ?_
    rw [mem_lexIndepTail]
    have hu_notA : ¬ u.val < sdsDepth m n - 1 :=
      mem_lexDomApex.not.mp (Finset.disjoint_left.mp hdisj huI)
    have hne_val : u.val ≠ sdsDepth m n - 1 := fun heq ↦ by
      have huv₀ : u = v₀ := Fin.ext heq
      exact hv₀ (huv₀ ▸ huI)
    omega

/-- `lexIndepWithK n m` is an independent set of `lexGraph n m` when `1 ≤ m ≤ n.choose 2`. -/
theorem isIndepSet_lexIndepWithK {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexGraph n m).IsIndepSet (lexIndepWithK n m : Set (Fin n)) := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  have hpk1 : 1 ≤ sdsLastTerm m n := (sdsLastTerm_bounds hm1 hmn).2.1
  intro u hu v hv huv hadj
  rw [Finset.mem_coe, mem_lexIndepWithK] at hu hv
  rw [lexGraph_adj_iff_sds hm1 hmn] at hadj
  have hne_val : u.val ≠ v.val := Fin.val_ne_of_ne huv
  omega

/-- `lexIndepTail n m` is an independent set of `lexGraph n m` when `1 ≤ m ≤ n.choose 2`. -/
theorem isIndepSet_lexIndepTail {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexGraph n m).IsIndepSet (lexIndepTail n m : Set (Fin n)) := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_lexIndepTail] at hu hv
  rw [lexGraph_adj_iff_sds hm1 hmn] at hadj
  omega

/-- `lexIndepWithK n m` is a dominating set of `lexGraph n m` when `1 ≤ m ≤ n.choose 2`. -/
theorem isDominatingSet_lexIndepWithK {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexGraph n m).IsDominatingSet (lexIndepWithK n m : Set (Fin n)) := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro u hu
  rw [Finset.mem_coe, mem_lexIndepWithK] at hu
  push Not at hu
  set v₀ := lexDepthVertex hm1 hmn
  refine ⟨v₀, Finset.mem_coe.mpr (mem_lexIndepWithK.mpr (Or.inl (val_lexDepthVertex hm1 hmn))), ?_⟩
  have huv₀ : u ≠ v₀ := fun heq ↦ hu.1 (heq ▸ val_lexDepthVertex hm1 hmn)
  rw [lexGraph_adj_iff_sds hm1 hmn]
  exact ⟨huv₀, Or.inr (Or.inr (Or.inr ⟨val_lexDepthVertex hm1 hmn, hu.2⟩))⟩

/-- `lexIndepTail n m` is a dominating set of `lexGraph n m` when `1 ≤ m ≤ n.choose 2`. -/
theorem isDominatingSet_lexIndepTail {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexGraph n m).IsDominatingSet (lexIndepTail n m : Set (Fin n)) := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hkb := sdsDepth_bounds hm1 hmn
  have hpk1 : 1 ≤ sdsLastTerm m n := (sdsLastTerm_bounds hm1 hmn).2.1
  let w₀ : Fin n := ⟨sdsDepth m n, by omega⟩
  rw [SimpleGraph.isDominatingSet_iff]
  intro u hu
  rw [Finset.mem_coe, mem_lexIndepTail, not_le] at hu
  refine ⟨w₀, Finset.mem_coe.mpr (mem_lexIndepTail.mpr le_rfl), ?_⟩
  have huw₀ : u < w₀ := Fin.lt_def.mpr hu
  rw [lexGraph_adj_iff_of_lt hm1 hmn huw₀]
  change u.val < sdsDepth m n - 1 ∨
    (u.val = sdsDepth m n - 1 ∧ sdsDepth m n < sdsDepth m n + sdsLastTerm m n)
  omega

/-- File-local helper: any independent dominating set is an inclusion-maximal independent set. -/
private lemma maximal_isIndepSet_of_isDominatingSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hind : G.IsIndepSet S) (hdom : G.IsDominatingSet S) :
    Maximal G.IsIndepSet S := by
  rw [SimpleGraph.isMaximalIndepSet_iff]
  refine ⟨hind, fun T hT hST u huT ↦ ?_⟩
  by_contra huS
  obtain ⟨v, hvS, hadj⟩ := (G.isDominatingSet_iff S).mp hdom u huS
  exact hT huT (hST hvS) (G.ne_of_adj hadj) hadj

/-- `lexIndepWithK n m` is an inclusion-maximal independent set of `lexGraph n m`
(`1 ≤ m ≤ n.choose 2`). -/
theorem maximal_isIndepSet_lexIndepWithK {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    Maximal (lexGraph n m).IsIndepSet (lexIndepWithK n m : Set (Fin n)) :=
  maximal_isIndepSet_of_isDominatingSet (isIndepSet_lexIndepWithK hm1 hmn)
    (isDominatingSet_lexIndepWithK hm1 hmn)

/-- `lexIndepTail n m` is an inclusion-maximal independent set of `lexGraph n m`
(`1 ≤ m ≤ n.choose 2`). -/
theorem maximal_isIndepSet_lexIndepTail {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    Maximal (lexGraph n m).IsIndepSet (lexIndepTail n m : Set (Fin n)) :=
  maximal_isIndepSet_of_isDominatingSet (isIndepSet_lexIndepTail hm1 hmn)
    (isDominatingSet_lexIndepTail hm1 hmn)

/-- Every independent finset `I` of `lexGraph n m` (`1 ≤ m ≤ n.choose 2`) has cardinality at most
`n - sdsDepth m n`. -/
theorem card_le_of_isIndepSet_lexGraph {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    {I : Finset (Fin n)} (hI : (lexGraph n m).IsIndepSet (I : Set (Fin n))) :
    #I ≤ n - sdsDepth m n := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hkb := sdsDepth_bounds hm1 hmn
  have hpkb := sdsLastTerm_bounds hm1 hmn
  rcases le_or_gt #I 1 with hle1 | hgt1
  · omega
  · rcases isIndepSet_subset_lexIndepWithK_or_lexIndepTail hm1 hmn hI hgt1 with hsubB | hsubC
    · have hc := (Finset.card_le_card hsubB).trans_eq (card_lexIndepWithK hm1 hmn)
      omega
    · exact (Finset.card_le_card hsubC).trans_eq (card_lexIndepTail hm1 hmn)

/-- `lexIndepTail n m` is always a maximum independent set of `lexGraph n m` when
`1 ≤ m ≤ n.choose 2`. -/
theorem isMaximumIndepSet_lexIndepTail {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexGraph n m).IsMaximumIndepSet (lexIndepTail n m) :=
  ⟨isIndepSet_lexIndepTail hm1 hmn, fun I hI ↦
    (card_le_of_isIndepSet_lexGraph (I := I) hm1 hmn hI).trans_eq
      (card_lexIndepTail hm1 hmn).symm⟩

/-- Independence number of `lexGraph n m` (`1 ≤ m ≤ n.choose 2`):
`(lexGraph n m).indepNum = n - sdsDepth m n`. -/
theorem indepNum_lexGraph {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexGraph n m).indepNum = n - sdsDepth m n :=
  ((lexGraph n m).maximumIndepSet_card_eq_indepNum (lexIndepTail n m)
    (isMaximumIndepSet_lexIndepTail hm1 hmn)).symm.trans (card_lexIndepTail hm1 hmn)

/-- Every maximum independent set `I` of `lexGraph n m` (`1 ≤ m ≤ n.choose 2`) has cardinality
`n - sdsDepth m n`. -/
theorem card_of_isMaximumIndepSet_lexGraph {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    {I : Finset (Fin n)} (hI : (lexGraph n m).IsMaximumIndepSet I) :
    #I = n - sdsDepth m n :=
  ((lexGraph n m).maximumIndepSet_card_eq_indepNum I hI).trans (indepNum_lexGraph hm1 hmn)

/-- Characterization of maximum independent sets of `lexGraph n m` (`1 ≤ m ≤ n.choose 2`) by
independence and size `n - sdsDepth m n`. -/
theorem isMaximumIndepSet_lexGraph_iff {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2)
    {I : Finset (Fin n)} :
    (lexGraph n m).IsMaximumIndepSet I ↔
      (lexGraph n m).IsIndepSet (I : Set (Fin n)) ∧ #I = n - sdsDepth m n := by
  refine ⟨fun hI ↦ ⟨hI.isIndepSet, card_of_isMaximumIndepSet_lexGraph hm1 hmn hI⟩, ?_⟩
  rintro ⟨hind, hcard⟩
  exact ⟨hind, fun J hJ ↦ (card_le_of_isIndepSet_lexGraph hm1 hmn hJ).trans_eq hcard.symm⟩

/-- When `1 < sdsLastTerm m n` (`1 ≤ m ≤ n.choose 2`), `lexIndepTail n m` is the unique maximum
independent set of `lexGraph n m`. -/
theorem isMaximumIndepSet_lexGraph_iff_of_one_lt_sdsLastTerm {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) (hpk : 1 < sdsLastTerm m n) {I : Finset (Fin n)} :
    (lexGraph n m).IsMaximumIndepSet I ↔ I = lexIndepTail n m := by
  refine ⟨fun hI ↦ ?_, fun h ↦ h ▸ isMaximumIndepSet_lexIndepTail hm1 hmn⟩
  have hcard : #I = n - sdsDepth m n := card_of_isMaximumIndepSet_lexGraph hm1 hmn hI
  have hpk_le : sdsLastTerm m n ≤ n - sdsDepth m n := (sdsLastTerm_bounds hm1 hmn).2.2
  have hgt1 : 1 < #I := by omega
  rcases isIndepSet_subset_lexIndepWithK_or_lexIndepTail hm1 hmn hI.isIndepSet hgt1 with
    hsubB | hsubC
  · exfalso
    have hc := (Finset.card_le_card hsubB).trans_eq (card_lexIndepWithK hm1 hmn)
    omega
  · exact Finset.eq_of_subset_of_card_le hsubC
      ((card_lexIndepTail hm1 hmn).trans hcard.symm).le

/-- Distinctness of `lexIndepWithK n m` and `lexIndepTail n m` whenever `1 ≤ m ≤ n.choose 2`. -/
theorem lexIndepWithK_ne_lexIndepTail {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    lexIndepWithK n m ≠ lexIndepTail n m := by
  intro heq
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  set v₀ := lexDepthVertex hm1 hmn
  have hv₀B : v₀ ∈ lexIndepWithK n m :=
    mem_lexIndepWithK.mpr (Or.inl (val_lexDepthVertex hm1 hmn))
  have hv₀C : v₀ ∈ lexIndepTail n m := heq ▸ hv₀B
  rw [mem_lexIndepTail, val_lexDepthVertex] at hv₀C
  omega

/-- Equivalence `m < n.choose 2 ↔ 2 ≤ n - lexDepth n m` when `1 ≤ m ≤ n.choose 2`. -/
theorem lt_choose_two_iff_two_le_sub_lexDepth {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    m < n.choose 2 ↔ 2 ≤ n - lexDepth n m := by
  rw [lexDepth_def]
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  constructor
  · intro hm_lt
    have hcomp : 1 ≤ complEdges n m := by
      rw [complEdges_def]
      omega
    have hdecomp := complEdges_eq_sds_decomp hm1 hmn
    have hpk1 : 1 ≤ sdsLastTerm m n := (sdsLastTerm_bounds hm1 hmn).2.1
    by_contra hlt2
    have hle1 : n - sdsDepth m n ≤ 1 := by omega
    have hch0 : (n - sdsDepth m n).choose 2 = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · simp [h0]
      · simp [h1]
    omega
  · intro h2
    rcases hmn.lt_or_eq with hlt | rfl
    · exact hlt
    · have hat := (sds_at_choose_two hn2).2.2.2.1
      omega

/-- When `sdsLastTerm m n = 1` and `2 ≤ n - sdsDepth m n` (`1 ≤ m ≤ n.choose 2`), `lexGraph n m`
has exactly two maximum independent sets, namely `lexIndepWithK n m` and `lexIndepTail n m`. -/
theorem isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) (hpk : sdsLastTerm m n = 1)
    (hnk : 2 ≤ n - sdsDepth m n) {I : Finset (Fin n)} :
    (lexGraph n m).IsMaximumIndepSet I ↔ I = lexIndepWithK n m ∨ I = lexIndepTail n m := by
  rw [isMaximumIndepSet_lexGraph_iff hm1 hmn]
  constructor
  · rintro ⟨hind, hcard⟩
    have hgt1 : 1 < #I := by omega
    rcases isIndepSet_subset_lexIndepWithK_or_lexIndepTail hm1 hmn hind hgt1 with hsubB | hsubC
    · refine Or.inl (Finset.eq_of_subset_of_card_le hsubB ?_)
      rw [card_lexIndepWithK hm1 hmn, hpk, hcard]
      omega
    · refine Or.inr (Finset.eq_of_subset_of_card_le hsubC ?_)
      rw [card_lexIndepTail hm1 hmn, hcard]
  · rintro (rfl | rfl)
    · refine ⟨isIndepSet_lexIndepWithK hm1 hmn, ?_⟩
      rw [card_lexIndepWithK hm1 hmn, hpk]
      omega
    · exact ⟨isIndepSet_lexIndepTail hm1 hmn, card_lexIndepTail hm1 hmn⟩

/-- Reformulation of `isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one` under the strict edge
bound `m < n.choose 2`. -/
theorem isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one_of_lt {n m : ℕ}
    (hm1 : 1 ≤ m) (hm_lt : m < n.choose 2) (hpk : sdsLastTerm m n = 1) {I : Finset (Fin n)} :
    (lexGraph n m).IsMaximumIndepSet I ↔ I = lexIndepWithK n m ∨ I = lexIndepTail n m :=
  isMaximumIndepSet_lexGraph_iff_of_sdsLastTerm_eq_one hm1 hm_lt.le hpk
    (by rw [← lexDepth_def]; exact (lt_choose_two_iff_two_le_sub_lexDepth hm1 hm_lt.le).mp hm_lt)

/-- Boundary witness at `m = n.choose 2` (`n = 3, m = 3`): `L(3, 3) = K_3` satisfies `1 ≤ 3 ≤ 3`,
`sdsDepth 3 3 = 2`, and `sdsLastTerm 3 3 = 1`, yet the singleton `{0} = lexDomApex 3 3` is a third
maximum independent set distinct from both `lexIndepWithK 3 3 = {1}` and
`lexIndepTail 3 3 = {2}`. -/
theorem exists_three_isMaximumIndepSet_lexGraph_three_three :
    sdsDepth 3 3 = 2 ∧ sdsLastTerm 3 3 = 1 ∧
      (lexGraph 3 3).IsMaximumIndepSet ({0} : Finset (Fin 3)) ∧
      ({0} : Finset (Fin 3)) ≠ lexIndepWithK 3 3 ∧
      ({0} : Finset (Fin 3)) ≠ lexIndepTail 3 3 := by
  have hat := sds_at_choose_two (n := 3) (by decide)
  have hch : (3 : ℕ).choose 2 = 3 := by decide
  rw [hch] at hat
  refine ⟨hat.2.1, hat.2.2.1, ?_, ?_, ?_⟩
  · rw [isMaximumIndepSet_lexGraph_iff (by decide) (by decide), hat.2.1]
    exact ⟨by simp [SimpleGraph.IsIndepSet], by decide⟩
  · intro heq
    have h0 : (0 : Fin 3) ∈ lexIndepWithK 3 3 := heq ▸ Finset.mem_singleton_self 0
    rw [mem_lexIndepWithK, hat.2.1, hat.2.2.1] at h0
    omega
  · intro heq
    have h0 : (0 : Fin 3) ∈ lexIndepTail 3 3 := heq ▸ Finset.mem_singleton_self 0
    rw [mem_lexIndepTail, hat.2.1] at h0
    omega

/-- Concrete witness on `L(5, 6)` (`n = 5`, `m = 6`, `sdsDepth 6 5 = 2`, `sdsLastTerm 6 5 = 2`)
confirming that the unshifted 0-indexed set `{u : Fin 5 | u.val = 1 ∨ 2 ≤ u.val}` (corresponding to
1-indexed `{k, p_k + 1, ..., n} = {2, 3, 4, 5}`) is not independent in `lexGraph 5 6` because
vertices `1` and `2` are adjacent, whereas the shifted set `lexIndepWithK 5 6 = {1, 4}`
(1-indexed `{k, k + p_k + 1, ..., n} = {2, 5}`) is an independent dominating set of size `2`. -/
theorem not_isIndepSet_printed_B_lexGraph_five_six :
    let B_unshifted : Finset (Fin 5) :=
      Finset.univ.filter fun u : Fin 5 ↦
        u.val = sdsDepth 6 5 - 1 ∨ sdsLastTerm 6 5 ≤ u.val
    sdsDepth 6 5 = 2 ∧ sdsLastTerm 6 5 = 2 ∧
      ¬ (lexGraph 5 6).IsIndepSet (B_unshifted : Set (Fin 5)) ∧
      (lexGraph 5 6).IsIndepSet (lexIndepWithK 5 6 : Set (Fin 5)) ∧
      (lexGraph 5 6).IsDominatingSet (lexIndepWithK 5 6 : Set (Fin 5)) ∧
      #(lexIndepWithK 5 6) = 5 - sdsDepth 6 5 - sdsLastTerm 6 5 + 1 := by
  intro B_unshifted
  have hb := benchmark_5_6
  refine ⟨hb.1, hb.2.1, ?_, isIndepSet_lexIndepWithK (by decide) (by decide),
    isDominatingSet_lexIndepWithK (by decide) (by decide),
    card_lexIndepWithK (by decide) (by decide)⟩
  intro hind
  have h1 : (1 : Fin 5) ∈ B_unshifted := by
    simp [B_unshifted, hb.1]
  have h2 : (2 : Fin 5) ∈ B_unshifted := by
    simp [B_unshifted, hb.2.1]
  have hadj : (lexGraph 5 6).Adj 1 2 := by
    rw [lexGraph_five_six_adj_of_lt (by decide)]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  exact hind h1 h2 (by decide) hadj

/-! ### 5. Exact enumeration of `r`-independent sets in `L(n, m)` -/

/-- At `m = 0`, `lexGraph n 0` is edgeless, so every `r`-subset of `Fin n` is independent. -/
theorem card_indepSetFinset_lexGraph_zero_edges (n r : ℕ) :
    #((lexGraph n 0).indepSetFinset r) = n.choose r := by
  have heq : (lexGraph n 0).indepSetFinset r = (Finset.univ : Finset (Fin n)).powersetCard r := by
    ext I
    simp [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff, SimpleGraph.IsIndepSet,
      Set.Pairwise]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Every `lexGraph n m` has exactly `1` independent set of size `0` (namely `∅`). -/
@[simp]
theorem card_indepSetFinset_lexGraph_zero (n m : ℕ) :
    #((lexGraph n m).indepSetFinset 0) = 1 := by
  rw [← SimpleGraph.indepSetCount_eq_card_indepSetFinset, SimpleGraph.indepSetCount_zero]

/-- Every `lexGraph n m` has exactly `n` independent sets of size `1` (the `n` singletons). -/
@[simp]
theorem card_indepSetFinset_lexGraph_one (n m : ℕ) :
    #((lexGraph n m).indepSetFinset 1) = n := by
  have heq : (lexGraph n m).indepSetFinset 1 =
      (Finset.univ : Finset (Fin n)).image singleton := by
    ext I
    simp only [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hcard⟩
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨by simp [SimpleGraph.IsIndepSet], Finset.card_singleton u⟩
  rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ, Fintype.card_fin]

/-- Type-1 `r`-independent sets of `lexGraph n m` (`1 ≤ m ≤ n.choose 2`, `1 ≤ r`): the number of
`r`-element independent sets containing `lexDepthVertex hm1 hmn` equals
`(n - sdsDepth m n - sdsLastTerm m n).choose (r - 1)`. -/
theorem card_indepSetFinset_lexGraph_mem_depthVertex {n m r : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) (hr : 1 ≤ r) :
    #{I ∈ (lexGraph n m).indepSetFinset r | lexDepthVertex hm1 hmn ∈ I} =
      (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) := by
  rcases sds_param_bounds hm1 hmn with ⟨hk1, hpk1, hkpk_le⟩
  set k := sdsDepth m n
  set pk := sdsLastTerm m n
  set v₀ := lexDepthVertex hm1 hmn
  have hv₀_val : v₀.val = k - 1 := rfl
  set U := (Finset.finInitialSegment n (k + pk))ᶜ
  have hv₀_notMem_U : v₀ ∉ U := by
    simp only [U, Finset.mem_compl, Finset.mem_finInitialSegment, hv₀_val, not_not]
    omega
  have heq :
      {I ∈ (lexGraph n m).indepSetFinset r | v₀ ∈ I} =
        (U.powersetCard (r - 1)).image (insert v₀) := by
    ext I
    simp only [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff,
      Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hind, hcard⟩, hv₀I⟩
      refine ⟨I.erase v₀, ⟨fun u hu ↦ ?_, ?_⟩, Finset.insert_erase hv₀I⟩
      · obtain ⟨huv₀, huI⟩ := Finset.mem_erase.mp hu
        simp only [U, Finset.mem_compl, Finset.mem_finInitialSegment, not_lt]
        have hnot_adj : ¬ (lexGraph n m).Adj v₀ u := hind hv₀I huI (Ne.symm huv₀)
        rw [lexGraph_adj_iff_sds hm1 hmn, val_lexDepthVertex] at hnot_adj
        have hne_val : u.val ≠ k - 1 :=
          fun heq ↦ huv₀ (Fin.ext (heq.trans (val_lexDepthVertex hm1 hmn).symm))
        omega
      · rw [Finset.card_erase_of_mem hv₀I, hcard]
    · rintro ⟨S, ⟨hSU, hScard⟩, rfl⟩
      have hv₀S : v₀ ∉ S := fun h ↦ hv₀_notMem_U (hSU h)
      have hsubB : insert v₀ S ⊆ lexIndepWithK n m := by
        intro u hu
        rw [mem_lexIndepWithK]
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact Or.inl (val_lexDepthVertex hm1 hmn)
        · have huU := hSU huS
          simp only [U, Finset.mem_compl, Finset.mem_finInitialSegment, not_lt] at huU
          exact Or.inr huU
      refine ⟨⟨(isIndepSet_lexIndepWithK hm1 hmn).mono (Finset.coe_subset.mpr hsubB), ?_⟩,
        Finset.mem_insert_self v₀ S⟩
      rw [Finset.card_insert_of_notMem hv₀S, hScard]
      omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_compl,
    Fintype.card_fin, Finset.card_finInitialSegment_of_le hkpk_le]
  · congr 1
    omega
  · intro S₁ hS₁ S₂ hS₂ hins
    have hnot₁ : v₀ ∉ S₁ := fun h ↦ hv₀_notMem_U ((Finset.mem_powersetCard.mp hS₁).1 h)
    have hnot₂ : v₀ ∉ S₂ := fun h ↦ hv₀_notMem_U ((Finset.mem_powersetCard.mp hS₂).1 h)
    rw [← Finset.erase_insert hnot₁, ← Finset.erase_insert hnot₂, hins]

/-- Type-2 `r`-independent sets of `lexGraph n m` (`1 ≤ m ≤ n.choose 2`, `2 ≤ r`): the number of
`r`-element independent sets not containing `lexDepthVertex hm1 hmn` equals
`(n - sdsDepth m n).choose r`. -/
theorem card_indepSetFinset_lexGraph_notMem_depthVertex {n m r : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) (hr : 2 ≤ r) :
    #{I ∈ (lexGraph n m).indepSetFinset r | lexDepthVertex hm1 hmn ∉ I} =
      (n - sdsDepth m n).choose r := by
  have hk1 : 1 ≤ sdsDepth m n := (sdsDepth_bounds hm1 hmn).1
  set v₀ := lexDepthVertex hm1 hmn
  have heq :
      {I ∈ (lexGraph n m).indepSetFinset r | v₀ ∉ I} =
        (lexIndepTail n m).powersetCard r := by
    ext I
    simp only [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hind, hcard⟩, hv₀I⟩
      have hdisj := disjoint_lexDomApex_of_isIndepSet_of_one_lt_card hm1 hmn hind (by omega)
      refine ⟨fun u huI ↦ mem_lexIndepTail.mpr ?_, hcard⟩
      have hu_notA : ¬ u.val < sdsDepth m n - 1 :=
        mem_lexDomApex.not.mp (Finset.disjoint_left.mp hdisj huI)
      have hne_val : u.val ≠ sdsDepth m n - 1 := fun heq ↦ by
        have huv₀ : u = v₀ := Fin.ext heq
        exact hv₀I (huv₀ ▸ huI)
      omega
    · rintro ⟨hsubC, hcard⟩
      refine ⟨⟨(isIndepSet_lexIndepTail hm1 hmn).mono (Finset.coe_subset.mpr hsubC), hcard⟩,
        fun hv₀I ↦ ?_⟩
      have hv₀C := mem_lexIndepTail.mp (hsubC hv₀I)
      rw [val_lexDepthVertex] at hv₀C
      omega
  rw [heq, Finset.card_powersetCard, card_lexIndepTail hm1 hmn]

/-- Exact number of `r`-element independent sets in `lexGraph n m` for all `2 ≤ r` and
`1 ≤ m ≤ n.choose 2`:
`#((lexGraph n m).indepSetFinset r) =`
`(n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r`. -/
theorem card_indepSetFinset_lexGraph_of_two_le {n m r : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) (hr : 2 ≤ r) :
    #((lexGraph n m).indepSetFinset r) =
      (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r := by
  rw [← Finset.card_filter_add_card_filter_not
      (fun I : Finset (Fin n) ↦ lexDepthVertex hm1 hmn ∈ I),
    card_indepSetFinset_lexGraph_mem_depthVertex hm1 hmn (by omega),
    card_indepSetFinset_lexGraph_notMem_depthVertex hm1 hmn hr]

/-- Exact number of `r`-element independent sets (`2 < r`) in `lexGraph n m`
(`1 ≤ m ≤ n.choose 2`):
`#((lexGraph n m).indepSetFinset r) =`
`(n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r`. -/
theorem card_indepSetFinset_lexGraph {n m r : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) (hr : 2 < r) :
    #((lexGraph n m).indepSetFinset r) =
      (n - sdsDepth m n - sdsLastTerm m n).choose (r - 1) + (n - sdsDepth m n).choose r :=
  card_indepSetFinset_lexGraph_of_two_le hm1 hmn hr.le

/-- Concrete `r = 1` witness on `L(5, 6)` showing why `2 ≤ r` is sharp for the two-binomial
formula: `L(5, 6)` has `5` independent sets of size `1`, whereas
`(5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose 0 + (5 - sdsDepth 6 5).choose 1 = 4`. -/
theorem card_indepSetFinset_lexGraph_five_six_one :
    #((lexGraph 5 6).indepSetFinset 1) = 5 ∧
      (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) +
        (5 - sdsDepth 6 5).choose 1 = 4 ∧
      (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) +
        (5 - sdsDepth 6 5).choose 1 < #((lexGraph 5 6).indepSetFinset 1) := by
  have hb := benchmark_5_6
  have hc1 : #((lexGraph 5 6).indepSetFinset 1) = 5 := card_indepSetFinset_lexGraph_one 5 6
  have hrhs :
      (5 - sdsDepth 6 5 - sdsLastTerm 6 5).choose (1 - 1) +
        (5 - sdsDepth 6 5).choose 1 = 4 := by
    rw [hb.1, hb.2.1]
    decide
  exact ⟨hc1, hrhs, by omega⟩

/-- Closed-form Merrifield–Simmons index (total number of independent sets) of `lexGraph n m`
when `1 ≤ m ≤ n.choose 2`:
`(lexGraph n m).merrifieldSimmonsIndex =`
`2 ^ (n - sdsDepth m n) + 2 ^ (n - sdsDepth m n - sdsLastTerm m n) + sdsDepth m n - 1`. -/
theorem merrifieldSimmonsIndex_lexGraph {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n.choose 2) :
    (lexGraph n m).merrifieldSimmonsIndex =
      2 ^ (n - sdsDepth m n) + 2 ^ (n - sdsDepth m n - sdsLastTerm m n) +
        sdsDepth m n - 1 := by
  have hn2 : 2 ≤ n := two_le_of_one_le_le_choose_two hm1 hmn
  have hkb := sdsDepth_bounds hm1 hmn
  have hpkb := sdsLastTerm_bounds hm1 hmn
  set k := sdsDepth m n
  set pk := sdsLastTerm m n
  set a := n - k - pk
  set b := n - k
  rw [SimpleGraph.merrifieldSimmonsIndex_eq_sum_indepSetCount, Fintype.card_fin]
  have hsum_eq :
      ∑ r ∈ Finset.range (n + 1), (lexGraph n m).indepSetCount r =
        (∑ i ∈ Finset.range (n - 1), #((lexGraph n m).indepSetFinset (i + 2))) + n + 1 := by
    have hn_eq : n + 1 = (n - 1) + 1 + 1 := by omega
    rw [hn_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    simp_rw [SimpleGraph.indepSetCount_eq_card_indepSetFinset]
    rw [card_indepSetFinset_lexGraph_zero, card_indepSetFinset_lexGraph_one]
  rw [hsum_eq]
  have hterm :
      ∑ i ∈ Finset.range (n - 1), #((lexGraph n m).indepSetFinset (i + 2)) =
        (∑ i ∈ Finset.range (n - 1), a.choose (i + 1)) +
          ∑ i ∈ Finset.range (n - 1), b.choose (i + 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact card_indepSetFinset_lexGraph_of_two_le hm1 hmn (Nat.le_add_left 2 i)
  have ha_sum : (∑ i ∈ Finset.range (n - 1), a.choose (i + 1)) + 1 = 2 ^ a := by
    have h1 : (∑ i ∈ Finset.range (n - 1), a.choose (i + 1)) + a.choose 0 =
        ∑ r ∈ Finset.range n, a.choose r := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn1, Finset.sum_range_succ']
    rw [Nat.choose_zero_right] at h1
    rw [h1, ← Nat.sum_range_choose a]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ n)) fun r _ hnot ↦ ?_
    exact Nat.choose_eq_zero_of_lt (by simp at hnot; omega)
  have hb_sum : (∑ i ∈ Finset.range (n - 1), b.choose (i + 2)) + b + 1 = 2 ^ b := by
    have h1 : (∑ i ∈ Finset.range (n - 1), b.choose (i + 2)) + b.choose 1 + b.choose 0 =
        ∑ r ∈ Finset.range (n + 1), b.choose r := by
      have hn_eq : n + 1 = (n - 1) + 1 + 1 := by omega
      conv_rhs => rw [hn_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    rw [Nat.choose_one_right, Nat.choose_zero_right] at h1
    rw [h1, ← Nat.sum_range_choose b]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : b + 1 ≤ n + 1)) fun r _ hnot ↦ ?_
    exact Nat.choose_eq_zero_of_lt (by simp at hnot; omega)
  rw [hterm]
  have hbk : b + k = n := by omega
  omega

end Papers.arxiv_2106_15668

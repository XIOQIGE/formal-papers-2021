module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Finn Stutzenstein, "Spanner
   Approximations in Practice", arXiv:2107.02018, https://arxiv.org/abs/2107.02018. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02018.BBMRY
public import Papers.arxiv_2107_02018.ConnectivityBounds
public import Papers.arxiv_2107_02018.Defs
public import Papers.arxiv_2107_02018.ElkinNeiman
public import Papers.arxiv_2107_02018.GreedyAndKP

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

This module supplies unconditional, non-degenerate joint-hypothesis witnesses for the main
definitions and headline theorems across `Defs`, `ConnectivityBounds`, `GreedyAndKP`, `BBMRY`,
and `ElkinNeiman`:

## Main results

* `exists_nontrivial_weighted_spanner_witness`: non-uniform positive-weighted `K₄` on `Fin 4`
  whose proper subgraph `pathGraph 4` has sparseness `1 / 2`, lightness `1`, is both a sparsest
  and lightest `2`-spanner, and is strictly not a `1`-spanner.
* `exists_nontrivial_kp_shrinking_witness`: `4`-vertex diamond graph (`5` edges, two triangles)
  demonstrating `KP` star addition + on-the-fly removal of covered edges yielding a proper
  `3`-edge `2`-spanner.
* `exists_nontrivial_bbmry_antispanner_witness`: asymmetric positive-weighted `4`-vertex digraph
  where `A = E^{0,3} \ R` is a non-minimal antispanner disjoint from `R` and greedy minimization
  strictly shrinks `A` to a minimal antispanner `A' < A`.
* `exists_nontrivial_en_spanner_witness`: `4`-cycle `C₄` with non-constant radii
  `r = (7/4, 1/4, 1/4, 0)` where `enSpanner C₄ r 2 firstStep` strictly drops edge `s(2, 3)` and
  outputs a proper `3`-edge `3`-spanner of `C₄`.
-/

public section

namespace Papers.arxiv_2107_02018

open SimpleGraph

/-! ### Weighted spanner, sparseness, lightness, and sharpness witness -/

/-- Non-degenerate weighted spanner witness on `K₄` (`Fin 4`) with non-uniform positive weights
(`1` along `0 - 1 - 2 - 3` and `2` on chord edges): `pathGraph 4` is a proper subgraph with
size `3 < 6`, sparseness `1 / 2`, `mstWeight = 3`, lightness `1`, is both a sparsest and a
lightest `2`-spanner, and fails to be a `1`-spanner. -/
theorem exists_nontrivial_weighted_spanner_witness :
    ∃ (G H : SimpleGraph (Fin 4)) (w : Sym2 (Fin 4) → ℝ),
      G.Connected ∧
      (∀ a b : Fin 4, G.Adj a b → 0 < w s(a, b)) ∧
      w s(0, 1) ≠ w s(0, 3) ∧
      H < G ∧
      spannerSize H = 3 ∧
      spannerSize G = 6 ∧
      spannerSparseness G H = 1 / 2 ∧
      mstWeight G w = 3 ∧
      spannerLightness G H w = 1 ∧
      IsSparsestSpanner G w 2 H ∧
      IsLightestSpanner G w 2 H ∧
      ¬ IsWeightedMultSpanner G w 1 H := by
  classical
  let G : SimpleGraph (Fin 4) := ⊤
  let H : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
  let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e ∈ H.edgeSet then 1 else 2
  have h01 : H.Adj 0 1 := by simp [H, SimpleGraph.pathGraph_adj]
  have h12 : H.Adj 1 2 := by simp [H, SimpleGraph.pathGraph_adj]
  have h23 : H.Adj 2 3 := by simp [H, SimpleGraph.pathGraph_adj]
  have hn03 : ¬ H.Adj 0 3 := by simp [H, SimpleGraph.pathGraph_adj]
  have hGconn : G.Connected := SimpleGraph.connected_top
  have hHtree : H.IsTree := SimpleGraph.isTree_pathGraph_add_one 3
  have hw_pos : ∀ a b : Fin 4, G.Adj a b → 0 < w s(a, b) := fun a b _ ↦ by
    dsimp only [w]; split_ifs <;> norm_num
  have hw_nn : ∀ ⦃a b : Fin 4⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ (hw_pos a b h).le
  have hwH_nn : ∀ ⦃a b : Fin 4⦄, H.Adj a b → 0 ≤ w s(a, b) := fun a b h ↦ hw_nn h.ne
  have hw_ge1 : ∀ e : Sym2 (Fin 4), 1 ≤ w e := fun e ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hH_edges : H.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [H, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.pathGraph_adj, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> decide
  have hH_size : spannerSize H = 3 := by
    rw [spannerSize_eq_card_edgeFinset, hH_edges]
    decide
  have hG_size : spannerSize G = 6 := by
    rw [spannerSize_eq_card_edgeFinset]
    have hcard : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
    exact hcard
  have hH_wt_eq : H.edgeWeightSum w = 3 := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hsum : ∑ e ∈ H.edgeFinset, w e = ∑ _e ∈ H.edgeFinset, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hmem : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      simp [w, hmem]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← spannerSize_eq_card_edgeFinset, hH_size]
    norm_num
  have hH_mst : G.IsMST w H := by
    refine ⟨⟨le_top, hHtree⟩, fun T hT ↦ ?_⟩
    rw [hH_wt_eq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hTcard : T.edgeFinset.card = 3 := by
      have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp hT.2).2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      have h2 : Fintype.card T.edgeSet = T.edgeFinset.card := by
        rw [← Set.toFinset_card]
        rfl
      omega
    have hsum1 : (3 : ℝ) = ∑ _e ∈ T.edgeFinset, (1 : ℝ) := by
      rw [Finset.sum_const, hTcard, nsmul_eq_mul, mul_one]
      norm_num
    rw [hsum1]
    exact Finset.sum_le_sum fun e _ ↦ hw_ge1 e
  have hmst_eq : mstWeight G w = 3 := (mstWeight_eq_of_isMST hH_mst).trans hH_wt_eq
  have hH_walkLen : ∀ {a b : Fin 4} (p : H.Walk a b), H.walkLength w p = (p.length : ℝ) := by
    intro a b p
    induction p with
    | nil => simp
    | cons hadj q ih =>
      have hmem : s(_, _) ∈ H.edgeSet := H.mem_edgeSet.mpr hadj
      simp [w, hmem, ih, add_comm]
  have hH_span2 : IsWeightedMultSpanner G w 2 H := by
    refine isWeightedMultSpanner_of_forall_adj hw_nn le_top fun u v _ ↦ ?_
    refine ⟨hHtree.1 u v, ?_⟩
    by_cases hadjH : H.Adj u v
    · have h1 := H.vertexDist_adj_le hwH_nn hadjH
      have hnn := hwH_nn hadjH
      linarith
    · obtain ⟨q⟩ := hHtree.1 u v
      have hlt4 : q.bypass.length < 4 := by
        simpa using q.bypass_isPath.length_lt
      have hle3 : H.vertexDist w u v ≤ 3 :=
        ((H.vertexDist_le hwH_nn q.bypass).trans_eq (hH_walkLen q.bypass)).trans
          (by exact_mod_cast Nat.le_of_lt_succ hlt4)
      have hw2 : w s(u, v) = 2 := by
        have hnot : s(u, v) ∉ H.edgeSet := hadjH
        simp [w, hnot]
      linarith
  have hG_ne : G.edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hH_sparsest : IsSparsestSpanner G w 2 H := by
    refine isSparsestSpanner_iff.mpr ⟨hH_span2, fun H' hH' ↦ ?_⟩
    rw [spannerSparseness_le_iff hG_ne, hH_size]
    simpa using card_sub_one_le_spannerSize_of_connected hGconn hH'
  have hH_lightest : IsLightestSpanner G w 2 H := by
    refine isLightestSpanner_iff.mpr ⟨hH_span2, fun H' hH' ↦ ?_⟩
    rw [spannerLightness_le_iff (by rw [hmst_eq]; norm_num), hH_wt_eq, ← hmst_eq]
    exact (one_le_spannerLightness_of_connected hGconn (fun a b h ↦ hw_pos a b h)
      (by decide) hH').1
  have hnot1 : ¬ IsWeightedMultSpanner G w 1 H := by
    intro h1
    have hdG : G.vertexDist w 0 3 ≤ 2 := by
      have h03 : G.Adj 0 3 := by decide
      have hw2 : w s(0, 3) = 2 := by
        have hnot : s((0 : Fin 4), 3) ∉ H.edgeSet := hn03
        simp [w, hnot]
      exact (G.vertexDist_adj_le hw_nn h03).trans_eq hw2
    have hstep_lb : ∀ {a b : Fin 4} (p : H.Walk a b),
        (b.val : ℝ) - (a.val : ℝ) ≤ H.walkLength w p := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y _ hxy q ih =>
        have hxy' : x.val + 1 = y.val ∨ y.val + 1 = x.val :=
          SimpleGraph.pathGraph_adj.mp hxy
        have hmem : s(x, y) ∈ H.edgeSet := H.mem_edgeSet.mpr hxy
        have hwx : w s(x, y) = 1 := by simp [w, hmem]
        have hdiff : (y.val : ℝ) - (x.val : ℝ) ≤ 1 := by
          rcases hxy' with h | h
          · have hcast : (x.val : ℝ) + 1 = (y.val : ℝ) := by exact_mod_cast h
            linarith
          · have hcast : (y.val : ℝ) + 1 = (x.val : ℝ) := by exact_mod_cast h
            linarith
        rw [SimpleGraph.walkLength_cons, hwx]
        linarith
    obtain ⟨p, -, hp⟩ := H.exists_isPath_walkLength_eq_vertexDist hwH_nn (hHtree.1 0 3)
    have hdH : 3 ≤ H.vertexDist w 0 3 := by
      rw [← hp]
      have := hstep_lb p
      norm_num at this
      exact this
    have hle := h1.dist_le (hGconn 0 3)
    linarith
  refine ⟨G, H, w, hGconn, hw_pos, ?_, ?_, hH_size, hG_size, ?_, hmst_eq, ?_,
    hH_sparsest, hH_lightest, hnot1⟩
  · have hmem01 : s((0 : Fin 4), 1) ∈ H.edgeSet := h01
    have hnot03 : s((0 : Fin 4), 3) ∉ H.edgeSet := hn03
    simp [w, hmem01, hnot03]
  · refine lt_of_le_of_ne le_top fun heq ↦ ?_
    exact hn03 (heq ▸ (by decide : G.Adj 0 3))
  · rw [spannerSparseness_eq_div, hH_size, hG_size]; norm_num
  · rw [spannerLightness_eq_div, hH_wt_eq, hmst_eq]; norm_num

/-! ### `KP` triangle-covering and graph-shrinking witness on the diamond graph -/

/-- Non-degenerate `KP` shrinking witness on the `4`-vertex diamond graph (`5` edges, two
triangles sharing edge `s(1, 2)`): one star step centered at `w = 1` with `U = {0, 2, 3}` covers
both chord edges `s(0, 2)` and `s(2, 3)`, empties `Hu`, and yields a proper `3`-edge
`2`-spanner. -/
theorem exists_nontrivial_kp_shrinking_witness :
    ∃ (G Hs Hu : SimpleGraph (Fin 4)),
      G ≠ ⊤ ∧
      KPInvariant G Hs Hu ∧
      Hu = ⊥ ∧
      Hs < G ∧
      spannerSize G = 5 ∧
      spannerSize Hs = 3 ∧
      IsCoveredEdge G Hs 0 2 ∧
      IsCoveredEdge G Hs 2 3 ∧
      IsUnweightedMultSpanner G 2 (Hs ⊔ Hu) := by
  classical
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(1, 3), s(0, 2)}
  let U : Set (Fin 4) := {0, 2, 3}
  have hU : U ⊆ G.neighborSet 1 := by
    intro u hu
    rcases hu with rfl | rfl | rfl <;> simp [G]
  let Hs : SimpleGraph (Fin 4) := ⊥ ⊔ starGraph 1 U
  let Hu : SimpleGraph (Fin 4) := G \ (starGraph 1 U ⊔ inducedEdgeSubgraph G U)
  have hInv : KPInvariant G Hs Hu := kpInvariant_step (kpInvariant_init G) hU
  have hHu_bot : Hu = ⊥ := by
    ext x y
    simp only [Hu, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hGxy, hnot⟩
    apply hnot
    rw [SimpleGraph.sup_adj, starGraph_adj, inducedEdgeSubgraph_adj]
    simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff] at hGxy
    rcases hGxy.1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨rfl, Or.inl rfl, by decide⟩)
    · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl, by decide⟩)
    · exact Or.inl (Or.inl ⟨rfl, Or.inr (Or.inl rfl), by decide⟩)
    · exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl rfl), by decide⟩)
    · exact Or.inr ⟨by simp [G], Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨by simp [G], Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
    · exact Or.inl (Or.inl ⟨rfl, Or.inr (Or.inr rfl), by decide⟩)
    · exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr rfl), by decide⟩)
    · exact Or.inr ⟨by simp [G], Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨by simp [G], Or.inr (Or.inl rfl), Or.inl rfl⟩
  have hG_edges : G.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(1, 3), s(0, 2)} := by
    ext e
    simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨by simp, by decide⟩
  have hHs_edges : Hs.edgeFinset = {s(0, 1), s(1, 2), s(1, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Hs, bot_sup_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        starGraph_adj, U, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> decide
  have hG_size : spannerSize G = 5 := by rw [spannerSize_eq_card_edgeFinset, hG_edges]; decide
  have hHs_size : spannerSize Hs = 3 := by rw [spannerSize_eq_card_edgeFinset, hHs_edges]; decide
  have hcov02 : IsCoveredEdge G Hs 0 2 := by
    refine isCoveredEdge_iff.mpr ⟨by simp [G], ?_, 1, by simp [G], by simp [G], ?_, ?_⟩
    · simp only [Hs, bot_sup_eq, starGraph_adj]; decide
    · simp only [Hs, bot_sup_eq, starGraph_adj, U, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · simp only [Hs, bot_sup_eq, starGraph_adj, U, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
  have hcov23 : IsCoveredEdge G Hs 2 3 := by
    refine isCoveredEdge_iff.mpr ⟨by simp [G], ?_, 1, by simp [G], by simp [G], ?_, ?_⟩
    · simp only [Hs, bot_sup_eq, starGraph_adj]; decide
    · simp only [Hs, bot_sup_eq, starGraph_adj, U, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · simp only [Hs, bot_sup_eq, starGraph_adj, U, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
  refine ⟨G, Hs, Hu, ?_, hInv, hHu_bot, ?_, hG_size, hHs_size, hcov02, hcov23,
    isUnweightedMultSpanner_two_of_kpInvariant hInv⟩
  · intro htop
    have hn03 : ¬ G.Adj 0 3 := by simp [G]
    exact hn03 (htop ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3))
  · refine lt_of_le_of_ne hInv.hs_le fun heq ↦ ?_
    have h02 := isCoveredEdge_iff.mp hcov02
    exact h02.2.1 (heq ▸ h02.1)

/-! ### `BBMRY` antispanner construction and strict greedy minimization witness -/

/-- Non-degenerate `BBMRY` witness on an asymmetric positive-weighted `4`-vertex digraph `D`
(`0 → 1` wt `1`, `1 → 3` wt `1`, `0 → 2` wt `2`, `2 → 3` wt `1`, `0 → 3` wt `4`, `α = 2`):
for unsettled arc `(0, 3)` under `R = singleArc 0 1`, `A = E^{0,3} \ R` is a non-minimal
antispanner disjoint from `R`, and `greedyMinimizeList` strictly shrinks `A` to a minimal
antispanner `A' < A` still disjoint from `R`. -/
theorem exists_nontrivial_bbmry_antispanner_witness :
    ∃ (D R A A' : Digraph (Fin 4)) (w : Fin 4 → Fin 4 → ℝ),
      (∀ a b, D.Adj a b → 0 < w a b) ∧
      D.Adj 0 3 ∧
      R ≤ D ∧
      ¬ Settles D w 2 R 0 3 ∧
      A = localArcs D w 2 0 3 \ R ∧
      IsAntispanner D w 2 0 3 A ∧
      R ⊓ A = ⊥ ∧
      ¬ IsMinimalAntispanner D w 2 0 3 A ∧
      A' < A ∧
      IsMinimalAntispanner D w 2 0 3 A' ∧
      R ⊓ A' = ⊥ := by
  let D : Digraph (Fin 4) :=
    { Adj := fun a b ↦
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
        (a = 0 ∧ b = 3) }
  let w : Fin 4 → Fin 4 → ℝ := fun a b ↦
    if a = 0 ∧ b = 2 then 2 else if a = 0 ∧ b = 3 then 4 else 1
  let R : Digraph (Fin 4) := singleArc 0 1
  have hw_pos : ∀ a b, D.Adj a b → 0 < w a b := fun a b _ ↦ by
    dsimp only [w]; split_ifs <;> norm_num
  have hw_nn : ∀ ⦃a b⦄, D.Adj a b → 0 ≤ w a b := fun a b h ↦ (hw_pos a b h).le
  have h01 : D.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h13 : D.Adj 1 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : D.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : D.Adj 2 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h03 : D.Adj 0 3 := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hRD : R ≤ D := by
    intro a b hab
    obtain ⟨rfl, rfl⟩ := singleArc_adj.mp hab
    exact h01
  have hnot_settle : ¬ Settles D w 2 R 0 3 := by
    intro hset
    obtain ⟨p⟩ := digraphReachable_iff_nonempty_arrowWalk.mp (settles_iff.mp hset).2.1
    cases p with
    | @cons _ _ _ e =>
      have : (3 : Fin 4) = 1 := (singleArc_adj.mp e.down).2
      exact absurd this (by decide)
  have hd03_ge : 2 ≤ digraphDist D w 0 3 := by
    obtain ⟨p, -, hp⟩ := exists_isPath_digraphWalkWeight_eq_digraphDist hw_nn
      (digraphReachable_of_adj h03)
    rw [← hp]
    cases p with
    | @cons b _ q e =>
      rcases e.down with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd h (by decide)
      · cases q with
        | @cons a _ q' e' =>
          rw [digraphWalkWeight_cons, digraphWalkWeight_cons]
          have hnn := digraphWalkWeight_nonneg hw_nn q'
          have h1 : 1 ≤ w a 1 := by dsimp only [w]; split_ifs <;> norm_num
          have h2 : 1 ≤ w 1 3 := by dsimp only [w]; split_ifs <;> norm_num
          linarith
      · exact absurd h (by decide)
      · cases q with
        | @cons a _ q' e' =>
          rw [digraphWalkWeight_cons, digraphWalkWeight_cons]
          have hnn := digraphWalkWeight_nonneg hw_nn q'
          have h1 : 1 ≤ w a 2 := by dsimp only [w]; split_ifs <;> norm_num
          have h2 : 1 ≤ w 2 3 := by dsimp only [w]; split_ifs <;> norm_num
          linarith
      · rw [digraphWalkWeight_cons]
        have hnn := digraphWalkWeight_nonneg hw_nn q
        have h4 : w 0 3 = 4 := by simp [w]
        linarith
  let A : Digraph (Fin 4) := localArcs D w 2 0 3 \ R
  obtain ⟨hA_anti, hRA⟩ := isAntispanner_localArcs_sdiff (α := 2) (s := 0) (t := 3)
    hw_nn hRD hnot_settle
  have h02_mem_A : A.Adj 0 2 := by
    refine ⟨?_, fun h ↦ absurd (singleArc_adj.mp h).2 (by decide)⟩
    let p : TauCeti.ArrowWalk D.AdjHom 0 3 :=
      ((TauCeti.ArrowWalk.nil 0).cons (PLift.up h02)).cons (PLift.up h23)
    refine localArcs_adj_of_walk p h02 ?_ ?_
    · simp [p, TauCeti.ArrowWalk.arrows_cons]
    · have hwt : digraphWalkWeight w p = 3 := by
        simp only [p, digraphWalkWeight_cons, digraphWalkWeight_nil, w]; norm_num
      linarith
  have h23_mem_A : A.Adj 2 3 := by
    refine ⟨?_, fun h ↦ absurd (singleArc_adj.mp h).1 (by decide)⟩
    let p : TauCeti.ArrowWalk D.AdjHom 0 3 :=
      ((TauCeti.ArrowWalk.nil 0).cons (PLift.up h02)).cons (PLift.up h23)
    refine localArcs_adj_of_walk p h23 ?_ ?_
    · simp [p, TauCeti.ArrowWalk.arrows_cons]
    · have hwt : digraphWalkWeight w p = 3 := by
        simp only [p, digraphWalkWeight_cons, digraphWalkWeight_nil, w]; norm_num
      linarith
  have h13_mem_A : A.Adj 1 3 := by
    refine ⟨?_, fun h ↦ absurd (singleArc_adj.mp h).1 (by decide)⟩
    let p : TauCeti.ArrowWalk D.AdjHom 0 3 :=
      ((TauCeti.ArrowWalk.nil 0).cons (PLift.up h01)).cons (PLift.up h13)
    refine localArcs_adj_of_walk p h13 ?_ ?_
    · simp [p, TauCeti.ArrowWalk.arrows_cons]
    · have hwt : digraphWalkWeight w p = 2 := by
        simp only [p, digraphWalkWeight_cons, digraphWalkWeight_nil, w]; norm_num
      linarith
  have h03_mem_A : A.Adj 0 3 := by
    refine ⟨?_, fun h ↦ absurd (singleArc_adj.mp h).2 (by decide)⟩
    let p : TauCeti.ArrowWalk D.AdjHom 0 3 := (TauCeti.ArrowWalk.nil 0).cons (PLift.up h03)
    refine localArcs_adj_of_walk p h03 ?_ ?_
    · simp [p, TauCeti.ArrowWalk.arrows_cons]
    · have hwt : digraphWalkWeight w p = 4 := by
        simp only [p, digraphWalkWeight_cons, digraphWalkWeight_nil, w]; norm_num
      linarith
  have hA_drop02 : IsAntispanner D w 2 0 3 (A \ singleArc 0 2) := by
    refine isAntispanner_iff.mpr ⟨sdiff_le.trans (isAntispanner_iff.mp hA_anti).1, fun hset ↦ ?_⟩
    obtain ⟨p⟩ := digraphReachable_iff_nonempty_arrowWalk.mp (settles_iff.mp hset).2.1
    cases p with
    | @cons b _ _ e =>
      have hb_adj : D.Adj b 3 := e.down.1
      have hnot_in : ¬ (A \ singleArc 0 2).Adj b 3 := e.down.2
      rcases hb_adj with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd h (by decide)
      · exact hnot_in ⟨h13_mem_A, fun h ↦ absurd (singleArc_adj.mp h).1 (by decide)⟩
      · exact absurd h (by decide)
      · exact hnot_in ⟨h23_mem_A, fun h ↦ absurd (singleArc_adj.mp h).1 (by decide)⟩
      · exact hnot_in ⟨h03_mem_A, fun h ↦ absurd (singleArc_adj.mp h).2 (by decide)⟩
  have hA_not_min : ¬ IsMinimalAntispanner D w 2 0 3 A := by
    intro hmin
    exact ((isMinimalAntispanner_iff_forall_erase hw_nn).mp hmin).2 0 2 h02_mem_A hA_drop02
  let allArcs : List (Fin 4 × Fin 4) := [(0, 1), (1, 3), (0, 2), (2, 3), (0, 3)]
  have harcs : ∀ u v : Fin 4, A.Adj u v → (u, v) ∈ allArcs := by
    intro u v huv
    rcases (isAntispanner_iff.mp hA_anti).1 huv with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [allArcs]
  let A' : Digraph (Fin 4) := greedyMinimizeList D w 2 0 3 allArcs A
  obtain ⟨hA'le, hA'min⟩ := isMinimalAntispanner_greedyMinimize hw_nn hA_anti harcs
  have hA'lt : A' < A := lt_of_le_of_ne hA'le fun heq ↦ hA_not_min (heq ▸ hA'min)
  have hRA' : R ⊓ A' = ⊥ :=
    le_antisymm (le_trans (inf_le_inf_left R hA'le) hRA.le) bot_le
  exact ⟨D, R, A, A', w, hw_pos, h03, hRD, hnot_settle, rfl, hA_anti, hRA, hA_not_min,
    hA'lt, hA'min, hRA'⟩

/-! ### `EN` strict-sparsification witness on the `4`-cycle `C₄` -/

/-- Non-degenerate `EN` witness on the `4`-cycle `C₄` (`0 - 1 - 2 - 3 - 0`) with `k = 2`
(`α = 3`) and non-constant radii `r = (7/4, 1/4, 1/4, 0)` satisfying `0 ≤ r u < 2`:
`enSpanner C₄ r 2 firstStep` strictly drops edge `s(2, 3)` and produces a proper `3`-edge
`3`-spanner of `C₄`. -/
theorem exists_nontrivial_en_spanner_witness :
    ∃ (G : SimpleGraph (Fin 4)) (r : Fin 4 → ℝ) (firstStep : Fin 4 → Fin 4 → Fin 4),
      G.Connected ∧
      (∀ u : Fin 4, 0 ≤ r u ∧ r u < 2) ∧
      IsShortestPathFirstStep G firstStep ∧
      enSpanner G r 2 firstStep < G ∧
      spannerSize (enSpanner G r 2 firstStep) = 3 ∧
      spannerSize G = 4 ∧
      IsUnweightedMultSpanner G 3 (enSpanner G r 2 firstStep) := by
  classical
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  let r : Fin 4 → ℝ := fun v ↦
    if v = 0 then (7 / 4 : ℝ) else if v = 3 then 0 else (1 / 4 : ℝ)
  let firstStep : Fin 4 → Fin 4 → Fin 4 := fun x u ↦
    match x.val, u.val with
    | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 3
    | 1, 0 => 0 | 1, 2 => 2 | 1, 3 => 0
    | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 3
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 2
    | _, _ => x
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  have h23 : G.Adj 2 3 := by simp [G]
  have h30 : G.Adj 3 0 := by simp [G]
  have hn02 : ¬ G.Adj 0 2 := by simp [G]
  have hn13 : ¬ G.Adj 1 3 := by simp [G]
  have hconn : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h30.symm.reachable
    · exact h01.symm.reachable
    · exact .rfl
    · exact h12.reachable
    · exact h12.reachable.trans h23.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact .rfl
    · exact h23.reachable
    · exact h30.reachable
    · exact h30.reachable.trans h01.reachable
    · exact h23.symm.reachable
    · exact .rfl
  have hd01 : G.dist 0 1 = 1 := G.dist_eq_one_iff_adj.mpr h01
  have hd12 : G.dist 1 2 = 1 := G.dist_eq_one_iff_adj.mpr h12
  have hd23 : G.dist 2 3 = 1 := G.dist_eq_one_iff_adj.mpr h23
  have hd30 : G.dist 3 0 = 1 := G.dist_eq_one_iff_adj.mpr h30
  have hd10 : G.dist 1 0 = 1 := by rw [G.dist_comm, hd01]
  have hd21 : G.dist 2 1 = 1 := by rw [G.dist_comm, hd12]
  have hd32 : G.dist 3 2 = 1 := by rw [G.dist_comm, hd23]
  have hd03 : G.dist 0 3 = 1 := by rw [G.dist_comm, hd30]
  have hd02 : G.dist 0 2 = 2 := by
    refine le_antisymm (G.dist_le (.cons h01 (.cons h12 .nil))) ?_
    have h0 : G.dist 0 2 ≠ 0 := fun h ↦ by
      have := (G.dist_eq_zero_iff_eq_or_not_reachable.mp h).resolve_right (not_not.mpr (hconn 0 2))
      exact absurd this (by decide)
    have h1 : G.dist 0 2 ≠ 1 := fun h ↦ hn02 (G.dist_eq_one_iff_adj.mp h)
    omega
  have hd20 : G.dist 2 0 = 2 := by rw [G.dist_comm, hd02]
  have hd13 : G.dist 1 3 = 2 := by
    refine le_antisymm (G.dist_le (.cons h12 (.cons h23 .nil))) ?_
    have h0 : G.dist 1 3 ≠ 0 := fun h ↦ by
      have := (G.dist_eq_zero_iff_eq_or_not_reachable.mp h).resolve_right (not_not.mpr (hconn 1 3))
      exact absurd this (by decide)
    have h1 : G.dist 1 3 ≠ 1 := fun h ↦ hn13 (G.dist_eq_one_iff_adj.mp h)
    omega
  have hd31 : G.dist 3 1 = 2 := by rw [G.dist_comm, hd13]
  have hstep : IsShortestPathFirstStep G firstStep := by
    rw [isShortestPathFirstStep_iff]
    intro x u _ hne
    fin_cases x <;> fin_cases u
    · exact absurd rfl hne
    · exact ⟨h01, by simp [firstStep, hd01]⟩
    · exact ⟨h01, by simp [firstStep, hd12, hd02]⟩
    · exact ⟨h30.symm, by simp [firstStep, hd03]⟩
    · exact ⟨h01.symm, by simp [firstStep, hd10]⟩
    · exact absurd rfl hne
    · exact ⟨h12, by simp [firstStep, hd12]⟩
    · exact ⟨h01.symm, by simp [firstStep, hd03, hd13]⟩
    · exact ⟨h12.symm, by simp [firstStep, hd10, hd20]⟩
    · exact ⟨h12.symm, by simp [firstStep, hd21]⟩
    · exact absurd rfl hne
    · exact ⟨h23, by simp [firstStep, hd23]⟩
    · exact ⟨h30, by simp [firstStep, hd30]⟩
    · exact ⟨h30, by simp [firstStep, hd01, hd31]⟩
    · exact ⟨h23.symm, by simp [firstStep, hd32]⟩
    · exact absurd rfl hne
  have hr_nn : ∀ u : Fin 4, 0 ≤ r u := fun u ↦ by fin_cases u <;> simp only [r] <;> norm_num
  have hr_lt : ∀ u : Fin 4, r u < (2 : ℕ) := fun u ↦ by fin_cases u <;> simp only [r] <;> norm_num
  have hspan : IsUnweightedMultSpanner G 3 (enSpanner G r 2 firstStep) := by
    have h3 : (2 : ℝ) * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
    rw [← h3]
    exact isUnweightedMultSpanner_enSpanner G (k := 2) (by omega) hr_nn hr_lt hstep
  have hnot23 : ¬ (enSpanner G r 2 firstStep).Adj 2 3 := by
    rw [enSpanner_adj]
    rintro ⟨_, ⟨u, _, hu_ne, hmsg, hfs⟩ | ⟨u, _, hu_ne, hmsg, hfs⟩⟩
    · have hM2 : (1 / 4 : ℝ) ≤ enMaxMsg G r 2 2 := by
        simpa [r] using self_le_enMaxMsg G r 2 2
      fin_cases u
      · simp [firstStep] at hfs
      · simp [firstStep] at hfs
      · exact hu_ne rfl
      · change enMaxMsg G r 2 2 - 1 ≤ enMessage G r 3 2 at hmsg
        have hm32 : enMessage G r 3 2 = -1 := by
          rw [enMessage_eq_reversed, hd23]; simp [r]
        linarith
    · have h0_mem3 : (0 : Fin 4) ∈ G.metricBallFinset 3 2 := by
        have hed : G.edist 3 0 = (G.dist 3 0 : ℕ∞) := by
          rw [SimpleGraph.dist, ENat.natCast_toNat (G.edist_ne_top_iff_reachable.mpr (hconn 3 0))]
        rw [G.mem_metricBallFinset_iff, hed, hd30]
        simp
      have hM3 : (3 / 4 : ℝ) ≤ enMaxMsg G r 2 3 := by
        have hm03 : enMessage G r 0 3 = 3 / 4 := by
          rw [enMessage_eq_reversed, hd30]; simp [r]; norm_num
        linarith [enMessage_le_enMaxMsg G r 2 h0_mem3]
      fin_cases u
      · simp [firstStep] at hfs
      · simp [firstStep] at hfs
      · change enMaxMsg G r 2 3 - 1 ≤ enMessage G r 2 3 at hmsg
        have hm23 : enMessage G r 2 3 = -(3 / 4 : ℝ) := by
          rw [enMessage_eq_reversed, hd32]; simp [r]; norm_num
        linarith
      · exact hu_ne rfl
  have hG_edges : G.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
    ext e
    simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by simp, by decide⟩
  have hG_size : spannerSize G = 4 := by rw [spannerSize_eq_card_edgeFinset, hG_edges]; decide
  have hH_lt : enSpanner G r 2 firstStep < G := by
    refine lt_of_le_of_ne (enSpanner_le G r 2 firstStep) fun heq ↦ ?_
    have hadj : (enSpanner G r 2 firstStep).Adj 2 3 := by rw [heq]; exact h23
    exact hnot23 hadj
  have hH_le3 : spannerSize (enSpanner G r 2 firstStep) ≤ 3 := by
    rw [spannerSize_eq_card_edgeFinset]
    have hsub : (enSpanner G r 2 firstStep).edgeFinset ⊆ G.edgeFinset.erase s(2, 3) := by
      intro e he
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩
      · have hmem : s((2 : Fin 4), 3) ∈ (enSpanner G r 2 firstStep).edgeSet := by
          rw [← heq]
          exact SimpleGraph.mem_edgeFinset.mp he
        exact hnot23 hmem
      · exact SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono (enSpanner_le G r 2 firstStep)
            (SimpleGraph.mem_edgeFinset.mp he))
    have hcard : (G.edgeFinset.erase s(2, 3)).card = 3 := by rw [hG_edges]; decide
    exact (Finset.card_le_card hsub).trans_eq hcard
  have hH_ge3 : 3 ≤ spannerSize (enSpanner G r 2 firstStep) := by
    simpa using card_sub_one_le_spannerSize_of_connected_unweighted hconn hspan
  refine ⟨G, r, firstStep, hconn, fun u ↦ ⟨hr_nn u, by simpa using hr_lt u⟩,
    hstep, hH_lt, by omega, hG_size, hspan⟩

end Papers.arxiv_2107_02018

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11720.KeyLemma

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Forbidden Local Configurations in a Minimal Counterexample

Formalizes the closed-neighborhood boundary weight-change decomposition and the six forbidden local
configurations (Claim 2.1, ) for a minimal counterexample to the weighted
independent domination bound for $C_4$-free subcubic graphs from Cho, Choi, Kwon, and Park
(`arXiv:2112.11720`), using only standard Lean axioms.

## Main declarations

- **Closed-neighborhood cut decomposition**:
  `Papers.arxiv_2112_11720.cutNeighborCount_closedNeighborFinset_le_one`,
  `Papers.arxiv_2112_11720.pairwiseDisjoint_neighborFinset_sdiff_closedNeighborFinset`,
  `Papers.arxiv_2112_11720.weightChange_closedNeighborFinset_eq_sum`,
  `Papers.arxiv_2112_11720.weightChange_closedNeighborFinset_le_five_mul_two_add_ten_mul_three`.
- **Forbidden configurations**:
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.degreeNeighborCount_one_le_one`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.weightChange_closedNeighborFinset_le`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.nine_mul_t1_add_t2_add_weight_lt`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.not_degree_one_adj_degree_le_two`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.one_le_degreeNeighborCount_three`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.exists_degree_three_neighbor`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.not_degree_three_with_one_and_two_neighbor`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.not_triangle_with_degree_one_neighbor`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.not_triangle_with_degree_two`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.not_path_three_three_three_with_one_neighbor`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.claim_vcond`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2, lines 304–383 (`\begin{claim}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 1. Closed-Neighborhood Cut-Edge Decomposition -/

section ClosedNeighborhoodCut

variable {V : Type*}

private lemma singleEdgeGain_le_five {d : ℕ} (hd : d ≤ 3) :
    vertexWeightOfDegree (d - 1) - vertexWeightOfDegree d ≤ 5 := by
  interval_cases d <;> simp

private lemma singleEdgeGain_le_three_of_two_le {d : ℕ} (h2 : 2 ≤ d) (h3 : d ≤ 3) :
    vertexWeightOfDegree (d - 1) - vertexWeightOfDegree d ≤ 3 := by
  interval_cases d <;> simp

private lemma singleEdgeGain_eq_one_of_eq_three {d : ℕ} (hd : d = 3) :
    vertexWeightOfDegree (d - 1) - vertexWeightOfDegree d = 1 := by
  subst hd
  simp

private lemma five_le_vertexWeight {G : SimpleGraph V} [G.LocallyFinite] (hsub : IsSubcubic G)
    (v : V) : 5 ≤ vertexWeight G v := by
  have hd := (isSubcubic_def G).mp hsub v
  rw [vertexWeight_def]
  interval_cases G.degree v <;> simp

private lemma pos_degreeNeighborCount_of_adj {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    {v u : V} (hvu : G.Adj v u) (hdu : G.degree u = k) :
    1 ≤ degreeNeighborCount G k v := by
  rw [degreeNeighborCount_def]
  exact Finset.card_pos.mpr ⟨u, (mem_degreeNeighborFinset G k v u).mpr ⟨hvu, hdu⟩⟩

private lemma two_le_degree_of_two_adj {G : SimpleGraph V} [G.LocallyFinite] {v a b : V}
    (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) : 2 ≤ G.degree v := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h <;> rw [h, mem_neighborFinset]
    · exact ha
    · exact hb
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hab, card_neighborFinset_eq_degree] at hcard
  exact hcard

private lemma neighborFinset_eq_pair [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v a b : V} (hd : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h <;> rw [h, mem_neighborFinset]
    · exact ha
    · exact hb
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_neighborFinset_eq_degree, hd, Finset.card_pair hab]

private lemma neighborFinset_eq_triple [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {v a b c : V} (hd : G.degree v ≤ 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h <;> rw [h, mem_neighborFinset]
    · exact ha
    · exact hb
    · exact hc
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_neighborFinset_eq_degree, hcard3]
  exact hd

private lemma exists_third_neighbor {G : SimpleGraph V} [G.LocallyFinite]
    {v a b : V} (hd : G.degree v = 3) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h <;> rw [h, mem_neighborFinset]
    · exact ha
    · exact hb
  have hpos : 0 < (G.neighborFinset v \ ({a, b} : Finset V)).card := by
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hd, Finset.card_pair hab]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hc
  exact ⟨c, hc.1, hc.2.1, hc.2.2⟩

/-- In a $C_4$-free graph, every vertex outside `N[v]` has at most one neighbor inside `N[v]`. -/
theorem cutNeighborCount_closedNeighborFinset_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hfree : IsC4Free G) (v : V) {w : V}
    (hw : w ∉ G.closedNeighborFinset v) :
    cutNeighborCount G (G.closedNeighborFinset v) w ≤ 1 := by
  rw [cutNeighborCount_def, Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [Finset.mem_inter, mem_neighborFinset] at ha hb
  have hw' : w ∉ G.closedNeighborSet v := by
    rwa [← G.coe_closedNeighborFinset v, Finset.mem_coe]
  have ha' : a ∈ G.closedNeighborSet v := by
    rw [← G.coe_closedNeighborFinset v, Finset.mem_coe]
    exact ha.2
  have hb' : b ∈ G.closedNeighborSet v := by
    rw [← G.coe_closedNeighborFinset v, Finset.mem_coe]
    exact hb.2
  exact not_two_neighbors_in_closedNeighborSet hfree hw' hab ha' hb' ha.1 hb.1

/-- In a $C_4$-free graph, the external neighborhoods `N(u) \ N[v]` for `u ∈ N(v)` are pairwise
disjoint. -/
theorem pairwiseDisjoint_neighborFinset_sdiff_closedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hfree : IsC4Free G) (v : V) :
    ((G.neighborFinset v : Set V)).PairwiseDisjoint
      (fun u ↦ G.neighborFinset u \ G.closedNeighborFinset v) := by
  intro u₁ hu₁ u₂ hu₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hw₁ hw₂
  simp only [Finset.mem_coe, mem_neighborFinset] at hu₁ hu₂
  simp only [Finset.mem_sdiff, mem_neighborFinset] at hw₁ hw₂
  have hw : w ∉ G.closedNeighborSet v := by
    rw [← G.coe_closedNeighborFinset v, Finset.mem_coe]
    exact hw₁.2
  have hu₁' : u₁ ∈ G.closedNeighborSet v := (G.mem_closedNeighborSet v u₁).mpr (Or.inr hu₁)
  have hu₂' : u₂ ∈ G.closedNeighborSet v := (G.mem_closedNeighborSet v u₂).mpr (Or.inr hu₂)
  exact not_two_neighbors_in_closedNeighborSet hfree hw hne hu₁' hu₂' hw₁.1.symm hw₂.1.symm

/-- Decomposition of the boundary weight change `c_G(N[v])` in a subcubic $C_4$-free graph by
grouping cut edges according to their endpoint `u ∈ N(v)`. -/
theorem weightChange_closedNeighborFinset_eq_sum [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hsub : IsSubcubic G) (hfree : IsC4Free G) (v : V) :
    weightChange G (G.closedNeighborFinset v) =
      ∑ u ∈ G.neighborFinset v,
        ∑ w ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) := by
  classical
  let g : V → ℕ := fun w ↦
    vertexWeightOfDegree (G.degree w - cutNeighborCount G (G.closedNeighborFinset v) w) -
      vertexWeightOfDegree (G.degree w)
  let B : Finset V :=
    (G.neighborFinset v).biUnion fun u ↦ G.neighborFinset u \ G.closedNeighborFinset v
  have hB_sub : B ⊆ Finset.univ.filter fun w ↦ w ∉ G.closedNeighborFinset v := by
    intro w hw
    simp only [B, Finset.mem_biUnion, Finset.mem_sdiff] at hw
    obtain ⟨u, _, _, hwU⟩ := hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwU⟩
  have hcut_eq_one : ∀ w ∈ B, cutNeighborCount G (G.closedNeighborFinset v) w = 1 := by
    intro w hw
    simp only [B, Finset.mem_biUnion, Finset.mem_sdiff, mem_neighborFinset] at hw
    obtain ⟨u, hvu, huw, hwU⟩ := hw
    have hle := cutNeighborCount_closedNeighborFinset_le_one hfree v hwU
    have hge : 1 ≤ cutNeighborCount G (G.closedNeighborFinset v) w := by
      rw [cutNeighborCount_def]
      refine Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (mem_neighborFinset G w u).mpr huw.symm
      · exact (G.mem_closedNeighborFinset v u).mpr (Or.inr hvu)
    omega
  have hcut_eq_zero :
      ∀ w, w ∉ G.closedNeighborFinset v → w ∉ B →
        cutNeighborCount G (G.closedNeighborFinset v) w = 0 := by
    intro w hwU hwB
    rw [cutNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    simp only [Finset.mem_inter, mem_neighborFinset, G.mem_closedNeighborFinset] at hu
    rcases hu.2 with h | hvu
    · rw [h] at hu
      exact hwU ((G.mem_closedNeighborFinset v w).mpr (Or.inr hu.1.symm))
    · refine hwB (Finset.mem_biUnion.mpr ⟨u, (mem_neighborFinset G v u).mpr hvu, ?_⟩)
      exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G u w).mpr hu.1.symm, hwU⟩
  rw [weightChange_eq_sum_vertexWeightOfDegree G hsub (G.closedNeighborFinset v)]
  have hsum_compl :
      (∑ w : ↑(G.closedNeighborFinset v : Set V)ᶜ, g w.1) =
        ∑ w ∈ Finset.univ.filter (fun w ↦ w ∉ G.closedNeighborFinset v), g w := by
    refine Finset.sum_bij (fun w _ ↦ w.1)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w.1, w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  change (∑ w : ↑(G.closedNeighborFinset v : Set V)ᶜ, g w.1) = _
  rw [hsum_compl]
  have hsum_B :
      ∑ w ∈ Finset.univ.filter (fun w ↦ w ∉ G.closedNeighborFinset v), g w = ∑ w ∈ B, g w := by
    refine (Finset.sum_subset hB_sub fun w hw hwB ↦ ?_).symm
    have hwU : w ∉ G.closedNeighborFinset v := (Finset.mem_filter.mp hw).2
    simp [g, hcut_eq_zero w hwU hwB]
  rw [hsum_B]
  have hcongr : ∑ w ∈ B, g w =
      ∑ w ∈ B, (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp [g, hcut_eq_one w hw]
  rw [hcongr,
    Finset.sum_biUnion (pairwiseDisjoint_neighborFinset_sdiff_closedNeighborFinset hfree v)]

/-- For any neighbor `u` of `v`, `u` has at most `d(u) - 1` neighbors outside `N[v]`. -/
lemma card_neighborFinset_sdiff_closedNeighborFinset_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {v u : V} (hvu : G.Adj v u) :
    (G.neighborFinset u \ G.closedNeighborFinset v).card ≤ G.degree u - 1 := by
  have h1 : 1 ≤ (G.neighborFinset u ∩ G.closedNeighborFinset v).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G u v).mpr hvu.symm, G.self_mem_closedNeighborFinset v⟩⟩
  have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (G.closedNeighborFinset v)
  rw [card_neighborFinset_eq_degree] at hsum
  omega

/-- If `v - u - w - v` is a triangle, then `u` has at most `d(u) - 2` neighbors outside `N[v]`. -/
lemma card_neighborFinset_sdiff_closedNeighborFinset_le_sub_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {v u w : V}
    (hvu : G.Adj v u) (huw : G.Adj u w) (hvw : G.Adj v w) :
    (G.neighborFinset u \ G.closedNeighborFinset v).card ≤ G.degree u - 2 := by
  have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u ∩ G.closedNeighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h <;> rw [h, Finset.mem_inter, mem_neighborFinset]
    · exact ⟨hvu.symm, G.self_mem_closedNeighborFinset v⟩
    · exact ⟨huw, (G.mem_closedNeighborFinset v w).mpr (Or.inr hvw)⟩
  have h2 : 2 ≤ (G.neighborFinset u ∩ G.closedNeighborFinset v).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hvw.ne] at this
  have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (G.closedNeighborFinset v)
  rw [card_neighborFinset_eq_degree] at hsum
  omega

/-- A `1`-neighbor `u` of `v` has no neighbors outside `N[v]`. -/
lemma neighborFinset_sdiff_closedNeighborFinset_eq_empty_of_degree_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {v u : V} (hvu : G.Adj v u) (hdu : G.degree u = 1) :
    G.neighborFinset u \ G.closedNeighborFinset v = ∅ := by
  have h := card_neighborFinset_sdiff_closedNeighborFinset_le hvu
  rw [hdu] at h
  exact Finset.card_eq_zero.mp (Nat.le_zero.mp h)

private lemma sum_neighborFinset_partition_degree {G : SimpleGraph V} [G.LocallyFinite]
    (hsub : IsSubcubic G) (v : V) (f : V → ℕ) :
    ∑ u ∈ G.neighborFinset v, f u =
      (∑ u ∈ degreeNeighborFinset G 1 v, f u) +
      (∑ u ∈ degreeNeighborFinset G 2 v, f u) +
      (∑ u ∈ degreeNeighborFinset G 3 v, f u) := by
  classical
  have hpart : G.neighborFinset v =
      degreeNeighborFinset G 1 v ∪ degreeNeighborFinset G 2 v ∪ degreeNeighborFinset G 3 v := by
    ext u
    simp only [Finset.mem_union, mem_degreeNeighborFinset, mem_neighborFinset]
    refine ⟨fun hadj ↦ ?_, fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    have hpos : 0 < G.degree u :=
      Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
    have hle := (isSubcubic_def G).mp hsub u
    rcases (by omega : G.degree u = 1 ∨ G.degree u = 2 ∨ G.degree u = 3) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hadj, h1⟩)
    · exact Or.inl (Or.inr ⟨hadj, h2⟩)
    · exact Or.inr ⟨hadj, h3⟩
  have hd12 : Disjoint (degreeNeighborFinset G 1 v) (degreeNeighborFinset G 2 v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [mem_degreeNeighborFinset] at h1 h2
    omega
  have hd123 : Disjoint (degreeNeighborFinset G 1 v ∪ degreeNeighborFinset G 2 v)
      (degreeNeighborFinset G 3 v) := by
    rw [Finset.disjoint_left]
    intro u h12 h3
    simp only [Finset.mem_union, mem_degreeNeighborFinset] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]

private lemma innerSum_le_five_mul_card {G : SimpleGraph V} [G.LocallyFinite]
    (hsub : IsSubcubic G) (S : Finset V) :
    ∑ w ∈ S, (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) ≤
      5 * S.card := by
  calc
    ∑ w ∈ S, (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w))
        ≤ ∑ _w ∈ S, 5 := Finset.sum_le_sum fun w _ ↦
          singleEdgeGain_le_five ((isSubcubic_def G).mp hsub w)
    _ = 5 * S.card := by simp [mul_comm]

private lemma innerSum_le_three_mul_card {G : SimpleGraph V} [G.LocallyFinite]
    (hsub : IsSubcubic G) {S : Finset V} (h2 : ∀ w ∈ S, 2 ≤ G.degree w) :
    ∑ w ∈ S, (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) ≤
      3 * S.card := by
  calc
    ∑ w ∈ S, (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w))
        ≤ ∑ _w ∈ S, 3 := Finset.sum_le_sum fun w hw ↦
          singleEdgeGain_le_three_of_two_le (h2 w hw) ((isSubcubic_def G).mp hsub w)
    _ = 3 * S.card := by simp [mul_comm]

/-- Universal closed-neighborhood weight-change bound in any subcubic $C_4$-free graph:
`c_G(N[v]) ≤ 5 t_2(v) + 10 t_3(v)`. -/
theorem weightChange_closedNeighborFinset_le_five_mul_two_add_ten_mul_three [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] (hsub : IsSubcubic G)
    (hfree : IsC4Free G) (v : V) :
    weightChange G (G.closedNeighborFinset v) ≤
      5 * degreeNeighborCount G 2 v + 10 * degreeNeighborCount G 3 v := by
  rw [weightChange_closedNeighborFinset_eq_sum hsub hfree v,
    sum_neighborFinset_partition_degree hsub v]
  have h1 :
      ∑ u ∈ degreeNeighborFinset G 1 v,
        ∑ w ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [mem_degreeNeighborFinset] at hu
    rw [neighborFinset_sdiff_closedNeighborFinset_eq_empty_of_degree_one hu.1 hu.2,
      Finset.sum_empty]
  have h2 :
      ∑ u ∈ degreeNeighborFinset G 2 v,
        ∑ w ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) ≤
        5 * degreeNeighborCount G 2 v := by
    calc
      _ ≤ ∑ _u ∈ degreeNeighborFinset G 2 v, 5 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [mem_degreeNeighborFinset] at hu
        have hle := innerSum_le_five_mul_card hsub (G.neighborFinset u \ G.closedNeighborFinset v)
        have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le hu.1
        omega
      _ = 5 * degreeNeighborCount G 2 v := by simp [degreeNeighborCount_def, mul_comm]
  have h3 :
      ∑ u ∈ degreeNeighborFinset G 3 v,
        ∑ w ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) ≤
        10 * degreeNeighborCount G 3 v := by
    calc
      _ ≤ ∑ _u ∈ degreeNeighborFinset G 3 v, 10 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [mem_degreeNeighborFinset] at hu
        have hle := innerSum_le_five_mul_card hsub (G.neighborFinset u \ G.closedNeighborFinset v)
        have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le hu.1
        omega
      _ = 10 * degreeNeighborCount G 3 v := by simp [degreeNeighborCount_def, mul_comm]
  omega

end ClosedNeighborhoodCut

/-! ### 2. Forbidden Local Configurations in a Minimal Counterexample -/

namespace IsMinimalCounterexample

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Every vertex in a minimal counterexample has at most one `1`-neighbor. -/
theorem degreeNeighborCount_one_le_one (hG : IsMinimalCounterexample G) (v : V) :
    degreeNeighborCount G 1 v ≤ 1 := by
  classical
  have hkey := hG.keyLemma_singleton v
  rw [setWeight_closedNeighborFinset_eq hG.isSubcubic v] at hkey
  have hwc := weightChange_closedNeighborFinset_le_five_mul_two_add_ten_mul_three
    hG.isSubcubic hG.isC4Free v
  have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic v
  have hdeg := (isSubcubic_def G).mp hG.isSubcubic v
  have hwv := five_le_vertexWeight hG.isSubcubic v
  omega

private lemma not_two_degree_one_neighbors (hG : IsMinimalCounterexample G) {u a b : V}
    (hab : a ≠ b) (hua : G.Adj u a) (hda : G.degree a = 1)
    (hub : G.Adj u b) (hdb : G.degree b = 1) : False := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ degreeNeighborFinset G 1 u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h <;> rw [h, mem_degreeNeighborFinset]
    · exact ⟨hua, hda⟩
    · exact ⟨hub, hdb⟩
  have hle1 := hG.degreeNeighborCount_one_le_one u
  rw [degreeNeighborCount_def] at hle1
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hcard2
  omega

private lemma innerSum_degree_three_le_eight (hG : IsMinimalCounterexample G) [DecidableEq V]
    {v u : V} (hvu : G.Adj v u) (hdu : G.degree u = 3) :
    ∑ w ∈ G.neighborFinset u \ G.closedNeighborFinset v,
      (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) ≤ 8 := by
  have hcard : (G.neighborFinset u \ G.closedNeighborFinset v).card ≤ 2 := by
    have := card_neighborFinset_sdiff_closedNeighborFinset_le hvu
    omega
  by_cases hex : ∃ w₁ ∈ G.neighborFinset u \ G.closedNeighborFinset v, G.degree w₁ = 1
  · obtain ⟨w₁, hw₁S, hdw₁⟩ := hex
    rw [← Finset.add_sum_erase _ _ hw₁S]
    have hterm1 :
        vertexWeightOfDegree (G.degree w₁ - 1) - vertexWeightOfDegree (G.degree w₁) = 5 := by
      simp [hdw₁]
    have hrest_deg :
        ∀ w ∈ (G.neighborFinset u \ G.closedNeighborFinset v).erase w₁, 2 ≤ G.degree w := by
      intro w hw
      have hne : w ≠ w₁ := (Finset.mem_erase.mp hw).1
      have hwS : w ∈ G.neighborFinset u \ G.closedNeighborFinset v := (Finset.mem_erase.mp hw).2
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hwS).1
      have huw₁ : G.Adj u w₁ := (mem_neighborFinset G u w₁).mp (Finset.mem_sdiff.mp hw₁S).1
      have hge1 := hG.one_le_degree w
      by_contra hlt2
      exact hG.not_two_degree_one_neighbors hne huw (by omega) huw₁ hdw₁
    have hrest := innerSum_le_three_mul_card hG.isSubcubic hrest_deg
    have hcard_er : ((G.neighborFinset u \ G.closedNeighborFinset v).erase w₁).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hw₁S]
      omega
    omega
  · push Not at hex
    have hdeg2 : ∀ w ∈ G.neighborFinset u \ G.closedNeighborFinset v, 2 ≤ G.degree w := by
      intro w hw
      have h1 := hG.one_le_degree w
      have hne1 := hex w hw
      omega
    have hle := innerSum_le_three_mul_card hG.isSubcubic hdeg2
    omega

/-- Improved closed-neighborhood weight-change bound `c_G(N[v]) ≤ 5 t_2(v) + 8 t_3(v)` using the
absence of vertices with two `1`-neighbors. -/
theorem weightChange_closedNeighborFinset_le (hG : IsMinimalCounterexample G) [DecidableEq V]
    (v : V) :
    weightChange G (G.closedNeighborFinset v) ≤
      5 * degreeNeighborCount G 2 v + 8 * degreeNeighborCount G 3 v := by
  rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v,
    sum_neighborFinset_partition_degree hG.isSubcubic v]
  have h1 :
      ∑ u ∈ degreeNeighborFinset G 1 v,
        ∑ w ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [mem_degreeNeighborFinset] at hu
    rw [neighborFinset_sdiff_closedNeighborFinset_eq_empty_of_degree_one hu.1 hu.2,
      Finset.sum_empty]
  have h2 :
      ∑ u ∈ degreeNeighborFinset G 2 v,
        ∑ w ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) ≤
        5 * degreeNeighborCount G 2 v := by
    calc
      _ ≤ ∑ _u ∈ degreeNeighborFinset G 2 v, 5 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [mem_degreeNeighborFinset] at hu
        have hle := innerSum_le_five_mul_card hG.isSubcubic
          (G.neighborFinset u \ G.closedNeighborFinset v)
        have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le hu.1
        omega
      _ = 5 * degreeNeighborCount G 2 v := by simp [degreeNeighborCount_def, mul_comm]
  have h3 :
      ∑ u ∈ degreeNeighborFinset G 3 v,
        ∑ w ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) ≤
        8 * degreeNeighborCount G 3 v := by
    calc
      _ ≤ ∑ _u ∈ degreeNeighborFinset G 3 v, 8 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [mem_degreeNeighborFinset] at hu
        exact hG.innerSum_degree_three_le_eight hu.1 hu.2
      _ = 8 * degreeNeighborCount G 3 v := by simp [degreeNeighborCount_def, mul_comm]
  omega

/-- Combined Key Lemma and boundary inequality:
`9 t_1(v) + t_2(v) + w_G(v) < 14 + 3 t_3(v)`. -/
theorem nine_mul_t1_add_t2_add_weight_lt (hG : IsMinimalCounterexample G) (v : V) :
    9 * degreeNeighborCount G 1 v + degreeNeighborCount G 2 v + vertexWeight G v <
      14 + 3 * degreeNeighborCount G 3 v := by
  classical
  have hkey := hG.keyLemma_singleton v
  rw [setWeight_closedNeighborFinset_eq hG.isSubcubic v] at hkey
  have hwc := hG.weightChange_closedNeighborFinset_le v
  omega

private lemma degreeNeighborCount_one_eq_zero_of_three_eq_zero (hG : IsMinimalCounterexample G)
    {v : V} (ht3 : degreeNeighborCount G 3 v = 0) :
    degreeNeighborCount G 1 v = 0 := by
  have hlt := hG.nine_mul_t1_add_t2_add_weight_lt v
  have hwv := five_le_vertexWeight hG.isSubcubic v
  omega

private lemma neighbor_degree_eq_two_of_three_eq_zero (hG : IsMinimalCounterexample G)
    {v u : V} (ht3 : degreeNeighborCount G 3 v = 0) (hvu : G.Adj v u) :
    G.degree u = 2 := by
  have ht1 := hG.degreeNeighborCount_one_eq_zero_of_three_eq_zero ht3
  have h1 := hG.one_le_degree u
  have h3 := (isSubcubic_def G).mp hG.isSubcubic u
  have hne1 : G.degree u ≠ 1 := fun hd1 ↦ by
    have := pos_degreeNeighborCount_of_adj hvu hd1
    omega
  have hne3 : G.degree u ≠ 3 := fun hd3 ↦ by
    have := pos_degreeNeighborCount_of_adj hvu hd3
    omega
  omega

/-- No `1`-vertex in a minimal counterexample is adjacent to a vertex of degree at most `2`. -/
theorem not_degree_one_adj_degree_le_two (hG : IsMinimalCounterexample G) {v u : V}
    (hv : G.degree v = 1) (hvu : G.Adj v u) (hu : G.degree u ≤ 2) : False := by
  classical
  have hnv : G.neighborFinset v = {u} := by
    have hsub : ({u} : Finset V) ⊆ G.neighborFinset v :=
      Finset.singleton_subset_iff.mpr ((mem_neighborFinset G v u).mpr hvu)
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [card_neighborFinset_eq_degree, hv, Finset.card_singleton]
  have ht3 : degreeNeighborCount G 3 v = 0 := by
    rw [degreeNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_degreeNeighborFinset] at hx
    have hxu : x = u := by
      have : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).mpr hx.1
      rw [hnv, Finset.mem_singleton] at this
      exact this
    subst hxu
    omega
  have hdu : G.degree u = 2 := hG.neighbor_degree_eq_two_of_three_eq_zero ht3 hvu
  have hexw : ∃ w : V, w ∈ (G.neighborFinset u).erase v := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr hvu.symm),
      card_neighborFinset_eq_degree, hdu]
    omega
  obtain ⟨w, hw_erase⟩ := hexw
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_erase).1
  have huw : G.Adj u w := (mem_neighborFinset G u w).mp (Finset.mem_erase.mp hw_erase).2
  have hnu : G.neighborFinset u = {v, w} :=
    neighborFinset_eq_pair hdu hwv.symm hvu.symm huw
  have hdw_ne1 : G.degree w ≠ 1 := fun hdw1 ↦
    hG.not_two_degree_one_neighbors hwv.symm hvu.symm hv huw hdw1
  have hdw_ne3 : G.degree w ≠ 3 := by
    intro hdw3
    have hkey := hG.keyLemma_singleton v
    rw [setWeight_closedNeighborFinset_eq hG.isSubcubic v] at hkey
    have ht1v : degreeNeighborCount G 1 v = 0 :=
      hG.degreeNeighborCount_one_eq_zero_of_three_eq_zero ht3
    have ht2v : degreeNeighborCount G 2 v = 1 := by
      have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic v
      omega
    have hwc : weightChange G (G.closedNeighborFinset v) = 1 := by
      rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v, hnv,
        Finset.sum_singleton]
      have hsdiff : G.neighborFinset u \ G.closedNeighborFinset v = {w} := by
        ext x
        simp only [Finset.mem_sdiff, hnu, Finset.mem_insert, Finset.mem_singleton,
          G.mem_closedNeighborFinset]
        constructor
        · rintro ⟨hx | hx, hnot⟩
          · exact absurd (Or.inl hx) hnot
          · exact hx
        · intro hx
          rw [hx]
          refine ⟨Or.inr rfl, ?_⟩
          rintro (h | hvw_adj)
          · exact hwv h
          · have : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw_adj
            rw [hnv, Finset.mem_singleton] at this
            exact huw.ne.symm this
      rw [hsdiff, Finset.sum_singleton, hdw3]
      simp
    rw [ht1v, ht2v, ht3, vertexWeight_of_degree_one hv, hwc] at hkey
    omega
  have hdw : G.degree w = 2 := by
    have h1 := hG.one_le_degree w
    have h3 := (isSubcubic_def G).mp hG.isSubcubic w
    omega
  have hlt_u := hG.nine_mul_t1_add_t2_add_weight_lt u
  have ht1u := pos_degreeNeighborCount_of_adj hvu.symm hv
  have ht2u := pos_degreeNeighborCount_of_adj huw hdw
  have ht3u : degreeNeighborCount G 3 u = 0 := by
    have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic u
    omega
  rw [vertexWeight_of_degree_two hdu, ht3u] at hlt_u
  omega

/-- Every vertex in a minimal counterexample has at least one `3`-neighbor. -/
theorem one_le_degreeNeighborCount_three (hG : IsMinimalCounterexample G) (v : V) :
    1 ≤ degreeNeighborCount G 3 v := by
  classical
  by_contra hnot
  have ht3 : degreeNeighborCount G 3 v = 0 := by omega
  have hdeg1 := hG.one_le_degree v
  have hdeg3 := (isSubcubic_def G).mp hG.isSubcubic v
  rcases (by omega : G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3) with hdv1 | hdv2 | hdv3
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega :
      0 < (G.neighborFinset v).card)
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
    have hdu : G.degree u = 2 := hG.neighbor_degree_eq_two_of_three_eq_zero ht3 hvu
    exact hG.not_degree_one_adj_degree_le_two hdv1 hvu (by omega)
  · -- Pick a `2`-vertex `a` with `t_3(a) = 0` at minimum walk distance to a `3`-vertex `z`.
    let P : ℕ → Prop := fun n ↦
      ∃ a z : V, G.degree a = 2 ∧ degreeNeighborCount G 3 a = 0 ∧ G.degree z = 3 ∧
        ∃ p : G.Walk a z, p.length = n
    have hexP : ∃ n, P n := by
      obtain ⟨z, hdz⟩ := hG.exists_degree_eq_three
      obtain ⟨p⟩ := hG.connected v z
      exact ⟨p.length, v, z, hdv2, ht3, hdz, p, rfl⟩
    let n₀ := Nat.find hexP
    obtain ⟨a, z, hda, ht3a, hdz, p, hplen⟩ := Nat.find_spec hexP
    cases p with
    | nil => omega
    | @cons _ u _ hau q =>
      have hdu : G.degree u = 2 := hG.neighbor_degree_eq_two_of_three_eq_zero ht3a hau
      have hu_t3_ne0 : degreeNeighborCount G 3 u ≠ 0 := by
        intro hu_t3
        have hlt : q.length < n₀ := by
          simp only [Walk.length_cons] at hplen
          omega
        exact Nat.find_min hexP hlt ⟨u, z, hdu, hu_t3, hdz, q, rfl⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [← degreeNeighborCount_def]; omega :
        0 < (degreeNeighborFinset G 3 u).card)
      rw [mem_degreeNeighborFinset] at hw
      have haw_ne : w ≠ a := fun h ↦ by subst h; omega
      have hnu : G.neighborFinset u = {a, w} :=
        neighborFinset_eq_pair hdu haw_ne.symm hau.symm hw.1
      have hw_notMem : w ∉ G.closedNeighborFinset a := by
        rw [G.mem_closedNeighborFinset]
        rintro (h | haw)
        · exact haw_ne h
        · have := hG.neighbor_degree_eq_two_of_three_eq_zero ht3a haw
          omega
      have hsdiff_u : G.neighborFinset u \ G.closedNeighborFinset a = {w} := by
        ext x
        simp only [Finset.mem_sdiff, hnu, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx, hnot⟩
          · rw [hx] at hnot
            exact absurd (G.self_mem_closedNeighborFinset a) hnot
          · exact hx
        · intro hx
          rw [hx]
          exact ⟨Or.inr rfl, hw_notMem⟩
      have hwc : weightChange G (G.closedNeighborFinset a) ≤ 4 := by
        rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free a]
        have hu_mem : u ∈ G.neighborFinset a := (mem_neighborFinset G a u).mpr hau
        rw [← Finset.add_sum_erase _ _ hu_mem]
        have hterm_u :
            ∑ x ∈ G.neighborFinset u \ G.closedNeighborFinset a,
              (vertexWeightOfDegree (G.degree x - 1) - vertexWeightOfDegree (G.degree x)) = 1 := by
          rw [hsdiff_u, Finset.sum_singleton, hw.2]
          simp
        have hrest :
            ∑ x ∈ (G.neighborFinset a).erase u,
              ∑ y ∈ G.neighborFinset x \ G.closedNeighborFinset a,
                (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤
              3 := by
          have hcard_er : ((G.neighborFinset a).erase u).card = 1 := by
            rw [Finset.card_erase_of_mem hu_mem, card_neighborFinset_eq_degree, hda]
          calc
            _ ≤ ∑ _x ∈ (G.neighborFinset a).erase u, 3 := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hax : G.Adj a x := (mem_neighborFinset G a x).mp (Finset.mem_erase.mp hx).2
              have hdx : G.degree x = 2 := hG.neighbor_degree_eq_two_of_three_eq_zero ht3a hax
              have hy_ge2 :
                  ∀ y ∈ G.neighborFinset x \ G.closedNeighborFinset a, 2 ≤ G.degree y := by
                intro y hy
                have hxy : G.Adj x y := (mem_neighborFinset G x y).mp (Finset.mem_sdiff.mp hy).1
                have hy1 := hG.one_le_degree y
                by_contra hlt2
                exact hG.not_degree_one_adj_degree_le_two (by omega) hxy.symm (by omega)
              have hle := innerSum_le_three_mul_card hG.isSubcubic hy_ge2
              have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le hax
              omega
            _ = 3 := by simp [hcard_er]
        omega
      have hkey := hG.keyLemma_singleton a
      rw [setWeight_closedNeighborFinset_eq hG.isSubcubic a] at hkey
      have ht1a := hG.degreeNeighborCount_one_eq_zero_of_three_eq_zero ht3a
      have ht2a : degreeNeighborCount G 2 a = 2 := by
        have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic a
        omega
      rw [ht1a, ht2a, ht3a, vertexWeight_of_degree_two hda] at hkey
      omega
  · -- `G.degree v = 3` and `t_3(v) = 0`: all three neighbors are `2`-vertices.
    have ht1 := hG.degreeNeighborCount_one_eq_zero_of_three_eq_zero ht3
    have ht2 : degreeNeighborCount G 2 v = 3 := by
      have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic v
      omega
    have hwc : weightChange G (G.closedNeighborFinset v) ≤ 9 := by
      rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v]
      calc
        _ ≤ ∑ _u ∈ G.neighborFinset v, 3 := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
          have hdu : G.degree u = 2 := hG.neighbor_degree_eq_two_of_three_eq_zero ht3 hvu
          have hw_ge2 : ∀ w ∈ G.neighborFinset u \ G.closedNeighborFinset v, 2 ≤ G.degree w := by
            intro w hw
            have huw : G.Adj u w := (mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
            have hw1 := hG.one_le_degree w
            by_contra hlt2
            exact hG.not_degree_one_adj_degree_le_two (by omega) huw.symm (by omega)
          have hle := innerSum_le_three_mul_card hG.isSubcubic hw_ge2
          have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le hvu
          omega
        _ = 9 := by simp [card_neighborFinset_eq_degree, hdv3]
    have hkey := hG.keyLemma_singleton v
    rw [setWeight_closedNeighborFinset_eq hG.isSubcubic v, ht1, ht2, ht3,
      vertexWeight_of_degree_three hdv3] at hkey
    omega

/-- Every vertex in a minimal counterexample has a `3`-neighbor. -/
theorem exists_degree_three_neighbor (hG : IsMinimalCounterexample G) (v : V) :
    ∃ u : V, G.Adj v u ∧ G.degree u = 3 := by
  have hpos : 0 < (degreeNeighborFinset G 3 v).card := by
    rw [← degreeNeighborCount_def]
    have := hG.one_le_degreeNeighborCount_three v
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (mem_degreeNeighborFinset G 3 v u).mp hu⟩

/-- No `3`-vertex in a minimal counterexample is adjacent to both a `1`-vertex and a `2`-vertex. -/
theorem not_degree_three_with_one_and_two_neighbor (hG : IsMinimalCounterexample G)
    {v u w : V} (hv : G.degree v = 3) (hu : G.Adj v u) (hdu : G.degree u = 1)
    (hw : G.Adj v w) (hdw : G.degree w = 2) : False := by
  classical
  have ht1 := pos_degreeNeighborCount_of_adj hu hdu
  have ht2 := pos_degreeNeighborCount_of_adj hw hdw
  have ht3 := hG.one_le_degreeNeighborCount_three v
  have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic v
  have ht1eq : degreeNeighborCount G 1 v = 1 := by omega
  have ht2eq : degreeNeighborCount G 2 v = 1 := by omega
  have ht3eq : degreeNeighborCount G 3 v = 1 := by omega
  have hwc : weightChange G (G.closedNeighborFinset v) ≤ 11 := by
    rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v,
      sum_neighborFinset_partition_degree hG.isSubcubic v]
    have h1 :
        ∑ x ∈ degreeNeighborFinset G 1 v,
          ∑ y ∈ G.neighborFinset x \ G.closedNeighborFinset v,
            (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [mem_degreeNeighborFinset] at hx
      rw [neighborFinset_sdiff_closedNeighborFinset_eq_empty_of_degree_one hx.1 hx.2,
        Finset.sum_empty]
    have h2 :
        ∑ x ∈ degreeNeighborFinset G 2 v,
          ∑ y ∈ G.neighborFinset x \ G.closedNeighborFinset v,
            (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 3 := by
      calc
        _ ≤ ∑ _x ∈ degreeNeighborFinset G 2 v, 3 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [mem_degreeNeighborFinset] at hx
          have hy_ge2 : ∀ y ∈ G.neighborFinset x \ G.closedNeighborFinset v, 2 ≤ G.degree y := by
            intro y hy
            have hxy : G.Adj x y := (mem_neighborFinset G x y).mp (Finset.mem_sdiff.mp hy).1
            have hy1 := hG.one_le_degree y
            by_contra hlt2
            exact hG.not_degree_one_adj_degree_le_two (by omega) hxy.symm (by omega)
          have hle := innerSum_le_three_mul_card hG.isSubcubic hy_ge2
          have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le hx.1
          omega
        _ = 3 := by simp [← degreeNeighborCount_def, ht2eq]
    have h3 :
        ∑ x ∈ degreeNeighborFinset G 3 v,
          ∑ y ∈ G.neighborFinset x \ G.closedNeighborFinset v,
            (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 8 := by
      calc
        _ ≤ ∑ _x ∈ degreeNeighborFinset G 3 v, 8 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [mem_degreeNeighborFinset] at hx
          exact hG.innerSum_degree_three_le_eight hx.1 hx.2
        _ = 8 := by simp [← degreeNeighborCount_def, ht3eq]
    omega
  have hkey := hG.keyLemma_singleton v
  rw [setWeight_closedNeighborFinset_eq hG.isSubcubic v, ht1eq, ht2eq, ht3eq,
    vertexWeight_of_degree_three hv] at hkey
  omega

/-- No triangle `v - u - w - v` in a minimal counterexample has a vertex `v` with a
`1`-neighbor. -/
theorem not_triangle_with_degree_one_neighbor (hG : IsMinimalCounterexample G)
    {v u w x : V} (hvu : G.Adj v u) (huw : G.Adj u w) (hwv : G.Adj w v)
    (hvx : G.Adj v x) (hdx : G.degree x = 1) : False := by
  classical
  have hdu2 := two_le_degree_of_two_adj hwv.ne.symm hvu.symm huw
  have hdw2 := two_le_degree_of_two_adj hvu.ne hwv huw.symm
  have hxu : x ≠ u := fun h ↦ by subst h; omega
  have hxw : x ≠ w := fun h ↦ by subst h; omega
  have hnv : G.neighborFinset v = {x, u, w} :=
    neighborFinset_eq_triple ((isSubcubic_def G).mp hG.isSubcubic v) hxu hxw huw.ne
      hvx hvu hwv.symm
  have hdv : G.degree v = 3 := by
    rw [← card_neighborFinset_eq_degree, hnv,
      Finset.card_insert_of_notMem (by simp [hxu, hxw]), Finset.card_pair huw.ne]
  have hsetW : 24 ≤ setWeight G (G.closedNeighborFinset v) := by
    rw [closedNeighborFinset_def, setWeight_insert_of_notMem G (by simp), hnv,
      setWeight_insert_of_notMem G (by simp [hxu, hxw]),
      setWeight_insert_of_notMem G (by simp [huw.ne]), setWeight_singleton,
      vertexWeight_of_degree_three hdv, vertexWeight_of_degree_one hdx]
    have hwu := five_le_vertexWeight hG.isSubcubic u
    have hww := five_le_vertexWeight hG.isSubcubic w
    omega
  have hwc : weightChange G (G.closedNeighborFinset v) ≤ 10 := by
    rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v, hnv,
      Finset.sum_insert (by simp [hxu, hxw]), Finset.sum_insert (by simp [huw.ne]),
      Finset.sum_singleton]
    have hx0 :
        ∑ y ∈ G.neighborFinset x \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) = 0 := by
      rw [neighborFinset_sdiff_closedNeighborFinset_eq_empty_of_degree_one hvx hdx,
        Finset.sum_empty]
    have hu5 :
        ∑ y ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 5 := by
      have hle := innerSum_le_five_mul_card hG.isSubcubic
        (G.neighborFinset u \ G.closedNeighborFinset v)
      have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le_sub_two hvu huw hwv.symm
      have hdu3 := (isSubcubic_def G).mp hG.isSubcubic u
      omega
    have hw5 :
        ∑ y ∈ G.neighborFinset w \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 5 := by
      have hle := innerSum_le_five_mul_card hG.isSubcubic
        (G.neighborFinset w \ G.closedNeighborFinset v)
      have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le_sub_two hwv.symm huw.symm hvu
      have hdw3 := (isSubcubic_def G).mp hG.isSubcubic w
      omega
    omega
  have hkey := hG.keyLemma_singleton v
  omega

private lemma not_triangle_with_two_degree_two (hG : IsMinimalCounterexample G)
    {v u w : V} (hv : G.degree v = 2) (hu : G.degree u = 2)
    (hvu : G.Adj v u) (huw : G.Adj u w) (hwv : G.Adj w v) : False := by
  classical
  have hnv : G.neighborFinset v = {u, w} := neighborFinset_eq_pair hv huw.ne hvu hwv.symm
  have hnu : G.neighborFinset u = {v, w} := neighborFinset_eq_pair hu hwv.ne.symm hvu.symm huw
  have hdw : G.degree w = 3 := by
    obtain ⟨z, hvz, hdz⟩ := hG.exists_degree_three_neighbor v
    have hz : z ∈ G.neighborFinset v := (mem_neighborFinset G v z).mpr hvz
    rw [hnv, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · omega
    · exact hdz
  obtain ⟨w', hww', hdw'⟩ := hG.exists_degree_three_neighbor w
  have hw'v : w' ≠ v := fun h ↦ by subst h; omega
  have hw'u : w' ≠ u := fun h ↦ by subst h; omega
  have hnw : G.neighborFinset w = {v, u, w'} :=
    neighborFinset_eq_triple (by omega) hvu.ne hw'v.symm hw'u.symm hwv huw.symm hww'
  have hsetW : setWeight G (G.closedNeighborFinset v) = 17 := by
    rw [closedNeighborFinset_def, setWeight_insert_of_notMem G (by simp), hnv,
      setWeight_insert_of_notMem G (by simp [huw.ne]), setWeight_singleton,
      vertexWeight_of_degree_two hv, vertexWeight_of_degree_two hu,
      vertexWeight_of_degree_three hdw]
  have hwc : weightChange G (G.closedNeighborFinset v) ≤ 1 := by
    rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v, hnv,
      Finset.sum_insert (by simp [huw.ne]), Finset.sum_singleton]
    have hu0 : G.neighborFinset u \ G.closedNeighborFinset v = ∅ := by
      ext x
      simp only [Finset.mem_sdiff, hnu, Finset.mem_insert, Finset.mem_singleton,
        G.mem_closedNeighborFinset, Finset.notMem_empty, iff_false, not_and, not_not]
      rintro (hx | hx) <;> rw [hx]
      · exact Or.inl rfl
      · exact Or.inr hwv.symm
    have hw_sub : G.neighborFinset w \ G.closedNeighborFinset v ⊆ {w'} := by
      intro x hx
      simp only [Finset.mem_sdiff, hnw, Finset.mem_insert, Finset.mem_singleton,
        G.mem_closedNeighborFinset] at hx
      rcases hx.1 with h | h | h
      · rw [h] at hx; exact absurd (Or.inl rfl) hx.2
      · rw [h] at hx; exact absurd (Or.inr hvu) hx.2
      · rw [h]; exact Finset.mem_singleton_self w'
    have hw1 :
        ∑ y ∈ G.neighborFinset w \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 1 := by
      calc
        _ ≤ ∑ y ∈ ({w'} : Finset V),
              (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) :=
          Finset.sum_le_sum_of_subset hw_sub
        _ = 1 := by simp [hdw']
    rw [hu0, Finset.sum_empty]
    omega
  have hkey := hG.keyLemma_singleton v
  omega

private lemma not_triangle_deg2_deg3_deg3_with_ext_deg2 (hG : IsMinimalCounterexample G)
    {v u w u' : V} (hv : G.degree v = 2) (hu : G.degree u = 3) (hw : G.degree w = 3)
    (hvu : G.Adj v u) (huw : G.Adj u w) (hwv : G.Adj w v)
    (huu' : G.Adj u u') (hu'v : u' ≠ v) (hu'w : u' ≠ w) (hdu' : G.degree u' = 2) : False := by
  classical
  have hnv : G.neighborFinset v = {u, w} := neighborFinset_eq_pair hv huw.ne hvu hwv.symm
  have hnu : G.neighborFinset u = {v, w, u'} :=
    neighborFinset_eq_triple (by omega) hwv.ne.symm hu'v.symm hu'w.symm hvu.symm huw huu'
  have hsetW : setWeight G (G.closedNeighborFinset u) = 22 := by
    rw [closedNeighborFinset_def, setWeight_insert_of_notMem G (by simp), hnu,
      setWeight_insert_of_notMem G (by simp [hwv.ne.symm, hu'v.symm]),
      setWeight_insert_of_notMem G (by simp [hu'w.symm]), setWeight_singleton,
      vertexWeight_of_degree_three hu, vertexWeight_of_degree_two hv,
      vertexWeight_of_degree_three hw, vertexWeight_of_degree_two hdu']
  have hwc : weightChange G (G.closedNeighborFinset u) ≤ 6 := by
    rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free u, hnu,
      Finset.sum_insert (by simp [hwv.ne.symm, hu'v.symm]),
      Finset.sum_insert (by simp [hu'w.symm]), Finset.sum_singleton]
    have hv0 : G.neighborFinset v \ G.closedNeighborFinset u = ∅ := by
      ext x
      simp only [Finset.mem_sdiff, hnv, Finset.mem_insert, Finset.mem_singleton,
        G.mem_closedNeighborFinset, Finset.notMem_empty, iff_false, not_and, not_not]
      rintro (hx | hx) <;> rw [hx]
      · exact Or.inl rfl
      · exact Or.inr huw
    have hw3 :
        ∑ y ∈ G.neighborFinset w \ G.closedNeighborFinset u,
          (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 3 := by
      have hy_ge2 : ∀ y ∈ G.neighborFinset w \ G.closedNeighborFinset u, 2 ≤ G.degree y := by
        intro y hy
        have hwy : G.Adj w y := (mem_neighborFinset G w y).mp (Finset.mem_sdiff.mp hy).1
        have hy1 := hG.one_le_degree y
        by_contra hlt2
        exact hG.not_triangle_with_degree_one_neighbor hwv hvu huw hwy (by omega)
      have hle := innerSum_le_three_mul_card hG.isSubcubic hy_ge2
      have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le_sub_two huw hwv hvu.symm
      omega
    have hu'3 :
        ∑ y ∈ G.neighborFinset u' \ G.closedNeighborFinset u,
          (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 3 := by
      have hy_ge2 : ∀ y ∈ G.neighborFinset u' \ G.closedNeighborFinset u, 2 ≤ G.degree y := by
        intro y hy
        have hu'y : G.Adj u' y := (mem_neighborFinset G u' y).mp (Finset.mem_sdiff.mp hy).1
        have hy1 := hG.one_le_degree y
        by_contra hlt2
        exact hG.not_degree_one_adj_degree_le_two (by omega) hu'y.symm (by omega)
      have hle := innerSum_le_three_mul_card hG.isSubcubic hy_ge2
      have hcard := card_neighborFinset_sdiff_closedNeighborFinset_le huu'
      omega
    rw [hv0, Finset.sum_empty]
    omega
  have hkey := hG.keyLemma_singleton u
  omega

/-- No triangle in a minimal counterexample contains a `2`-vertex. -/
theorem not_triangle_with_degree_two (hG : IsMinimalCounterexample G)
    {v u w : V} (hv : G.degree v = 2) (hvu : G.Adj v u) (huw : G.Adj u w) (hwv : G.Adj w v) :
    False := by
  classical
  have hdu2 := two_le_degree_of_two_adj hwv.ne.symm hvu.symm huw
  have hdw2 := two_le_degree_of_two_adj hvu.ne hwv huw.symm
  have hdu3 := (isSubcubic_def G).mp hG.isSubcubic u
  have hdw3 := (isSubcubic_def G).mp hG.isSubcubic w
  by_cases hdu : G.degree u = 2
  · exact hG.not_triangle_with_two_degree_two hv hdu hvu huw hwv
  by_cases hdw : G.degree w = 2
  · exact hG.not_triangle_with_two_degree_two hv hdw hwv.symm huw.symm hvu.symm
  have hdu_eq3 : G.degree u = 3 := by omega
  have hdw_eq3 : G.degree w = 3 := by omega
  obtain ⟨u', huu', hu'v, hu'w⟩ := exists_third_neighbor hdu_eq3 hwv.ne.symm hvu.symm huw
  obtain ⟨w', hww', hw'v, hw'u⟩ := exists_third_neighbor hdw_eq3 hvu.ne hwv huw.symm
  have hdu'_ne1 : G.degree u' ≠ 1 := fun h1 ↦
    hG.not_triangle_with_degree_one_neighbor huw hwv hvu huu' h1
  have hdw'_ne1 : G.degree w' ≠ 1 := fun h1 ↦
    hG.not_triangle_with_degree_one_neighbor hwv hvu huw hww' h1
  by_cases hdu'2 : G.degree u' = 2
  · exact hG.not_triangle_deg2_deg3_deg3_with_ext_deg2 hv hdu_eq3 hdw_eq3 hvu huw hwv huu'
      hu'v hu'w hdu'2
  by_cases hdw'2 : G.degree w' = 2
  · exact hG.not_triangle_deg2_deg3_deg3_with_ext_deg2 hv hdw_eq3 hdu_eq3 hwv.symm huw.symm hvu.symm
      hww' hw'v hw'u hdw'2
  have hdu'3 : G.degree u' = 3 := by
    have := hG.one_le_degree u'
    have := (isSubcubic_def G).mp hG.isSubcubic u'
    omega
  have hdw'3 : G.degree w' = 3 := by
    have := hG.one_le_degree w'
    have := (isSubcubic_def G).mp hG.isSubcubic w'
    omega
  have hnv : G.neighborFinset v = {u, w} := neighborFinset_eq_pair hv huw.ne hvu hwv.symm
  have hnu : G.neighborFinset u = {v, w, u'} :=
    neighborFinset_eq_triple (by omega) hwv.ne.symm (Ne.symm hu'v) (Ne.symm hu'w) hvu.symm huw huu'
  have hnw : G.neighborFinset w = {v, u, w'} :=
    neighborFinset_eq_triple (by omega) hvu.ne (Ne.symm hw'v) (Ne.symm hw'u) hwv huw.symm hww'
  have hsetW : setWeight G (G.closedNeighborFinset v) = 16 := by
    rw [closedNeighborFinset_def, setWeight_insert_of_notMem G (by simp), hnv,
      setWeight_insert_of_notMem G (by simp [huw.ne]), setWeight_singleton,
      vertexWeight_of_degree_two hv, vertexWeight_of_degree_three hdu_eq3,
      vertexWeight_of_degree_three hdw_eq3]
  have hwc : weightChange G (G.closedNeighborFinset v) ≤ 2 := by
    rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v, hnv,
      Finset.sum_insert (by simp [huw.ne]), Finset.sum_singleton]
    have hu_sub : G.neighborFinset u \ G.closedNeighborFinset v ⊆ {u'} := by
      intro x hx
      simp only [Finset.mem_sdiff, hnu, Finset.mem_insert, Finset.mem_singleton,
        G.mem_closedNeighborFinset] at hx
      rcases hx.1 with h | h | h
      · rw [h] at hx; exact absurd (Or.inl rfl) hx.2
      · rw [h] at hx; exact absurd (Or.inr hwv.symm) hx.2
      · rw [h]; exact Finset.mem_singleton_self u'
    have hw_sub : G.neighborFinset w \ G.closedNeighborFinset v ⊆ {w'} := by
      intro x hx
      simp only [Finset.mem_sdiff, hnw, Finset.mem_insert, Finset.mem_singleton,
        G.mem_closedNeighborFinset] at hx
      rcases hx.1 with h | h | h
      · rw [h] at hx; exact absurd (Or.inl rfl) hx.2
      · rw [h] at hx; exact absurd (Or.inr hvu) hx.2
      · rw [h]; exact Finset.mem_singleton_self w'
    have hu1 :
        ∑ y ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 1 := by
      calc
        _ ≤ ∑ y ∈ ({u'} : Finset V),
              (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) :=
          Finset.sum_le_sum_of_subset hu_sub
        _ = 1 := by simp [hdu'3]
    have hw1 :
        ∑ y ∈ G.neighborFinset w \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) ≤ 1 := by
      calc
        _ ≤ ∑ y ∈ ({w'} : Finset V),
              (vertexWeightOfDegree (G.degree y - 1) - vertexWeightOfDegree (G.degree y)) :=
          Finset.sum_le_sum_of_subset hw_sub
        _ = 1 := by simp [hdw'3]
    omega
  have hkey := hG.keyLemma_singleton v
  omega

/-- No path `v - u - w` of three `3`-vertices in a minimal counterexample has `v` adjacent to a
`1`-vertex while `u` has no `1`-neighbor. -/
theorem not_path_three_three_three_with_one_neighbor (hG : IsMinimalCounterexample G)
    {v u w x : V} (hvw : v ≠ w) (hvu : G.Adj v u) (huw : G.Adj u w)
    (hdv : G.degree v = 3) (hdu : G.degree u = 3) (hdw : G.degree w = 3)
    (hvx : G.Adj v x) (hdx : G.degree x = 1) (hu_no1 : degreeNeighborCount G 1 u = 0) :
    False := by
  classical
  have hxu : x ≠ u := fun h ↦ by subst h; omega
  obtain ⟨y, hvy, hyx, hyu⟩ := exists_third_neighbor hdv hxu hvx hvu
  have hdy : G.degree y = 3 := by
    have hy1 := hG.one_le_degree y
    have hy3 := (isSubcubic_def G).mp hG.isSubcubic y
    have hne1 : G.degree y ≠ 1 := fun hdy1 ↦
      hG.not_two_degree_one_neighbors (Ne.symm hyx) hvx hdx hvy hdy1
    have hne2 : G.degree y ≠ 2 := fun hdy2 ↦
      hG.not_degree_three_with_one_and_two_neighbor hdv hvx hdx hvy hdy2
    omega
  have hnv : G.neighborFinset v = {x, u, y} :=
    neighborFinset_eq_triple (by omega) hxu (Ne.symm hyx) (Ne.symm hyu) hvx hvu hvy
  have hsetW : setWeight G (G.closedNeighborFinset v) = 24 := by
    rw [closedNeighborFinset_def, setWeight_insert_of_notMem G (by simp), hnv,
      setWeight_insert_of_notMem G (by simp [hxu, Ne.symm hyx]),
      setWeight_insert_of_notMem G (by simp [Ne.symm hyu]), setWeight_singleton,
      vertexWeight_of_degree_three hdv, vertexWeight_of_degree_one hdx,
      vertexWeight_of_degree_three hdu, vertexWeight_of_degree_three hdy]
  have hw_mem_Su : w ∈ G.neighborFinset u \ G.closedNeighborFinset v := by
    refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G u w).mpr huw, ?_⟩
    rw [G.mem_closedNeighborFinset]
    rintro (h | hvw_adj)
    · exact hvw h.symm
    · exact hG.not_triangle_with_degree_one_neighbor hvu huw hvw_adj.symm hvx hdx
  have hwc : weightChange G (G.closedNeighborFinset v) ≤ 10 := by
    rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v, hnv,
      Finset.sum_insert (by simp [hxu, Ne.symm hyx]), Finset.sum_insert (by simp [Ne.symm hyu]),
      Finset.sum_singleton]
    have hx0 :
        ∑ z ∈ G.neighborFinset x \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree z - 1) - vertexWeightOfDegree (G.degree z)) = 0 := by
      rw [neighborFinset_sdiff_closedNeighborFinset_eq_empty_of_degree_one hvx hdx,
        Finset.sum_empty]
    have hu4 :
        ∑ z ∈ G.neighborFinset u \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree z - 1) - vertexWeightOfDegree (G.degree z)) ≤ 4 := by
      have hcard : (G.neighborFinset u \ G.closedNeighborFinset v).card ≤ 2 := by
        have := card_neighborFinset_sdiff_closedNeighborFinset_le hvu
        omega
      rw [← Finset.add_sum_erase _ _ hw_mem_Su]
      have hterm_w :
          vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w) = 1 :=
        singleEdgeGain_eq_one_of_eq_three hdw
      have hrest_deg :
          ∀ z ∈ (G.neighborFinset u \ G.closedNeighborFinset v).erase w, 2 ≤ G.degree z := by
        intro z hz
        have hzS : z ∈ G.neighborFinset u \ G.closedNeighborFinset v := (Finset.mem_erase.mp hz).2
        have huz : G.Adj u z := (mem_neighborFinset G u z).mp (Finset.mem_sdiff.mp hzS).1
        have hz1 := hG.one_le_degree z
        by_contra hlt2
        have := pos_degreeNeighborCount_of_adj huz (by omega : G.degree z = 1)
        omega
      have hrest := innerSum_le_three_mul_card hG.isSubcubic hrest_deg
      have hcard_er : ((G.neighborFinset u \ G.closedNeighborFinset v).erase w).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hw_mem_Su]
        omega
      omega
    have hy6 :
        ∑ z ∈ G.neighborFinset y \ G.closedNeighborFinset v,
          (vertexWeightOfDegree (G.degree z - 1) - vertexWeightOfDegree (G.degree z)) ≤ 6 := by
      have hcard : (G.neighborFinset y \ G.closedNeighborFinset v).card ≤ 2 := by
        have := card_neighborFinset_sdiff_closedNeighborFinset_le hvy
        omega
      by_cases hex : ∃ z₁ ∈ G.neighborFinset y \ G.closedNeighborFinset v, G.degree z₁ = 1
      · obtain ⟨z₁, hz₁S, hdz₁⟩ := hex
        rw [← Finset.add_sum_erase _ _ hz₁S]
        have hterm1 :
            vertexWeightOfDegree (G.degree z₁ - 1) - vertexWeightOfDegree (G.degree z₁) = 5 := by
          simp [hdz₁]
        have hyz₁ : G.Adj y z₁ := (mem_neighborFinset G y z₁).mp (Finset.mem_sdiff.mp hz₁S).1
        have hrest :
            ∑ z ∈ (G.neighborFinset y \ G.closedNeighborFinset v).erase z₁,
              (vertexWeightOfDegree (G.degree z - 1) - vertexWeightOfDegree (G.degree z)) ≤ 1 := by
          have hcard_er : ((G.neighborFinset y \ G.closedNeighborFinset v).erase z₁).card ≤ 1 := by
            rw [Finset.card_erase_of_mem hz₁S]
            omega
          calc
            _ ≤ ∑ _z ∈ (G.neighborFinset y \ G.closedNeighborFinset v).erase z₁, 1 := by
              refine Finset.sum_le_sum fun z hz ↦ ?_
              have hne : z ≠ z₁ := (Finset.mem_erase.mp hz).1
              have hzS : z ∈ G.neighborFinset y \ G.closedNeighborFinset v :=
                (Finset.mem_erase.mp hz).2
              have hyz : G.Adj y z := (mem_neighborFinset G y z).mp (Finset.mem_sdiff.mp hzS).1
              have hz1 := hG.one_le_degree z
              have hz3 := (isSubcubic_def G).mp hG.isSubcubic z
              have hne1 : G.degree z ≠ 1 := fun hdz1' ↦
                hG.not_two_degree_one_neighbors hne hyz hdz1' hyz₁ hdz₁
              have hne2 : G.degree z ≠ 2 := fun hdz2 ↦
                hG.not_degree_three_with_one_and_two_neighbor hdy hyz₁ hdz₁ hyz hdz2
              have hdz3 : G.degree z = 3 := by omega
              rw [singleEdgeGain_eq_one_of_eq_three hdz3]
            _ = ((G.neighborFinset y \ G.closedNeighborFinset v).erase z₁).card := by simp
            _ ≤ 1 := hcard_er
        omega
      · push Not at hex
        have hdeg2 : ∀ z ∈ G.neighborFinset y \ G.closedNeighborFinset v, 2 ≤ G.degree z := by
          intro z hz
          have h1 := hG.one_le_degree z
          have hne1 := hex z hz
          omega
        have hle := innerSum_le_three_mul_card hG.isSubcubic hdeg2
        omega
    omega
  have hkey := hG.keyLemma_singleton v
  omega

/-- Bundled statement of all six forbidden local configurations for a minimal counterexample. -/
theorem claim_vcond (hG : IsMinimalCounterexample G) :
    (∀ v : V, degreeNeighborCount G 1 v ≤ 1) ∧
    (∀ v : V, ∃ u : V, G.Adj v u ∧ G.degree u = 3) ∧
    (∀ ⦃v u w : V⦄, G.degree v = 3 → G.Adj v u → G.degree u = 1 →
      G.Adj v w → G.degree w = 2 → False) ∧
    (∀ ⦃v u w x : V⦄, G.Adj v u → G.Adj u w → G.Adj w v →
      G.Adj v x → G.degree x = 1 → False) ∧
    (∀ ⦃v u w : V⦄, G.degree v = 2 → G.Adj v u → G.Adj u w → G.Adj w v → False) ∧
    (∀ ⦃v u w x : V⦄, v ≠ w → G.Adj v u → G.Adj u w →
      G.degree v = 3 → G.degree u = 3 → G.degree w = 3 →
      G.Adj v x → G.degree x = 1 → degreeNeighborCount G 1 u = 0 → False) :=
  ⟨hG.degreeNeighborCount_one_le_one,
   hG.exists_degree_three_neighbor,
   fun _ _ _ ↦ hG.not_degree_three_with_one_and_two_neighbor,
   fun _ _ _ _ ↦ hG.not_triangle_with_degree_one_neighbor,
   fun _ _ _ ↦ hG.not_triangle_with_degree_two,
   fun _ _ _ _ ↦ hG.not_path_three_three_three_with_one_neighbor⟩

end IsMinimalCounterexample

end Papers.arxiv_2112_11720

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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2112_11720.ForbiddenConfigs

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Structure Between $2$-Vertices and $3$-Vertices in a Minimal Counterexample

Formalizes the partition of a $1$-vertex-free minimal counterexample into $A_0, A_1, A_2, B_0, B_1$,
the $2$-step $2$-neighbor bounds and neighborhood classifications (Claim 2.3, ),
and the existence of $A_2$-vertices, a structured cycle in $G[A_2 \cup B_1]$, and $5$-cycles for
pairs of $A_2$-vertices with a common $B_0$-neighbor (Claim 2.4, ) from Cho,
Choi, Kwon, and Park (`arXiv:2112.11720`), using only standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_11720`:

- **Vertex partition**: `isIndepSet_setB_zero`,
  `IsMinimalCounterexample.degree_eq_two_or_three_of_no_deg_one`,
  `IsMinimalCounterexample.setA_three_eq_empty`,
  `IsMinimalCounterexample.setB_two_eq_empty`,
  `IsMinimalCounterexample.mem_partition_AB`,
  `IsMinimalCounterexample.exists_unique_setB_one_neighbor`.
- **Claim 2.3**:
  `IsMinimalCounterexample.one_le_card_twoStepDegreeTwoFinset_of_mem_setB_one`,
  `IsMinimalCounterexample.mem_setB_one_of_adj_setB_one`,
  `IsMinimalCounterexample.mem_setA_two_of_adj_setB_one`,
  `IsMinimalCounterexample.exists_setB_one_and_setA_two_neighbors_of_mem_setB_one`,
  `IsMinimalCounterexample.succ_le_card_twoStepDegreeTwoFinset_of_mem_setA`,
  `IsMinimalCounterexample.neighbors_of_mem_setA_two`,
  `IsMinimalCounterexample.not_adj_setA_zero_setA_two`,
  `IsMinimalCounterexample.exists_setB_one_neighbor_of_mem_setA_two`,
  `IsMinimalCounterexample.mem_setA_two_of_adj_setA_two_with_setB_zero`,
  `IsMinimalCounterexample.exists_setB_zero_neighbor_of_setA_two_unique_setB_one`,
  `IsMinimalCounterexample.mem_setA_two_of_adj_setA_one_adj_setA_zero`,
  `IsMinimalCounterexample.exists_setA_one_neighbor_with_setA_two_of_mem_setA_zero`.
- **Claim 2.4**:
  `GoodCycle`,
  `IsMinimalCounterexample.setA_two_nonempty`,
  `IsMinimalCounterexample.exists_goodCycle`,
  `IsMinimalCounterexample.five_cycle_of_common_setB_zero_neighbor`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.11720`):
- Section 2, lines 496–582: partition into $A_0, A_1, A_2, B_0, B_1$,
  `\begin{claim}` (Claim 2.3), and `\begin{claim}` (Claim 2.4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 1. Partition into $A_0, A_1, A_2, B_0, B_1$ -/

section LocalHelpers

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma pos_degreeNeighborCount_of_adj {k : ℕ} {v u : V}
    (hvu : G.Adj v u) (hdu : G.degree u = k) : 1 ≤ degreeNeighborCount G k v := by
  rw [degreeNeighborCount_def]
  exact Finset.card_pos.mpr ⟨u, (mem_degreeNeighborFinset G k v u).mpr ⟨hvu, hdu⟩⟩

private lemma degreeNeighborCount_one_eq_zero (hno1 : ∀ v : V, G.degree v ≠ 1) (v : V) :
    degreeNeighborCount G 1 v = 0 := by
  rw [degreeNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_degreeNeighborFinset] at hu
  exact hno1 u hu.2

private lemma exists_unique_of_card_eq_one {s : Finset V} (hcard : s.card = 1) :
    ∃! x : V, x ∈ s := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  exact ⟨x, by simp [hx], fun y hy ↦ by simpa [hx] using hy⟩

private lemma exists_pair_of_card_eq_two {s : Finset V} (hcard : s.card = 2) :
    ∃ a b : V, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ ∀ x ∈ s, x = a ∨ x = b := by
  classical
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hcard
  exact ⟨a, b, hab, by simp [hs], by simp [hs], fun x hx ↦ by simpa [hs] using hx⟩

private lemma neighborFinset_eq_pair [DecidableEq V] {v a b : V}
    (hd : G.degree v = 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rw [mem_neighborFinset]
    · exact ha
    · exact hb
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_neighborFinset_eq_degree, hd, Finset.card_pair hab]

private lemma neighborFinset_eq_triple [DecidableEq V] {v a b c : V}
    (hd : G.degree v = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> rw [mem_neighborFinset]
    · exact ha
    · exact hb
    · exact hc
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_neighborFinset_eq_degree, hd, hcard3]

end LocalHelpers

section Partition

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- In any finite graph, $B_0$ is an independent set. -/
theorem isIndepSet_setB_zero (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsIndepSet (setB G 0 : Set V) := by
  intro v hv u hu _ hvu
  rw [Finset.mem_coe, mem_setB] at hv hu
  have hpos := pos_degreeNeighborCount_of_adj hvu hu.1
  omega

namespace IsMinimalCounterexample

/-- If a minimal counterexample has no `1`-vertices, every vertex has degree `2` or `3`. -/
theorem degree_eq_two_or_three_of_no_deg_one (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (v : V) : G.degree v = 2 ∨ G.degree v = 3 := by
  have h1 := hG.one_le_degree v
  have h3 := (isSubcubic_def G).mp hG.isSubcubic v
  have hne := hno1 v
  omega

private lemma degreeNeighborCount_two_add_three (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (v : V) :
    degreeNeighborCount G 2 v + degreeNeighborCount G 3 v = G.degree v := by
  have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic v
  have h1 := degreeNeighborCount_one_eq_zero hno1 v
  omega

/-- No vertex in a minimal counterexample lies in $A_3$. -/
theorem setA_three_eq_empty (hG : IsMinimalCounterexample G) : setA G 3 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_setA] at hv
  have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic v
  have ht3 := hG.one_le_degreeNeighborCount_three v
  omega

/-- No vertex in a minimal counterexample lies in $B_2$. -/
theorem setB_two_eq_empty (hG : IsMinimalCounterexample G) : setB G 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_setB] at hv
  have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic v
  have ht3 := hG.one_le_degreeNeighborCount_three v
  omega

/-- Without `1`-vertices, $V(G)$ is partitioned into $A_0, A_1, A_2, B_0, B_1$. -/
theorem mem_partition_AB (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (v : V) :
    v ∈ setA G 0 ∨ v ∈ setA G 1 ∨ v ∈ setA G 2 ∨ v ∈ setB G 0 ∨ v ∈ setB G 1 := by
  have hadd := hG.degreeNeighborCount_two_add_three hno1 v
  have ht3 := hG.one_le_degreeNeighborCount_three v
  rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 v with hd2 | hd3
  · rcases (by omega : degreeNeighborCount G 2 v = 0 ∨ degreeNeighborCount G 2 v = 1) with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((mem_setB G 0 v).mpr ⟨hd2, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((mem_setB G 1 v).mpr ⟨hd2, h⟩))))
  · rcases (by omega :
      degreeNeighborCount G 2 v = 0 ∨ degreeNeighborCount G 2 v = 1 ∨
        degreeNeighborCount G 2 v = 2) with h | h | h
    · exact Or.inl ((mem_setA G 0 v).mpr ⟨hd3, h⟩)
    · exact Or.inr (Or.inl ((mem_setA G 1 v).mpr ⟨hd3, h⟩))
    · exact Or.inr (Or.inr (Or.inl ((mem_setA G 2 v).mpr ⟨hd3, h⟩)))

/-- Every `2`-neighbor of a $B_1$-vertex also lies in $B_1$. -/
theorem mem_setB_one_of_adj_setB_one (hG : IsMinimalCounterexample G)
    {v u : V} (hv : v ∈ setB G 1) (hvu : G.Adj v u) (hdu : G.degree u = 2) :
    u ∈ setB G 1 := by
  rw [mem_setB] at hv ⊢
  have ht2 := pos_degreeNeighborCount_of_adj hvu.symm hv.1
  have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic u
  have ht3 := hG.one_le_degreeNeighborCount_three u
  exact ⟨hdu, by omega⟩

/-- Every $B_1$-vertex has a unique $B_1$-neighbor (its unique `2`-neighbor) and a unique
`3`-neighbor, so $G[B_1]$ is a disjoint union of $K_2$'s. -/
theorem exists_unique_setB_one_neighbor (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} (hv : v ∈ setB G 1) :
    (∃! u : V, u ∈ setB G 1 ∧ G.Adj v u) ∧ (∃! w : V, G.degree w = 3 ∧ G.Adj v w) := by
  have hv' := (mem_setB G 1 v).mp hv
  have hadd := hG.degreeNeighborCount_two_add_three hno1 v
  obtain ⟨u, hu, hu_uniq⟩ := exists_unique_of_card_eq_one
    (by rw [← degreeNeighborCount_def]; exact hv'.2 : (degreeNeighborFinset G 2 v).card = 1)
  obtain ⟨w, hw, hw_uniq⟩ := exists_unique_of_card_eq_one
    (by rw [← degreeNeighborCount_def]; omega : (degreeNeighborFinset G 3 v).card = 1)
  rw [mem_degreeNeighborFinset] at hu hw
  refine ⟨⟨u, ⟨hG.mem_setB_one_of_adj_setB_one hv hu.1 hu.2, hu.1⟩, fun x hx ↦ ?_⟩,
    ⟨w, ⟨hw.2, hw.1⟩, fun y hy ↦ ?_⟩⟩
  · exact hu_uniq x ((mem_degreeNeighborFinset G 2 v x).mpr ⟨hx.2, ((mem_setB G 1 x).mp hx.1).1⟩)
  · exact hw_uniq y ((mem_degreeNeighborFinset G 3 v y).mpr ⟨hy.2, hy.1⟩)

/-! ### 2. Claim 2.3: $2$-Step $2$-Neighbors and Local Neighborhoods -/

private lemma weightChange_closedNeighborFinset_le_twoStep (hG : IsMinimalCounterexample G)
    [DecidableEq V] (hno1 : ∀ v : V, G.degree v ≠ 1) (v : V) :
    weightChange G (G.closedNeighborFinset v) ≤
      degreeNeighborCount G 2 v + 2 * degreeNeighborCount G 3 v +
        2 * (twoStepDegreeTwoFinset G v).card := by
  let B : Finset V :=
    (G.neighborFinset v).biUnion fun u ↦ G.neighborFinset u \ G.closedNeighborFinset v
  have hdisj := pairwiseDisjoint_neighborFinset_sdiff_closedNeighborFinset hG.isC4Free v
  have hwc : weightChange G (G.closedNeighborFinset v) =
      ∑ w ∈ B, (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) := by
    rw [weightChange_closedNeighborFinset_eq_sum hG.isSubcubic hG.isC4Free v,
      Finset.sum_biUnion hdisj]
  have hfilter : B.filter (fun w ↦ G.degree w = 2) = twoStepDegreeTwoFinset G v := by
    ext w
    simp only [B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sdiff, mem_neighborFinset,
      G.mem_closedNeighborFinset, mem_twoStepDegreeTwoFinset, isTwoStepNeighbor_iff, not_or]
    constructor
    · rintro ⟨⟨u, hvu, huw, hwv, _⟩, hdw⟩
      exact ⟨⟨hwv, u, hvu, huw⟩, hdw⟩
    · rintro ⟨⟨hwv, u, hvu, huw⟩, hdw⟩
      exact ⟨⟨u, hvu, huw, hwv, fun hvw ↦
        hG.not_triangle_with_degree_two hdw huw.symm hvu.symm hvw⟩, hdw⟩
  have hsum_B :
      ∑ w ∈ B, (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) =
        B.card + 2 * (twoStepDegreeTwoFinset G v).card := by
    have hcongr :
        ∑ w ∈ B, (vertexWeightOfDegree (G.degree w - 1) - vertexWeightOfDegree (G.degree w)) =
          ∑ w ∈ B, (1 + if G.degree w = 2 then 2 else 0) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 w with h | h <;> simp [h]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
      hfilter]
  have hcard_B : B.card ≤ degreeNeighborCount G 2 v + 2 * degreeNeighborCount G 3 v := by
    rw [Finset.card_biUnion hdisj]
    have hpart : G.neighborFinset v = degreeNeighborFinset G 2 v ∪ degreeNeighborFinset G 3 v := by
      ext u
      simp only [Finset.mem_union, mem_degreeNeighborFinset, mem_neighborFinset]
      refine ⟨fun hvu ↦ ?_, fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 u with h2 | h3
      · exact Or.inl ⟨hvu, h2⟩
      · exact Or.inr ⟨hvu, h3⟩
    have hd23 : Disjoint (degreeNeighborFinset G 2 v) (degreeNeighborFinset G 3 v) := by
      rw [Finset.disjoint_left]
      intro u h2 h3; rw [mem_degreeNeighborFinset] at h2 h3; omega
    rw [hpart, Finset.sum_union hd23]
    have h2 : ∑ u ∈ degreeNeighborFinset G 2 v,
        (G.neighborFinset u \ G.closedNeighborFinset v).card ≤ degreeNeighborCount G 2 v :=
      calc _ ≤ ∑ _u ∈ degreeNeighborFinset G 2 v, 1 := Finset.sum_le_sum fun u hu ↦ by
              rw [mem_degreeNeighborFinset] at hu
              have := card_neighborFinset_sdiff_closedNeighborFinset_le hu.1; omega
        _ = degreeNeighborCount G 2 v := by simp [degreeNeighborCount_def]
    have h3 : ∑ u ∈ degreeNeighborFinset G 3 v,
        (G.neighborFinset u \ G.closedNeighborFinset v).card ≤ 2 * degreeNeighborCount G 3 v :=
      calc _ ≤ ∑ _u ∈ degreeNeighborFinset G 3 v, 2 := Finset.sum_le_sum fun u hu ↦ by
              rw [mem_degreeNeighborFinset] at hu
              have := card_neighborFinset_sdiff_closedNeighborFinset_le hu.1; omega
        _ = 2 * degreeNeighborCount G 3 v := by simp [degreeNeighborCount_def, mul_comm]
    omega
  omega

/-- Claim 2.3(i), first part: every $B_1$-vertex has at least one $2$-step $2$-neighbor. -/
theorem one_le_card_twoStepDegreeTwoFinset_of_mem_setB_one (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} (hv : v ∈ setB G 1) :
    1 ≤ (twoStepDegreeTwoFinset G v).card := by
  classical
  have hv' := (mem_setB G 1 v).mp hv
  have h1 := degreeNeighborCount_one_eq_zero hno1 v
  have hadd := hG.degreeNeighborCount_two_add_three hno1 v
  have hkey := hG.keyLemma_singleton v
  rw [setWeight_closedNeighborFinset_eq hG.isSubcubic v, h1, hv'.2,
    vertexWeight_of_degree_two hv'.1] at hkey
  have hwc := hG.weightChange_closedNeighborFinset_le_twoStep hno1 v
  rw [hv'.2] at hwc
  omega

/-- Every `3`-neighbor of a $B_1$-vertex lies in $A_2$. -/
theorem mem_setA_two_of_adj_setB_one (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v w : V}
    (hv : v ∈ setB G 1) (hvw : G.Adj v w) (hdw : G.degree w = 3) :
    w ∈ setA G 2 := by
  classical
  have hv' := (mem_setB G 1 v).mp hv
  obtain ⟨⟨v₁, ⟨hv₁B1, hvv₁⟩, _⟩, _⟩ := hG.exists_unique_setB_one_neighbor hno1 hv
  have hv₁' := (mem_setB G 1 v₁).mp hv₁B1
  have hv₁w : v₁ ≠ w := fun h ↦ by subst h; omega
  have hnv : G.neighborFinset v = {v₁, w} := neighborFinset_eq_pair hv'.1 hv₁w hvv₁ hvw
  have hpos := hG.one_le_card_twoStepDegreeTwoFinset_of_mem_setB_one hno1 hv
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (twoStepDegreeTwoFinset G v).card)
  rw [mem_twoStepDegreeTwoFinset, isTwoStepNeighbor_iff] at hz
  obtain ⟨⟨hzv, u, hvu, huz⟩, hdz⟩ := hz
  have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hvu
  rw [hnv, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  have hpair : 2 ≤ degreeNeighborCount G 2 u := by
    have hsub : ({v, z} : Finset V) ⊆ degreeNeighborFinset G 2 u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [mem_degreeNeighborFinset]
      · exact ⟨hvu.symm, hv'.1⟩
      · exact ⟨huz, hdz⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair hzv.symm, ← degreeNeighborCount_def] at hcard
  rcases hu_mem with rfl | rfl
  · omega
  · have hsum := sum_degreeNeighborCount_eq_degree hG.isSubcubic u
    have ht3 := hG.one_le_degreeNeighborCount_three u
    exact (mem_setA G 2 u).mpr ⟨hdw, by omega⟩

/-- Claim 2.3(i), second part: every $B_1$-vertex has a $B_1$-neighbor and an $A_2$-neighbor. -/
theorem exists_setB_one_and_setA_two_neighbors_of_mem_setB_one (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} (hv : v ∈ setB G 1) :
    (∃ u ∈ setB G 1, G.Adj v u) ∧ (∃ w ∈ setA G 2, G.Adj v w) := by
  obtain ⟨⟨u, ⟨huB1, hvu⟩, _⟩, ⟨w, ⟨hdw, hvw⟩, _⟩⟩ :=
    hG.exists_unique_setB_one_neighbor hno1 hv
  exact ⟨⟨u, huB1, hvu⟩, ⟨w, hG.mem_setA_two_of_adj_setB_one hno1 hv hvw hdw, hvw⟩⟩

/-- Claim 2.3(ii): every $A_i$-vertex has at least $i + 1$ $2$-step $2$-neighbors. -/
theorem succ_le_card_twoStepDegreeTwoFinset_of_mem_setA (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {i : ℕ} {v : V} (hv : v ∈ setA G i) :
    i + 1 ≤ (twoStepDegreeTwoFinset G v).card := by
  classical
  have hv' := (mem_setA G i v).mp hv
  have h1 := degreeNeighborCount_one_eq_zero hno1 v
  have hadd := hG.degreeNeighborCount_two_add_three hno1 v
  have hkey := hG.keyLemma_singleton v
  rw [setWeight_closedNeighborFinset_eq hG.isSubcubic v, h1, hv'.2,
    vertexWeight_of_degree_three hv'.1] at hkey
  have hwc := hG.weightChange_closedNeighborFinset_le_twoStep hno1 v
  rw [hv'.2] at hwc
  omega

private lemma card_twoStepDegreeTwoFinset_le_sum_degreeNeighborCount_two (v : V) :
    (twoStepDegreeTwoFinset G v).card ≤
      ∑ u ∈ G.neighborFinset v, degreeNeighborCount G 2 u := by
  classical
  have hsub : twoStepDegreeTwoFinset G v ⊆
      (G.neighborFinset v).biUnion fun u ↦ degreeNeighborFinset G 2 u := by
    intro w hw
    rw [mem_twoStepDegreeTwoFinset, isTwoStepNeighbor_iff] at hw
    obtain ⟨⟨_, u, hvu, huw⟩, hdw⟩ := hw
    exact Finset.mem_biUnion.mpr
      ⟨u, (mem_neighborFinset G v u).mpr hvu, (mem_degreeNeighborFinset G 2 u w).mpr ⟨huw, hdw⟩⟩
  calc (twoStepDegreeTwoFinset G v).card
      ≤ ((G.neighborFinset v).biUnion fun u ↦ degreeNeighborFinset G 2 u).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ G.neighborFinset v, (degreeNeighborFinset G 2 u).card := Finset.card_biUnion_le
    _ = ∑ u ∈ G.neighborFinset v, degreeNeighborCount G 2 u := by
        simp only [degreeNeighborCount_def]

/-- Claim 2.3(ii)-1: every $A_2$-vertex has a unique `3`-neighbor `u₃` and two distinct
`2`-neighbors `u₁, u₂` whose classes are `(A₂, B₁, B₁)`, `(A₁, B₁, B₁)`, or `(A₂, B₀, B₁)`. -/
theorem neighbors_of_mem_setA_two (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} (hv : v ∈ setA G 2) :
    ∃ u₃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₃ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧
      G.degree u₃ = 3 ∧ G.degree u₁ = 2 ∧ G.degree u₂ = 2 ∧
      (∀ w : V, G.Adj v w → w = u₃ ∨ w = u₁ ∨ w = u₂) ∧
      ((u₃ ∈ setA G 2 ∧ u₁ ∈ setB G 1 ∧ u₂ ∈ setB G 1) ∨
       (u₃ ∈ setA G 1 ∧ u₁ ∈ setB G 1 ∧ u₂ ∈ setB G 1) ∨
       (u₃ ∈ setA G 2 ∧
         ((u₁ ∈ setB G 0 ∧ u₂ ∈ setB G 1) ∨ (u₁ ∈ setB G 1 ∧ u₂ ∈ setB G 0)))) := by
  classical
  have hv' := (mem_setA G 2 v).mp hv
  have hadd := hG.degreeNeighborCount_two_add_three hno1 v
  obtain ⟨u₃, hu₃, _⟩ := exists_unique_of_card_eq_one
    (by rw [← degreeNeighborCount_def]; omega : (degreeNeighborFinset G 3 v).card = 1)
  obtain ⟨u₁, u₂, hu12, hu₁, hu₂, _⟩ := exists_pair_of_card_eq_two
    (by rw [← degreeNeighborCount_def]; exact hv'.2 : (degreeNeighborFinset G 2 v).card = 2)
  rw [mem_degreeNeighborFinset] at hu₃ hu₁ hu₂
  have h31 : u₃ ≠ u₁ := fun h ↦ by subst h; omega
  have h32 : u₃ ≠ u₂ := fun h ↦ by subst h; omega
  have hnv : G.neighborFinset v = {u₃, u₁, u₂} :=
    neighborFinset_eq_triple hv'.1 h31 h32 hu12 hu₃.1 hu₁.1 hu₂.1
  have hall : ∀ w : V, G.Adj v w → w = u₃ ∨ w = u₁ ∨ w = u₂ := fun w hvw ↦ by
    have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
    rw [hnv] at hw; simpa [Finset.mem_insert, Finset.mem_singleton] using hw
  have h3le := hG.succ_le_card_twoStepDegreeTwoFinset_of_mem_setA hno1 hv
  have hsum := card_twoStepDegreeTwoFinset_le_sum_degreeNeighborCount_two (G := G) v
  rw [hnv, Finset.sum_insert (by simp [h31, h32]), Finset.sum_insert (by simp [hu12]),
    Finset.sum_singleton] at hsum
  have hle3 : degreeNeighborCount G 2 u₃ ≤ 2 := by
    have := hG.degreeNeighborCount_two_add_three hno1 u₃
    have := hG.one_le_degreeNeighborCount_three u₃; omega
  have hle1 : degreeNeighborCount G 2 u₁ ≤ 1 := by
    have := hG.degreeNeighborCount_two_add_three hno1 u₁
    have := hG.one_le_degreeNeighborCount_three u₁; omega
  have hle2 : degreeNeighborCount G 2 u₂ ≤ 1 := by
    have := hG.degreeNeighborCount_two_add_three hno1 u₂
    have := hG.one_le_degreeNeighborCount_three u₂; omega
  refine ⟨u₃, u₁, u₂, hu12, hu₃.1, hu₁.1, hu₂.1, hu₃.2, hu₁.2, hu₂.2, hall, ?_⟩
  rcases (by omega :
      (degreeNeighborCount G 2 u₃ = 2 ∧ degreeNeighborCount G 2 u₁ = 1 ∧
        degreeNeighborCount G 2 u₂ = 1) ∨
      (degreeNeighborCount G 2 u₃ = 1 ∧ degreeNeighborCount G 2 u₁ = 1 ∧
        degreeNeighborCount G 2 u₂ = 1) ∨
      (degreeNeighborCount G 2 u₃ = 2 ∧ degreeNeighborCount G 2 u₁ = 0 ∧
        degreeNeighborCount G 2 u₂ = 1) ∨
      (degreeNeighborCount G 2 u₃ = 2 ∧ degreeNeighborCount G 2 u₁ = 1 ∧
        degreeNeighborCount G 2 u₂ = 0)) with
    ⟨h3, h1, h2⟩ | ⟨h3, h1, h2⟩ | ⟨h3, h1, h2⟩ | ⟨h3, h1, h2⟩
  · exact Or.inl ⟨(mem_setA G 2 u₃).mpr ⟨hu₃.2, h3⟩,
      (mem_setB G 1 u₁).mpr ⟨hu₁.2, h1⟩, (mem_setB G 1 u₂).mpr ⟨hu₂.2, h2⟩⟩
  · exact Or.inr (Or.inl ⟨(mem_setA G 1 u₃).mpr ⟨hu₃.2, h3⟩,
      (mem_setB G 1 u₁).mpr ⟨hu₁.2, h1⟩, (mem_setB G 1 u₂).mpr ⟨hu₂.2, h2⟩⟩)
  · exact Or.inr (Or.inr ⟨(mem_setA G 2 u₃).mpr ⟨hu₃.2, h3⟩,
      Or.inl ⟨(mem_setB G 0 u₁).mpr ⟨hu₁.2, h1⟩, (mem_setB G 1 u₂).mpr ⟨hu₂.2, h2⟩⟩⟩)
  · exact Or.inr (Or.inr ⟨(mem_setA G 2 u₃).mpr ⟨hu₃.2, h3⟩,
      Or.inr ⟨(mem_setB G 1 u₁).mpr ⟨hu₁.2, h1⟩, (mem_setB G 0 u₂).mpr ⟨hu₂.2, h2⟩⟩⟩)

/-- No $A_0$-vertex is adjacent to an $A_2$-vertex. -/
theorem not_adj_setA_zero_setA_two (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v u : V}
    (hv : v ∈ setA G 0) (hu : u ∈ setA G 2) : ¬ G.Adj v u := by
  intro hvu
  obtain ⟨u₃, u₁, u₂, _, _, _, _, hd3, hd1, hd2, hall, hcases⟩ :=
    hG.neighbors_of_mem_setA_two hno1 hu
  have hv' := (mem_setA G 0 v).mp hv
  rcases hall v hvu.symm with rfl | rfl | rfl
  · rcases hcases with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> (rw [mem_setA] at h; omega)
  · omega
  · omega

/-- Every $A_2$-vertex has at least one $B_1$-neighbor. -/
theorem exists_setB_one_neighbor_of_mem_setA_two (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} (hv : v ∈ setA G 2) :
    ∃ u ∈ setB G 1, G.Adj v u := by
  obtain ⟨_, u₁, u₂, _, _, h1, h2, _, _, _, _, hcases⟩ := hG.neighbors_of_mem_setA_two hno1 hv
  rcases hcases with ⟨_, hu₁, _⟩ | ⟨_, hu₁, _⟩ | ⟨_, ⟨_, hu₂⟩ | ⟨hu₁, _⟩⟩
  · exact ⟨u₁, hu₁, h1⟩
  · exact ⟨u₁, hu₁, h1⟩
  · exact ⟨u₂, hu₂, h2⟩
  · exact ⟨u₁, hu₁, h1⟩

/-- If an $A_2$-vertex has a $B_0$-neighbor, then it has a unique $B_1$-neighbor and a unique
`3`-neighbor, which lies in $A_2$. -/
theorem mem_setA_two_of_adj_setA_two_with_setB_zero (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} (hv : v ∈ setA G 2)
    (hB0 : ∃ y ∈ setB G 0, G.Adj v y) :
    (∃! u : V, u ∈ setB G 1 ∧ G.Adj v u) ∧
      (∃ w ∈ setA G 2, G.Adj v w ∧ ∀ z : V, G.Adj v z → G.degree z = 3 → z = w) := by
  obtain ⟨y, hyB0, hvy⟩ := hB0
  have hy' := (mem_setB G 0 y).mp hyB0
  obtain ⟨u₃, u₁, u₂, _, h3, h1, h2, hd3, hd1, hd2, hall, hcases⟩ :=
    hG.neighbors_of_mem_setA_two hno1 hv
  have huniq3 : ∀ z : V, G.Adj v z → G.degree z = 3 → z = u₃ := fun z hvz hdz ↦ by
    rcases hall z hvz with rfl | rfl | rfl
    · rfl
    · omega
    · omega
  have hy_cases : y = u₁ ∨ y = u₂ := by
    rcases hall y hvy with rfl | rfl | rfl
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with ⟨_, hu₁, hu₂⟩ | ⟨_, hu₁, hu₂⟩ | ⟨hu₃A2, ⟨hu₁B0, hu₂B1⟩ | ⟨hu₁B1, hu₂B0⟩⟩
  · rw [mem_setB] at hu₁ hu₂; rcases hy_cases with rfl | rfl <;> omega
  · rw [mem_setB] at hu₁ hu₂; rcases hy_cases with rfl | rfl <;> omega
  · refine ⟨⟨u₂, ⟨hu₂B1, h2⟩, fun z ⟨hzB1, hvz⟩ ↦ ?_⟩, ⟨u₃, hu₃A2, h3, huniq3⟩⟩
    have hz' := (mem_setB G 1 z).mp hzB1
    rcases hall z hvz with rfl | rfl | rfl
    · omega
    · rw [mem_setB] at hu₁B0; omega
    · rfl
  · refine ⟨⟨u₁, ⟨hu₁B1, h1⟩, fun z ⟨hzB1, hvz⟩ ↦ ?_⟩, ⟨u₃, hu₃A2, h3, huniq3⟩⟩
    have hz' := (mem_setB G 1 z).mp hzB1
    rcases hall z hvz with rfl | rfl | rfl
    · omega
    · rfl
    · rw [mem_setB] at hu₂B0; omega

/-- If an $A_2$-vertex has at most one $B_1$-neighbor, then it has a $B_0$-neighbor and a unique
`3`-neighbor, which lies in $A_2$. -/
theorem exists_setB_zero_neighbor_of_setA_two_unique_setB_one (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} (hv : v ∈ setA G 2)
    (huniq : ∀ u₁ u₂ : V, u₁ ∈ setB G 1 → G.Adj v u₁ → u₂ ∈ setB G 1 → G.Adj v u₂ → u₁ = u₂) :
    (∃ y ∈ setB G 0, G.Adj v y) ∧
      (∃ w ∈ setA G 2, G.Adj v w ∧ ∀ z : V, G.Adj v z → G.degree z = 3 → z = w) := by
  obtain ⟨u₃, u₁, u₂, hu12, h3, h1, h2, hd3, hd1, hd2, hall, hcases⟩ :=
    hG.neighbors_of_mem_setA_two hno1 hv
  have huniq3 : ∀ z : V, G.Adj v z → G.degree z = 3 → z = u₃ := fun z hvz hdz ↦ by
    rcases hall z hvz with rfl | rfl | rfl
    · rfl
    · omega
    · omega
  rcases hcases with ⟨_, hu₁, hu₂⟩ | ⟨_, hu₁, hu₂⟩ | ⟨hu₃A2, ⟨hu₁B0, _⟩ | ⟨_, hu₂B0⟩⟩
  · exact absurd (huniq u₁ u₂ hu₁ h1 hu₂ h2) hu12
  · exact absurd (huniq u₁ u₂ hu₁ h1 hu₂ h2) hu12
  · exact ⟨⟨u₁, hu₁B0, h1⟩, ⟨u₃, hu₃A2, h3, huniq3⟩⟩
  · exact ⟨⟨u₂, hu₂B0, h2⟩, ⟨u₃, hu₃A2, h3, huniq3⟩⟩

/-- If an $A_1$-vertex `u` is adjacent to an $A_0$-vertex `v`, then its other `3`-neighbor lies in
$A_2$. -/
theorem mem_setA_two_of_adj_setA_one_adj_setA_zero (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v u z : V}
    (hv : v ∈ setA G 0) (hu : u ∈ setA G 1) (hvu : G.Adj v u)
    (huz : G.Adj u z) (hdz : G.degree z = 3) (hzv : z ≠ v) :
    z ∈ setA G 2 := by
  classical
  have hv' := (mem_setA G 0 v).mp hv
  have hu' := (mem_setA G 1 u).mp hu
  obtain ⟨w, hw, _⟩ := exists_unique_of_card_eq_one
    (by rw [← degreeNeighborCount_def]; exact hu'.2 : (degreeNeighborFinset G 2 u).card = 1)
  rw [mem_degreeNeighborFinset] at hw
  have hwv : w ≠ v := fun h ↦ by subst h; omega
  have hwz : w ≠ z := fun h ↦ by subst h; omega
  have hnu : G.neighborFinset u = {w, v, z} :=
    neighborFinset_eq_triple hu'.1 hwv hwz hzv.symm hw.1 hvu.symm huz
  have hwB0 : degreeNeighborCount G 2 w = 0 := by
    rcases hG.mem_partition_AB hno1 w with h | h | h | h | h
    · rw [mem_setA] at h; omega
    · rw [mem_setA] at h; omega
    · rw [mem_setA] at h; omega
    · exact ((mem_setB G 0 w).mp h).2
    · have huA2 := hG.mem_setA_two_of_adj_setB_one hno1 h hw.1.symm hu'.1
      rw [mem_setA] at huA2; omega
  have h2le := hG.succ_le_card_twoStepDegreeTwoFinset_of_mem_setA hno1 hu
  have hsum := card_twoStepDegreeTwoFinset_le_sum_degreeNeighborCount_two (G := G) u
  rw [hnu, Finset.sum_insert (by simp [hwv, hwz]), Finset.sum_insert (by simp [hzv.symm]),
    Finset.sum_singleton, hwB0, hv'.2] at hsum
  have haddz := hG.degreeNeighborCount_two_add_three hno1 z
  have ht3z := hG.one_le_degreeNeighborCount_three z
  exact (mem_setA G 2 z).mpr ⟨hdz, by omega⟩

/-- Claim 2.3(ii)-2: every $A_0$-vertex has an $A_1$-neighbor which has an $A_2$-neighbor. -/
theorem exists_setA_one_neighbor_with_setA_two_of_mem_setA_zero (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {v : V} (hv : v ∈ setA G 0) :
    ∃ u ∈ setA G 1, G.Adj v u ∧ ∃ z ∈ setA G 2, G.Adj u z := by
  classical
  have hv' := (mem_setA G 0 v).mp hv
  have hpos := hG.succ_le_card_twoStepDegreeTwoFinset_of_mem_setA hno1 hv
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (twoStepDegreeTwoFinset G v).card)
  rw [mem_twoStepDegreeTwoFinset, isTwoStepNeighbor_iff] at hw
  obtain ⟨⟨_, u, hvu, huw⟩, hdw⟩ := hw
  have hdu3 : G.degree u = 3 := by
    rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 u with h2 | h3
    · have := pos_degreeNeighborCount_of_adj hvu h2; omega
    · exact h3
  have huA1 : u ∈ setA G 1 := by
    have ht2u := pos_degreeNeighborCount_of_adj huw hdw
    have hadd := hG.degreeNeighborCount_two_add_three hno1 u
    have ht3 := hG.one_le_degreeNeighborCount_three u
    have hne2 : degreeNeighborCount G 2 u ≠ 2 := fun h2 ↦
      hG.not_adj_setA_zero_setA_two hno1 hv ((mem_setA G 2 u).mpr ⟨hdu3, h2⟩) hvu
    exact (mem_setA G 1 u).mpr ⟨hdu3, by omega⟩
  have ht3u : (degreeNeighborFinset G 3 u).card = 2 := by
    have := hG.degreeNeighborCount_two_add_three hno1 u
    have := ((mem_setA G 1 u).mp huA1).2
    rw [← degreeNeighborCount_def]; omega
  obtain ⟨a, b, hab, ha, hb, _⟩ := exists_pair_of_card_eq_two ht3u
  rw [mem_degreeNeighborFinset] at ha hb
  by_cases hav : a = v
  · exact ⟨u, huA1, hvu, b, hG.mem_setA_two_of_adj_setA_one_adj_setA_zero hno1 hv huA1 hvu
      hb.1 hb.2 (by rwa [← hav, ne_comm]), hb.1⟩
  · exact ⟨u, huA1, hvu, a, hG.mem_setA_two_of_adj_setA_one_adj_setA_zero hno1 hv huA1 hvu
      ha.1 ha.2 hav, ha.1⟩

end IsMinimalCounterexample

end Partition

/-! ### 3. Claim 2.4: $A_2 \neq \emptyset$, Good Cycles, and $5$-Cycles -/

section GoodCycleSection

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- A simple cycle $C : x_0 x_1 \dots x_{k-1} x_0$ of length $k \ge 5$ in $G[A_2 \cup B_1]$ such
that every consecutive $A_2$-edge $(x_i, x_{i+1})$ has $x_i$ adjacent to $B_0$, no $A_2$-vertex on
$C$ has two $A_2$-neighbors on $C$, and every $B_1$-vertex on $C$ has one $B_1$-neighbor and one
$A_2$-neighbor on $C$. -/
structure GoodCycle (G : SimpleGraph V) [G.LocallyFinite] where
  /-- Length $k$ of the cycle. -/
  k : ℕ
  /-- The cycle has length at least $5$. -/
  hk : 5 ≤ k
  /-- Cyclic enumeration $i \mapsto x_i$ of the vertices of $C$. -/
  vert : ZMod k → V
  /-- The vertices of $C$ are pairwise distinct. -/
  injective : Function.Injective vert
  /-- Consecutive vertices along $C$ are adjacent in $G$. -/
  adj_succ : ∀ i : ZMod k, G.Adj (vert i) (vert (i + 1))
  /-- Every vertex of $C$ lies in $A_2$ or $B_1$. -/
  mem_A2_or_B1 : ∀ i : ZMod k, vert i ∈ setA G 2 ∨ vert i ∈ setB G 1
  /-- Whenever $x_i, x_{i+1} \in A_2$, the vertex $x_i$ has a $B_0$-neighbor. -/
  adj_A2_has_B0 : ∀ i : ZMod k,
    vert i ∈ setA G 2 → vert (i + 1) ∈ setA G 2 → ∃ y ∈ setB G 0, G.Adj (vert i) y
  /-- No $A_2$-vertex on $C$ has both cycle neighbors in $A_2$. -/
  not_both_A2_neighbors : ∀ i : ZMod k,
    vert i ∈ setA G 2 → ¬ (vert (i - 1) ∈ setA G 2 ∧ vert (i + 1) ∈ setA G 2)
  /-- Every $B_1$-vertex on $C$ is flanked by one $B_1$-vertex and one $A_2$-vertex. -/
  B1_neighbor_pattern : ∀ i : ZMod k, vert i ∈ setB G 1 →
    (vert (i - 1) ∈ setB G 1 ∧ vert (i + 1) ∈ setA G 2) ∨
    (vert (i - 1) ∈ setA G 2 ∧ vert (i + 1) ∈ setB G 1)

namespace GoodCycle

/-- The length of a `GoodCycle` is nonzero. -/
lemma neZero_k (C : GoodCycle G) : NeZero C.k := ⟨by have := C.hk; omega⟩

/-- Every vertex on a `GoodCycle` is adjacent to its cyclic predecessor. -/
lemma adj_pred (C : GoodCycle G) (i : ZMod C.k) : G.Adj (C.vert i) (C.vert (i - 1)) := by
  have h := C.adj_succ (i - 1); rw [sub_add_cancel] at h; exact h.symm

/-- Distinct cyclic indices give distinct vertices on a `GoodCycle`. -/
lemma vert_ne_of_ne (C : GoodCycle G) {i j : ZMod C.k} (h : i ≠ j) :
    C.vert i ≠ C.vert j := fun heq ↦ h (C.injective heq)

/-- If $x_i, x_{i+1} \in A_2$ on a `GoodCycle`, then the surrounding cycle vertices satisfy
$x_{i-3} \in A_2$, $x_{i-2}, x_{i-1} \in B_1$, $x_{i+2}, x_{i+3} \in B_1$, and $x_{i+4} \in A_2$. -/
lemma pred_B1_of_adj_A2 (C : GoodCycle G) {i : ZMod C.k}
    (hi : C.vert i ∈ setA G 2) (hi1 : C.vert (i + 1) ∈ setA G 2) :
    C.vert (i - 1) ∈ setB G 1 ∧ C.vert (i - 2) ∈ setB G 1 ∧ C.vert (i - 3) ∈ setA G 2 ∧
    C.vert (i + 2) ∈ setB G 1 ∧ C.vert (i + 3) ∈ setB G 1 ∧ C.vert (i + 4) ∈ setA G 2 := by
  have hdisj : ∀ {v : V}, v ∈ setA G 2 → v ∈ setB G 1 → False := fun hA hB ↦ by
    rw [mem_setA] at hA; rw [mem_setB] at hB; omega
  have hm1 : C.vert (i - 1) ∈ setB G 1 :=
    (C.mem_A2_or_B1 (i - 1)).resolve_left fun hA ↦ C.not_both_A2_neighbors i hi ⟨hA, hi1⟩
  have hm2 : C.vert (i - 2) ∈ setB G 1 := by
    rcases C.B1_neighbor_pattern (i - 1) hm1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · convert h1 using 2; ring
    · exfalso; apply hdisj hi; convert h2 using 2; ring
  have hm3 : C.vert (i - 3) ∈ setA G 2 := by
    rcases C.B1_neighbor_pattern (i - 2) hm2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exfalso; apply hdisj _ hm1; convert h2 using 2; ring
    · convert h1 using 2; ring
  have hp2 : C.vert (i + 2) ∈ setB G 1 :=
    (C.mem_A2_or_B1 (i + 2)).resolve_left fun hA ↦
      C.not_both_A2_neighbors (i + 1) hi1 ⟨by convert hi using 2; ring, by convert hA using 2; ring⟩
  have hp3 : C.vert (i + 3) ∈ setB G 1 := by
    rcases C.B1_neighbor_pattern (i + 2) hp2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exfalso; apply hdisj hi1; convert h1 using 2; ring
    · convert h2 using 2; ring
  have hp4 : C.vert (i + 4) ∈ setA G 2 := by
    rcases C.B1_neighbor_pattern (i + 3) hp3 with ⟨_, h2⟩ | ⟨h1, _⟩
    · convert h2 using 2; ring
    · exfalso; apply hdisj _ hp2; convert h1 using 2; ring
  exact ⟨hm1, hm2, hm3, hp2, hp3, hp4⟩

end GoodCycle

namespace IsMinimalCounterexample

/-- Claim 2.4(i): in a $1$-vertex-free minimal counterexample, $A_2$ is nonempty. -/
theorem setA_two_nonempty (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) : (setA G 2).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hB1_empty : setB G 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    obtain ⟨_, ⟨w, hwA2, _⟩⟩ := hG.exists_setB_one_and_setA_two_neighbors_of_mem_setB_one hno1 hv
    exact Finset.notMem_empty w (hemp ▸ hwA2)
  have hA0_empty : setA G 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    obtain ⟨_, _, _, z, hzA2, _⟩ :=
      hG.exists_setA_one_neighbor_with_setA_two_of_mem_setA_zero hno1 hv
    exact Finset.notMem_empty z (hemp ▸ hzA2)
  have hpart : ∀ v : V, v ∈ setB G 0 ∨ v ∈ setA G 1 := fun v ↦ by
    rcases hG.mem_partition_AB hno1 v with h | h | h | h | h
    · exact absurd (hA0_empty ▸ h) (Finset.notMem_empty v)
    · exact Or.inr h
    · exact absurd (hemp ▸ h) (Finset.notMem_empty v)
    · exact Or.inl h
    · exact absurd (hB1_empty ▸ h) (Finset.notMem_empty v)
  have hdeg2_eq : G.degreeEqFinset 2 = setB G 0 := by
    ext v; rw [mem_degreeEqFinset]
    refine ⟨fun hd2 ↦ (hpart v).resolve_right fun hA1 ↦ ?_, fun h ↦ ((mem_setB G 0 v).mp h).1⟩
    rw [mem_setA] at hA1; omega
  have hdeg3_eq : G.degreeEqFinset 3 = setA G 1 := by
    ext v; rw [mem_degreeEqFinset]
    refine ⟨fun hd3 ↦ (hpart v).resolve_left fun hB0 ↦ ?_, fun h ↦ ((mem_setA G 1 v).mp h).1⟩
    rw [mem_setB] at hB0; omega
  have hdom : G.IsDominatingSet (setB G 0 : Set V) := by
    intro v hv
    have hA1 : v ∈ setA G 1 := (hpart v).resolve_left hv
    obtain ⟨u, hu, _⟩ := exists_unique_of_card_eq_one
      (by rw [← degreeNeighborCount_def]; exact ((mem_setA G 1 v).mp hA1).2 :
        (degreeNeighborFinset G 2 v).card = 1)
    rw [mem_degreeNeighborFinset] at hu
    exact ⟨u, by rw [Finset.mem_coe, ← hdeg2_eq, mem_degreeEqFinset]; exact hu.2, hu.1⟩
  have hids : G.IsIndepDominatingSet (setB G 0 : Set V) :=
    (G.isIndepDominatingSet_iff _).mpr ⟨isIndepSet_setB_zero G, hdom⟩
  have hi_le : G.indepDominationNumber ≤ G.countDegree 2 := by
    rw [countDegree_def, hdeg2_eq]
    exact G.indepDominationNumber_le_of_isIndepDominatingSet hids
  have hdouble : 2 * G.countDegree 2 = G.countDegree 3 := by
    have hlhs :
        ∑ v ∈ setB G 0, ∑ u ∈ setA G 1, (if G.Adj v u then 1 else 0) = 2 * G.countDegree 2 := by
      have hinner : ∀ v ∈ setB G 0, ∑ u ∈ setA G 1, (if G.Adj v u then 1 else 0) = 2 := by
        intro v hv
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : (setA G 1).filter (fun u ↦ G.Adj v u) = degreeNeighborFinset G 3 v := by
          ext u
          simp only [Finset.mem_filter, mem_degreeNeighborFinset, ← hdeg3_eq, mem_degreeEqFinset]
          exact and_comm
        rw [hfilt, ← degreeNeighborCount_def]
        have := (mem_setB G 0 v).mp hv
        have := hG.degreeNeighborCount_two_add_three hno1 v; omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm,
        countDegree_def, hdeg2_eq]
    have hrhs :
        ∑ u ∈ setA G 1, ∑ v ∈ setB G 0, (if G.Adj v u then 1 else 0) = G.countDegree 3 := by
      have hinner : ∀ u ∈ setA G 1, ∑ v ∈ setB G 0, (if G.Adj v u then 1 else 0) = 1 := by
        intro u hu
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : (setB G 0).filter (fun v ↦ G.Adj v u) = degreeNeighborFinset G 2 u := by
          ext v
          simp only [Finset.mem_filter, mem_degreeNeighborFinset, ← hdeg2_eq, mem_degreeEqFinset]
          exact ⟨fun ⟨h2, hvu⟩ ↦ ⟨hvu.symm, h2⟩, fun ⟨huv, h2⟩ ↦ ⟨h2, huv.symm⟩⟩
        rw [hfilt, ← degreeNeighborCount_def]
        exact ((mem_setA G 1 u).mp hu).2
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one,
        countDegree_def, hdeg3_eq]
    rw [← hlhs, Finset.sum_comm, hrhs]
  have hc0 : G.countDegree 0 = 0 := by
    rw [countDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; rw [mem_degreeEqFinset] at hv; have := hG.one_le_degree v; omega
  have hc1 : G.countDegree 1 = 0 := by
    rw [countDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; rw [mem_degreeEqFinset] at hv; exact hno1 v hv
  have hw := graphWeight_eq_sum_countDegree G hG.isSubcubic
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  omega

/-- Walk state `(prev, curr)` used in the deterministic construction of a `GoodCycle`. -/
private structure WalkState (G : SimpleGraph V) [G.LocallyFinite] where
  prev : V
  curr : V
  curr_mem : curr ∈ setA G 2
  prev_mem : prev ∈ setA G 2 ∨ prev ∈ setB G 1
  adj : G.Adj prev curr

private noncomputable def WalkState.step (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (s : WalkState G) : WalkState G × List V := by
  classical
  by_cases hex : ∃ u₁ : V, u₁ ∈ setB G 1 ∧ G.Adj s.curr u₁ ∧ u₁ ≠ s.prev
  · let u₁ : V := Classical.choose hex
    have hu₁ := Classical.choose_spec hex
    have hex₂ := hG.exists_unique_setB_one_neighbor hno1 hu₁.1
    let u₂ : V := Classical.choose hex₂.1
    have hu₂ := (Classical.choose_spec hex₂.1).1
    have hex₃ := hG.exists_setB_one_and_setA_two_neighbors_of_mem_setB_one hno1 hu₂.1
    let u₃ : V := Classical.choose hex₃.2
    have hu₃ := Classical.choose_spec hex₃.2
    exact (⟨u₂, u₃, hu₃.1, Or.inr hu₂.1, hu₃.2⟩, [s.curr, u₁, u₂])
  · push Not at hex
    have huniq : ∀ a b : V, a ∈ setB G 1 → G.Adj s.curr a →
        b ∈ setB G 1 → G.Adj s.curr b → a = b := fun a b ha ha' hb hb' ↦ by
      rw [hex a ha ha', hex b hb hb']
    have hexw := hG.exists_setB_zero_neighbor_of_setA_two_unique_setB_one hno1 s.curr_mem huniq
    let w : V := Classical.choose hexw.2
    have hw := Classical.choose_spec hexw.2
    exact (⟨s.curr, w, hw.1, Or.inl s.curr_mem, hw.2.1⟩, [s.curr])

private lemma WalkState.step_spec (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) (s : WalkState G) :
    let res := s.step hG hno1
    (∃ u₁ u₂ : V,
      res.2 = [s.curr, u₁, u₂] ∧ u₁ ∈ setB G 1 ∧ u₂ ∈ setB G 1 ∧ u₁ ≠ s.prev ∧
      G.Adj s.curr u₁ ∧ G.Adj u₁ u₂ ∧ G.Adj u₂ res.1.curr ∧
      res.1.prev = u₂ ∧ res.1.curr ≠ s.curr) ∨
    (res.2 = [s.curr] ∧ s.prev ∈ setB G 1 ∧ (∃ y ∈ setB G 0, G.Adj s.curr y) ∧
      G.Adj s.curr res.1.curr ∧ res.1.prev = s.curr ∧ res.1.curr ≠ s.curr) := by
  classical
  dsimp only [WalkState.step]
  split_ifs with hex
  · left
    set u₁ : V := Classical.choose hex
    have hu₁ : u₁ ∈ setB G 1 ∧ G.Adj s.curr u₁ ∧ u₁ ≠ s.prev := Classical.choose_spec hex
    have hex₂ := hG.exists_unique_setB_one_neighbor hno1 hu₁.1
    set u₂ : V := Classical.choose hex₂.1
    have hu₂ : u₂ ∈ setB G 1 ∧ G.Adj u₁ u₂ := (Classical.choose_spec hex₂.1).1
    have hex₃ := hG.exists_setB_one_and_setA_two_neighbors_of_mem_setB_one hno1 hu₂.1
    set u₃ : V := Classical.choose hex₃.2
    have hu₃ : u₃ ∈ setA G 2 ∧ G.Adj u₂ u₃ := Classical.choose_spec hex₃.2
    have hu₃_ne : u₃ ≠ s.curr := fun heq ↦
      hG.not_triangle_with_degree_two ((mem_setB G 1 u₁).mp hu₁.1).1
        hu₂.2 (heq ▸ hu₃.2) hu₁.2.1
    exact ⟨u₁, u₂, rfl, hu₁.1, hu₂.1, hu₁.2.2, hu₁.2.1, hu₂.2, hu₃.2, rfl, hu₃_ne⟩
  · right
    push Not at hex
    have huniq : ∀ a b : V, a ∈ setB G 1 → G.Adj s.curr a →
        b ∈ setB G 1 → G.Adj s.curr b → a = b := fun a b ha ha' hb hb' ↦ by
      rw [hex a ha ha', hex b hb hb']
    obtain ⟨u, huB1, hu_adj⟩ := hG.exists_setB_one_neighbor_of_mem_setA_two hno1 s.curr_mem
    have hprevB1 : s.prev ∈ setB G 1 := (hex u huB1 hu_adj) ▸ huB1
    have hexw := hG.exists_setB_zero_neighbor_of_setA_two_unique_setB_one hno1 s.curr_mem huniq
    have hw := Classical.choose_spec hexw.2
    exact ⟨rfl, hprevB1, hexw.1, hw.2.1, rfl, hw.2.1.ne.symm⟩

private lemma forall_consecutive_flatten {α : Type*} (P : α → α → Prop)
    (bs : List (List α)) (hne : ∀ b ∈ bs, b ≠ [])
    (hinner : ∀ b ∈ bs, ∀ j (hj : j + 1 < b.length), P b[j] b[j + 1])
    (hlink : ∀ m (hm : m + 1 < bs.length),
      P (bs[m].getLast (hne bs[m] (List.getElem_mem _)))
        (bs[m + 1].head (hne bs[m + 1] (List.getElem_mem _)))) :
    ∀ j (hj : j + 1 < bs.flatten.length), P bs.flatten[j] bs.flatten[j + 1] := by
  induction bs with
  | nil => intro j hj; simp at hj
  | cons b bs ih =>
    intro j hj
    simp only [List.flatten_cons] at hj ⊢
    by_cases hjb : j + 1 < b.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hjb]
      exact hinner b (by simp) j hjb
    · by_cases hjeq : j + 1 = b.length
      · have hpos_bs : 0 < bs.flatten.length := by rw [List.length_append] at hj; omega
        cases bs with
        | nil => simp at hpos_bs
        | cons b' bs' =>
          have h0 : 0 < b'.length := List.length_pos_of_ne_nil (hne b' (by simp))
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hidx0 : j + 1 - b.length = 0 := by omega
          simp only [hidx0, List.flatten_cons, List.getElem_append_left h0]
          have hlk := hlink 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getLast_eq_getElem,
            List.head_eq_getElem_zero] at hlk
          simpa [show j = b.length - 1 by omega] using hlk
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hstep := ih (fun c hc ↦ hne c (by simp [hc]))
          (fun c hc ↦ hinner c (by simp [hc]))
          (fun m hm ↦ by
            have := hlink (m + 1) (by simp; omega)
            simpa only [List.getElem_cons_succ] using this)
          (j - b.length) (by rw [List.length_append] at hj; omega)
        simpa [show j + 1 - b.length = j - b.length + 1 by omega] using hstep

private lemma head_flatten_eq {α : Type*} (bs : List (List α)) (hbs : bs ≠ [])
    (hne : ∀ b ∈ bs, b ≠ []) (hflat : bs.flatten ≠ []) :
    bs.flatten.head hflat = (bs.head hbs).head (hne (bs.head hbs) (List.head_mem hbs)) := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b _ =>
    cases b with
    | nil => exact absurd rfl (hne [] (by simp))
    | cons _ _ => rfl

private lemma getLast_flatten_eq {α : Type*} (bs : List (List α)) (hbs : bs ≠ [])
    (hne : ∀ b ∈ bs, b ≠ []) (hflat : bs.flatten ≠ []) :
    bs.flatten.getLast hflat =
      (bs.getLast hbs).getLast (hne (bs.getLast hbs) (List.getLast_mem hbs)) := by
  induction bs with
  | nil => exact absurd rfl hbs
  | cons b bs' ih =>
    cases bs' with
    | nil => simp
    | cons b' bs'' =>
      have hflat' : (b' :: bs'').flatten ≠ [] := by
        intro heq
        have h0 : (b' :: bs'').flatten.length = 0 := by simp [heq]
        simp only [List.flatten_cons, List.length_append] at h0
        have := List.length_pos_of_ne_nil (hne b' (by simp)); omega
      change (b ++ (b' :: bs'').flatten).getLast _ = _
      rw [List.getLast_append_of_ne_nil _ hflat']
      exact ih (List.cons_ne_nil _ _) (fun c hc ↦ hne c (by simp [hc])) hflat'

/-- Claim 2.4(ii): every $1$-vertex-free minimal counterexample contains a `GoodCycle`. -/
theorem exists_goodCycle (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) : Nonempty (GoodCycle G) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hG.setA_two_nonempty hno1
  obtain ⟨u₀, hu₀, hvu₀⟩ := hG.exists_setB_one_neighbor_of_mem_setA_two hno1 hv₀
  let s₀ : WalkState G := ⟨u₀, v₀, hv₀, Or.inr hu₀, hvu₀.symm⟩
  let st : ℕ → WalkState G := fun n ↦ (fun s ↦ (s.step hG hno1).1)^[n] s₀
  have hst_succ : ∀ n, st (n + 1) = ((st n).step hG hno1).1 := fun n ↦
    Function.iterate_succ_apply' _ n s₀
  have hex_rep : ∃ d : ℕ, 0 < d ∧ ∃ p : ℕ, (st p).curr = (st (p + d)).curr := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n ↦ (st n).curr)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨b - a, by omega, a, by rwa [Nat.add_sub_cancel' (le_of_lt hlt)]⟩
    · exact ⟨a - b, by omega, b, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq.symm⟩
  set d : ℕ := Nat.find hex_rep with hd_def
  have hd_spec : 0 < d ∧ ∃ p : ℕ, (st p).curr = (st (p + d)).curr := Nat.find_spec hex_rep
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨p, hp_eq⟩ := hd_spec.2
  have hd_min : ∀ r δ, 0 < δ → δ < d → (st r).curr ≠ (st (r + δ)).curr := fun r δ h0 hlt heq ↦
    Nat.find_min hex_rep hlt ⟨h0, r, heq⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt2
    have hd1 : d = 1 := by omega
    rw [hd1, hst_succ p] at hp_eq
    rcases (st p).step_spec hG hno1 with ⟨_, _, _, _, _, _, _, _, _, _, hne⟩ | ⟨_, _, _, _, _, hne⟩
    · exact hne hp_eq.symm
    · exact hne hp_eq.symm
  let seg : ℕ → List V := fun m ↦ ((st (p + m)).step hG hno1).2
  let blocks : List (List V) := (List.range d).map seg
  let L : List V := blocks.flatten
  have hblocks_len : blocks.length = d := by simp [blocks]
  have hblocks_get : ∀ m (hm : m < blocks.length), blocks[m] = seg m := fun m _ ↦ by simp [blocks]
  have hseg_ne : ∀ m, seg m ≠ [] := fun m ↦ by
    rcases (st (p + m)).step_spec hG hno1 with ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> simp [seg, h]
  have hblocks_ne : ∀ b ∈ blocks, b ≠ [] := fun b hb ↦ by
    simp only [blocks, List.mem_map, List.mem_range] at hb
    obtain ⟨m, _, rfl⟩ := hb; exact hseg_ne m
  have hA_ne_B : ∀ {a b : V}, a ∈ setA G 2 → b ∈ setB G 1 → a ≠ b := fun ha hb h ↦ by
    rw [h] at ha; rw [mem_setA] at ha; rw [mem_setB] at hb; omega
  have hseg_mem : ∀ m, ∀ x ∈ seg m, x ∈ setA G 2 ∨ x ∈ setB G 1 := fun m x hx ↦ by
    rcases (st (p + m)).step_spec hG hno1 with ⟨u₁, u₂, heq, hu₁, hu₂, _⟩ | ⟨heq, _⟩
    · simp only [seg, heq, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl (st (p + m)).curr_mem
      · exact Or.inr hu₁
      · exact Or.inr hu₂
    · simp only [seg, heq, List.mem_singleton] at hx
      exact Or.inl (hx ▸ (st (p + m)).curr_mem)
  have hseg_nodup : ∀ m, (seg m).Nodup := fun m ↦ by
    rcases (st (p + m)).step_spec hG hno1 with
      ⟨u₁, u₂, heq, hu₁, hu₂, _, _, hu12, _, _, _⟩ | ⟨heq, _⟩
    · rw [show seg m = [(st (p + m)).curr, u₁, u₂] from heq]
      simp [hA_ne_B (st (p + m)).curr_mem hu₁, hA_ne_B (st (p + m)).curr_mem hu₂, hu12.ne]
    · rw [show seg m = [(st (p + m)).curr] from heq]; exact List.nodup_singleton _
  have hseg_disj : ∀ m₁ m₂, m₁ < m₂ → m₂ < d → List.Disjoint (seg m₁) (seg m₂) := by
    intro m₁ m₂ hm12 hm2d z hz₁ hz₂
    have hcurr_ne : (st (p + m₁)).curr ≠ (st (p + m₂)).curr := by
      simpa [show p + m₁ + (m₂ - m₁) = p + m₂ by omega] using
        hd_min (p + m₁) (m₂ - m₁) (by omega) (by omega)
    have hnext_ne : (st (p + m₁ + 1)).curr ≠ (st (p + m₂ + 1)).curr := by
      simpa [show p + m₁ + 1 + (m₂ - m₁) = p + m₂ + 1 by omega] using
        hd_min (p + m₁ + 1) (m₂ - m₁) (by omega) (by omega)
    have hB1_uniq3 : ∀ {b a₁ a₂ : V}, b ∈ setB G 1 → a₁ ∈ setA G 2 → a₂ ∈ setA G 2 →
        G.Adj b a₁ → G.Adj b a₂ → a₁ = a₂ := by
      intro b a₁ a₂ hb ha₁ ha₂ h1 h2
      obtain ⟨_, ⟨_, _, huniq⟩⟩ := hG.exists_unique_setB_one_neighbor hno1 hb
      exact (huniq a₁ ⟨((mem_setA G 2 _).mp ha₁).1, h1⟩).trans
        (huniq a₂ ⟨((mem_setA G 2 _).mp ha₂).1, h2⟩).symm
    have hback_contra : ∀ {b : V}, b ∈ setB G 1 →
        G.Adj b (st (p + m₁ + 1)).curr → G.Adj (st (p + m₂)).curr b →
        (st (p + m₁ + 1)).prev = b → b ≠ (st (p + m₂)).prev → False := by
      intro b hb h1 h2 hprev hne_prev
      have hcc : (st (p + m₁ + 1)).curr = (st (p + m₂)).curr :=
        hB1_uniq3 hb (st (p + m₁ + 1)).curr_mem (st (p + m₂)).curr_mem h1 h2.symm
      have hm_eq : m₂ = m₁ + 1 := by
        by_contra hne
        have h := hd_min (p + m₁ + 1) (m₂ - (m₁ + 1)) (by omega) (by omega)
        rw [show p + m₁ + 1 + (m₂ - (m₁ + 1)) = p + m₂ by omega] at h
        exact h hcc
      exact hne_prev (by rw [hm_eq, show p + (m₁ + 1) = p + m₁ + 1 by omega, hprev])
    rcases (st (p + m₁)).step_spec hG hno1 with
      ⟨u₁, u₂, heq1, hu₁B1, hu₂B1, _, hc1u1, hu1u2, hu2c1', hprev1', _⟩ | ⟨heq1, _⟩
    · simp only [seg, heq1, List.mem_cons, List.not_mem_nil, or_false] at hz₁
      rcases (st (p + m₂)).step_spec hG hno1 with
        ⟨v₁, v₂, heq2, hv₁B1, hv₂B1, hv1_ne_prev, hc2v1, hv1v2, hv2c2', _, _⟩ | ⟨heq2, _⟩
      · simp only [seg, heq2, List.mem_cons, List.not_mem_nil, or_false] at hz₂
        rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with hz | hz | hz
        · exact hcurr_ne hz
        · exact hA_ne_B (st (p + m₁)).curr_mem hv₁B1 hz
        · exact hA_ne_B (st (p + m₁)).curr_mem hv₂B1 hz
        · exact hA_ne_B (st (p + m₂)).curr_mem hu₁B1 hz.symm
        · exact hcurr_ne (hB1_uniq3 hu₁B1 (st (p + m₁)).curr_mem (st (p + m₂)).curr_mem
            hc1u1.symm (hz ▸ hc2v1.symm))
        · obtain ⟨⟨_, _, hb_uniq⟩, _⟩ := hG.exists_unique_setB_one_neighbor hno1 hu₁B1
          have hu2v1 : u₂ = v₁ :=
            (hb_uniq u₂ ⟨hu₂B1, hu1u2⟩).trans (hb_uniq v₁ ⟨hv₁B1, hz ▸ hv1v2.symm⟩).symm
          exact hback_contra hu₂B1 (by rw [hst_succ]; exact hu2c1') (hu2v1 ▸ hc2v1)
            (by rw [hst_succ]; exact hprev1') (hu2v1 ▸ hv1_ne_prev)
        · exact hA_ne_B (st (p + m₂)).curr_mem hu₂B1 hz.symm
        · exact hback_contra hu₂B1 (by rw [hst_succ]; exact hu2c1') (hz ▸ hc2v1)
            (by rw [hst_succ]; exact hprev1') (hz ▸ hv1_ne_prev)
        · exact hnext_ne (hB1_uniq3 hu₂B1 (st (p + m₁ + 1)).curr_mem (st (p + m₂ + 1)).curr_mem
            (by rw [hst_succ]; exact hu2c1') (by rw [hst_succ, hz]; exact hv2c2'))
      · simp only [seg, heq2, List.mem_singleton] at hz₂; subst hz₂
        rcases hz₁ with hz | hz | hz
        · exact hcurr_ne hz.symm
        · exact hA_ne_B (st (p + m₂)).curr_mem hu₁B1 hz
        · exact hA_ne_B (st (p + m₂)).curr_mem hu₂B1 hz
    · simp only [seg, heq1, List.mem_singleton] at hz₁; subst hz₁
      rcases (st (p + m₂)).step_spec hG hno1 with ⟨v₁, v₂, heq2, hv₁B1, hv₂B1, _⟩ | ⟨heq2, _⟩
      · simp only [seg, heq2, List.mem_cons, List.not_mem_nil, or_false] at hz₂
        rcases hz₂ with hz | hz | hz
        · exact hcurr_ne hz
        · exact hA_ne_B (st (p + m₁)).curr_mem hv₁B1 hz
        · exact hA_ne_B (st (p + m₁)).curr_mem hv₂B1 hz
      · simp only [seg, heq2, List.mem_singleton] at hz₂; exact hcurr_ne hz₂
  have hL_nodup : L.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun b hb ↦ ?_, List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
    · simp only [blocks, List.mem_map, List.mem_range] at hb
      obtain ⟨m, _, rfl⟩ := hb; exact hseg_nodup m
    · rw [hblocks_get i hi, hblocks_get j hj]; exact hseg_disj i j hij (by omega)
  let P : V → V → Prop := fun a b ↦
    G.Adj a b ∧ (a ∈ setA G 2 → b ∈ setA G 2 → ∃ y ∈ setB G 0, G.Adj a y)
  have hP_inner : ∀ m, ∀ j (hj : j + 1 < (seg m).length), P (seg m)[j] (seg m)[j + 1] := by
    intro m j hj
    rcases (st (p + m)).step_spec hG hno1 with
      ⟨u₁, u₂, heq, hu₁B1, _, _, hc1u1, hu1u2, _, _, _⟩ | ⟨heq, _⟩
    · have hj2 : j < 2 := by simp [seg, heq] at hj; omega
      interval_cases j
      · refine ⟨by simp [seg, heq, hc1u1], fun _ h2 ↦ ?_⟩
        simp only [seg, heq, List.getElem_cons_succ, List.getElem_cons_zero] at h2
        exact absurd rfl (hA_ne_B h2 hu₁B1)
      · refine ⟨by simp [seg, heq, hu1u2], fun h1 _ ↦ ?_⟩
        simp only [seg, heq, List.getElem_cons_succ, List.getElem_cons_zero] at h1
        exact absurd rfl (hA_ne_B h1 hu₁B1)
    · simp [seg, heq] at hj
  have hseg_head : ∀ m, (seg m).head (hseg_ne m) = (st (p + m)).curr := fun m ↦ by
    rcases (st (p + m)).step_spec hG hno1 with ⟨_, _, heq, _⟩ | ⟨heq, _⟩ <;> simp [seg, heq]
  have hP_link : ∀ m, P ((seg m).getLast (hseg_ne m)) (st (p + m + 1)).curr := by
    intro m
    rw [hst_succ (p + m)]
    rcases (st (p + m)).step_spec hG hno1 with
      ⟨u₁, u₂, heq, _, hu₂B1, _, _, _, hu2c', _, _⟩ | ⟨heq, _, hB0, hcc', _, _⟩
    · refine ⟨by simp [seg, heq, hu2c'], fun hA _ ↦ ?_⟩
      simp only [seg, heq] at hA
      exact absurd rfl (hA_ne_B hA hu₂B1)
    · exact ⟨by simp [seg, heq, hcc'], fun _ _ ↦ by simpa [seg, heq] using hB0⟩
  have hL_consec : ∀ j (hj : j + 1 < L.length), P L[j] L[j + 1] := by
    refine forall_consecutive_flatten P blocks hblocks_ne (fun b hb ↦ ?_) (fun m hm ↦ ?_)
    · simp only [blocks, List.mem_map, List.mem_range] at hb
      obtain ⟨m, _, rfl⟩ := hb; exact hP_inner m
    · have h1 : blocks[m] = seg m := hblocks_get m (by omega)
      have h2 : blocks[m + 1] = seg (m + 1) := hblocks_get (m + 1) hm
      have hhead : (seg (m + 1)).head (hseg_ne (m + 1)) = (st (p + m + 1)).curr := by
        rw [hseg_head (m + 1), show p + (m + 1) = p + m + 1 by omega]
      simpa only [h1, h2, hhead] using hP_link m
  have hblocks_nonempty : blocks ≠ [] := fun heq ↦ by
    have := hblocks_len; rw [heq] at this; simp at this; omega
  have hL_ge3 : 3 ≤ L.length := by
    have hlen_m : ∀ m, 1 ≤ (seg m).length := fun m ↦ List.length_pos_of_ne_nil (hseg_ne m)
    have h0_or_1 : (seg 0).length = 3 ∨ (seg 1).length = 3 := by
      rcases (st (p + 0)).step_spec hG hno1 with ⟨_, _, heq, _⟩ | ⟨_, _, _, _, hprev1, _⟩
      · left; simp [seg, heq]
      · right
        have hprev_A2 : (st (p + 1)).prev ∈ setA G 2 := by
          rw [show p + 1 = p + 0 + 1 by omega, hst_succ (p + 0), hprev1]
          exact (st (p + 0)).curr_mem
        rcases (st (p + 1)).step_spec hG hno1 with ⟨_, _, heq, _⟩ | ⟨_, hprevB1, _⟩
        · simp [seg, heq]
        · exact absurd rfl (hA_ne_B hprev_A2 hprevB1)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd_ge2
    have hrange : List.range d = 0 :: 1 :: (List.range r).map (· + 2) := by
      rw [hr, Nat.add_comm 2 r, List.range_succ_eq_map, List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def, Nat.add_assoc]
    have hsum : L.length = (blocks.map List.length).sum := List.length_flatten
    rw [hsum]; simp only [blocks, hrange, List.map_cons, List.sum_cons]
    have := hlen_m 0; have := hlen_m 1; omega
  have hL_ne : L ≠ [] := fun h ↦ by rw [h] at hL_ge3; simp at hL_ge3
  have hL_wrap : P L[L.length - 1] L[0] := by
    have hhead : L[0] = (st p).curr := by
      have h0 := head_flatten_eq blocks hblocks_nonempty hblocks_ne hL_ne
      rw [List.head_eq_getElem_zero] at h0
      have hb0 : blocks.head hblocks_nonempty = seg 0 := by
        rw [List.head_eq_getElem_zero]; exact hblocks_get 0 (by omega)
      rw [h0]; simpa [hb0] using hseg_head 0
    have hlast : L[L.length - 1] = (seg (d - 1)).getLast (hseg_ne (d - 1)) := by
      have hl := getLast_flatten_eq blocks hblocks_nonempty hblocks_ne hL_ne
      have hbd : blocks.getLast hblocks_nonempty = seg (d - 1) := by
        rw [List.getLast_eq_getElem]
        convert hblocks_get (d - 1) (by omega) using 2; omega
      rw [List.getLast_eq_getElem] at hl
      rw [hl]; simp only [hbd]
    rw [hhead, hlast, hp_eq]
    simpa [show p + (d - 1) + 1 = p + d by omega] using hP_link (d - 1)
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ setA G 2 ∨ L[j] ∈ setB G 1 := fun j hj ↦ by
    have hmemL : L[j] ∈ L := List.getElem_mem hj
    rw [List.mem_flatten] at hmemL
    obtain ⟨b, hb, hxb⟩ := hmemL
    simp only [blocks, List.mem_map, List.mem_range] at hb
    obtain ⟨m, _, rfl⟩ := hb; exact hseg_mem m _ hxb
  have hL_ge5 : 5 ≤ L.length := by
    by_contra hlt5
    rcases (by omega : L.length = 3 ∨ L.length = 4) with hk3 | hk4
    · have h01 : G.Adj L[0] L[1] := (hL_consec 0 (by omega)).1
      have h12 : G.Adj L[1] L[2] := (hL_consec 1 (by omega)).1
      have h20 : G.Adj L[2] L[0] := by simpa [hk3] using hL_wrap.1
      have hA : ∀ j (hj : j < L.length), L[j] ∈ setA G 2 := fun j hj ↦
        (hL_mem j hj).resolve_right fun hB ↦ by
          have hd2 := ((mem_setB G 1 _).mp hB).1
          have hj3 : j < 3 := by omega
          interval_cases j
          · exact hG.not_triangle_with_degree_two hd2 h01 h12 h20
          · exact hG.not_triangle_with_degree_two hd2 h12 h20 h01
          · exact hG.not_triangle_with_degree_two hd2 h20 h01 h12
      have h12_ne : L[1] ≠ L[2] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hL_nodup).mp h; omega
      have hsub : ({L[1], L[2]} : Finset V) ⊆ degreeNeighborFinset G 3 L[0] := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> rw [mem_degreeNeighborFinset]
        · exact ⟨h01, ((mem_setA G 2 _).mp (hA 1 (by omega))).1⟩
        · exact ⟨h20.symm, ((mem_setA G 2 _).mp (hA 2 (by omega))).1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair h12_ne, ← degreeNeighborCount_def] at hcard
      have := (mem_setA G 2 L[0]).mp (hA 0 (by omega))
      have := hG.degreeNeighborCount_two_add_three hno1 L[0]; omega
    · have h01 : G.Adj L[0] L[1] := (hL_consec 0 (by omega)).1
      have h12 : G.Adj L[1] L[2] := (hL_consec 1 (by omega)).1
      have h23 : G.Adj L[2] L[3] := (hL_consec 2 (by omega)).1
      have h30 : G.Adj L[3] L[0] := by simpa [hk4] using hL_wrap.1
      have h02_ne : L[0] ≠ L[2] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hL_nodup).mp h; omega
      have h13_ne : L[1] ≠ L[3] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hL_nodup).mp h; omega
      exact not_two_common_neighbors_of_isC4Free hG.isC4Free h02_ne h13_ne
        h01 h12.symm h30.symm h23
  let k : ℕ := L.length
  have hk_ne0 : NeZero k := ⟨by omega⟩
  have hk_gt1 : Fact (1 < k) := ⟨by omega⟩
  let vert : ZMod k → V := fun i ↦ L[i.val]'(ZMod.val_lt i)
  have hinj : Function.Injective vert := fun i j hij ↦
    ZMod.val_injective k ((List.Nodup.getElem_inj_iff hL_nodup).mp hij)
  have hP_succ : ∀ i : ZMod k, P (vert i) (vert (i + 1)) := by
    intro i
    have hlt := ZMod.val_lt i
    by_cases hlast : i.val + 1 < k
    · have hval1 : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one k, Nat.mod_eq_of_lt hlast]
      simpa only [vert, hval1] using hL_consec i.val hlast
    · have hi_eq : i.val = k - 1 := by omega
      have hval1 : (i + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one k, hi_eq, show k - 1 + 1 = k by omega, Nat.mod_self]
      simpa only [vert, hi_eq, hval1] using hL_wrap
  have hadj_succ : ∀ i : ZMod k, G.Adj (vert i) (vert (i + 1)) := fun i ↦ (hP_succ i).1
  have hadj_pred : ∀ i : ZMod k, G.Adj (vert i) (vert (i - 1)) := fun i ↦ by
    have h := hadj_succ (i - 1); rw [sub_add_cancel] at h; exact h.symm
  have hpm_ne : ∀ i : ZMod k, vert (i - 1) ≠ vert (i + 1) := fun i heq ↦ by
    have h2 : ((2 : ℕ) : ZMod k) = 0 := by
      have hi := hinj heq
      have hsub : (i + 1) - (i - 1) = 0 := by rw [hi, sub_self]
      push_cast; convert hsub using 1; ring
    have hval := congrArg ZMod.val h2
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < k)] at hval; omega
  refine ⟨⟨k, hL_ge5, vert, hinj, hadj_succ, fun i ↦ hL_mem i.val (ZMod.val_lt i),
    fun i hi hi1 ↦ (hP_succ i).2 hi hi1, fun i hi ⟨hm, hp⟩ ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have hsub : ({vert (i - 1), vert (i + 1)} : Finset V) ⊆ degreeNeighborFinset G 3 (vert i) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> rw [mem_degreeNeighborFinset]
      · exact ⟨hadj_pred i, ((mem_setA G 2 _).mp hm).1⟩
      · exact ⟨hadj_succ i, ((mem_setA G 2 _).mp hp).1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (hpm_ne i), ← degreeNeighborCount_def] at hcard
    have := (mem_setA G 2 (vert i)).mp hi
    have := hG.degreeNeighborCount_two_add_three hno1 (vert i); omega
  · obtain ⟨⟨_, _, hu_uniq⟩, ⟨_, _, hw_uniq⟩⟩ := hG.exists_unique_setB_one_neighbor hno1 hi
    rcases hL_mem (i - 1).val (ZMod.val_lt _) with hmA | hmB <;>
      rcases hL_mem (i + 1).val (ZMod.val_lt _) with hpA | hpB
    · exact absurd ((hw_uniq _ ⟨((mem_setA G 2 _).mp hmA).1, hadj_pred i⟩).trans
        (hw_uniq _ ⟨((mem_setA G 2 _).mp hpA).1, hadj_succ i⟩).symm) (hpm_ne i)
    · exact Or.inr ⟨hmA, hpB⟩
    · exact Or.inl ⟨hmB, hpA⟩
    · exact absurd ((hu_uniq _ ⟨hmB, hadj_pred i⟩).trans
        (hu_uniq _ ⟨hpB, hadj_succ i⟩).symm) (hpm_ne i)

/-- Claim 2.4(iii): if two distinct $A_2$-vertices `x, y` share a common $B_0$-neighbor `v`,
then there exist $B_1$-vertices `x₁, y₁` forming a $5$-cycle `v - x - x₁ - y₁ - y - v`. -/
theorem five_cycle_of_common_setB_zero_neighbor (hG : IsMinimalCounterexample G)
    (hno1 : ∀ v : V, G.degree v ≠ 1) {x y v : V}
    (hx : x ∈ setA G 2) (hy : y ∈ setA G 2) (hxy : x ≠ y)
    (hv : v ∈ setB G 0) (hvx : G.Adj v x) (hvy : G.Adj v y) :
    ∃ x₁ ∈ setB G 1, ∃ y₁ ∈ setB G 1, G.Adj x x₁ ∧ G.Adj x₁ y₁ ∧ G.Adj y₁ y := by
  classical
  have hx' := (mem_setA G 2 x).mp hx
  have hy' := (mem_setA G 2 y).mp hy
  have hv' := (mem_setB G 0 v).mp hv
  obtain ⟨⟨x₁, ⟨hx₁B1, hxx₁⟩, _⟩, ⟨x', hx'A2, hxx', _⟩⟩ :=
    hG.mem_setA_two_of_adj_setA_two_with_setB_zero hno1 hx ⟨v, hv, hvx.symm⟩
  obtain ⟨⟨y₁, ⟨hy₁B1, hyy₁⟩, _⟩, ⟨y', hy'A2, hyy', _⟩⟩ :=
    hG.mem_setA_two_of_adj_setA_two_with_setB_zero hno1 hy ⟨v, hv, hvy.symm⟩
  refine ⟨x₁, hx₁B1, y₁, hy₁B1, hxx₁, ?_, hyy₁.symm⟩
  by_contra hnotadj
  have hx₁' := (mem_setB G 1 x₁).mp hx₁B1
  have hy₁' := (mem_setB G 1 y₁).mp hy₁B1
  have hx'deg := ((mem_setA G 2 x').mp hx'A2).1
  have hy'deg := ((mem_setA G 2 y').mp hy'A2).1
  obtain ⟨⟨x₂, ⟨hx₂B1, hx₁x₂⟩, _⟩, ⟨_, _, hx₁_uniq3⟩⟩ :=
    hG.exists_unique_setB_one_neighbor hno1 hx₁B1
  have hx₂' := (mem_setB G 1 x₂).mp hx₂B1
  have hxx₁_ne : x ≠ x₁ := fun h ↦ by subst h; omega
  have hxx₂_ne : x ≠ x₂ := fun h ↦ by subst h; omega
  have hxv_ne : x ≠ v := fun h ↦ by subst h; omega
  have hxy₁_ne : x ≠ y₁ := fun h ↦ by subst h; omega
  have hyx₁_ne : y ≠ x₁ := fun h ↦ by subst h; omega
  have hyx₂_ne : y ≠ x₂ := fun h ↦ by subst h; omega
  have hyv_ne : y ≠ v := fun h ↦ by subst h; omega
  have hyy₁_ne : y ≠ y₁ := fun h ↦ by subst h; omega
  have hy'x₁_ne : y' ≠ x₁ := fun h ↦ by subst h; omega
  have hy'x₂_ne : y' ≠ x₂ := fun h ↦ by subst h; omega
  have hy'v_ne : y' ≠ v := fun h ↦ by subst h; omega
  have hy'y₁_ne : y' ≠ y₁ := fun h ↦ by subst h; omega
  have hyy'_ne : y ≠ y' := hyy'.ne
  have hxy'_ne : x ≠ y' := fun h ↦
    hG.not_triangle_with_degree_two hv'.1 hvx (h ▸ hyy'.symm) hvy.symm
  have hx₁v_ne : x₁ ≠ v := fun h ↦ by subst h; omega
  have hx₂v_ne : x₂ ≠ v := fun h ↦ by subst h; omega
  have hy₁v_ne : y₁ ≠ v := fun h ↦ by subst h; omega
  have hx₁x₂_ne : x₁ ≠ x₂ := hx₁x₂.ne
  have hx₁y₁_ne : x₁ ≠ y₁ := fun h ↦
    not_two_common_neighbors_of_isC4Free hG.isC4Free hxy hx₁v_ne.symm
      hvx.symm hvy.symm hxx₁ (h ▸ hyy₁)
  have hx₂y₁_ne : x₂ ≠ y₁ := fun h ↦ hnotadj (h ▸ hx₁x₂)
  have hx₁y_notadj : ¬ G.Adj x₁ y := fun hadj ↦
    hxy ((hx₁_uniq3 x ⟨hx'.1, hxx₁.symm⟩).trans (hx₁_uniq3 y ⟨hy'.1, hadj⟩).symm)
  have hS_indep : G.IsIndepSet (({x₁, y} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hx₁y_notadj hadj
    · exact hx₁y_notadj hadj.symm
    · exact hab rfl
  have hnx₁ : G.neighborFinset x₁ = {x, x₂} :=
    neighborFinset_eq_pair hx₁'.1 hxx₂_ne hxx₁.symm hx₁x₂
  have hny : G.neighborFinset y = {v, y₁, y'} :=
    neighborFinset_eq_triple hy'.1 hy₁v_ne.symm hy'v_ne.symm hy'y₁_ne.symm hvy.symm hyy₁ hyy'
  have hnv : G.neighborFinset v = {x, y} :=
    neighborFinset_eq_pair hv'.1 hxy hvx hvy
  have hnx : G.neighborFinset x = {v, x₁, x'} :=
    neighborFinset_eq_triple hx'.1 hx₁v_ne.symm (fun h ↦ by subst h; omega)
      (fun h ↦ by subst h; omega) hvx.symm hxx₁ hxx'
  let S : Finset V := {x₁, y}
  let U : Finset V := G.finsetClosedNeighborFinset S
  have hU_eq : U = {x₁, x₂, x, y, v, y₁, y'} := by
    ext w
    simp only [U, S, G.mem_finsetClosedNeighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | ⟨s, hs | hs, hsw⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hs] at hsw
        have hw : w ∈ G.neighborFinset x₁ := (mem_neighborFinset G x₁ w).mpr hsw
        rw [hnx₁] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      · rw [hs] at hsw
        have hw : w ∈ G.neighborFinset y := (mem_neighborFinset G y w).mpr hsw
        rw [hny] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨x₁, Or.inl rfl, hx₁x₂⟩
      · exact Or.inr ⟨x₁, Or.inl rfl, hxx₁.symm⟩
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨y, Or.inr rfl, hvy.symm⟩
      · exact Or.inr ⟨y, Or.inr rfl, hyy₁⟩
      · exact Or.inr ⟨y, Or.inr rfl, hyy'⟩
  have hsetW : setWeight G U = 39 := by
    rw [hU_eq,
      setWeight_insert_of_notMem G (by simp [hx₁x₂_ne, hxx₁_ne.symm, hyx₁_ne.symm, hx₁v_ne,
        hx₁y₁_ne, hy'x₁_ne.symm]),
      setWeight_insert_of_notMem G (by simp [hxx₂_ne.symm, hyx₂_ne.symm, hx₂v_ne, hx₂y₁_ne,
        hy'x₂_ne.symm]),
      setWeight_insert_of_notMem G (by simp [hxy, hxv_ne, hxy₁_ne, hxy'_ne]),
      setWeight_insert_of_notMem G (by simp [hyv_ne, hyy₁_ne, hyy'_ne]),
      setWeight_insert_of_notMem G (by simp [hy₁v_ne.symm, hy'v_ne.symm]),
      setWeight_insert_of_notMem G (by simp [hy'y₁_ne.symm]),
      setWeight_singleton,
      vertexWeight_of_degree_two hx₁'.1, vertexWeight_of_degree_two hx₂'.1,
      vertexWeight_of_degree_three hx'.1, vertexWeight_of_degree_three hy'.1,
      vertexWeight_of_degree_two hv'.1, vertexWeight_of_degree_two hy₁'.1,
      vertexWeight_of_degree_three hy'deg]
  have hdeg_of_adj_U : ∀ {w u : V}, w ∉ U → u ∈ U → G.Adj w u →
      ((u = x₂ ∨ u = x) ∧ G.degree w = 3) ∨ ((u = y₁ ∨ u = y') ∧ G.degree w = 2) := by
    intro w u hwU huU hwu
    rw [hU_eq] at huU
    simp only [Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with hu | hu | hu | hu | hu | hu | hu
    · rw [hu] at hwu
      have hw : w ∈ G.neighborFinset x₁ := (mem_neighborFinset G x₁ w).mpr hwu.symm
      rw [hnx₁] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact absurd (by rw [hU_eq]; simp) hwU
    · rw [hu] at hwu
      left; refine ⟨Or.inl hu, ?_⟩
      rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 w with hw2 | hw3
      · exfalso
        have hwB1 := hG.mem_setB_one_of_adj_setB_one hx₂B1 hwu.symm hw2
        obtain ⟨⟨_, _, hb_uniq⟩, _⟩ := hG.exists_unique_setB_one_neighbor hno1 hx₂B1
        have hwx1 : w = x₁ :=
          (hb_uniq w ⟨hwB1, hwu.symm⟩).trans (hb_uniq x₁ ⟨hx₁B1, hx₁x₂.symm⟩).symm
        exact hwU (by rw [hwx1, hU_eq]; simp)
      · exact hw3
    · rw [hu] at hwu
      left; refine ⟨Or.inr hu, ?_⟩
      have hw : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr hwu.symm
      rw [hnx] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact absurd (by rw [hU_eq]; simp) hwU
      · exact absurd (by rw [hU_eq]; simp) hwU
      · exact hx'deg
    · rw [hu] at hwu
      have hw : w ∈ G.neighborFinset y := (mem_neighborFinset G y w).mpr hwu.symm
      rw [hny] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact absurd (by rw [hU_eq]; simp) hwU
    · rw [hu] at hwu
      have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hwu.symm
      rw [hnv] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact absurd (by rw [hU_eq]; simp) hwU
    · rw [hu] at hwu
      right; refine ⟨Or.inl hu, ?_⟩
      rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 w with hw2 | hw3
      · exact hw2
      · exfalso
        obtain ⟨_, ⟨_, _, hz_uniq⟩⟩ := hG.exists_unique_setB_one_neighbor hno1 hy₁B1
        have hwy : w = y := (hz_uniq w ⟨hw3, hwu.symm⟩).trans (hz_uniq y ⟨hy'.1, hyy₁.symm⟩).symm
        exact hwU (by rw [hwy, hU_eq]; simp)
    · rw [hu] at hwu
      right; refine ⟨Or.inr hu, ?_⟩
      rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 w with hw2 | hw3
      · exact hw2
      · exfalso
        have ht3 : (degreeNeighborFinset G 3 y').card = 1 := by
          have := hG.degreeNeighborCount_two_add_three hno1 y'
          have := ((mem_setA G 2 y').mp hy'A2).2
          rw [← degreeNeighborCount_def]; omega
        obtain ⟨_, _, hz_uniq⟩ := exists_unique_of_card_eq_one ht3
        have hwy : w = y :=
          (hz_uniq w ((mem_degreeNeighborFinset G 3 y' w).mpr ⟨hwu.symm, hw3⟩)).trans
            (hz_uniq y ((mem_degreeNeighborFinset G 3 y' y).mpr ⟨hyy'.symm, hy'.1⟩)).symm
        exact hwU (by rw [hwy, hU_eq]; simp)
  have hcut_le1 : ∀ w : V, w ∉ U → cutNeighborCount G U w ≤ 1 := by
    intro w hwU
    rw [cutNeighborCount_def, Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    simp only [Finset.mem_inter, mem_neighborFinset] at ha hb
    rcases hdeg_of_adj_U hwU ha.2 ha.1 with ⟨ha_x, hdw3⟩ | ⟨ha_y, hdw2⟩
    · rcases hdeg_of_adj_U hwU hb.2 hb.1 with ⟨hb_x, _⟩ | ⟨_, hdw2⟩
      · have hwx1 : w ≠ x₁ := fun h ↦ hwU (by rw [h, hU_eq]; simp)
        rcases ha_x with rfl | rfl <;> rcases hb_x with rfl | rfl
        · exact hab rfl
        · exact not_two_common_neighbors_of_isC4Free hG.isC4Free hwx1 hxx₂_ne.symm
            ha.1 hx₁x₂ hb.1 hxx₁.symm
        · exact not_two_common_neighbors_of_isC4Free hG.isC4Free hwx1 hxx₂_ne
            ha.1 hxx₁.symm hb.1 hx₁x₂
        · exact hab rfl
      · omega
    · rcases hdeg_of_adj_U hwU hb.2 hb.1 with ⟨_, hdw3⟩ | ⟨hb_y, _⟩
      · omega
      · have hwy : w ≠ y := fun h ↦ hwU (by rw [h, hU_eq]; simp)
        rcases ha_y with rfl | rfl <;> rcases hb_y with rfl | rfl
        · exact hab rfl
        · exact not_two_common_neighbors_of_isC4Free hG.isC4Free hwy hy'y₁_ne.symm
            ha.1 hyy₁ hb.1 hyy'
        · exact not_two_common_neighbors_of_isC4Free hG.isC4Free hwy hy'y₁_ne
            ha.1 hyy' hb.1 hyy₁
        · exact hab rfl
  let f : V → ℕ := fun u ↦
    ∑ w : ↑(U : Set V)ᶜ, if G.Adj w.1 u then (if G.degree w.1 = 2 then 3 else 1) else 0
  have hwc_le : weightChange G U ≤ 11 := by
    rw [weightChange_eq_sum_vertexWeightOfDegree G hG.isSubcubic U]
    have hterm : ∀ w : ↑(U : Set V)ᶜ,
        vertexWeightOfDegree (G.degree w.1 - cutNeighborCount G U w.1) -
          vertexWeightOfDegree (G.degree w.1) =
        ∑ u ∈ U, if G.Adj w.1 u then (if G.degree w.1 = 2 then 3 else 1) else 0 := by
      intro w
      have hc := hcut_le1 w.1 w.2
      have hsum_ite :
          ∑ u ∈ U, (if G.Adj w.1 u then (if G.degree w.1 = 2 then 3 else 1) else 0) =
            cutNeighborCount G U w.1 * (if G.degree w.1 = 2 then 3 else 1) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          cutNeighborCount_def]
        congr 2; ext u; simp [and_comm]
      rw [hsum_ite]
      rcases hG.degree_eq_two_or_three_of_no_deg_one hno1 w.1 with h | h <;>
        interval_cases cutNeighborCount G U w.1 <;> simp [h]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    change ∑ u ∈ U, f u ≤ 11
    have hf_le : ∀ (u : V) (c : ℕ),
        (∀ w : V, w ∉ U → G.Adj w u → (if G.degree w = 2 then 3 else 1) ≤ c) →
        f u ≤ c * (G.neighborFinset u \ U).card := by
      intro u c hbound
      calc f u ≤ ∑ w : ↑(U : Set V)ᶜ, (if G.Adj w.1 u then c else 0) :=
            Finset.sum_le_sum fun w _ ↦ by
              by_cases hadj : G.Adj w.1 u
              · simp only [hadj, ↓reduceIte]; exact hbound w.1 w.2 hadj
              · simp [hadj]
        _ = c * (G.neighborFinset u \ U).card := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_comm]
            congr 1
            refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
              (fun _ _ _ _ h ↦ Subtype.ext h) ?_
            · exact Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset G u w.1).mpr (Finset.mem_filter.mp hw).2.symm, w.2⟩
            · intro z hz; rw [Finset.mem_sdiff, mem_neighborFinset] at hz
              exact ⟨⟨z, hz.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1.symm⟩, rfl⟩
    have hf_zero : ∀ u : V, G.neighborFinset u ⊆ U → f u = 0 := fun u hsub ↦
      Finset.sum_eq_zero fun w _ ↦ by
        by_cases hadj : G.Adj w.1 u
        · exact absurd (hsub ((mem_neighborFinset G u w.1).mpr hadj.symm)) w.2
        · simp [hadj]
    have hx₁_z : f x₁ = 0 := hf_zero x₁ (by rw [hnx₁, hU_eq]; intro z hz; simp at hz ⊢; tauto)
    have hy_z : f y = 0 := hf_zero y (by rw [hny, hU_eq]; intro z hz; simp at hz ⊢; tauto)
    have hv_z : f v = 0 := hf_zero v (by rw [hnv, hU_eq]; intro z hz; simp at hz ⊢; tauto)
    have hx₂_le : f x₂ ≤ 1 := by
      have h1 := hf_le x₂ 1 fun w hwU hwx₂ ↦ by
        rcases hdeg_of_adj_U hwU (by rw [hU_eq]; simp) hwx₂ with ⟨_, hd3⟩ | ⟨h | h, _⟩
        · simp [hd3]
        · exact absurd h hx₂y₁_ne
        · exact absurd h hy'x₂_ne.symm
      have hsub : G.neighborFinset x₂ \ U ⊆ (G.neighborFinset x₂).erase x₁ := fun z hz ↦ by
        rw [Finset.mem_sdiff] at hz
        exact Finset.mem_erase.mpr ⟨fun h ↦ hz.2 (by rw [h, hU_eq]; simp), hz.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G x₂ x₁).mpr hx₁x₂.symm),
        card_neighborFinset_eq_degree, hx₂'.1] at hcard; omega
    have hx_le : f x ≤ 1 := by
      have h1 := hf_le x 1 fun w hwU hwx ↦ by
        rcases hdeg_of_adj_U hwU (by rw [hU_eq]; simp) hwx with ⟨_, hd3⟩ | ⟨h | h, _⟩
        · simp [hd3]
        · exact absurd h hxy₁_ne
        · exact absurd h hxy'_ne
      have hsub : G.neighborFinset x \ U ⊆ {x'} := fun z hz ↦ by
        rw [Finset.mem_sdiff, hnx] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz.1 with rfl | rfl | rfl
        · exact absurd (by rw [hU_eq]; simp) hz.2
        · exact absurd (by rw [hU_eq]; simp) hz.2
        · rfl
      have hcard := Finset.card_le_card hsub; rw [Finset.card_singleton] at hcard; omega
    have hy₁_le : f y₁ ≤ 3 := by
      have h1 := hf_le y₁ 3 fun _ _ _ ↦ by split_ifs <;> omega
      have hsub : G.neighborFinset y₁ \ U ⊆ (G.neighborFinset y₁).erase y := fun z hz ↦ by
        rw [Finset.mem_sdiff] at hz
        exact Finset.mem_erase.mpr ⟨fun h ↦ hz.2 (by rw [h, hU_eq]; simp), hz.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G y₁ y).mpr hyy₁.symm),
        card_neighborFinset_eq_degree, hy₁'.1] at hcard; omega
    have hy'_le : f y' ≤ 6 := by
      have h1 := hf_le y' 3 fun _ _ _ ↦ by split_ifs <;> omega
      have hsub : G.neighborFinset y' \ U ⊆ (G.neighborFinset y').erase y := fun z hz ↦ by
        rw [Finset.mem_sdiff] at hz
        exact Finset.mem_erase.mpr ⟨fun h ↦ hz.2 (by rw [h, hU_eq]; simp), hz.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G y' y).mpr hyy'.symm),
        card_neighborFinset_eq_degree, hy'deg] at hcard; omega
    rw [hU_eq,
      Finset.sum_insert (by simp [hx₁x₂_ne, hxx₁_ne.symm, hyx₁_ne.symm, hx₁v_ne, hx₁y₁_ne,
        hy'x₁_ne.symm]),
      Finset.sum_insert (by simp [hxx₂_ne.symm, hyx₂_ne.symm, hx₂v_ne, hx₂y₁_ne, hy'x₂_ne.symm]),
      Finset.sum_insert (by simp [hxy, hxv_ne, hxy₁_ne, hxy'_ne]),
      Finset.sum_insert (by simp [hyv_ne, hyy₁_ne, hyy'_ne]),
      Finset.sum_insert (by simp [hy₁v_ne.symm, hy'v_ne.symm]),
      Finset.sum_insert (by simp [hy'y₁_ne.symm]),
      Finset.sum_singleton]
    omega
  have hkey := hG.keyLemma (S := S) (by simp [S]) hS_indep
  have hScard : S.card = 2 := Finset.card_pair hyx₁_ne.symm
  change setWeight G U < 14 * S.card + weightChange G U at hkey
  omega

end IsMinimalCounterexample

end GoodCycleSection

end Papers.arxiv_2112_11720

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Tobias Heuer, Peter
   Sanders, Christian Schulz, Daniel Seemaier, "Deep Multilevel Graph Partitioning",
   arXiv:2105.02022, https://arxiv.org/abs/2105.02022. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2105_02022.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balance Constraint, Adaptive Imbalance, and General `k` Splitting

Formalizes the mathematical properties of balancing, coarsening bounds, recursive bipartitioning,
and general-`k` block subdivision from Sections 2, 3, and 4 of Gottesbüren, Heuer, Sanders,
Schulz, and Seemaier, *Deep Multilevel Graph Partitioning* (`arXiv:2105.02022`):

## Main definitions

- `greedyBalancedPartition`: Constructive greedy algorithm computing an `L_{max, k}`-balanced
  `k`-way partition of any weighted graph (`main.tex:794-799`).
- `Partition.blockExcess`, `Partition.rebalancePartition`: Block overload `o(B)` and terminating
  greedy rebalancing procedure restoring `L_{max, k}`-balance from any partition
  (`main.tex:798-805, 904-905`).
- `WeightedGraph.maxClusterWeightBound`, `relativeGain`, `degreeBucket`: Coarsening weight cap
  `U = ε * c(V) / k'`, relative gain, and logarithmic degree buckets (`main.tex:842-863, 906-907`).
- `adaptiveImbalance`, `RecursiveBipartition`: Adaptive imbalance parameter `ε'` and recursive
  bipartition tree (`main.tex:581-591, 697`).
- `iterSplitFinalCounts`, `splitHeavyCounts`: Final block-count subdivision for general `k`
  (`main.tex:776-787`).

## Main results

- `exists_balanced_partition`, `greedyBalancedPartition_isBalanced`: Every weighted graph admits
  an `L_{max, k}`-balanced `k`-way partition, found constructively by the greedy algorithm
  (`main.tex:797-799`).
- `exists_no_traditionallyBalanced_partition`: Sharp contrast showing a concrete weighted graph
  with no traditional `L_k`-balanced partition (`main.tex:518-521, 790-797`).
- `Partition.rebalancePartition_isBalanced`: Greedy single-vertex moves always restore
  `L_{max, k}`-balance from any initial partition (`main.tex:798-804`).
- `isTraditionallyBalanced_of_isBalanced_of_maxNodeWeight_le`: Enforcing `max_v c(v) ≤ U` implies
  `L_{max, k'} = (1 + ε) * c(V) / k' ≤ L_{k'}` (`main.tex:842-845`).
- `RecursiveBipartition.leaf_weight_le`: If every recursive bipartition is `ε'`-balanced, every
  leaf block of the final `k`-way partition is `ε`-balanced (`main.tex:589-591`).
- `generalK_heavy_light_counts`: At `k' = floor₂(k)` blocks, there are exactly `k - k'` heavy
  blocks (`f_B = 2`) and `2 * k' - k` light blocks (`f_B = 1`), and splitting heavy blocks yields
  `k` blocks (`main.tex:784-787`).
-/

public section

namespace Papers.arxiv_2105_02022

/-! ### Average-weight block existence and greedy `L_{max, k}`-balanced partitioning -/

section GreedyBalance

variable {V : Type*}

/-- Every `k`-way partition (`k ≥ 1`) has a block of weight at most the average `c(V) / k`
(`main.tex:798-799`). -/
theorem Partition.exists_blockWeight_le_avg [Fintype V] {k : ℕ} (hk : 0 < k)
    (G : WeightedGraph V) (P : Partition V k) :
    ∃ i : Fin k, (P.blockWeight G i : ℝ) ≤ (G.totalNodeWeight : ℝ) / k := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j : Fin k ↦ P.blockWeight G j) hne
  refine ⟨i, ?_⟩
  have hsum : k * P.blockWeight G i ≤ G.totalNodeWeight := by
    calc k * P.blockWeight G i
        = ∑ _j : Fin k, P.blockWeight G i := by simp
      _ ≤ ∑ j : Fin k, P.blockWeight G j :=
          Finset.sum_le_sum (fun j _ ↦ hi j (Finset.mem_univ j))
      _ = G.totalNodeWeight := P.sum_blockWeight G
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk_pos]
  have hsumR : (k : ℝ) * (P.blockWeight G i : ℝ) ≤ (G.totalNodeWeight : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- If some block strictly exceeds `c(V) / k`, then another block has weight strictly less than
`c(V) / k`. -/
theorem Partition.exists_blockWeight_lt_avg [Fintype V] {k : ℕ} (hk : 0 < k)
    (G : WeightedGraph V) (P : Partition V k) {i₀ : Fin k}
    (hi₀ : (G.totalNodeWeight : ℝ) / k < (P.blockWeight G i₀ : ℝ)) :
    ∃ j : Fin k, (P.blockWeight G j : ℝ) < (G.totalNodeWeight : ℝ) / k := by
  by_contra hall
  push Not at hall
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum_gt : (G.totalNodeWeight : ℝ) < ∑ j : Fin k, (P.blockWeight G j : ℝ) := by
    have hlt : ∑ _j : Fin k, ((G.totalNodeWeight : ℝ) / k) <
        ∑ j : Fin k, (P.blockWeight G j : ℝ) :=
      Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    have hlhs : ∑ _j : Fin k, ((G.totalNodeWeight : ℝ) / k) = (G.totalNodeWeight : ℝ) := by
      simp [mul_div_cancel₀ _ (ne_of_gt hk_pos)]
    linarith
  have hsum_eq : ∑ j : Fin k, (P.blockWeight G j : ℝ) = (G.totalNodeWeight : ℝ) := by
    exact_mod_cast P.sum_blockWeight G
  linarith

/-- Select a block index minimizing a weight function `w : Fin k → ℕ` (for `0 < k`). -/
private def minWeightBlock {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) : Fin k :=
  (List.finRange k).foldl (fun best j ↦ if w j < w best then j else best) ⟨0, hk⟩

private lemma minWeightBlock_le {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) (j : Fin k) :
    w (minWeightBlock hk w) ≤ w j := by
  unfold minWeightBlock
  have hfold : ∀ (l : List (Fin k)) (init : Fin k),
      w (l.foldl (fun best x ↦ if w x < w best then x else best) init) ≤ w init ∧
        ∀ x ∈ l, w (l.foldl (fun best y ↦ if w y < w best then y else best) init) ≤ w x := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨le_rfl, fun _ hx ↦ by simp at hx⟩
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      set init' := if w a < w init then a else init
      have hinit'_le : w init' ≤ w init := by
        dsimp only [init']
        split_ifs with h <;> omega
      have hinit'_a : w init' ≤ w a := by
        dsimp only [init']
        split_ifs with h <;> omega
      obtain ⟨h1, h2⟩ := ih init'
      refine ⟨h1.trans hinit'_le, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact h1.trans hinit'_a
      · exact h2 x hxt
  exact (hfold (List.finRange k) ⟨0, hk⟩).2 j (List.mem_finRange j)

/-- Fold vertices of a list greedily into minimum-weight blocks, returning `(blockWeights, f)`. -/
private def greedyFold [DecidableEq V] (G : WeightedGraph V) {k : ℕ} (hk : 0 < k) :
    List V → (Fin k → ℕ) × (V → Fin k)
  | [] => (fun _ ↦ 0, fun _ ↦ ⟨0, hk⟩)
  | v :: vs =>
      let (w, f) := greedyFold G hk vs
      let i := minWeightBlock hk w
      (Function.update w i (w i + G.nodeWeight v), Function.update f v i)

private lemma greedyFold_spec [Fintype V] [DecidableEq V] (G : WeightedGraph V) {k : ℕ}
    (hk : 0 < k) :
    ∀ (l : List V), l.Nodup →
      let res := greedyFold G hk l
      (∀ j : Fin k, res.1 j = ∑ u ∈ l.toFinset.filter (fun u ↦ res.2 u = j), G.nodeWeight u) ∧
      (∀ j : Fin k, (res.1 j : ℝ) ≤ (G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ))
  | [], _ => by
      refine ⟨fun j ↦ ?_, fun _ ↦ ?_⟩
      · simp only [List.toFinset_nil, Finset.filter_empty, Finset.sum_empty]
        rfl
      · simp only [greedyFold, Nat.cast_zero]
        positivity
  | v :: vs, hnd => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hv_not_mem, hnd_vs⟩ := hnd
      obtain ⟨hw_eq, hw_bound⟩ := greedyFold_spec G hk vs hnd_vs
      set w := (greedyFold G hk vs).1
      set f := (greedyFold G hk vs).2
      set i := minWeightBlock hk w
      have hsum_vs : ∑ j : Fin k, w j ≤ G.totalNodeWeight := by
        have heq : ∑ j : Fin k, w j = G.setNodeWeight vs.toFinset := by
          rw [WeightedGraph.setNodeWeight_eq_sum]
          trans (∑ j : Fin k, ∑ u ∈ vs.toFinset.filter (fun u ↦ f u = j), G.nodeWeight u)
          · exact Finset.sum_congr rfl (fun j _ ↦ hw_eq j)
          · rw [← Finset.sum_biUnion]
            · congr 1
              ext u
              simp
            · intro a _ b _ hab
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro u ha hb
              simp only [Finset.mem_filter] at ha hb
              exact hab (ha.2.symm.trans hb.2)
        rw [heq]
        exact G.setNodeWeight_le_totalNodeWeight vs.toFinset
      have hwi_le_avg : (w i : ℝ) ≤ (G.totalNodeWeight : ℝ) / k := by
        have hmul : k * w i ≤ G.totalNodeWeight := by
          calc k * w i = ∑ _j : Fin k, w i := by simp
            _ ≤ ∑ j : Fin k, w j := Finset.sum_le_sum (fun j _ ↦ minWeightBlock_le hk w j)
            _ ≤ G.totalNodeWeight := hsum_vs
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
        rw [le_div_iff₀ hk_pos]
        have hmulR : (k : ℝ) * (w i : ℝ) ≤ (G.totalNodeWeight : ℝ) := by exact_mod_cast hmul
        linarith
      constructor
      · intro j
        change Function.update w i (w i + G.nodeWeight v) j =
          ∑ u ∈ (v :: vs).toFinset.filter (fun u ↦ Function.update f v i u = j), G.nodeWeight u
        have hflt : (v :: vs).toFinset.filter (fun u ↦ Function.update f v i u = j) =
            (if j = i then insert v (vs.toFinset.filter (fun u ↦ f u = j))
              else vs.toFinset.filter (fun u ↦ f u = j)) := by
          ext u
          by_cases huv : u = v
          · subst huv
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji, hv_not_mem, Ne.symm hji]
          · by_cases hji : j = i
            · subst hji; simp [huv]
            · simp [huv, hji]
        rw [hflt]
        by_cases hji : j = i
        · subst hji
          have hv_not_flt : v ∉ vs.toFinset.filter (fun u ↦ f u = i) := by
            simp [hv_not_mem]
          simp only [Function.update_self, ↓reduceIte, Finset.sum_insert hv_not_flt, hw_eq i]
          ring
        · simp [hji, hw_eq j]
      · intro j
        change (Function.update w i (w i + G.nodeWeight v) j : ℝ) ≤
          (G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ)
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, Nat.cast_add]
          have hcv : (G.nodeWeight v : ℝ) ≤ (G.maxNodeWeight : ℝ) := by
            exact_mod_cast G.nodeWeight_le_maxNodeWeight v
          linarith
        · simpa [hji] using hw_bound j

/-- Constructive greedy `k`-way partition assigning vertices sequentially to a block of minimum
current weight (`main.tex:797-799`). -/
noncomputable def greedyBalancedPartition [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (k : ℕ) (hk : 0 < k) : Partition V k :=
  ⟨(greedyFold G hk Finset.univ.toList).2⟩

/-- The greedy algorithm produces a partition whose every block has weight at most
`c(V) / k + max_v c(v)` (`main.tex:797-799`). -/
theorem greedyBalancedPartition_blockWeight_le [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (k : ℕ) (hk : 0 < k) (i : Fin k) :
    ((greedyBalancedPartition G k hk).blockWeight G i : ℝ) ≤
      (G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ) := by
  have hnd : (Finset.univ : Finset V).toList.Nodup := Finset.nodup_toList _
  obtain ⟨hw_eq, hw_bound⟩ := greedyFold_spec G hk Finset.univ.toList hnd
  have hbw : (greedyBalancedPartition G k hk).blockWeight G i =
      (greedyFold G hk Finset.univ.toList).1 i := by
    rw [hw_eq i, Partition.blockWeight_eq_setNodeWeight, WeightedGraph.setNodeWeight_eq_sum]
    congr 1
    ext v
    simp [greedyBalancedPartition]
  rw [hbw]
  exact hw_bound i

/-- The greedy algorithm always produces an `L_{max, k}`-balanced `k`-way partition
(`main.tex:797-799`). -/
theorem greedyBalancedPartition_isBalanced [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (k : ℕ) (hk : 0 < k) (ε : ℝ) :
    (greedyBalancedPartition G k hk).IsBalanced G ε :=
  (Partition.isBalanced_iff _ _ _).mpr fun i ↦
    (greedyBalancedPartition_blockWeight_le G k hk i).trans
      (G.avg_add_maxNodeWeight_le_maxBalanceBound k ε)

/-- Every finite weighted graph admits an `L_{max, k}`-balanced `k`-way partition for every
`k ≥ 1` (`main.tex:797`). -/
theorem exists_balanced_partition [Fintype V] (G : WeightedGraph V) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) : ∃ P : Partition V k, P.IsBalanced G ε := by
  classical
  exact ⟨greedyBalancedPartition G k hk, greedyBalancedPartition_isBalanced G k hk ε⟩

/-- Contrast with the traditional balance constraint `L_k`: there exists a weighted graph on `Fin 2`
admitting no `L_2`-balanced 2-way partition at `ε = 0.03`, while admitting an `L_{max, 2}`-balanced
2-way partition (`main.tex:518-521, 790-797`). -/
theorem exists_no_traditionallyBalanced_partition :
    ∃ G : WeightedGraph (Fin 2),
      (¬ ∃ P : Partition (Fin 2) 2, P.IsTraditionallyBalanced G (3 / 100)) ∧
      (∃ P : Partition (Fin 2) 2, P.IsBalanced G (3 / 100)) := by
  let G : WeightedGraph (Fin 2) :=
    { graph := ⊥
      nodeWeight := fun v ↦ if v = 0 then 3 else 1
      nodeWeight_pos := fun v ↦ by fin_cases v <;> decide
      edgeWeight := fun _ ↦ 0
      edgeWeight_pos_of_mem := fun h ↦ by simp at h
      edgeWeight_eq_zero_of_not_mem := fun _ ↦ rfl }
  refine ⟨G, ?_, exists_balanced_partition G 2 (by decide) (3 / 100)⟩
  rintro ⟨P, hP⟩
  have htot : G.totalNodeWeight = 4 := by
    rw [WeightedGraph.totalNodeWeight_eq_setNodeWeight, WeightedGraph.setNodeWeight_eq_sum,
      Fin.sum_univ_two]
    simp [G]
  have hceil : Nat.ceil ((G.totalNodeWeight : ℝ) / (2 : ℕ)) = 2 := by
    rw [htot]
    norm_num
  have hbound : G.traditionalBalanceBound 2 (3 / 100) = 206 / 100 := by
    rw [WeightedGraph.traditionalBalanceBound_eq, hceil]
    norm_num
  have hmem : (0 : Fin 2) ∈ P.block (P.blockOf 0) := by simp
  have hge3 : 3 ≤ P.blockWeight G (P.blockOf 0) := by
    rw [Partition.blockWeight_eq_setNodeWeight, WeightedGraph.setNodeWeight_eq_sum]
    calc 3 = G.nodeWeight 0 := rfl
      _ ≤ ∑ v ∈ P.block (P.blockOf 0), G.nodeWeight v :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  have hle := (Partition.isTraditionallyBalanced_iff P G (3 / 100)).mp hP (P.blockOf 0)
  rw [hbound] at hle
  have hge3R : (3 : ℝ) ≤ (P.blockWeight G (P.blockOf 0) : ℝ) := by exact_mod_cast hge3
  linarith

end GreedyBalance

/-! ### Greedy rebalancing algorithm and excess weight -/

section Rebalancing

variable {V : Type*} {k : ℕ}

/-- Excess weight `o(B) := max(0, c(B) - L_{max, k})` of block `i` (`main.tex:905`). -/
noncomputable def Partition.blockExcess [Fintype V] (P : Partition V k) (G : WeightedGraph V)
    (ε : ℝ) (i : Fin k) : ℝ :=
  max 0 ((P.blockWeight G i : ℝ) - G.maxBalanceBound k ε)

/-- A partition is `L_{max, k}`-balanced iff every block has zero excess weight. -/
theorem Partition.isBalanced_iff_blockExcess_eq_zero [Fintype V] (P : Partition V k)
    (G : WeightedGraph V) (ε : ℝ) :
    P.IsBalanced G ε ↔ ∀ i : Fin k, P.blockExcess G ε i = 0 := by
  rw [Partition.isBalanced_iff]
  simp [Partition.blockExcess]

/-- Reassign a single vertex `v` to block `j`. -/
def Partition.moveVertex [DecidableEq V] (P : Partition V k) (v : V) (j : Fin k) :
    Partition V k :=
  ⟨Function.update P.blockOf v j⟩

/-- Moving `v` from block `i = P.blockOf v` to `j ≠ i` decreases `blockWeight i` by `c(v)`. -/
theorem Partition.moveVertex_blockWeight_src [Fintype V] [DecidableEq V] (P : Partition V k)
    (G : WeightedGraph V) {v : V} {j : Fin k} (hne : P.blockOf v ≠ j) :
    (P.moveVertex v j).blockWeight G (P.blockOf v) + G.nodeWeight v =
      P.blockWeight G (P.blockOf v) := by
  have hv_mem : v ∈ P.block (P.blockOf v) := by simp
  have hblk : (P.moveVertex v j).block (P.blockOf v) = (P.block (P.blockOf v)).erase v := by
    ext u
    by_cases huv : u = v
    · subst huv; simp [moveVertex, Ne.symm hne]
    · simp [moveVertex, huv]
  rw [Partition.blockWeight_eq_setNodeWeight, Partition.blockWeight_eq_setNodeWeight,
    WeightedGraph.setNodeWeight_eq_sum, WeightedGraph.setNodeWeight_eq_sum,
    hblk, Finset.sum_erase_add _ _ hv_mem]

/-- Moving `v` from block `i ≠ j` to `j` increases `blockWeight j` by `c(v)`. -/
theorem Partition.moveVertex_blockWeight_dst [Fintype V] [DecidableEq V] (P : Partition V k)
    (G : WeightedGraph V) {v : V} {j : Fin k} (hne : P.blockOf v ≠ j) :
    (P.moveVertex v j).blockWeight G j = P.blockWeight G j + G.nodeWeight v := by
  have hv_nmem : v ∉ P.block j := by simp [hne]
  have hblk : (P.moveVertex v j).block j = insert v (P.block j) := by
    ext u
    by_cases huv : u = v
    · subst huv; simp [moveVertex]
    · simp [moveVertex, huv]
  rw [Partition.blockWeight_eq_setNodeWeight, Partition.blockWeight_eq_setNodeWeight,
    WeightedGraph.setNodeWeight_eq_sum, WeightedGraph.setNodeWeight_eq_sum,
    hblk, Finset.sum_insert hv_nmem, add_comm]

/-- Moving `v` leaves all blocks other than `P.blockOf v` and `j` unchanged. -/
theorem Partition.moveVertex_blockWeight_other [Fintype V] [DecidableEq V] (P : Partition V k)
    (G : WeightedGraph V) {v : V} {j r : Fin k} (hri : r ≠ P.blockOf v) (hrj : r ≠ j) :
    (P.moveVertex v j).blockWeight G r = P.blockWeight G r := by
  have hblk : (P.moveVertex v j).block r = P.block r := by
    ext u
    by_cases huv : u = v
    · subst huv; simp [moveVertex, Ne.symm hri, Ne.symm hrj]
    · simp [moveVertex, huv]
  rw [Partition.blockWeight_eq_setNodeWeight, Partition.blockWeight_eq_setNodeWeight, hblk]

/-- Discrete total overload potential `∑ i, (c(V_i) - ⌊L_{max, k}⌋₊)` used to prove termination
of greedy rebalancing. -/
noncomputable def Partition.natTotalOverload [Fintype V] (P : Partition V k)
    (G : WeightedGraph V) (ε : ℝ) : ℕ :=
  ∑ i : Fin k, (P.blockWeight G i - Nat.floor (G.maxBalanceBound k ε))

/-- A partition is `L_{max, k}`-balanced iff `natTotalOverload = 0`. -/
theorem Partition.isBalanced_iff_natTotalOverload_eq_zero [Fintype V] (P : Partition V k)
    (G : WeightedGraph V) (ε : ℝ) :
    P.IsBalanced G ε ↔ P.natTotalOverload G ε = 0 := by
  have hL_nonneg : 0 ≤ G.maxBalanceBound k ε :=
    le_trans (by positivity) (G.avg_add_maxNodeWeight_le_maxBalanceBound k ε)
  rw [Partition.isBalanced_iff]
  unfold Partition.natTotalOverload
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i _
    have hle : P.blockWeight G i ≤ Nat.floor (G.maxBalanceBound k ε) :=
      (Nat.le_floor_iff hL_nonneg).mpr (h i)
    omega
  · intro h i
    have h0 := h i (Finset.mem_univ i)
    have hle : P.blockWeight G i ≤ Nat.floor (G.maxBalanceBound k ε) := by omega
    exact (Nat.le_floor_iff hL_nonneg).mp hle

/-- Whenever a partition violates `L_{max, k}`-balance (`k ≥ 1`), there exist a vertex `v` in an
overloaded block and an underloaded target block `j` such that moving `v` to `j` keeps `j`
balanced and strictly decreases the total integer overload (`main.tex:798-805`). -/
theorem Partition.exists_balancing_move [Fintype V] [DecidableEq V] (hk : 0 < k)
    (G : WeightedGraph V) (ε : ℝ) (P : Partition V k) (hnbal : ¬ P.IsBalanced G ε) :
    ∃ (v : V) (j : Fin k),
      P.blockOf v ≠ j ∧
      ((P.moveVertex v j).blockWeight G j : ℝ) ≤ G.maxBalanceBound k ε ∧
      (P.moveVertex v j).natTotalOverload G ε < P.natTotalOverload G ε := by
  rw [Partition.isBalanced_iff] at hnbal
  push Not at hnbal
  obtain ⟨i, hi_over⟩ := hnbal
  have hL_ge : (G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ) ≤ G.maxBalanceBound k ε :=
    G.avg_add_maxNodeWeight_le_maxBalanceBound k ε
  have hL_nonneg : 0 ≤ G.maxBalanceBound k ε := le_trans (by positivity) hL_ge
  have hi_gt_avg : (G.totalNodeWeight : ℝ) / k < (P.blockWeight G i : ℝ) := by
    have : (0 : ℝ) ≤ (G.maxNodeWeight : ℝ) := by positivity
    linarith
  obtain ⟨j, hj_lt_avg⟩ := P.exists_blockWeight_lt_avg hk G hi_gt_avg
  have hij : i ≠ j := by
    intro h; subst h; linarith
  have hi_pos : 0 < P.blockWeight G i := by
    have h0 : (0 : ℝ) < (P.blockWeight G i : ℝ) := lt_of_le_of_lt hL_nonneg hi_over
    exact_mod_cast h0
  have hne_i : (P.block i).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : P.blockWeight G i = 0 := by
      rw [Partition.blockWeight_eq_setNodeWeight, hempty, WeightedGraph.setNodeWeight_empty]
    omega
  obtain ⟨v, hv⟩ := hne_i
  have hv_blk : P.blockOf v = i := (P.mem_block).mp hv
  have hv_ne : P.blockOf v ≠ j := by rwa [hv_blk]
  refine ⟨v, j, hv_ne, ?_, ?_⟩
  · rw [P.moveVertex_blockWeight_dst G hv_ne, Nat.cast_add]
    have hcv : (G.nodeWeight v : ℝ) ≤ (G.maxNodeWeight : ℝ) := by
      exact_mod_cast G.nodeWeight_le_maxNodeWeight v
    linarith
  · set F := Nat.floor (G.maxBalanceBound k ε)
    have hi_gt_F : F < P.blockWeight G i := by
      by_contra hle
      push Not at hle
      have := (Nat.le_floor_iff hL_nonneg).mp hle
      linarith
    have hj_le_F : (P.moveVertex v j).blockWeight G j ≤ F := by
      rw [Nat.le_floor_iff hL_nonneg, P.moveVertex_blockWeight_dst G hv_ne, Nat.cast_add]
      have hcv : (G.nodeWeight v : ℝ) ≤ (G.maxNodeWeight : ℝ) := by
        exact_mod_cast G.nodeWeight_le_maxNodeWeight v
      linarith
    have hi_drop : (P.moveVertex v j).blockWeight G i - F < P.blockWeight G i - F := by
      have hsrc := P.moveVertex_blockWeight_src G hv_ne
      rw [hv_blk] at hsrc
      have hcv_pos : 0 < G.nodeWeight v := G.nodeWeight_pos v
      omega
    unfold Partition.natTotalOverload
    apply Finset.sum_lt_sum
    · intro r _
      by_cases hri : r = i
      · subst hri; exact le_of_lt hi_drop
      · by_cases hrj : r = j
        · subst hrj; omega
        · have hne1 : r ≠ P.blockOf v := by rwa [hv_blk]
          rw [P.moveVertex_blockWeight_other G hne1 hrj]
    · exact ⟨i, Finset.mem_univ i, hi_drop⟩

/-- Terminating greedy rebalancing procedure that repeatedly moves a vertex out of an overloaded
block into an underloaded block until `L_{max, k}`-balance holds (`main.tex:798-805`). -/
noncomputable def Partition.rebalancePartition [Fintype V] [DecidableEq V] (hk : 0 < k)
    (G : WeightedGraph V) (ε : ℝ) (P : Partition V k) : Partition V k :=
  if h0 : P.natTotalOverload G ε = 0 then
    P
  else
    have hnbal : ¬ P.IsBalanced G ε :=
      fun h ↦ h0 ((P.isBalanced_iff_natTotalOverload_eq_zero G ε).mp h)
    let h := P.exists_balancing_move hk G ε hnbal
    let v := Classical.choose h
    let j := Classical.choose (Classical.choose_spec h)
    (P.moveVertex v j).rebalancePartition hk G ε
termination_by P.natTotalOverload G ε
decreasing_by
  exact (Classical.choose_spec (Classical.choose_spec h)).2.2

/-- Greedy rebalancing always produces an `L_{max, k}`-balanced partition (`main.tex:798-805`). -/
theorem Partition.rebalancePartition_isBalanced [Fintype V] [DecidableEq V] (hk : 0 < k)
    (G : WeightedGraph V) (ε : ℝ) (P : Partition V k) :
    (P.rebalancePartition hk G ε).IsBalanced G ε := by
  unfold Partition.rebalancePartition
  split_ifs with h0
  · exact (P.isBalanced_iff_natTotalOverload_eq_zero G ε).mpr h0
  · exact Partition.rebalancePartition_isBalanced hk G ε _
termination_by P.natTotalOverload G ε
decreasing_by
  have hnbal : ¬ P.IsBalanced G ε :=
    fun h ↦ h0 ((P.isBalanced_iff_natTotalOverload_eq_zero G ε).mp h)
  exact (Classical.choose_spec (Classical.choose_spec
    (P.exists_balancing_move hk G ε hnbal))).2.2

end Rebalancing

/-! ### Coarsening cluster-weight cap `U`, relative gain, and degree buckets -/

section CoarseningAndImplementation

variable {V : Type*}

/-- Maximum cluster weight bound `U := ε * (c(V) / k')` used during coarsening
(`main.tex:842`). -/
noncomputable def WeightedGraph.maxClusterWeightBound [Fintype V] (G : WeightedGraph V)
    (k' : ℕ) (ε : ℝ) : ℝ :=
  ε * ((G.totalNodeWeight : ℝ) / k')

/-- Under the coarsening cluster-weight bound `max_v c(v) ≤ U = ε * c(V) / k'`, the additive
branch of `L_{max, k'}` is dominated by the multiplicative branch, so
`L_{max, k'} = (1 + ε) * c(V) / k' ≤ L_{k'}` (`main.tex:842-845`). -/
theorem WeightedGraph.maxBalanceBound_eq_mul_avg_of_maxNodeWeight_le [Fintype V]
    (G : WeightedGraph V) (k' : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hU : (G.maxNodeWeight : ℝ) ≤ G.maxClusterWeightBound k' ε) :
    G.maxBalanceBound k' ε = (1 + ε) * ((G.totalNodeWeight : ℝ) / k') ∧
      G.maxBalanceBound k' ε ≤ G.traditionalBalanceBound k' ε := by
  have hle : (G.totalNodeWeight : ℝ) / k' + (G.maxNodeWeight : ℝ) ≤
      (1 + ε) * ((G.totalNodeWeight : ℝ) / k') := by
    unfold WeightedGraph.maxClusterWeightBound at hU
    linarith
  have heq : G.maxBalanceBound k' ε = (1 + ε) * ((G.totalNodeWeight : ℝ) / k') := by
    rw [WeightedGraph.maxBalanceBound_eq_max]
    exact max_eq_left hle
  refine ⟨heq, ?_⟩
  rw [heq]
  exact G.mul_avg_le_traditionalBalanceBound k' hε

/-- When `max_v c(v) ≤ U = ε * c(V) / k'`, every `L_{max, k'}`-balanced partition automatically
satisfies the traditional balance constraint `L_{k'}` (`main.tex:844-845`). -/
theorem Partition.isTraditionallyBalanced_of_isBalanced_of_maxNodeWeight_le [Fintype V]
    {k' : ℕ} (G : WeightedGraph V) (P : Partition V k') {ε : ℝ} (hε : 0 ≤ ε)
    (hU : (G.maxNodeWeight : ℝ) ≤ G.maxClusterWeightBound k' ε) (hbal : P.IsBalanced G ε) :
    P.IsTraditionallyBalanced G ε :=
  (Partition.isTraditionallyBalanced_iff P G ε).mpr fun i ↦
    ((Partition.isBalanced_iff P G ε).mp hbal i).trans
      (G.maxBalanceBound_eq_mul_avg_of_maxNodeWeight_le k' hε hU).2

/-- Relative gain of moving a vertex of weight `w` with edge-cut reduction `d`:
`d * w` if `d ≥ 0` and `d / w` if `d < 0` (`main.tex:906-907`). -/
noncomputable def relativeGain (d : ℤ) (w : ℕ) : ℝ :=
  if 0 ≤ d then (d : ℝ) * (w : ℝ) else (d : ℝ) / (w : ℝ)

/-- Relative gain preserves the sign of `d` whenever `w > 0`. -/
theorem relativeGain_nonneg_iff {d : ℤ} {w : ℕ} (hw : 0 < w) :
    0 ≤ relativeGain d w ↔ 0 ≤ d := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  unfold relativeGain
  split_ifs with hd
  · constructor
    · intro _; exact hd
    · intro _; have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd
      exact mul_nonneg hdR (le_of_lt hwR)
  · have hd_lt : (d : ℝ) < 0 := by exact_mod_cast (not_le.mp hd)
    have hdiv : (d : ℝ) / (w : ℝ) < 0 := div_neg_of_neg_of_pos hd_lt hwR
    constructor
    · intro hge; linarith
    · intro hle; exact absurd hle hd

/-- Exponentially spaced degree bucket index `i` such that `2 ^ i ≤ d < 2 ^ (i + 1)`
(`main.tex:862-863`). -/
def degreeBucket (d : ℕ) : ℕ :=
  Nat.log 2 d

/-- Every positive degree `d ≥ 1` belongs to its unique exponential bucket `[2^i, 2^{i+1})`
(`main.tex:862-863`). -/
theorem mem_degreeBucket_bounds {d : ℕ} (hd : 1 ≤ d) :
    2 ^ degreeBucket d ≤ d ∧ d < 2 ^ (degreeBucket d + 1) :=
  ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) d⟩

end CoarseningAndImplementation

/-! ### Adaptive imbalance in recursive bipartitioning (`main.tex:581-591, 697`) -/

section AdaptiveImbalance

/-- Adaptive imbalance ratio
`ε' := ((1 + ε) * (c(V) / k) * (k' / c(V'))) ^ (1 / ⌈log₂ k'⌉) - 1`
used when recursively bipartitioning a subgraph of weight `subWeight` into `k'` blocks
(`main.tex:589`). -/
noncomputable def adaptiveImbalance (totalWeight : ℝ) (k : ℕ) (ε : ℝ)
    (subWeight : ℝ) (k' : ℕ) : ℝ :=
  ((1 + ε) * (totalWeight / k) * (k' / subWeight)) ^ (1 / (Nat.clog 2 k' : ℝ)) - 1

/-- Explicit formula for `adaptiveImbalance`. -/
theorem adaptiveImbalance_eq (totalWeight : ℝ) (k : ℕ) (ε : ℝ)
    (subWeight : ℝ) (k' : ℕ) :
    adaptiveImbalance totalWeight k ε subWeight k' =
      ((1 + ε) * (totalWeight / k) * (k' / subWeight)) ^ (1 / (Nat.clog 2 k' : ℝ)) - 1 := by
  unfold adaptiveImbalance; rfl

/-- When `k` and `b = |Π|` satisfy `k = b * k'` with `k' = 2^r`, the adaptive imbalance formula
matches Algorithm 2 (`main.tex:697`):
`((1 + ε) * (c(V) / (b * c(V_i)))) ^ (1 / r) - 1`. -/
theorem adaptiveImbalance_pow_two_eq (totalWeight : ℝ) {b r : ℕ} (hb : 0 < b) (ε : ℝ)
    (subWeight : ℝ) :
    adaptiveImbalance totalWeight (b * 2 ^ r) ε subWeight (2 ^ r) =
      ((1 + ε) * (totalWeight / (b * subWeight))) ^ (1 / (r : ℝ)) - 1 := by
  unfold adaptiveImbalance
  have hclog : Nat.clog 2 (2 ^ r) = r := Nat.clog_pow 2 r (by decide)
  rw [hclog]
  have h2r : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
  have hbR : (b : ℝ) ≠ 0 := by positivity
  congr 2
  push_cast
  field_simp

/-- A recursive bipartition tree decomposing a finite vertex subset `verts` into `targetBlocks`
blocks (`k' ≥ 1`) by recursively splitting `k' ≥ 2` into `⌊k' / 2⌋` and `⌈k' / 2⌉` blocks
(`main.tex:550-551, 581-591, 781-783`). -/
inductive RecursiveBipartition (V : Type*) where
  /-- Leaf block (`k' = 1`). -/
  | leaf (verts : Finset V) : RecursiveBipartition V
  /-- Internal bipartition splitting `verts` into two disjoint subtrees for `⌊k'/2⌋` and
  `⌈k'/2⌉` blocks (`k' ≥ 2`). -/
  | split (verts : Finset V) (targetBlocks : ℕ) (hk : 2 ≤ targetBlocks)
      (left right : RecursiveBipartition V) : RecursiveBipartition V

namespace RecursiveBipartition

variable {V : Type*}

/-- The vertex set owned by a recursive bipartition node. -/
def verts : RecursiveBipartition V → Finset V
  | .leaf s => s
  | .split s _ _ _ _ => s

/-- Vertex set of a leaf node. -/
@[simp]
theorem verts_leaf (s : Finset V) : (RecursiveBipartition.leaf s).verts = s := by
  unfold verts; rfl

/-- Vertex set of a split node. -/
@[simp]
theorem verts_split (s : Finset V) (k' : ℕ) (hk : 2 ≤ k') (l r : RecursiveBipartition V) :
    (RecursiveBipartition.split s k' hk l r).verts = s := by
  unfold verts; rfl

/-- The number of final blocks targeted by a recursive bipartition node. -/
def targetBlocks : RecursiveBipartition V → ℕ
  | .leaf _ => 1
  | .split _ k' _ _ _ => k'

/-- Target block count of a leaf node. -/
@[simp]
theorem targetBlocks_leaf (s : Finset V) : (RecursiveBipartition.leaf s).targetBlocks = 1 := by
  unfold targetBlocks; rfl

/-- Target block count of a split node. -/
@[simp]
theorem targetBlocks_split (s : Finset V) (k' : ℕ) (hk : 2 ≤ k')
    (l r : RecursiveBipartition V) :
    (RecursiveBipartition.split s k' hk l r).targetBlocks = k' := by
  unfold targetBlocks; rfl

/-- The list of all leaf blocks produced by a recursive bipartition tree. -/
def leaves : RecursiveBipartition V → List (Finset V)
  | .leaf s => [s]
  | .split _ _ _ l r => l.leaves ++ r.leaves

/-- Structural well-formedness: children partition the parent vertex set and target
`⌊k' / 2⌋` and `⌈k' / 2⌉` blocks respectively (`main.tex:551, 781-782`). -/
def IsValid [DecidableEq V] : RecursiveBipartition V → Prop
  | .leaf _ => True
  | .split s k' _ l r =>
      Disjoint l.verts r.verts ∧
      l.verts ∪ r.verts = s ∧
      l.targetBlocks = k' / 2 ∧
      r.targetBlocks = (k' + 1) / 2 ∧
      l.IsValid ∧ r.IsValid

/-- Every leaf node is structurally valid. -/
theorem isValid_leaf [DecidableEq V] (s : Finset V) :
    (RecursiveBipartition.leaf s).IsValid := by
  unfold IsValid; trivial

/-- Structural validity characterization for a split node. -/
theorem isValid_split_iff [DecidableEq V] (s : Finset V) (k' : ℕ) (hk : 2 ≤ k')
    (l r : RecursiveBipartition V) :
    (RecursiveBipartition.split s k' hk l r).IsValid ↔
      Disjoint l.verts r.verts ∧ l.verts ∪ r.verts = s ∧
      l.targetBlocks = k' / 2 ∧ r.targetBlocks = (k' + 1) / 2 ∧
      l.IsValid ∧ r.IsValid := by
  conv_lhs => unfold IsValid

/-- The number of leaf blocks equals `targetBlocks` for every valid recursive bipartition. -/
theorem length_leaves [DecidableEq V] :
    ∀ {T : RecursiveBipartition V}, T.IsValid → T.leaves.length = T.targetBlocks
  | .leaf _, _ => rfl
  | .split _ k' _ l r, ⟨_, _, hl_k, hr_k, hl_val, hr_val⟩ => by
      simp only [leaves, List.length_append, targetBlocks]
      rw [length_leaves hl_val, length_leaves hr_val, hl_k, hr_k]
      omega

/-- Every split in the tree satisfies the adaptive `ε'`-balance constraint of `main.tex:589-591`:
when splitting `S` (`k' ≥ 2`) into `(S_0, S_1)` targeting `(⌊k'/2⌋, ⌈k'/2⌉)`, each child weight
satisfies `c(S_b) ≤ (1 + ε') * (k_b / k') * c(S)`. -/
def IsAdaptivelyBalanced (G : WeightedGraph V) (totalWeight : ℝ) (k : ℕ) (ε : ℝ) :
    RecursiveBipartition V → Prop
  | .leaf _ => True
  | .split s k' _ l r =>
      let ε' := adaptiveImbalance totalWeight k ε (G.setNodeWeight s : ℝ) k'
      ((G.setNodeWeight l.verts : ℝ) ≤
        (1 + ε') * ((l.targetBlocks : ℝ) / k') * (G.setNodeWeight s : ℝ)) ∧
      ((G.setNodeWeight r.verts : ℝ) ≤
        (1 + ε') * ((r.targetBlocks : ℝ) / k') * (G.setNodeWeight s : ℝ)) ∧
      l.IsAdaptivelyBalanced G totalWeight k ε ∧
      r.IsAdaptivelyBalanced G totalWeight k ε

/-- Every leaf node is adaptively balanced. -/
theorem isAdaptivelyBalanced_leaf (G : WeightedGraph V) (totalWeight : ℝ) (k : ℕ) (ε : ℝ)
    (s : Finset V) :
    (RecursiveBipartition.leaf s).IsAdaptivelyBalanced G totalWeight k ε := by
  unfold IsAdaptivelyBalanced; trivial

/-- Adaptive balance characterization for a split node. -/
theorem isAdaptivelyBalanced_split_iff (G : WeightedGraph V) (totalWeight : ℝ) (k : ℕ) (ε : ℝ)
    (s : Finset V) (k' : ℕ) (hk : 2 ≤ k') (l r : RecursiveBipartition V) :
    (RecursiveBipartition.split s k' hk l r).IsAdaptivelyBalanced G totalWeight k ε ↔
      let ε' := adaptiveImbalance totalWeight k ε (G.setNodeWeight s : ℝ) k'
      ((G.setNodeWeight l.verts : ℝ) ≤
        (1 + ε') * ((l.targetBlocks : ℝ) / k') * (G.setNodeWeight s : ℝ)) ∧
      ((G.setNodeWeight r.verts : ℝ) ≤
        (1 + ε') * ((r.targetBlocks : ℝ) / k') * (G.setNodeWeight s : ℝ)) ∧
      l.IsAdaptivelyBalanced G totalWeight k ε ∧
      r.IsAdaptivelyBalanced G totalWeight k ε := by
  conv_lhs => unfold IsAdaptivelyBalanced

private lemma adaptive_step_bound {M w_parent w_child : ℝ} {k' k_child : ℕ}
    (hM : 0 ≤ M) (hk' : 2 ≤ k') (hparent : w_parent ≤ M * k') (hw_nonneg : 0 ≤ w_parent)
    (hchild_le : w_child ≤
      (M * k' / w_parent) ^ (1 / (Nat.clog 2 k' : ℝ)) * ((k_child : ℝ) / k') * w_parent) :
    w_child ≤ M * k_child := by
  by_cases hw0 : w_parent = 0
  · rw [hw0, mul_zero] at hchild_le
    exact hchild_le.trans (mul_nonneg hM (Nat.cast_nonneg k_child))
  · have hw_pos : 0 < w_parent := lt_of_le_of_ne hw_nonneg (Ne.symm hw0)
    have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hk')
    have hR_ge : 1 ≤ M * k' / w_parent := (one_le_div hw_pos).mpr hparent
    have hd_ge1 : (1 : ℝ) ≤ (Nat.clog 2 k' : ℝ) := by
      exact_mod_cast (Nat.clog_pos (by decide) hk')
    have hexp_le1 : 1 / (Nat.clog 2 k' : ℝ) ≤ 1 := div_le_one_of_le₀ hd_ge1 (by positivity)
    have hrpow_le : (M * k' / w_parent) ^ (1 / (Nat.clog 2 k' : ℝ)) ≤ M * k' / w_parent := by
      calc (M * k' / w_parent) ^ (1 / (Nat.clog 2 k' : ℝ))
          ≤ (M * k' / w_parent) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_ge hexp_le1
        _ = M * k' / w_parent := Real.rpow_one _
    have hcoeff_nonneg : 0 ≤ ((k_child : ℝ) / k') * w_parent := by positivity
    calc w_child
        ≤ (M * k' / w_parent) ^ (1 / (Nat.clog 2 k' : ℝ)) *
            (((k_child : ℝ) / k') * w_parent) := by linarith
      _ ≤ (M * k' / w_parent) * (((k_child : ℝ) / k') * w_parent) :=
          mul_le_mul_of_nonneg_right hrpow_le hcoeff_nonneg
      _ = M * k_child := by
          field_simp

private lemma leaf_weight_le_aux [DecidableEq V] (G : WeightedGraph V)
    {totalWeight : ℝ} {k : ℕ} {ε : ℝ}
    (hM_nonneg : 0 ≤ (1 + ε) * (totalWeight / k)) :
    ∀ {T : RecursiveBipartition V},
      T.IsValid →
      T.IsAdaptivelyBalanced G totalWeight k ε →
      (G.setNodeWeight T.verts : ℝ) ≤ (1 + ε) * (totalWeight / k) * T.targetBlocks →
      ∀ B ∈ T.leaves, (G.setNodeWeight B : ℝ) ≤ (1 + ε) * (totalWeight / k)
  | .leaf s, _, _, hbound, B, hB => by
      simp only [leaves, List.mem_singleton] at hB
      subst hB
      simpa [verts, targetBlocks] using hbound
  | .split s k' hk' l r, ⟨_, _, _, _, hl_val, hr_val⟩,
      ⟨hl_bal, hr_bal, hl_adapt, hr_adapt⟩, hbound, B, hB => by
      set M := (1 + ε) * (totalWeight / k)
      have hparent : (G.setNodeWeight s : ℝ) ≤ M * k' := by simpa [verts, targetBlocks] using hbound
      have heq_base : (1 + adaptiveImbalance totalWeight k ε (G.setNodeWeight s : ℝ) k') =
          (M * k' / (G.setNodeWeight s : ℝ)) ^ (1 / (Nat.clog 2 k' : ℝ)) := by
        unfold adaptiveImbalance
        have hmul : M * ((k' : ℝ) / (G.setNodeWeight s : ℝ)) =
            M * (k' : ℝ) / (G.setNodeWeight s : ℝ) := by ring
        rw [hmul]
        ring
      rw [heq_base] at hl_bal hr_bal
      have hl_bound : (G.setNodeWeight l.verts : ℝ) ≤ M * l.targetBlocks :=
        adaptive_step_bound hM_nonneg hk' hparent (Nat.cast_nonneg _) hl_bal
      have hr_bound : (G.setNodeWeight r.verts : ℝ) ≤ M * r.targetBlocks :=
        adaptive_step_bound hM_nonneg hk' hparent (Nat.cast_nonneg _) hr_bal
      simp only [leaves, List.mem_append] at hB
      rcases hB with hBl | hBr
      · exact leaf_weight_le_aux G hM_nonneg hl_val hl_adapt hl_bound B hBl
      · exact leaf_weight_le_aux G hM_nonneg hr_val hr_adapt hr_bound B hBr

/-- Main proposition of adaptive recursive bipartitioning (`main.tex:589-591`):
if a valid recursive bipartition tree of `V` into `k ≥ 1` blocks is adaptively balanced with
imbalance parameter `ε ≥ 0`, then every final block `B` satisfies
`c(B) ≤ (1 + ε) * (c(V) / k)`. -/
theorem leaf_weight_le [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    {T : RecursiveBipartition V} {k : ℕ} {ε : ℝ}
    (hk : 0 < k) (hε : 0 ≤ ε)
    (hverts : T.verts = Finset.univ) (htarget : T.targetBlocks = k)
    (hval : T.IsValid)
    (hadapt : T.IsAdaptivelyBalanced G (G.totalNodeWeight : ℝ) k ε)
    {B : Finset V} (hB : B ∈ T.leaves) :
    (G.setNodeWeight B : ℝ) ≤ (1 + ε) * ((G.totalNodeWeight : ℝ) / k) := by
  have hM_nonneg : 0 ≤ (1 + ε) * ((G.totalNodeWeight : ℝ) / k) := by positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hroot : (G.setNodeWeight T.verts : ℝ) ≤
      (1 + ε) * ((G.totalNodeWeight : ℝ) / k) * T.targetBlocks := by
    rw [hverts, htarget, ← WeightedGraph.totalNodeWeight_eq_setNodeWeight]
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hk_pos)]
    have htot_nonneg : (0 : ℝ) ≤ G.totalNodeWeight := Nat.cast_nonneg _
    nlinarith
  exact leaf_weight_le_aux G hM_nonneg hval hadapt hroot B hB

end RecursiveBipartition

end AdaptiveImbalance

/-! ### Handling general `k` (`main.tex:776-787`) -/

section GeneralK

/-- One round of splitting each block's final block count `f` into `⌊f / 2⌋` and `⌈f / 2⌉`
(`main.tex:781-782`). -/
def splitFinalCounts (counts : List ℕ) : List ℕ :=
  counts.flatMap (fun f ↦ [f / 2, (f + 1) / 2])

/-- Iterated final block-count splitting starting from `[k]` for `r` rounds (`main.tex:780-785`). -/
def iterSplitFinalCounts (k : ℕ) : ℕ → List ℕ
  | 0 => [k]
  | r + 1 => splitFinalCounts (iterSplitFinalCounts k r)

/-- Final step for general `k`: bipartition only heavy blocks (`f = 2` becomes `[1, 1]`),
leaving light blocks (`f = 1`) untouched (`main.tex:786-787`). -/
def splitHeavyCounts (counts : List ℕ) : List ℕ :=
  counts.flatMap (fun f ↦ if f = 2 then [1, 1] else [f])

private lemma splitFinalCounts_length (l : List ℕ) :
    (splitFinalCounts l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [splitFinalCounts, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private lemma splitFinalCounts_sum (l : List ℕ) :
    (splitFinalCounts l).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [splitFinalCounts, List.flatMap_cons, List.sum_append, List.sum_cons,
      List.sum_nil] at ih ⊢
    omega

/-- After `r` rounds of splitting `[k]`, there are `2 ^ r` blocks. -/
theorem iterSplitFinalCounts_length (k r : ℕ) :
    (iterSplitFinalCounts k r).length = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [iterSplitFinalCounts, splitFinalCounts_length, ih, pow_succ']

/-- After `r` rounds of splitting `[k]`, the final block counts still sum to `k`. -/
theorem iterSplitFinalCounts_sum (k r : ℕ) :
    (iterSplitFinalCounts k r).sum = k := by
  induction r with
  | zero => simp [iterSplitFinalCounts]
  | succ r ih =>
    simp only [iterSplitFinalCounts, splitFinalCounts_sum, ih]

/-- After `r` rounds of splitting `[k]`, every block count equals either `⌊k / 2^r⌋` or
`⌊k / 2^r⌋ + 1`. -/
theorem iterSplitFinalCounts_mem_bounds (k r : ℕ) :
    ∀ f ∈ iterSplitFinalCounts k r, f = k / 2 ^ r ∨ f = k / 2 ^ r + 1 := by
  induction r with
  | zero =>
    intro f hf
    simp only [iterSplitFinalCounts, List.mem_singleton] at hf
    left
    simpa using hf
  | succ r ih =>
    intro f hf
    simp only [iterSplitFinalCounts, splitFinalCounts, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with ⟨g, hg, rfl | rfl⟩
    · have hdiv : k / 2 ^ (r + 1) = (k / 2 ^ r) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv]
      rcases ih g hg with rfl | rfl <;> omega
    · have hdiv : k / 2 ^ (r + 1) = (k / 2 ^ r) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv]
      rcases ih g hg with rfl | rfl <;> omega

private lemma list_count_one_two {l : List ℕ} (hmem : ∀ f ∈ l, f = 1 ∨ f = 2) :
    l.count 1 + l.count 2 = l.length ∧ l.count 1 + 2 * l.count 2 = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hmem a (by simp)
    obtain ⟨hlen, hsum⟩ := ih (fun f hf ↦ hmem f (by simp [hf]))
    rcases ha with rfl | rfl
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2),
        List.length_cons, List.sum_cons]
      omega
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1),
        List.length_cons, List.sum_cons]
      omega

private lemma splitHeavyCounts_length_of_one_two {l : List ℕ} (hmem : ∀ f ∈ l, f = 1 ∨ f = 2) :
    (splitHeavyCounts l).length = l.sum ∧ ∀ f ∈ splitHeavyCounts l, f = 1 := by
  induction l with
  | nil => simp [splitHeavyCounts]
  | cons a t ih =>
    have ha := hmem a (by simp)
    obtain ⟨hlen, hall⟩ := ih (fun f hf ↦ hmem f (by simp [hf]))
    rcases ha with rfl | rfl
    · simp only [splitHeavyCounts, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, List.sum_cons, List.mem_append, List.mem_singleton,
        show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hlen ⊢
      refine ⟨by omega, ?_⟩
      rintro f (rfl | hf)
      · rfl
      · exact hall f hf
    · simp only [splitHeavyCounts, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, List.sum_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, ↓reduceIte] at hlen ⊢
      refine ⟨by omega, ?_⟩
      rintro f ((rfl | rfl) | hf)
      · rfl
      · rfl
      · exact hall f hf

/-- Main general-`k` theorem (`main.tex:784-787`): for every `k ≥ 1`, letting
`k' := floor₂(k) = 2 ^ ⌊log₂ k⌋` and `L := iterSplitFinalCounts k ⌊log₂ k⌋`, the `k'`-way
partition has exclusively light (`f_B = 1`) and heavy (`f_B = 2`) blocks, with exactly
`k - k'` heavy blocks and `2 * k' - k` light blocks, and bipartitioning only the heavy blocks
produces a `k`-way partition with every final block count equal to `1`. -/
theorem generalK_heavy_light_counts {k : ℕ} (hk : 1 ≤ k) :
    let m := Nat.log 2 k
    let k' := floorPow2 k
    let L := iterSplitFinalCounts k m
    L.length = k' ∧
    (∀ f ∈ L, f = 1 ∨ f = 2) ∧
    L.count 2 = k - k' ∧
    L.count 1 = 2 * k' - k ∧
    (splitHeavyCounts L).length = k ∧
    (∀ f ∈ splitHeavyCounts L, f = 1) := by
  intro m k' L
  have hk'_eq : k' = 2 ^ m := floorPow2_eq_two_pow_log k
  have hk'_le : k' ≤ k := floorPow2_le hk
  have hk_lt : k < 2 * k' := lt_two_mul_floorPow2 k
  have hdiv : k / 2 ^ m = 1 := by
    rw [← hk'_eq]
    have hk'_pos : 0 < k' := floorPow2_pos k
    have h1 : 1 ≤ k / k' := (Nat.le_div_iff_mul_le hk'_pos).mpr (by simpa using hk'_le)
    have h2 : k / k' < 2 := (Nat.div_lt_iff_lt_mul hk'_pos).mpr (by linarith)
    omega
  have hlen : L.length = k' := by
    rw [hk'_eq]
    exact iterSplitFinalCounts_length k m
  have hsum : L.sum = k := iterSplitFinalCounts_sum k m
  have hmem : ∀ f ∈ L, f = 1 ∨ f = 2 := by
    intro f hf
    have h := iterSplitFinalCounts_mem_bounds k m f hf
    rw [hdiv] at h
    exact h
  obtain ⟨hc_len, hc_sum⟩ := list_count_one_two hmem
  obtain ⟨hsplit_len, hsplit_one⟩ := splitHeavyCounts_length_of_one_two hmem
  refine ⟨hlen, hmem, ?_, ?_, ?_, hsplit_one⟩
  · omega
  · omega
  · rw [hsplit_len, hsum]

end GeneralK

end Papers.arxiv_2105_02022

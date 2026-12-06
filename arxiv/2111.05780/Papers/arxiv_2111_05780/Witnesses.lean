module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.DisjointBST
public import Papers.arxiv_2111_05780.Hardness2GBST
public import Papers.arxiv_2111_05780.HardnessPBST
public import Papers.arxiv_2111_05780.KonigLabeling
public import Papers.arxiv_2111_05780.PartitionBST
public import Papers.arxiv_2111_05780.PolyTime2GBST
public import Papers.arxiv_2111_05780.PolyTimeDBST
public import Papers.arxiv_2111_05780.PolyTimePBST
public import Papers.arxiv_2111_05780.TreePartition
public import Papers.arxiv_2111_05780.TreeSelection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate ground witnesses (`6` distinct points at coordinates
`0, 1, 3, 4, 7, 8 ∈ ℝ` with non-uniform pairwise distances in `{0, 1, 2, 3, 4, 5, 6, 7, 8}`,
`n = 3` tuples of size `k = 2`, and `k = 2, n = 3` / `k = 3, n = 2` balanced partitions) inhabiting
every custom predicate and structure in `Papers.arxiv_2111_05780` and instantiating the headline
existence, approximation, and polynomial-time Turing-machine theorems.

## Main definitions

* `witnessPts`: six distinct real points `{0, 1, 3, 4, 7, 8} : Finset ℝ`.
* `witnessDistMatrix`: the `6 × 6` non-uniform integer metric matrix `|p_i - p_j|`.
* `witnessTuplesA`, `witnessTuplesB`: two distinct equipartitions of `0, …, 5` into `3` pairs.

## Main results

* `witness_konig_and_labeling`: non-degenerate witness of `IsEquipartition` and **Theorems 1–2**.
* `witness_kDBST_metric`: non-degenerate witness of `DBSTSolution` and **Theorem 3** (metric).
* `witness_twoGBST_metric`: non-degenerate witness of `IsClusterPartition`, `GBSTSolution`, and
  **Theorems 5–6** (metric).
* `witness_kPBST_metric`: non-degenerate witness of `PBSTSolution` and **Theorems 8–9** (metric).
* `witness_listEquipartition_polytime`: non-degenerate witness of `IsListEquipartitionPair` and
  polynomial-time **Theorem 2**.
* `witness_encoded_twoGBST_polytime`: non-degenerate witness of `IsEncodedMetricTwoGBSTInstance`,
  `IsFeasibleEncodedGBST`, and polynomial-time **Theorem 5**.
* `witness_encoded_kDBST_polytime`: non-degenerate witness of `IsEncodedMetricDBSTInstance`,
  `IsFeasibleEncodedDBST`, and polynomial-time **Theorem 3**.
* `witness_encoded_kPBST_polytime`: non-degenerate witness of `IsEncodedMetricPBSTInstance`,
  `IsFeasibleEncodedPBST`, and polynomial-time **Theorem 8**.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity

/-! ### Non-degenerate 6-point metric ground instance -/

/-- Six distinct points `{0, 1, 3, 4, 7, 8} ⊆ ℝ` with non-uniform pairwise distances. -/
noncomputable def witnessPts : Finset ℝ := {0, 1, 3, 4, 7, 8}

/-- Explicit 1D coordinates `[0, 1, 3, 4, 7, 8]` for the `6 × 6` encoded metric matrix. -/
@[expose] def witnessCoords : List ℕ := [0, 1, 3, 4, 7, 8]

/-- Non-uniform `6 × 6` integer metric matrix `D[i][j] = |p_i - p_j|` on `witnessCoords`. -/
@[expose] def witnessDistMatrix : List (List ℕ) :=
  witnessCoords.map fun a => witnessCoords.map fun b => if a ≤ b then b - a else a - b

/-- First equipartition of `{0, …, 5}` into `n = 3` pairs of size `k = 2`. -/
@[expose] def witnessTuplesA : List (List ℕ) := [[0, 1], [2, 3], [4, 5]]

/-- Second, distinct equipartition of `{0, …, 5}` into `n = 3` pairs of size `k = 2`. -/
@[expose] def witnessTuplesB : List (List ℕ) := [[0, 2], [1, 4], [3, 5]]

private def wPt (x : ℝ) (hx : x ∈ witnessPts) : witnessPts := ⟨x, hx⟩

private theorem witnessPts_card : Fintype.card witnessPts = 6 := by
  rw [Fintype.card_coe]
  simp only [witnessPts]
  norm_num

/-- First equipartition of `witnessPts` into `n = 3` pairs `{{0, 1}, {3, 4}, {7, 8}}`. -/
noncomputable def witnessPartA : Fin 3 → Finset witnessPts
  | ⟨0, _⟩ => {wPt 0 (by simp [witnessPts]), wPt 1 (by simp [witnessPts])}
  | ⟨1, _⟩ => {wPt 3 (by simp [witnessPts]), wPt 4 (by simp [witnessPts])}
  | ⟨2, _⟩ => {wPt 7 (by simp [witnessPts]), wPt 8 (by simp [witnessPts])}

/-- Second equipartition of `witnessPts` into `n = 3` pairs `{{0, 3}, {1, 7}, {4, 8}}`. -/
noncomputable def witnessPartB : Fin 3 → Finset witnessPts
  | ⟨0, _⟩ => {wPt 0 (by simp [witnessPts]), wPt 3 (by simp [witnessPts])}
  | ⟨1, _⟩ => {wPt 1 (by simp [witnessPts]), wPt 7 (by simp [witnessPts])}
  | ⟨2, _⟩ => {wPt 4 (by simp [witnessPts]), wPt 8 (by simp [witnessPts])}

private theorem witnessPartA_isEquipartition :
    IsEquipartition (Finset.univ : Finset witnessPts) 3 2 witnessPartA := by
  refine ⟨?_, fun _ => Finset.subset_univ _, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [witnessPartA, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · simp only [witnessPartA, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · simp only [witnessPartA, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · exact hij rfl
    · simp only [witnessPartA, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · simp only [witnessPartA, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · simp only [witnessPartA, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · exact hij rfl
  · intro x _
    have hx := x.2
    simp only [witnessPts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h
    · exact ⟨0, by simp [witnessPartA, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨0, by simp [witnessPartA, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨1, by simp [witnessPartA, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨1, by simp [witnessPartA, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨2, by simp [witnessPartA, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨2, by simp [witnessPartA, wPt, Subtype.ext_iff, h]⟩
  · intro i
    fin_cases i <;>
      (dsimp only [witnessPartA, wPt]; apply Finset.card_pair; intro h
       have := congrArg Subtype.val h; norm_num at this)

private theorem witnessPartB_isEquipartition :
    IsEquipartition (Finset.univ : Finset witnessPts) 3 2 witnessPartB := by
  refine ⟨?_, fun _ => Finset.subset_univ _, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [witnessPartB, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · simp only [witnessPartB, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · simp only [witnessPartB, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · exact hij rfl
    · simp only [witnessPartB, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · simp only [witnessPartB, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · simp only [witnessPartB, Finset.mem_insert, Finset.mem_singleton, wPt,
        Subtype.ext_iff] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> linarith
    · exact hij rfl
  · intro x _
    have hx := x.2
    simp only [witnessPts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h
    · exact ⟨0, by simp [witnessPartB, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨1, by simp [witnessPartB, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨0, by simp [witnessPartB, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨2, by simp [witnessPartB, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨1, by simp [witnessPartB, wPt, Subtype.ext_iff, h]⟩
    · exact ⟨2, by simp [witnessPartB, wPt, Subtype.ext_iff, h]⟩
  · intro i
    fin_cases i <;>
      (dsimp only [witnessPartB, wPt]; apply Finset.card_pair; intro h
       have := congrArg Subtype.val h; norm_num at this)

/-! ### Metric witnesses for Theorems 1–3, 5–6, 8–9 -/

/-- Non-degenerate ground witness for `IsEquipartition` and **Theorems 1–2** on `6` distinct real
points partitioned into `3` pairs in two distinct ways. -/
theorem witness_konig_and_labeling :
    IsEquipartition (Finset.univ : Finset witnessPts) 3 2 witnessPartA ∧
    IsEquipartition (Finset.univ : Finset witnessPts) 3 2 witnessPartB ∧
    (∃ (r : Fin 3 → witnessPts) (π : Equiv.Perm (Fin 3)),
      ∀ i : Fin 3, r i ∈ witnessPartA i ∧ r i ∈ witnessPartB (π i)) ∧
    (∃ label : witnessPts → Fin 2,
      (∀ i : Fin 3, ∀ c : Fin 2, ∃! x, x ∈ witnessPartA i ∧ label x = c) ∧
      (∀ j : Fin 3, ∀ c : Fin 2, ∃! x, x ∈ witnessPartB j ∧ label x = c)) :=
  ⟨witnessPartA_isEquipartition, witnessPartB_isEquipartition,
    konig_common_system_of_representatives (by omega)
      witnessPartA_isEquipartition witnessPartB_isEquipartition,
    exists_common_partition_labeling (by omega)
      witnessPartA_isEquipartition witnessPartB_isEquipartition⟩

/-- Non-degenerate ground witness for `DBSTSolution` and **Theorem 3** (`exists_kDBST_approx` and
`exists_twoDBST_approx`) on `6` distinct points in `ℝ` with `n = 3, k = 2`. -/
theorem witness_kDBST_metric :
    (∃ sol : DBSTSolution witnessPartA 2,
      ∀ opt : DBSTSolution witnessPartA 2, sol.bottleneck ≤ 4 * opt.bottleneck) ∧
    (∃ sol : DTSPSolution witnessPartA 2,
      ∀ opt : DTSPSolution witnessPartA 2, sol.bottleneck ≤ 12 * opt.bottleneck) :=
  ⟨exists_twoDBST_approx (by omega) witnessPartA_isEquipartition,
    exists_twoDTSP_approx (by omega) witnessPartA_isEquipartition⟩

/-- Non-degenerate ground witness for `IsClusterPartition`, `GBSTSolution`, **Theorem 5**
(`exists_twoGBST_approx`), **Theorem 6** (`exists_cluster_selection_tree_dist_le_three`), and
`exists_twoGTSP_approx` on `6` distinct real points in `3` clusters of size `2`. -/
theorem witness_twoGBST_metric :
    IsClusterPartition 3 witnessPartA ∧
    (∀ i : Fin 3, (witnessPartA i).card ≤ 2) ∧
    (∃ sol : GBSTSolution witnessPartA,
      ∀ opt : GBSTSolution witnessPartA, sol.bottleneck ≤ 3 * opt.bottleneck) ∧
    (∃ sol : GTSPSolution witnessPartA,
      ∀ opt : GTSPSolution witnessPartA, sol.bottleneck ≤ 9 * opt.bottleneck) := by
  have hC : IsClusterPartition 3 witnessPartA :=
    ⟨witnessPartA_isEquipartition.pairwiseDisjoint,
      fun x => witnessPartA_isEquipartition.cover x (Finset.mem_univ x),
      fun i => Finset.card_pos.mp (by rw [witnessPartA_isEquipartition.card_eq]; omega)⟩
  have hcard : ∀ i : Fin 3, (witnessPartA i).card ≤ 2 := fun i => by
    rw [witnessPartA_isEquipartition.card_eq]
  exact ⟨hC, hcard, exists_twoGBST_approx (by omega) hC hcard,
    exists_twoGTSP_approx (by omega) hC hcard⟩

/-- Non-degenerate ground witness for `PBSTSolution`, **Theorem 9** (`balanced_tree_partition`),
and **Theorem 8** metric existence (`exists_kPBST_approx` and `exists_kPTSP_approx`) on `6`
distinct points in `ℝ` with `k = 2, n = 3` and `k = 3, n = 2`. -/
theorem witness_kPBST_metric :
    (∃ sol : PBSTSolution witnessPts 2 3,
      ∀ opt : PBSTSolution witnessPts 2 3, sol.bottleneck ≤ 2 * opt.bottleneck) ∧
    (∃ sol : PBSTSolution witnessPts 3 2,
      ∀ opt : PBSTSolution witnessPts 3 2, sol.bottleneck ≤ 2 * opt.bottleneck) ∧
    (∃ sol : PTSPSolution witnessPts 2 3,
      ∀ opt : PTSPSolution witnessPts 2 3, sol.bottleneck ≤ 6 * opt.bottleneck) := by
  obtain ⟨s2, hs2⟩ := exists_kPBST_approx (V := witnessPts) (k := 2) (n := 3)
    (by omega) (by omega) (by rw [witnessPts_card])
  obtain ⟨s3, hs3⟩ := exists_kPBST_approx (V := witnessPts) (k := 3) (n := 2)
    (by omega) (by omega) (by rw [witnessPts_card])
  obtain ⟨t2, ht2⟩ := exists_kPTSP_approx (V := witnessPts) (k := 2) (n := 3)
    (by omega) (by omega) (by rw [witnessPts_card])
  have hf2 : (pbstApproxFactor 2 : ℝ) = 2 := by
    rw [pbstApproxFactor_of_le_three (by omega)]; norm_num
  have hf3 : (pbstApproxFactor 3 : ℝ) = 2 := by
    rw [pbstApproxFactor_of_le_three (by omega)]; norm_num
  refine ⟨⟨s2, fun opt => ?_⟩, ⟨s3, fun opt => ?_⟩, ⟨t2, fun opt => ?_⟩⟩
  · simpa only [hf2] using hs2 opt
  · simpa only [hf3] using hs3 opt
  · have h := ht2 opt; rw [hf2] at h; linarith

/-! ### Encoded Turing-machine witnesses for Theorems 2, 3, 5, 8 -/

private theorem witnessDistMatrix_dist {i j : ℕ}
    (hi : i < witnessDistMatrix.length) (hj : j < witnessDistMatrix.length) :
    TSP.dist witnessDistMatrix i j =
      if witnessCoords[i]'(by simpa [witnessDistMatrix] using hi) ≤
          witnessCoords[j]'(by simpa [witnessDistMatrix] using hj) then
        witnessCoords[j]'(by simpa [witnessDistMatrix] using hj) -
          witnessCoords[i]'(by simpa [witnessDistMatrix] using hi)
      else
        witnessCoords[i]'(by simpa [witnessDistMatrix] using hi) -
          witnessCoords[j]'(by simpa [witnessDistMatrix] using hj) := by
  have hi' : i < witnessCoords.length := by simpa [witnessDistMatrix] using hi
  have hj' : j < witnessCoords.length := by simpa [witnessDistMatrix] using hj
  simp only [TSP.dist, List.getD_eq_getElem?_getD, witnessDistMatrix, List.getElem?_map,
    List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]

private theorem witnessDistMatrix_isInstance : KCenter.IsInstance witnessDistMatrix := by
  have hrow : ∀ r ∈ witnessDistMatrix, r.length = witnessDistMatrix.length := by
    intro r hr
    simp only [witnessDistMatrix, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp [witnessDistMatrix]
  refine ⟨hrow, fun i hi => ?_, ⟨fun i hi j hj => ?_, fun i hi j hj l hl => ?_⟩⟩
  · rw [witnessDistMatrix_dist hi hi]; split_ifs <;> omega
  · rw [witnessDistMatrix_dist hi hj, witnessDistMatrix_dist hj hi]; split_ifs <;> omega
  · rw [witnessDistMatrix_dist hi hl, witnessDistMatrix_dist hi hj, witnessDistMatrix_dist hj hl]
    split_ifs <;> omega

/-- Non-degenerate ground witness for `IsListEquipartitionPair` and the polynomial-time
**Theorem 2** labeling algorithm (`commonPartitionLabeling_correct`). -/
theorem witness_listEquipartition_polytime :
    IsListEquipartitionPair 3 2 witnessTuplesA witnessTuplesB ∧
    (∀ l ∈ witnessTuplesA, ∀ c < 2,
      ∃! x, x ∈ l ∧ (x, c) ∈ commonPartitionLabeling (witnessTuplesA, witnessTuplesB)) ∧
    (∀ l ∈ witnessTuplesB, ∀ c < 2,
      ∃! x, x ∈ l ∧ (x, c) ∈ commonPartitionLabeling (witnessTuplesA, witnessTuplesB)) := by
  have hAB : IsListEquipartitionPair 3 2 witnessTuplesA witnessTuplesB := by
    rw [isListEquipartitionPair_iff]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun x => ?_⟩
    simp [witnessTuplesA, witnessTuplesB]
    tauto
  obtain ⟨_, hA, hB⟩ := commonPartitionLabeling_correct (by omega) hAB
  exact ⟨hAB, hA, hB⟩

/-- Non-degenerate ground witness for `IsEncodedMetricTwoGBSTInstance`, `IsFeasibleEncodedGBST`,
and the polynomial-time **Theorem 5** approximation algorithm (`exists_polytime_twoGBST_approx`) on
`witnessDistMatrix` (`6` points, `3` pairs, explicit spanning tree `0 - 2 - 4`). -/
theorem witness_encoded_twoGBST_polytime :
    IsEncodedMetricTwoGBSTInstance witnessDistMatrix witnessTuplesA ∧
    IsFeasibleEncodedGBST witnessDistMatrix witnessTuplesA [0, 2, 4] [(0, 2), (2, 4)] ∧
    ∃ A : List (List ℕ) × List (List ℕ) → List ℕ × List (ℕ × ℕ),
      IsFeasibleEncodedGBST witnessDistMatrix witnessTuplesA
        (A (witnessDistMatrix, witnessTuplesA)).1 (A (witnessDistMatrix, witnessTuplesA)).2 ∧
      graphBottleneckNat witnessDistMatrix
          (edgeListGraph witnessDistMatrix (A (witnessDistMatrix, witnessTuplesA)).1
            (A (witnessDistMatrix, witnessTuplesA)).2) ≤
        3 * graphBottleneckNat witnessDistMatrix
          (edgeListGraph witnessDistMatrix [0, 2, 4] [(0, 2), (2, 4)]) := by
  have hK := witnessDistMatrix_isInstance
  have hinst : IsEncodedMetricTwoGBSTInstance witnessDistMatrix witnessTuplesA := by
    rw [isEncodedMetricTwoGBSTInstance_iff]
    refine ⟨hK, ⟨⟨hK.length_row, hK.dist_self, hK.isMetric.symm⟩,
      by decide, by decide, fun v hv => ?_⟩⟩
    change v < 6 at hv
    interval_cases v
    · exact ⟨⟨0, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨0, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨1, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨1, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨2, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨2, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
  have hfeas : IsFeasibleEncodedGBST witnessDistMatrix witnessTuplesA [0, 2, 4]
      [(0, 2), (2, 4)] := by
    rw [isFeasibleEncodedGBST_iff]
    refine ⟨(isTree_pathTreeEdges (D := witnessDistMatrix) (vs := [0, 2, 4])
      (by decide) (by decide) (by decide)).1, fun i => ?_⟩
    fin_cases i
    · refine ⟨⟨0, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
      have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
      fin_cases x <;> simp_all [witnessTuplesA]
    · refine ⟨⟨2, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
      have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
      fin_cases x <;> simp_all [witnessTuplesA]
    · refine ⟨⟨4, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
      have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
      fin_cases x <;> simp_all [witnessTuplesA]
  obtain ⟨A, _, hspec⟩ := exists_polytime_twoGBST_approx
  obtain ⟨hAf, hAapx⟩ := hspec witnessDistMatrix witnessTuplesA (by decide) hinst
  exact ⟨hinst, hfeas, A, hAf, hAapx [0, 2, 4] [(0, 2), (2, 4)] hfeas⟩

/-- Non-degenerate ground witness for `IsEncodedMetricDBSTInstance`, `IsFeasibleEncodedDBST`, and
the polynomial-time **Theorem 3** approximation algorithm (`exists_polytime_kDBST_approx`) on
`witnessDistMatrix` (`k = 2`, `n = 3` pairs, explicit disjoint trees `0-2-4` and `1-3-5`). -/
theorem witness_encoded_kDBST_polytime :
    let parts0 : List (List ℕ × List (ℕ × ℕ)) :=
      [([0, 2, 4], [(0, 2), (2, 4)]), ([1, 3, 5], [(1, 3), (3, 5)])]
    IsEncodedMetricDBSTInstance 2 witnessDistMatrix witnessTuplesA ∧
    IsFeasibleEncodedDBST 2 witnessDistMatrix witnessTuplesA parts0 ∧
    ∃ A : List (List ℕ) × List (List ℕ) → List (List ℕ × List (ℕ × ℕ)),
      IsFeasibleEncodedDBST 2 witnessDistMatrix witnessTuplesA
        (A (witnessDistMatrix, witnessTuplesA)) ∧
      pbstOutputBottleneckNat witnessDistMatrix (A (witnessDistMatrix, witnessTuplesA)) ≤
        4 * pbstOutputBottleneckNat witnessDistMatrix parts0 := by
  intro parts0
  have hK := witnessDistMatrix_isInstance
  have hinst : IsEncodedMetricDBSTInstance 2 witnessDistMatrix witnessTuplesA := by
    rw [isEncodedMetricDBSTInstance_iff]
    refine ⟨hK, by omega, by decide, by decide, fun v hv => ?_⟩
    change v < 6 at hv
    interval_cases v
    · exact ⟨⟨0, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨0, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨1, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨1, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨2, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
    · exact ⟨⟨2, by decide⟩, by decide, fun j hj => by fin_cases j <;> simp_all [witnessTuplesA]⟩
  have hfeas : IsFeasibleEncodedDBST 2 witnessDistMatrix witnessTuplesA parts0 := by
    rw [isFeasibleEncodedDBST_iff]
    refine ⟨rfl, fun c => ?_, fun c₁ c₂ hne => ?_, fun c i => ?_⟩
    · fin_cases c
      · exact (isTree_pathTreeEdges (D := witnessDistMatrix) (vs := [0, 2, 4])
          (by decide) (by decide) (by decide)).1
      · exact (isTree_pathTreeEdges (D := witnessDistMatrix) (vs := [1, 3, 5])
          (by decide) (by decide) (by decide)).1
    · dsimp only; rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := mem_selectedVerts.mp hx1; have h2 := mem_selectedVerts.mp hx2
      fin_cases c₁ <;> fin_cases c₂ <;> simp_all [parts0]
      · omega
      · omega
    · fin_cases c <;> fin_cases i
      · refine ⟨⟨0, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
        have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
        fin_cases x <;> simp_all [parts0, witnessTuplesA]
      · refine ⟨⟨2, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
        have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
        fin_cases x <;> simp_all [parts0, witnessTuplesA]
      · refine ⟨⟨4, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
        have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
        fin_cases x <;> simp_all [parts0, witnessTuplesA]
      · refine ⟨⟨1, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
        have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
        fin_cases x <;> simp_all [parts0, witnessTuplesA]
      · refine ⟨⟨3, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
        have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
        fin_cases x <;> simp_all [parts0, witnessTuplesA]
      · refine ⟨⟨5, by decide⟩, ⟨mem_selectedVerts.mpr (by decide), by decide⟩, fun x hx => ?_⟩
        have h1 := mem_selectedVerts.mp hx.1; have h2 := hx.2
        fin_cases x <;> simp_all [parts0, witnessTuplesA]
  obtain ⟨A, _, hspec⟩ := exists_polytime_kDBST_approx
  obtain ⟨hAf, hAapx⟩ := hspec 2 witnessDistMatrix witnessTuplesA hinst
  exact ⟨hinst, hfeas, A, hAf, hAapx parts0 hfeas⟩

/-- Non-degenerate ground witness for `IsEncodedMetricPBSTInstance`, `IsFeasibleEncodedPBST`, and
the polynomial-time **Theorem 8** approximation algorithm (`exists_polytime_kPBST_approx`) on
`witnessDistMatrix` (`k = 2, n = 3`, explicit disjoint spanning trees `0-1-2` and `3-4-5`). -/
theorem witness_encoded_kPBST_polytime :
    let parts0 : List (List ℕ × List (ℕ × ℕ)) :=
      [([0, 1, 2], [(0, 1), (1, 2)]), ([3, 4, 5], [(3, 4), (4, 5)])]
    IsEncodedMetricPBSTInstance 2 witnessDistMatrix ∧
    IsFeasibleEncodedPBST 2 witnessDistMatrix parts0 ∧
    ∃ A : List (List ℕ) → List (List ℕ × List (ℕ × ℕ)),
      IsFeasibleEncodedPBST 2 witnessDistMatrix (A witnessDistMatrix) ∧
      pbstOutputBottleneckNat witnessDistMatrix (A witnessDistMatrix) ≤
        2 * pbstOutputBottleneckNat witnessDistMatrix parts0 := by
  intro parts0
  have hK := witnessDistMatrix_isInstance
  have hinst : IsEncodedMetricPBSTInstance 2 witnessDistMatrix := by
    rw [isEncodedMetricPBSTInstance_iff]
    exact ⟨hK, 3, by omega, by decide⟩
  have hfeas : IsFeasibleEncodedPBST 2 witnessDistMatrix parts0 := by
    rw [isFeasibleEncodedPBST_iff]
    refine ⟨rfl, fun c => ?_, fun c => ?_, fun c₁ c₂ hne => ?_⟩
    · fin_cases c
      · exact (isTree_pathTreeEdges (D := witnessDistMatrix) (vs := [0, 1, 2])
          (by decide) (by decide) (by decide)).1
      · exact (isTree_pathTreeEdges (D := witnessDistMatrix) (vs := [3, 4, 5])
          (by decide) (by decide) (by decide)).1
    · fin_cases c
      · have hcard : (selectedVerts witnessDistMatrix [0, 1, 2]).card = 3 := by
          have : selectedVerts witnessDistMatrix [0, 1, 2] =
              {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
            ext x; rw [mem_selectedVerts]; fin_cases x <;> decide
          rw [this]; decide
        change (selectedVerts witnessDistMatrix [0, 1, 2]).card * 2 = witnessDistMatrix.length
        rw [hcard]; decide
      · have hcard : (selectedVerts witnessDistMatrix [3, 4, 5]).card = 3 := by
          have : selectedVerts witnessDistMatrix [3, 4, 5] =
              {⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩} := by
            ext x; rw [mem_selectedVerts]; fin_cases x <;> decide
          rw [this]; decide
        change (selectedVerts witnessDistMatrix [3, 4, 5]).card * 2 = witnessDistMatrix.length
        rw [hcard]; decide
    · dsimp only; rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := mem_selectedVerts.mp hx1; have h2 := mem_selectedVerts.mp hx2
      fin_cases c₁ <;> fin_cases c₂ <;> simp_all [parts0]
      · omega
      · omega
  obtain ⟨A, _, hspec⟩ := exists_polytime_kPBST_approx 2 (by omega)
  obtain ⟨hAf, hAapx⟩ := hspec witnessDistMatrix hinst
  exact ⟨hinst, hfeas, A, hAf, by
    simpa only [pbstApproxFactor_of_le_three (by omega : 2 ≤ 3)] using hAapx parts0 hfeas⟩

end Papers.arxiv_2111_05780

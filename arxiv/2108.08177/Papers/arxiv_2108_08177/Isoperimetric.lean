module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Qinghui Liu, Zhiyi Tang
- Title: "A note on circular wirelength for hypercubes"
- Source: arXiv:2108.08177 (v1), https://arxiv.org/abs/2108.08177
  (published DOI: 10.1007/s10473-023-0223-3)
- Copyright: Copyright (c) 2021 Qinghui Liu, Zhiyi Tang (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0 Section 5,
  Disclaimer of Warranties and Limitation of Liability).
- Modifications: This Lean 4 formalization is an AI-generated adaptation modified
  from the arXiv preprint above.
- Non-endorsement: Nothing in this formalization implies endorsement by the
  original authors or licensors.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingIsoperimetry
public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.SubcubeCount

import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.SpecialBijection

/-!
# Hypercube Edge Boundaries, Cubals, Half-Plane Type, and Coordinate-Slice Inequalities

This module formalizes the hypercube edge-isoperimetric preliminaries, cubal decompositions,
coordinate-slice preimages, half-plane type index, and type-constrained edge-boundary bounds from
Qinghui Liu and Zhiyi Tang, *A note on circular wirelength for hypercubes* (`arXiv:2108.08177v1`).

## Main declarations

* `Papers.arxiv_2108_08177.hypercubeTheta`, `Papers.arxiv_2108_08177.minHypercubeTheta`,
  `Papers.arxiv_2108_08177.thetaRec`:
  edge-boundary size $\theta(n, S)$ on $Q_n$, minimum edge-boundary function $\theta(n, k)$,
  Harper--Bernstein--Hart initial-segment attainment, recurrences, and prefix-sum identity.
* `Papers.arxiv_2108_08177.IsParallelNeighbor`,
  `Papers.arxiv_2108_08177.isParallelNeighbor_iff_subset_neighbor`,
  `Papers.arxiv_2108_08177.IsCubal`, `Papers.arxiv_2108_08177.isCubal_initialBinFinset`,
  `Papers.arxiv_2108_08177.isCubal_three_two_witness`,
  `Papers.arxiv_2108_08177.IsCubal.hypercubeTheta_eq`,
  `Papers.arxiv_2108_08177.not_exists_cubal_reversed_two_three`:
  parallel-neighbor relation on subcubes (and literal neighborhood equivalence for disjoint
  subcubes), $k$-cubal sets, cubality of initial binary segments (with concrete $N = 2$ witness
  in $Q_2$), exact edge-boundary formula on $k$-cubals, and index-order counterexample for
  $n = 2, k = 3$.
* `Papers.arxiv_2108_08177.coordSlicePreimage`, `Papers.arxiv_2108_08177.halfPlanes`,
  `Papers.arxiv_2108_08177.hypercubeSlice_compl`,
  `Papers.arxiv_2108_08177.compl_mem_halfPlanes`,
  `Papers.arxiv_2108_08177.card_hypercubeSlice`,
  `Papers.arxiv_2108_08177.card_of_mem_halfPlanes`,
  `Papers.arxiv_2108_08177.hypercubeType`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType`: coordinate-slice preimages
  $g_{n, i, b}^{-1}(S)$, the family $\mathscr{H}_n$ of $2n$ half-planes (with complement and
  cardinality identities), Guu's type index $\mathrm{Type}(S)$, and the type-constrained minimum
  edge boundary $\theta(n, k, t)$ with attainment on $2t \le k \le 2^{n-1}$.
* `Papers.arxiv_2108_08177.hypercubeTheta_eq_sum_card_symmDiff`,
  `Papers.arxiv_2108_08177.hypercubeTheta_eq_add_card_symmDiff`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_half_ge`,
  `Papers.arxiv_2108_08177.hypercubeType_le_two_mul_add_sdiff_left`,
  `Papers.arxiv_2108_08177.hypercubeType_le_two_mul_add_sdiff_right`,
  `Papers.arxiv_2108_08177.hypercubeType_compl`:
  coordinate-cut decompositions of $\theta(n, S)$, lower bounds on $\theta(n, k, t)$, slice-type
  subadditivity bounds, and complement-type identity.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`):
  * Section 1 (lines 111--118, 148--157):
    `Papers.arxiv_2108_08177.hypercubeTheta`, `Papers.arxiv_2108_08177.minHypercubeTheta`,
    `Papers.arxiv_2108_08177.halfPlanes`, `Papers.arxiv_2108_08177.hypercubeType`,
    `Papers.arxiv_2108_08177.minHypercubeThetaOfType`.
  * Section 2.1 (`\label{dip}`, lines 244--293): `Papers.arxiv_2108_08177.IsParallelNeighbor`,
    `Papers.arxiv_2108_08177.isParallelNeighbor_iff_subset_neighbor`,
    `Papers.arxiv_2108_08177.IsCubal`, `Papers.arxiv_2108_08177.isCubal_initialBinFinset`,
    `Papers.arxiv_2108_08177.isCubal_three_two_witness`,
    `Papers.arxiv_2108_08177.IsCubal.hypercubeTheta_eq`,
    `Papers.arxiv_2108_08177.minHypercubeTheta_of_le_half`,
    `Papers.arxiv_2108_08177.minHypercubeTheta_sub`,
    `Papers.arxiv_2108_08177.minHypercubeTheta_succ_two_mul`,
    `Papers.arxiv_2108_08177.thetaRec`,
    `Papers.arxiv_2108_08177.minHypercubeTheta_eq_thetaRec`,
    `Papers.arxiv_2108_08177.sum_minHypercubeTheta_le_half`.
  * Section 2.3 (`\label{sectype}`, `\label{{B}'}`, lines 340--356):
    `Papers.arxiv_2108_08177.exists_card_eq_and_hypercubeType_eq`,
    `Papers.arxiv_2108_08177.exists_minHypercubeThetaOfType_eq`,
    `Papers.arxiv_2108_08177.hypercubeTheta_ge_of_hypercubeType`,
    `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge`,
    `Papers.arxiv_2108_08177.minHypercubeThetaOfType_half_ge`.
  * Section 2.4 & Section 4 (`\label{halfplane}`, lines 459--473, 906--1015):
    `Papers.arxiv_2108_08177.coordSlicePreimage`,
    `Papers.arxiv_2108_08177.hypercubeSlice_compl`,
    `Papers.arxiv_2108_08177.compl_mem_halfPlanes`,
    `Papers.arxiv_2108_08177.card_hypercubeSlice`,
    `Papers.arxiv_2108_08177.card_of_mem_halfPlanes`,
    `Papers.arxiv_2108_08177.hypercubeTheta_eq_sum_card_symmDiff`,
    `Papers.arxiv_2108_08177.hypercubeTheta_eq_add_card_symmDiff`,
    `Papers.arxiv_2108_08177.hypercubeType_le_two_mul_add_sdiff_left`,
    `Papers.arxiv_2108_08177.hypercubeType_le_two_mul_add_sdiff_right`,
    `Papers.arxiv_2108_08177.hypercubeType_compl`.

## Formalization Notes

* Section 2.1 (`\label{dip}`, line 251 of `arXiv:2108.08177v1`): for strictly increasing subcube
  dimensions $0 \le c_1 < c_2 < \dots < c_N \le n$, the prose writes that each $c_i$-subcube lies
  in a neighbor of every $c_j$-subcube for $j < i$. Under strictly increasing dimensions, the
  smaller $c_i$-subcube lies in a parallel neighbor of each larger $c_j$-subcube for $i < j$
  (giving $(N - i) 2^{c_i}$ cross-subcube edges in `\label{E(k)}`).
  `Papers.arxiv_2108_08177.IsCubal` formalizes the $i < j$ condition, and
  `Papers.arxiv_2108_08177.not_exists_cubal_reversed_two_three` records that for
  $n = 2, k = 3$ ($c_1 = 0, c_2 = 1$), no disjoint $0$-subcube and $1$-subcube satisfy the
  reversed inclusion.
-/

public section

set_option linter.style.longFile 1700

namespace Subcube

export PaperLib.Subcube (initialBinFinset)

/-- Coordinate half-plane `{x : ι → Bool | x i = b}` in the hypercube. -/
def hypercubeSlice {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (b : Bool) :
    Finset (ι → Bool) :=
  Finset.univ.filter (fun x ↦ x i = b)

@[simp]
theorem mem_hypercubeSlice_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {b : Bool}
    {x : ι → Bool} : x ∈ hypercubeSlice i b ↔ x i = b := by
  simp [hypercubeSlice]

end Subcube

namespace Papers.arxiv_2108_08177

open Finset PaperLib

/-! ### 1. Hypercube Edge Boundary $\theta(n, S)$ and Minimum Boundary $\theta(n, k)$ -/

/-- Edge-boundary cardinality $\theta(n, S)$ of a vertex subset `S` in $Q_n$. -/
noncomputable def hypercubeTheta (n : ℕ) (S : Finset (Fin n → Bool)) : ℕ :=
  #((SimpleGraph.hypercubeGraph n).cutEdgeFinset S)

/-- Definitional expansion of `Papers.arxiv_2108_08177.hypercubeTheta`. -/
theorem hypercubeTheta_def (n : ℕ) (S : Finset (Fin n → Bool)) :
    hypercubeTheta n S = #((SimpleGraph.hypercubeGraph n).cutEdgeFinset S) := by rfl

@[simp]
theorem hypercubeTheta_empty (n : ℕ) : hypercubeTheta n ∅ = 0 := by simp [hypercubeTheta_def]

@[simp]
theorem hypercubeTheta_univ (n : ℕ) : hypercubeTheta n Finset.univ = 0 := by
  simp [hypercubeTheta_def]

@[simp]
theorem hypercubeTheta_compl (n : ℕ) (S : Finset (Fin n → Bool)) :
    hypercubeTheta n Sᶜ = hypercubeTheta n S := by simp [hypercubeTheta_def]

/-- Degree-sum identity `2 * e(S) + θ(n, S) = n * |S|` on $Q_n$. -/
theorem two_mul_card_internalEdgeFinset_add_hypercubeTheta (n : ℕ) (S : Finset (Fin n → Bool)) :
    2 * #((SimpleGraph.hypercubeGraph n).internalEdgeFinset S) + hypercubeTheta n S =
      n * S.card := by
  rw [hypercubeTheta_def]
  have hreg := SimpleGraph.isRegularOfDegree_hypercubeGraph n
  exact hreg.two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset S

/-- Minimum edge-boundary cardinality $\theta(n, k)$ over all $k$-element subsets of $Q_n$. -/
noncomputable def minHypercubeTheta (n k : ℕ) : ℕ :=
  (SimpleGraph.hypercubeGraph n).minEdgeBoundaryCard k

/-- Definitional expansion of `Papers.arxiv_2108_08177.minHypercubeTheta`. -/
theorem minHypercubeTheta_def (n k : ℕ) :
    minHypercubeTheta n k = (SimpleGraph.hypercubeGraph n).minEdgeBoundaryCard k := by rfl

/-- Every $k$-element subset `S` of $Q_n$ has edge boundary at least `minHypercubeTheta n k`. -/
theorem minHypercubeTheta_le_hypercubeTheta {n k : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.card = k) : minHypercubeTheta n k ≤ hypercubeTheta n S :=
  (SimpleGraph.hypercubeGraph n).minEdgeBoundaryCard_le_card_edgeBoundaryFinset hS

/-- For `k ≤ 2 ^ n`, there exists a $k$-element subset of $Q_n$ attaining
`minHypercubeTheta n k`. -/
theorem exists_card_eq_and_hypercubeTheta_eq {n k : ℕ} (hk : k ≤ 2 ^ n) :
    ∃ S : Finset (Fin n → Bool), S.card = k ∧ hypercubeTheta n S = minHypercubeTheta n k :=
  (SimpleGraph.hypercubeGraph n).exists_card_eq_and_card_edgeBoundaryFinset_eq
    (by simpa using hk)

@[simp]
theorem minHypercubeTheta_zero (n : ℕ) : minHypercubeTheta n 0 = 0 :=
  le_antisymm (by simpa using minHypercubeTheta_le_hypercubeTheta (n := n) (S := ∅) card_empty)
    (Nat.zero_le _)

@[simp]
theorem minHypercubeTheta_two_pow (n : ℕ) : minHypercubeTheta n (2 ^ n) = 0 :=
  le_antisymm
    (by simpa using minHypercubeTheta_le_hypercubeTheta (n := n) (S := Finset.univ) (by simp))
    (Nat.zero_le _)

private lemma card_internalEdgeFinset_initialBinFinset {n k : ℕ} (hk : k ≤ 2 ^ n) :
    #((SimpleGraph.hypercubeGraph n).internalEdgeFinset (Subcube.initialBinFinset k n)) =
      ∑ j ∈ Finset.range k, j.popcount := by
  rw [(SimpleGraph.hypercubeGraph n).internalEdgeFinset_def,
    ← Subcube.containedSubcubeCount_one_eq_card_edgeFinset_filter,
    Subcube.containedSubcubeCount_initialBinFinset hk]
  simp

/-- Harper--Bernstein--Hart attainment: for `k ≤ 2 ^ n`, `Subcube.initialBinFinset k n` achieves
`minHypercubeTheta n k`. -/
theorem minHypercubeTheta_eq_hypercubeTheta_initialBinFinset {n k : ℕ} (hk : k ≤ 2 ^ n) :
    minHypercubeTheta n k = hypercubeTheta n (Subcube.initialBinFinset k n) := by
  refine le_antisymm (minHypercubeTheta_le_hypercubeTheta (Subcube.card_initialBinFinset hk)) ?_
  obtain ⟨S, hScard, hSmin⟩ := exists_card_eq_and_hypercubeTheta_eq hk
  have hint : #((SimpleGraph.hypercubeGraph n).internalEdgeFinset S) ≤
      #((SimpleGraph.hypercubeGraph n).internalEdgeFinset (Subcube.initialBinFinset k n)) := by
    rw [(SimpleGraph.hypercubeGraph n).internalEdgeFinset_def,
      (SimpleGraph.hypercubeGraph n).internalEdgeFinset_def]
    exact Subcube.card_edgeFinset_filter_le_initialBinFinset hScard
  have h1 := two_mul_card_internalEdgeFinset_add_hypercubeTheta n S
  have h2 := two_mul_card_internalEdgeFinset_add_hypercubeTheta n (Subcube.initialBinFinset k n)
  rw [hScard, hSmin] at h1
  rw [Subcube.card_initialBinFinset hk] at h2
  omega

/-- Twice `∑ j ∈ range k, j.popcount` never exceeds `n * k` when `k ≤ 2 ^ n`. -/
theorem two_mul_sum_popcount_le_mul {n k : ℕ} (hk : k ≤ 2 ^ n) :
    2 * ∑ j ∈ Finset.range k, j.popcount ≤ n * k := by
  have h := two_mul_card_internalEdgeFinset_add_hypercubeTheta n (Subcube.initialBinFinset k n)
  rw [card_internalEdgeFinset_initialBinFinset hk, Subcube.card_initialBinFinset hk] at h
  omega

/-- Popcount formula `minHypercubeTheta n k = n * k - 2 * ∑ j ∈ range k, j.popcount` for
`k ≤ 2 ^ n`. -/
theorem minHypercubeTheta_eq_sub_two_mul_sum_popcount {n k : ℕ} (hk : k ≤ 2 ^ n) :
    minHypercubeTheta n k = n * k - 2 * ∑ j ∈ Finset.range k, j.popcount := by
  have h := two_mul_card_internalEdgeFinset_add_hypercubeTheta n (Subcube.initialBinFinset k n)
  rw [card_internalEdgeFinset_initialBinFinset hk, Subcube.card_initialBinFinset hk,
    ← minHypercubeTheta_eq_hypercubeTheta_initialBinFinset hk] at h
  omega

/-- Lower-half recurrence `minHypercubeTheta n k = minHypercubeTheta (n - 1) k + k` for `1 ≤ n`
and `k ≤ 2 ^ (n - 1)`. -/
theorem minHypercubeTheta_of_le_half {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 ^ (n - 1)) :
    minHypercubeTheta n k = minHypercubeTheta (n - 1) k + k := by
  have hk_n : k ≤ 2 ^ n := hk.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hle := two_mul_sum_popcount_le_mul hk
  rw [minHypercubeTheta_eq_sub_two_mul_sum_popcount hk_n,
    minHypercubeTheta_eq_sub_two_mul_sum_popcount hk]
  have hmul : n * k = (n - 1) * k + k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [Nat.add_mul]
  omega

/-- Complement symmetry `minHypercubeTheta n (2 ^ n - k) = minHypercubeTheta n k` for
`k ≤ 2 ^ n`. -/
theorem minHypercubeTheta_sub {n k : ℕ} (hk : k ≤ 2 ^ n) :
    minHypercubeTheta n (2 ^ n - k) = minHypercubeTheta n k := by
  simpa [minHypercubeTheta_def] using
    (SimpleGraph.hypercubeGraph n).minEdgeBoundaryCard_sub_card (m := k) (by simpa using hk)

private lemma sum_range_two_mul_popcount (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), j.popcount = 2 * (∑ i ∈ Finset.range k, i.popcount) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, Nat.popcount_two_mul, Nat.popcount_two_mul_add_one]
    ring

/-- Doubling identity `minHypercubeTheta (n + 1) (2 * k) = 2 * minHypercubeTheta n k` for
`k ≤ 2 ^ n`. -/
theorem minHypercubeTheta_succ_two_mul {n k : ℕ} (hk : k ≤ 2 ^ n) :
    minHypercubeTheta (n + 1) (2 * k) = 2 * minHypercubeTheta n k := by
  have hk2 : 2 * k ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
  have hle := two_mul_sum_popcount_le_mul hk
  rw [minHypercubeTheta_eq_sub_two_mul_sum_popcount hk2,
    minHypercubeTheta_eq_sub_two_mul_sum_popcount hk, sum_range_two_mul_popcount]
  have hmul : (n + 1) * (2 * k) = 2 * (n * k) + 2 * k := by ring
  omega

/-- Computable recurrence computing `minHypercubeTheta n k` for `k ≤ 2 ^ n`. -/
@[expose] def thetaRec : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k =>
    if k ≤ 2 ^ n then thetaRec n k + k
    else thetaRec n (2 ^ (n + 1) - k) + (2 ^ (n + 1) - k)

@[simp, grind =]
theorem thetaRec_zero (k : ℕ) : thetaRec 0 k = 0 := rfl

@[simp, grind =]
theorem thetaRec_succ (n k : ℕ) :
    thetaRec (n + 1) k =
      if k ≤ 2 ^ n then thetaRec n k + k
      else thetaRec n (2 ^ (n + 1) - k) + (2 ^ (n + 1) - k) := rfl

/-- For `k ≤ 2 ^ n`, `minHypercubeTheta n k` agrees with `thetaRec n k`. -/
theorem minHypercubeTheta_eq_thetaRec {n k : ℕ} (hk : k ≤ 2 ^ n) :
    minHypercubeTheta n k = thetaRec n k := by
  induction n generalizing k with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · simp
    · simpa using minHypercubeTheta_two_pow 0
  | succ n ih =>
    rw [thetaRec_succ]
    split_ifs with hle
    · rw [minHypercubeTheta_of_le_half (by omega) (by simpa using hle), Nat.add_sub_cancel, ih hle]
    · have hsub_le : 2 ^ (n + 1) - k ≤ 2 ^ n := by rw [pow_succ']; omega
      rw [← minHypercubeTheta_sub hk,
        minHypercubeTheta_of_le_half (by omega) (by simpa using hsub_le),
        Nat.add_sub_cancel, ih hsub_le]

/-- Prefix-sum identity `∑ i ∈ range (2 ^ (n - 1) + 1), minHypercubeTheta n i = 2 ^ (2 * n - 2)`
for `1 ≤ n`. -/
theorem sum_minHypercubeTheta_le_half {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (2 ^ (n - 1) + 1), minHypercubeTheta n i = 2 ^ (2 * n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 2 = 2 * m by omega]
  induction m with
  | zero =>
    rw [pow_zero, sum_range_succ, sum_range_one, minHypercubeTheta_zero,
      minHypercubeTheta_of_le_half (by omega) (by simp), Nat.sub_self, zero_add]
    simpa using minHypercubeTheta_two_pow 0
  | succ m ih =>
    have hstep : ∀ i ∈ range (2 ^ (m + 1) + 1),
        minHypercubeTheta (m + 2) i = minHypercubeTheta (m + 1) i + i := fun i hi ↦
      minHypercubeTheta_of_le_half (by omega) (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hi))
    rw [sum_congr rfl hstep, sum_add_distrib]
    have hsplit : range (2 ^ (m + 1) + 1) =
        range (2 ^ m + 1) ∪ Ico (2 ^ m + 1) (2 ^ (m + 1) + 1) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdisj : Disjoint (range (2 ^ m + 1)) (Ico (2 ^ m + 1) (2 ^ (m + 1) + 1)) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by rw [mem_range] at hi1; rw [mem_Ico] at hi2; omega
    have htail : ∑ i ∈ Ico (2 ^ m + 1) (2 ^ (m + 1) + 1), minHypercubeTheta (m + 1) i =
        ∑ j ∈ range (2 ^ m), minHypercubeTheta (m + 1) j :=
      sum_bij (fun i _ ↦ 2 ^ (m + 1) - i)
        (fun i hi ↦ by rw [mem_Ico] at hi; rw [mem_range]; rw [pow_succ'] at hi; omega)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨2 ^ (m + 1) - j,
          mem_Ico.mpr ⟨by rw [mem_range] at hj; rw [pow_succ']; omega, by rw [pow_succ']; omega⟩,
          by rw [mem_range] at hj; rw [pow_succ']; omega⟩)
        (fun i hi ↦ (minHypercubeTheta_sub (by rw [mem_Ico] at hi; omega)).symm)
    have hmid : minHypercubeTheta (m + 1) (2 ^ m) = 2 ^ m := by
      rw [minHypercubeTheta_of_le_half (by omega) (by simp), Nat.add_sub_cancel,
        minHypercubeTheta_two_pow, zero_add]
    have hhead := sum_range_succ (minHypercubeTheta (m + 1)) (2 ^ m)
    rw [ih, hmid] at hhead
    have hpow_sq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
    have hpow_next : 2 ^ (2 * (m + 1)) = 4 * (2 ^ m * 2 ^ m) := by
      rw [show 2 * (m + 1) = m + m + 2 by ring, pow_add, pow_add]; ring
    have htheta_sum : ∑ i ∈ range (2 ^ (m + 1) + 1), minHypercubeTheta (m + 1) i =
        2 ^ (2 * m) + ∑ j ∈ range (2 ^ m), minHypercubeTheta (m + 1) j := by
      rw [hsplit, sum_union hdisj, htail, ih]
    have hid : ∑ i ∈ range (2 ^ (m + 1) + 1), i = 2 * (2 ^ m * 2 ^ m) + 2 ^ m := by
      have hid2 := sum_range_id_mul_two (2 ^ (m + 1) + 1)
      rw [Nat.add_sub_cancel] at hid2
      have hmul : (2 ^ (m + 1) + 1) * 2 ^ (m + 1) = (2 * (2 ^ m * 2 ^ m) + 2 ^ m) * 2 := by
        rw [pow_succ']; ring
      rw [hmul] at hid2
      omega
    rw [htheta_sum, hid]
    omega

/-! ### 2. Parallel Subcube Neighbors and $k$-Cubals -/

/-- Subcube `c₁` lies in a parallel neighbor of `c₂` if `c₂` fixes some coordinate `r` to `b` and
setting coordinate `r` to `b` maps every vertex of `c₁` into `c₂`. -/
def IsParallelNeighbor {n : ℕ} (c₁ c₂ : Subcube (Fin n)) : Prop :=
  ∃ r : Fin n, ∃ b : Bool, c₂ r = some b ∧ ∀ x ∈ c₁.verts, Function.update x r b ∈ c₂.verts

/-- Definitional expansion of `Papers.arxiv_2108_08177.IsParallelNeighbor`. -/
theorem isParallelNeighbor_def {n : ℕ} (c₁ c₂ : Subcube (Fin n)) :
    IsParallelNeighbor c₁ c₂ =
      (∃ r : Fin n, ∃ b : Bool, c₂ r = some b ∧
        ∀ x ∈ c₁.verts, Function.update x r b ∈ c₂.verts) := by rfl

@[simp, grind =]
theorem isParallelNeighbor_iff {n : ℕ} {c₁ c₂ : Subcube (Fin n)} :
    IsParallelNeighbor c₁ c₂ ↔
      ∃ r : Fin n, ∃ b : Bool, c₂ r = some b ∧
        ∀ x ∈ c₁.verts, Function.update x r b ∈ c₂.verts := Iff.rfl

/-- For disjoint subcubes `c₁` and `c₂` in $Q_n$, `IsParallelNeighbor c₁ c₂` coincides with
neighborhood inclusion (`cwl-2021.tex:251`). -/
theorem isParallelNeighbor_iff_subset_neighbor {n : ℕ} {c₁ c₂ : Subcube (Fin n)}
    (hdisj : Disjoint c₁.verts c₂.verts) :
    IsParallelNeighbor c₁ c₂ ↔
      c₁.verts ⊆ {y | ∃ x ∈ c₂.verts, (SimpleGraph.hypercubeGraph n).Adj x y} := by
  refine ⟨fun ⟨r, b, _, hupd⟩ y hy ↦ ?_, fun hsub ↦ ?_⟩
  · have hx_mem : Function.update y r b ∈ c₂.verts := hupd y hy
    have hne : b ≠ y r := fun heq ↦ Set.disjoint_left.mp hdisj hy
      ((show Function.update y r b = y by subst heq; exact Function.update_eq_self r y) ▸ hx_mem)
    exact ⟨Function.update y r b, hx_mem, (SimpleGraph.adj_hypercubeGraph_update y r hne).symm⟩
  · have hnc : ¬ c₁.Compatible c₂ := fun hc ↦
      (Subcube.compatible_iff_verts_inter_nonempty.mp hc).ne_empty
        (Set.disjoint_iff_inter_eq_empty.mp hdisj)
    obtain ⟨r, b₁, b₂, hc₁r, hc₂r, hb⟩ := Subcube.not_compatible_iff_exists_coord.mp hnc
    refine ⟨r, b₂, hc₂r, fun y hy ↦ Subcube.mem_verts_iff.mpr fun i b hci ↦ ?_⟩
    by_cases hir : i = r
    · subst hir; rw [Function.update_self]; exact Option.some.inj (hc₂r.symm.trans hci)
    · obtain ⟨x, hx, hadj⟩ := hsub hy
      obtain ⟨j, _, h_eq⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
      have hjr : j = r := by_contra fun hne ↦ hb
        ((Subcube.mem_verts_iff.mp hy r b₁ hc₁r).symm.trans
          ((h_eq r (Ne.symm hne)).symm.trans (Subcube.mem_verts_iff.mp hx r b₂ hc₂r)))
      rw [Function.update_of_ne hir]
      exact (h_eq i (hjr ▸ hir)).symm.trans (Subcube.mem_verts_iff.mp hx i b hci)

/-- A vertex subset `S` of $Q_n$ is a $k$-cubal if it decomposes into `N ≥ 1` pairwise disjoint
subcubes `C 0, …, C (N - 1)` of strictly increasing dimensions `c 0 < ⋯ < c (N - 1) ≤ n` with
`k = ∑ i, 2 ^ c i` such that `C i` lies in a parallel neighbor of `C j` whenever `i < j`. -/
def IsCubal {n : ℕ} (k : ℕ) (S : Finset (Fin n → Bool)) : Prop :=
  ∃ (N : ℕ) (_ : 1 ≤ N) (c : Fin N → ℕ) (C : Fin N → Subcube (Fin n)),
    StrictMono c ∧ (∀ i, c i ≤ n) ∧ k = (∑ i, 2 ^ c i) ∧ (∀ i, (C i).dim = c i) ∧
      Pairwise (fun i j ↦ Disjoint (C i).verts (C j).verts) ∧
      (S : Set (Fin n → Bool)) = (⋃ i, (C i).verts) ∧
      ∀ i j, i < j → IsParallelNeighbor (C i) (C j)

/-- Definitional expansion of `Papers.arxiv_2108_08177.IsCubal`. -/
theorem isCubal_def {n : ℕ} (k : ℕ) (S : Finset (Fin n → Bool)) :
    IsCubal k S =
      (∃ (N : ℕ) (_ : 1 ≤ N) (c : Fin N → ℕ) (C : Fin N → Subcube (Fin n)),
        StrictMono c ∧ (∀ i, c i ≤ n) ∧ k = (∑ i, 2 ^ c i) ∧ (∀ i, (C i).dim = c i) ∧
          Pairwise (fun i j ↦ Disjoint (C i).verts (C j).verts) ∧
          (S : Set (Fin n → Bool)) = (⋃ i, (C i).verts) ∧
          ∀ i j, i < j → IsParallelNeighbor (C i) (C j)) := by rfl

@[simp, grind =]
theorem isCubal_iff {n : ℕ} {k : ℕ} {S : Finset (Fin n → Bool)} :
    IsCubal k S ↔
      ∃ (N : ℕ) (_ : 1 ≤ N) (c : Fin N → ℕ) (C : Fin N → Subcube (Fin n)),
        StrictMono c ∧ (∀ i, c i ≤ n) ∧ k = (∑ i, 2 ^ c i) ∧ (∀ i, (C i).dim = c i) ∧
          Pairwise (fun i j ↦ Disjoint (C i).verts (C j).verts) ∧
          (S : Set (Fin n → Bool)) = (⋃ i, (C i).verts) ∧
          ∀ i j, i < j → IsParallelNeighbor (C i) (C j) := Iff.rfl

private lemma ofBoolVec_lt_iff_exists_coord {n : ℕ} {x y : Fin n → Bool} :
    Nat.ofBoolVec x < Nat.ofBoolVec y ↔
      ∃ r : Fin n, x r = false ∧ y r = true ∧ ∀ q : Fin n, r < q → x q = y q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∀ z : Fin (n + 1) → Bool, Nat.ofBoolVec z =
        Nat.ofBoolVec (z ∘ Fin.castSucc) + (z (Fin.last n)).toNat * 2 ^ n := fun z ↦ by
      simp [Nat.ofBoolVec_def, Fin.sum_univ_castSucc]
    rw [hsplit x, hsplit y]
    have hx_lt := Nat.ofBoolVec_lt_two_pow (x ∘ Fin.castSucc)
    have hy_lt := Nat.ofBoolVec_lt_two_pow (y ∘ Fin.castSucc)
    constructor
    · intro hlt
      cases hx : x (Fin.last n) <;> cases hy : y (Fin.last n)
      · rw [hx, hy] at hlt
        obtain ⟨r, hrf, hrt, hhigh⟩ := (@ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)).mp
          (by simpa using hlt)
        refine ⟨r.castSucc, hrf, hrt, fun q hq ↦ ?_⟩
        rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
        · exact hhigh q' (Fin.castSucc_lt_castSucc_iff.mp hq)
        · exact hx.trans hy.symm
      · exact ⟨Fin.last n, hx, hy, fun q hq ↦ absurd hq (Fin.not_lt.mpr (Fin.le_last q))⟩
      · rw [hx, hy] at hlt; simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul] at hlt
        omega
      · rw [hx, hy] at hlt; simp only [Bool.toNat_true, one_mul] at hlt
        obtain ⟨r, hrf, hrt, hhigh⟩ := (@ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)).mp (by omega)
        refine ⟨r.castSucc, hrf, hrt, fun q hq ↦ ?_⟩
        rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
        · exact hhigh q' (Fin.castSucc_lt_castSucc_iff.mp hq)
        · exact hx.trans hy.symm
    · rintro ⟨r, hrf, hrt, hhigh⟩
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
      · have hlast : x (Fin.last n) = y (Fin.last n) :=
          hhigh (Fin.last n) (Fin.castSucc_lt_last r')
        have hlt' := (@ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)).mpr ⟨r', hrf, hrt,
          fun q' hq' ↦ hhigh q'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hq')⟩
        rw [hlast]; omega
      · rw [hrf, hrt]; simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul]; omega

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun r : Fin n ↦ r.1 < m)).card = m := by
  conv_rhs => rw [← Finset.card_fin m]
  exact (Finset.card_bij (fun (j : Fin m) _ ↦ Fin.castLE hm j)
    (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
    (fun r hr ↦ ⟨⟨r.1, (mem_filter.mp hr).2⟩, mem_univ _, rfl⟩)).symm

/-- Every nonempty initial binary segment `Subcube.initialBinFinset k n` (`1 ≤ k ≤ 2 ^ n`) is a
$k$-cubal. -/
theorem isCubal_initialBinFinset {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    IsCubal k (Subcube.initialBinFinset k n) := by
  rcases eq_or_lt_of_le hk2 with rfl | hk_lt
  · refine ⟨1, le_rfl, fun _ ↦ n, fun _ ↦ ⊤,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne,
      fun _ ↦ le_rfl, by simp, fun _ ↦ by simp [Subcube.dim_top],
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne⟩
    have huniv : Subcube.initialBinFinset (2 ^ n) n = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Subcube.card_initialBinFinset le_rfl])
    rw [huniv, Finset.coe_univ]; ext x; simp
  · let B : Finset ℕ := Finset.equivBitIndices k
    have hN : 1 ≤ B.card := by rw [← Nat.popcount_def]; exact Nat.popcount_pos_iff.mpr hk1
    let N := B.card
    let e : Fin N ≃o B := B.orderIsoOfFin rfl
    let c : Fin N → ℕ := fun i ↦ (e i).1
    have hc_mono : StrictMono c := fun _ _ hij ↦ e.strictMono hij
    have hc_bit : ∀ i : Fin N, k.testBit (c i) = true := fun i ↦ by
      have hmem : c i ∈ Finset.equivBitIndices k := (e i).2
      rwa [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hmem
    have hc_lt : ∀ i : Fin N, c i < n := fun i ↦ by
      by_contra hge
      have hpow : 2 ^ n ≤ 2 ^ c i := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
      have hle_k : 2 ^ c i ≤ k := Nat.ge_two_pow_of_testBit (hc_bit i)
      omega
    have hk_sum : k = ∑ i : Fin N, 2 ^ c i := by
      have hsymm : ∑ d ∈ B, 2 ^ d = k := Finset.equivBitIndices.symm_apply_apply k
      rw [← hsymm, ← Finset.sum_coe_sort B (fun d ↦ 2 ^ d)]
      exact (e.toEquiv.sum_comp (fun d : B ↦ 2 ^ d.1)).symm
    let σ : Fin N → Finset (Fin n) := fun i ↦ Finset.univ.filter (fun r : Fin n ↦ r.1 < c i)
    let v : Fin N → (Fin n → Bool) := fun i ↦
      Function.update (Nat.binVec n k) ⟨c i, hc_lt i⟩ false
    let C : Fin N → Subcube (Fin n) := fun i ↦ Subcube.ofVertexFinset (v i) (σ i)
    have hmem_C : ∀ (i : Fin N) (x : Fin n → Bool),
        x ∈ (C i).verts ↔
          x ⟨c i, hc_lt i⟩ = false ∧ ∀ r : Fin n, c i < r.1 → x r = k.testBit r.1 := by
      intro i x; rw [Subcube.mem_verts_ofVertexFinset_iff]
      refine ⟨fun hx ↦ ⟨?_, fun r hr ↦ ?_⟩, fun ⟨hfalse, hhigh⟩ r hr ↦ ?_⟩
      · simpa [v] using hx ⟨c i, hc_lt i⟩ (by simp [σ])
      · have hne : r ≠ ⟨c i, hc_lt i⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simpa [v, hne] using hx r (by simp [σ]; omega)
      · have hge : c i ≤ r.1 := by simpa [σ] using hr
        rcases eq_or_lt_of_le hge with heq | hgt
        · obtain rfl : r = ⟨c i, hc_lt i⟩ := Fin.ext heq.symm
          simp [v, hfalse]
        · have hne : r ≠ ⟨c i, hc_lt i⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [v, hne, hhigh r hgt]
    refine ⟨N, hN, c, C, hc_mono, fun i ↦ (hc_lt i).le, hk_sum,
      fun i ↦ by
        rw [Subcube.dim_ofVertexFinset]; exact card_filter_val_lt (hc_lt i).le,
      ?_, ?_, ?_⟩
    · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 := ((hmem_C j x).mp hxj).1
        have h2 := ((hmem_C i x).mp hxi).2 ⟨c j, hc_lt j⟩ (hc_mono hlt)
        rw [h1, hc_bit j] at h2; exact Bool.false_ne_true h2
      · have h1 := ((hmem_C i x).mp hxi).1
        have h2 := ((hmem_C j x).mp hxj).2 ⟨c i, hc_lt i⟩ (hc_mono hgt)
        rw [h1, hc_bit i] at h2; exact Bool.false_ne_true h2
    · ext x
      rw [Finset.mem_coe, Subcube.mem_initialBinFinset_iff_ofBoolVec_lt hk2,
        ← Nat.ofBoolVec_binVec hk_lt, ofBoolVec_lt_iff_exists_coord, Set.mem_iUnion]
      refine ⟨fun ⟨r, hrf, hrt, hhigh⟩ ↦ ?_, fun ⟨i, hx⟩ ↦ ?_⟩
      · have hr_mem : r.1 ∈ B := by
          simpa [B, Finset.equivBitIndices_apply, Nat.mem_bitIndices] using hrt
        let i : Fin N := e.symm ⟨r.1, hr_mem⟩
        have hci : c i = r.1 := congrArg Subtype.val (e.apply_symm_apply ⟨r.1, hr_mem⟩)
        have hri : (⟨c i, hc_lt i⟩ : Fin n) = r := Fin.ext hci
        exact ⟨i, (hmem_C i x).mpr
          ⟨hri ▸ hrf, fun q hq ↦ hhigh q (by rw [Fin.lt_def, ← hci]; exact hq)⟩⟩
      · obtain ⟨hfalse, hhigh⟩ := (hmem_C i x).mp hx
        exact ⟨⟨c i, hc_lt i⟩, hfalse, hc_bit i, fun q hq ↦ hhigh q hq⟩
    · intro i j hij
      let rj : Fin n := ⟨c j, hc_lt j⟩
      refine ⟨rj, false, ?_, fun x hx ↦ ?_⟩
      · have hnot : rj ∉ σ j := by simp [σ, rj]
        simp [C, Subcube.ofVertexFinset_apply_of_notMem hnot, v, rj]
      · rw [hmem_C j]
        obtain ⟨_, hhigh_i⟩ := (hmem_C i x).mp hx
        refine ⟨by simp [rj], fun q hq ↦ ?_⟩
        have hne : q ≠ rj := fun h ↦ by subst h; simp [rj] at hq
        rw [Function.update_of_ne hne]
        exact hhigh_i q (lt_trans (hc_mono hij) hq)

/-- Concrete $N = 2$ cubal witness in $Q_2$: `Subcube.initialBinFinset 3 2` is a $3$-cubal. -/
theorem isCubal_three_two_witness : IsCubal 3 (Subcube.initialBinFinset 3 2) :=
  isCubal_initialBinFinset (by omega) (by omega)

private lemma popcount_two_pow_add {d j : ℕ} (hj : j < 2 ^ d) :
    (2 ^ d + j).popcount = 1 + j.popcount := by
  induction d generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ d ih =>
    have hj2 : j / 2 < 2 ^ d := by rw [pow_succ'] at hj; omega
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · have hj_eq : j = 2 * (j / 2) := by omega
      conv_lhs => rw [hj_eq, pow_succ', ← Nat.mul_add, Nat.popcount_two_mul]
      conv_rhs => rw [hj_eq, Nat.popcount_two_mul]
      exact ih hj2
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      conv_lhs => rw [hj_eq, pow_succ', ← add_assoc, ← Nat.mul_add, Nat.popcount_two_mul_add_one]
      conv_rhs => rw [hj_eq, Nat.popcount_two_mul_add_one]
      rw [ih hj2]; omega

private lemma sum_range_two_pow_popcount (m : ℕ) :
    ∑ j ∈ Finset.range (2 ^ m), j.popcount = m * 2 ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, sum_range_add, ih]
    have hshift : ∑ j ∈ range (2 ^ d), (2 ^ d + j).popcount =
        2 ^ d + ∑ j ∈ range (2 ^ d), j.popcount := by
      rw [sum_congr rfl fun j hj ↦ popcount_two_pow_add (mem_range.mp hj), sum_add_distrib]
      simp
    rw [hshift, ih]
    rcases d with _ | e
    · simp
    · simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring

private lemma sum_two_pow_lt_of_strictMono {M : ℕ} {c : Fin M → ℕ} (hc : StrictMono c)
    {L : ℕ} (hL : ∀ i, c i < L) : ∑ i : Fin M, 2 ^ c i < 2 ^ L := by
  have himg_sub : Finset.univ.image c ⊆ Finset.range L := fun d hd ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hd; exact mem_range.mpr (hL i)
  have hsum_eq : ∑ i : Fin M, 2 ^ c i = ∑ d ∈ Finset.univ.image c, 2 ^ d :=
    (Finset.sum_image fun _ _ _ _ hij ↦ hc.injective hij).symm
  have hgeom : ∀ m : ℕ, ∑ d ∈ Finset.range m, 2 ^ d < 2 ^ m := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [sum_range_succ, pow_succ']; omega
  exact (hsum_eq.trans_le (Finset.sum_le_sum_of_subset himg_sub)).trans_lt (hgeom L)

private lemma sum_range_popcount_eq_sum_strictMono {N : ℕ} {c : Fin N → ℕ} (hc : StrictMono c) :
    ∑ j ∈ Finset.range (∑ i : Fin N, 2 ^ c i), j.popcount =
      ∑ i : Fin N, ((N - 1 - i.val) * 2 ^ c i + c i * 2 ^ (c i - 1)) := by
  induction N with
  | zero => simp
  | succ M ih =>
    let c' : Fin M → ℕ := fun i ↦ c i.castSucc
    let L : ℕ := c (Fin.last M)
    have hc' : StrictMono c' := fun _ _ hij ↦ hc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    let k' := ∑ i : Fin M, 2 ^ c' i
    have hk'_lt : k' < 2 ^ L :=
      sum_two_pow_lt_of_strictMono hc' fun i ↦ hc (Fin.castSucc_lt_last i)
    rw [show (∑ i : Fin (M + 1), 2 ^ c i) = 2 ^ L + k' by
      rw [Fin.sum_univ_castSucc]; exact add_comm k' (2 ^ L),
      sum_range_add, sum_range_two_pow_popcount]
    have hshift : ∑ j ∈ range k', (2 ^ L + j).popcount = k' + ∑ j ∈ range k', j.popcount := by
      rw [sum_congr rfl fun j hj ↦ popcount_two_pow_add ((mem_range.mp hj).trans hk'_lt),
        sum_add_distrib]
      simp
    rw [hshift, ih hc', Fin.sum_univ_castSucc]
    simp only [Nat.add_sub_cancel, Fin.val_last, Nat.sub_self, zero_mul, zero_add, L]
    have hstep : ∑ x : Fin M, ((M - (x.castSucc : ℕ)) * 2 ^ c x.castSucc +
          c x.castSucc * 2 ^ (c x.castSucc - 1)) =
        k' + ∑ i : Fin M, ((M - 1 - i.val) * 2 ^ c' i + c' i * 2 ^ (c' i - 1)) := by
      rw [show k' = ∑ i : Fin M, 2 ^ c' i from rfl, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      have hsub : M - (i.castSucc : ℕ) = 1 + (M - 1 - i.val) := by
        have := i.2; rw [Fin.val_castSucc]; omega
      rw [hsub]; dsimp only [c']; ring
    rw [hstep]; ring

private lemma sum_card_filter_adj_eq_two_mul_internal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ u ∈ A, #(A.filter (G.Adj u ·)) = 2 * #(G.internalEdgeFinset A) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A hx ih =>
    rw [G.card_internalEdgeFinset_insert_of_notMem hx, sum_insert hx]
    have hx_self : #((insert x A).filter (G.Adj x ·)) = #(A.filter (G.Adj x ·)) := by
      rw [filter_insert, ite_eq_right_iff.mpr fun h ↦ (G.loopless.irrefl x h).elim]
    have hrest : ∑ u ∈ A, #((insert x A).filter (G.Adj u ·)) =
        #(A.filter (G.Adj x ·)) + ∑ u ∈ A, #(A.filter (G.Adj u ·)) := by
      have hcongr : ∀ u ∈ A, #((insert x A).filter (G.Adj u ·)) =
          (if G.Adj x u then 1 else 0) + #(A.filter (G.Adj u ·)) := fun u _ ↦ by
        rw [filter_insert]
        by_cases hadj : G.Adj x u
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hadj.symm).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hadj).elim,
            card_insert_of_notMem fun hmem ↦ hx (mem_filter.mp hmem).1]
          omega
        · have hnu : ¬ G.Adj u x := fun h ↦ hadj h.symm
          rw [ite_eq_right_iff.mpr fun h ↦ (hnu h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hadj h).elim, zero_add]
      rw [sum_congr rfl hcongr, sum_add_distrib, ← card_filter]
    rw [hx_self, hrest, ih]; ring

private lemma sum_card_filter_adj_comm {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, #(B.filter (G.Adj u ·)) = ∑ v ∈ B, #(A.filter (G.Adj v ·)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp only [G.adj_comm]

private lemma card_filter_adj_subcube {n : ℕ} (c : Subcube (Fin n)) (S_c : Finset (Fin n → Bool))
    (hSc : (S_c : Set (Fin n → Bool)) = c.verts) {u : Fin n → Bool} (hu : u ∈ S_c) :
    #(S_c.filter ((SimpleGraph.hypercubeGraph n).Adj u ·)) = c.dim := by
  have hfin := Subcube.isFiniteDim_of_finite c
  rw [← hfin.card_freeFinset]
  have hu_verts : u ∈ c.verts := hSc ▸ Finset.mem_coe.mpr hu
  refine (Finset.card_bij (fun (r : Fin n) _ ↦ Function.update u r (!u r)) ?_ ?_ ?_).symm
  · intro r hr
    have hcr : c r = none := (Subcube.mem_freeFinset_iff hfin).mp hr
    refine mem_filter.mpr ⟨?_, SimpleGraph.adj_hypercubeGraph_update u r (Bool.not_ne_self (u r))⟩
    rw [← Finset.mem_coe, hSc, Subcube.mem_verts_iff]
    intro j b hcj
    have hjr : j ≠ r := fun h ↦ by subst h; simp [hcr] at hcj
    rw [Function.update_of_ne hjr]
    exact Subcube.mem_verts_iff.mp hu_verts j b hcj
  · intro r₁ _ r₂ _ heq
    by_contra hne
    have h := congrFun heq r₁
    rw [Function.update_self, Function.update_of_ne hne] at h
    exact Bool.not_ne_self (u r₁) h
  · intro v hv
    obtain ⟨hv_mem, hadj⟩ := mem_filter.mp hv
    have hv_verts : v ∈ c.verts := hSc ▸ Finset.mem_coe.mpr hv_mem
    obtain ⟨r, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
    refine ⟨r, (Subcube.mem_freeFinset_iff hfin).mpr ?_, rfl⟩
    cases hcr : c r with
    | none => rfl
    | some b =>
      have hub : u r = b := Subcube.mem_verts_iff.mp hu_verts r b hcr
      have hvb : Function.update u r (!u r) r = b := Subcube.mem_verts_iff.mp hv_verts r b hcr
      rw [Function.update_self, hub] at hvb
      exact absurd hvb (Bool.not_ne_self b)

private lemma card_filter_adj_parallelNeighbor {n : ℕ} {c₁ c₂ : Subcube (Fin n)}
    {S₁ S₂ : Finset (Fin n → Bool)} (hS₁ : (S₁ : Set (Fin n → Bool)) = c₁.verts)
    (hS₂ : (S₂ : Set (Fin n → Bool)) = c₂.verts) (hdisj : Disjoint c₁.verts c₂.verts)
    (hpar : IsParallelNeighbor c₁ c₂) {u : Fin n → Bool} (hu : u ∈ S₁) :
    #(S₂.filter ((SimpleGraph.hypercubeGraph n).Adj u ·)) = 1 := by
  obtain ⟨r, b, hc₂r, hupd⟩ := hpar
  have hu_verts : u ∈ c₁.verts := hS₁ ▸ Finset.mem_coe.mpr hu
  have hw_verts : Function.update u r b ∈ c₂.verts := hupd u hu_verts
  have hurb : b ≠ u r := fun heq ↦ by
    have hu_eq : Function.update u r b = u := by subst heq; exact Function.update_eq_self r u
    exact Set.disjoint_left.mp hdisj hu_verts (hu_eq ▸ hw_verts)
  rw [Finset.card_eq_one]
  refine ⟨Function.update u r b, ?_⟩
  ext v; simp only [mem_filter, mem_singleton]
  refine ⟨fun ⟨hv, hadj⟩ ↦ ?_, fun h ↦ h ▸
    ⟨Finset.mem_coe.mp (hS₂.symm ▸ hw_verts), SimpleGraph.adj_hypercubeGraph_update u r hurb⟩⟩
  have hvr : v r = b := Subcube.mem_verts_iff.mp (hS₂ ▸ Finset.mem_coe.mpr hv) r b hc₂r
  obtain ⟨i, _, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
  have hir : i = r := by_contra fun hne_ir ↦ hurb (hvr.symm.trans (heq r (Ne.symm hne_ir)).symm)
  subst hir; ext j
  by_cases hji : j = i
  · subst hji; rw [Function.update_self, hvr]
  · rw [Function.update_of_ne hji, (heq j hji).symm]

/-- Every $k$-cubal `S` in $Q_n$ has cardinality `k`. -/
theorem IsCubal.card_eq {n k : ℕ} {S : Finset (Fin n → Bool)} (hS : IsCubal k S) :
    S.card = k := by
  classical
  obtain ⟨N, _, c, C, _, _, rfl, hdim, hdisj, hS_eq, _⟩ := hS
  let S_sub : Fin N → Finset (Fin n → Bool) := fun i ↦ (C i).verts.toFinset
  have hbi : S = Finset.univ.biUnion S_sub := by
    ext x; simpa [S_sub] using Set.ext_iff.mp hS_eq x
  have hpdisj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint S_sub :=
    fun i _ j _ hij ↦ Finset.disjoint_coe.mp (by simpa [S_sub] using hdisj hij)
  rw [hbi, Finset.card_biUnion hpdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hncard := (Subcube.isFiniteDim_of_finite (C i)).ncard_verts
  rwa [hdim i, ← Set.coe_toFinset (C i).verts, Set.ncard_coe_finset] at hncard

/-- If a $k$-cubal exists in $Q_n$, then `k ≤ 2 ^ n`. -/
theorem IsCubal.le_two_pow {n k : ℕ} {S : Finset (Fin n → Bool)} (hS : IsCubal k S) :
    k ≤ 2 ^ n := by
  rw [← hS.card_eq]; simpa using Finset.card_le_univ S

/-- Twice the cubal internal-edge sum is at most `n * k` whenever `StrictMono c`,
`k = ∑ i, 2 ^ c i`, and `k ≤ 2 ^ n`. -/
theorem two_mul_sum_cubal_le {n k N : ℕ} {c : Fin N → ℕ} (hc : StrictMono c)
    (hk : k = ∑ i : Fin N, 2 ^ c i) (hle : k ≤ 2 ^ n) :
    2 * ∑ i : Fin N, ((N - 1 - i.val) * 2 ^ c i + c i * 2 ^ (c i - 1)) ≤ n * k := by
  subst hk
  rw [← sum_range_popcount_eq_sum_strictMono hc]
  exact two_mul_sum_popcount_le_mul hle

private lemma card_internalEdgeFinset_of_isCubal {n k : ℕ} {S : Finset (Fin n → Bool)}
    (hS : IsCubal k S) :
    #((SimpleGraph.hypercubeGraph n).internalEdgeFinset S) =
      ∑ j ∈ Finset.range k, j.popcount := by
  classical
  obtain ⟨N, _, c, C, hc, _, rfl, hdim, hdisj, hS_eq, hpar⟩ := hS
  rw [sum_range_popcount_eq_sum_strictMono hc]
  let G := SimpleGraph.hypercubeGraph n
  let S_sub : Fin N → Finset (Fin n → Bool) := fun i ↦ (C i).verts.toFinset
  have hcoe : ∀ i, (S_sub i : Set (Fin n → Bool)) = (C i).verts := fun i ↦
    Set.coe_toFinset (C i).verts
  have hcard_i : ∀ i, (S_sub i).card = 2 ^ c i := fun i ↦ by
    have hncard := (Subcube.isFiniteDim_of_finite (C i)).ncard_verts
    rwa [hdim i, ← hcoe i, Set.ncard_coe_finset] at hncard
  have hpdisj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint S_sub :=
    fun i _ j _ hij ↦ Finset.disjoint_coe.mp (by simpa [S_sub] using hdisj hij)
  have hbi : S = Finset.univ.biUnion S_sub := by
    ext x; simpa [S_sub] using Set.ext_iff.mp hS_eq x
  let W : Fin N → Fin N → ℕ := fun i j ↦ ∑ u ∈ S_sub i, #((S_sub j).filter (G.Adj u ·))
  have htwo := (sum_card_filter_adj_eq_two_mul_internal G S).symm
  have hsum_S : ∑ u ∈ S, #(S.filter (G.Adj u ·)) = ∑ i : Fin N, ∑ j : Fin N, W i j := by
    rw [show ∑ u ∈ S, #(S.filter (G.Adj u ·)) =
        ∑ u ∈ univ.biUnion S_sub, #(S.filter (G.Adj u ·)) by rw [← hbi],
      Finset.sum_biUnion hpdisj]
    refine sum_congr rfl fun i _ ↦ ?_
    have hfib : ∀ u ∈ S_sub i, #(S.filter (G.Adj u ·)) =
        ∑ j : Fin N, #((S_sub j).filter (G.Adj u ·)) := fun u _ ↦ by
      rw [hbi, Finset.filter_biUnion, Finset.card_biUnion
        (fun j₁ hj₁ j₂ hj₂ hne ↦ (hpdisj hj₁ hj₂ hne).mono (filter_subset _ _) (filter_subset _ _))]
    rw [sum_congr rfl hfib, Finset.sum_comm]
  have hW_diag : ∀ i : Fin N, W i i = 2 * (c i * 2 ^ (c i - 1)) := fun i ↦ by
    dsimp only [W]
    rw [sum_congr rfl fun u hu ↦
      (card_filter_adj_subcube (C i) (S_sub i) (hcoe i) hu).trans (hdim i),
      sum_const, hcard_i i, smul_eq_mul]
    rcases c i with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
  have hW_lt : ∀ {i j : Fin N}, i < j → W i j = 2 ^ c i := fun {i j} hij ↦ by
    dsimp only [W]
    rw [sum_congr rfl fun u hu ↦
      card_filter_adj_parallelNeighbor (hcoe i) (hcoe j) (hdisj hij.ne) (hpar i j hij) hu,
      sum_const, hcard_i i, smul_eq_mul, mul_one]
  have hW_symm : ∀ i j : Fin N, W j i = W i j := fun i j ↦ sum_card_filter_adj_comm G _ _
  have hlt_sum : (∑ i : Fin N, ∑ j ∈ univ.filter (i < ·), W i j) =
      ∑ i : Fin N, (N - 1 - i.val) * 2 ^ c i := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_congr rfl fun j hj ↦ hW_lt (mem_filter.mp hj).2, sum_const, smul_eq_mul]
    have hIoi : univ.filter (fun j : Fin N ↦ i < j) = Finset.Ioi i := by ext j; simp
    rw [hIoi, Fin.card_Ioi]
  have hgt_sum : (∑ i : Fin N, ∑ j ∈ univ.filter (· < i), W i j) =
      ∑ j : Fin N, (N - 1 - j.val) * 2 ^ c j := by
    calc
      (∑ i : Fin N, ∑ j ∈ univ.filter (· < i), W i j)
          = ∑ i : Fin N, ∑ j : Fin N, if j < i then W i j else 0 := by simp [sum_filter]
      _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then W j i else 0 := by
            rw [Finset.sum_comm]
            exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by rw [hW_symm j i]
      _ = ∑ j : Fin N, ∑ i ∈ univ.filter (j < ·), W j i := by simp [sum_filter]
      _ = ∑ j : Fin N, (N - 1 - j.val) * 2 ^ c j := hlt_sum
  have hsplit_inner : ∀ i : Fin N, (∑ j : Fin N, W i j) =
      W i i + (∑ j ∈ univ.filter (i < ·), W i j) + (∑ j ∈ univ.filter (· < i), W i j) := fun i ↦ by
    have hpart : (univ : Finset (Fin N)) =
        ({i} ∪ univ.filter (i < ·)) ∪ univ.filter (· < i) := by
      ext j; simp only [mem_univ, mem_union, mem_singleton, mem_filter, true_and]
      exact ⟨fun _ ↦ (lt_trichotomy i j).elim (Or.inl ∘ Or.inr)
        fun h ↦ h.elim (fun heq ↦ Or.inl (Or.inl heq.symm)) Or.inr, fun _ ↦ trivial⟩
    have hd1 : Disjoint ({i} : Finset (Fin N)) (univ.filter (i < ·)) := by simp
    have hd2 : Disjoint (({i} : Finset (Fin N)) ∪ univ.filter (i < ·)) (univ.filter (· < i)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [mem_filter] at hj2
      rcases mem_union.mp hj1 with hj1 | hj1
      · rw [mem_singleton] at hj1; exact absurd hj2.2 (hj1 ▸ lt_irrefl i)
      · exact lt_asymm (mem_filter.mp hj1).2 hj2.2
    conv_lhs => rw [hpart]
    rw [sum_union hd2, sum_union hd1, sum_singleton]
  rw [hsum_S, sum_congr rfl fun i _ ↦ hsplit_inner i, sum_add_distrib, sum_add_distrib,
    sum_congr rfl fun i _ ↦ hW_diag i, hlt_sum, hgt_sum] at htwo
  have hrhs : (∑ x : Fin N, 2 * (c x * 2 ^ (c x - 1))) +
        (∑ i : Fin N, (N - 1 - i.val) * 2 ^ c i) +
        (∑ j : Fin N, (N - 1 - j.val) * 2 ^ c j) =
      2 * ∑ i : Fin N, ((N - 1 - i.val) * 2 ^ c i + c i * 2 ^ (c i - 1)) := by
    rw [Finset.mul_sum]
    simp only [sum_add_distrib, two_mul]
    ring
  rw [hrhs] at htwo
  dsimp only [G] at htwo
  omega

/-- Every $k$-cubal `S` in $Q_n$ attains the minimum edge boundary `minHypercubeTheta n k`. -/
theorem IsCubal.hypercubeTheta_eq_minHypercubeTheta {n k : ℕ} {S : Finset (Fin n → Bool)}
    (hS : IsCubal k S) :
    hypercubeTheta n S = minHypercubeTheta n k := by
  have hk := hS.le_two_pow
  have h := two_mul_card_internalEdgeFinset_add_hypercubeTheta n S
  rw [card_internalEdgeFinset_of_isCubal hS, hS.card_eq] at h
  rw [minHypercubeTheta_eq_sub_two_mul_sum_popcount hk]
  omega

/-- Exact edge-boundary formula for a $k$-cubal `S` in $Q_n$ with binary expansion
`k = ∑ i : Fin N, 2 ^ c i` (`StrictMono c`). -/
theorem IsCubal.hypercubeTheta_eq {n k N : ℕ} {S : Finset (Fin n → Bool)} (hS : IsCubal k S)
    {c : Fin N → ℕ} (hc : StrictMono c) (hk : k = ∑ i : Fin N, 2 ^ c i) :
    hypercubeTheta n S = minHypercubeTheta n k ∧
      hypercubeTheta n S =
        n * k - 2 * ∑ i : Fin N, ((N - 1 - i.val) * 2 ^ c i + c i * 2 ^ (c i - 1)) := by
  refine ⟨hS.hypercubeTheta_eq_minHypercubeTheta, ?_⟩
  rw [hS.hypercubeTheta_eq_minHypercubeTheta,
    minHypercubeTheta_eq_sub_two_mul_sum_popcount hS.le_two_pow]
  conv_rhs => rw [hk, ← sum_range_popcount_eq_sum_strictMono hc, ← hk]

/-- Standalone counterexample for $n = 2, k = 3$ ($c_0 = 0 < c_1 = 1$): no disjoint $0$-subcube
`C 0` and $1$-subcube `C 1` in $Q_2$ satisfy `IsParallelNeighbor (C 1) (C 0)` or have `(C 1).verts`
contained in the neighborhood of `(C 0).verts`. -/
theorem not_exists_cubal_reversed_two_three :
    (¬ ∃ C : Fin 2 → Subcube (Fin 2),
      (C 0).dim = 0 ∧ (C 1).dim = 1 ∧ Disjoint (C 0).verts (C 1).verts ∧
        IsParallelNeighbor (C 1) (C 0)) ∧
    (¬ ∃ C : Fin 2 → Subcube (Fin 2),
      (C 0).dim = 0 ∧ (C 1).dim = 1 ∧ Disjoint (C 0).verts (C 1).verts ∧
        (C 1).verts ⊆ {y | ∃ x ∈ (C 0).verts, (SimpleGraph.hypercubeGraph 2).Adj x y}) := by
  have hno_sub : ¬ ∃ C : Fin 2 → Subcube (Fin 2),
      (C 0).dim = 0 ∧ (C 1).dim = 1 ∧ Disjoint (C 0).verts (C 1).verts ∧
        (C 1).verts ⊆ {y | ∃ x ∈ (C 0).verts, (SimpleGraph.hypercubeGraph 2).Adj x y} := by
    rintro ⟨C, hdim0, hdim1, _, hsub⟩
    have hncard0 := (Subcube.isFiniteDim_of_finite (C 0)).ncard_verts
    rw [hdim0, pow_zero] at hncard0
    obtain ⟨x₀, hverts0⟩ := Set.ncard_eq_one.mp hncard0
    let u := (C 1).lowerVertex
    let v := (C 1).upperVertex
    obtain ⟨x₁, hx₁, hadj_u⟩ := hsub (Subcube.lowerVertex_mem_verts (C 1))
    obtain ⟨x₂, hx₂, hadj_v⟩ := hsub (Subcube.upperVertex_mem_verts (C 1))
    rw [hverts0, Set.mem_singleton_iff] at hx₁ hx₂
    rw [hx₁] at hadj_u; rw [hx₂] at hadj_v
    have hadj_uv : (SimpleGraph.hypercubeGraph 2).Adj u v := by
      have hcard : (Subcube.isFiniteDim_of_finite (C 1)).freeFinset.card = 1 := by
        rw [(Subcube.isFiniteDim_of_finite (C 1)).card_freeFinset, hdim1]
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
      have hr_none : C 1 r = none :=
        (Subcube.mem_freeFinset_iff (Subcube.isFiniteDim_of_finite (C 1))).mp (by simp [hr])
      refine SimpleGraph.hypercubeGraph_adj_iff_existsUnique.mpr ⟨r, ?_, fun i hi ↦ ?_⟩
      · simp [u, v, Subcube.lowerVertex_apply, Subcube.upperVertex_apply, hr_none]
      · by_contra hir
        have hnot : i ∉ (Subcube.isFiniteDim_of_finite (C 1)).freeFinset := by simp [hr, hir]
        cases hci : C 1 i with
        | none =>
          exact hnot
            ((Subcube.mem_freeFinset_iff (Subcube.isFiniteDim_of_finite (C 1))).mpr hci)
        | some b =>
          exact hi (by simp [u, v, Subcube.lowerVertex_apply, Subcube.upperVertex_apply, hci])
    obtain ⟨col⟩ := SimpleGraph.isBipartite_hypercubeGraph 2
    have h1 : (col x₀).1 ≠ (col u).1 := Fin.val_ne_of_ne (col.valid hadj_u)
    have h2 : (col x₀).1 ≠ (col v).1 := Fin.val_ne_of_ne (col.valid hadj_v)
    have h3 : (col u).1 ≠ (col v).1 := Fin.val_ne_of_ne (col.valid hadj_uv)
    have := (col x₀).2; have := (col u).2; have := (col v).2
    omega
  refine ⟨fun ⟨C, hd0, hd1, hdisj, r, b, _, hupd⟩ ↦ hno_sub ⟨C, hd0, hd1, hdisj, ?_⟩, hno_sub⟩
  intro y hy
  have hx_mem : Function.update y r b ∈ (C 0).verts := hupd y hy
  have hne : b ≠ y r := fun heq ↦ by
    have hy_eq : Function.update y r b = y := by subst heq; exact Function.update_eq_self r y
    rw [hy_eq] at hx_mem
    exact Set.disjoint_left.mp hdisj hx_mem hy
  exact ⟨Function.update y r b, hx_mem, (SimpleGraph.adj_hypercubeGraph_update y r hne).symm⟩

/-- Closed-form formula for `minHypercubeTheta n k` along `k = ∑ i : Fin N, 2 ^ c i`
(`StrictMono c`, `k ≤ 2 ^ n`). -/
theorem minHypercubeTheta_eq_of_strictMono {n k N : ℕ} {c : Fin N → ℕ} (hc : StrictMono c)
    (hk : k = ∑ i : Fin N, 2 ^ c i) (hle : k ≤ 2 ^ n) :
    minHypercubeTheta n k =
      n * k - 2 * ∑ i : Fin N, ((N - 1 - i.val) * 2 ^ c i + c i * 2 ^ (c i - 1)) := by
  rw [minHypercubeTheta_eq_sub_two_mul_sum_popcount hle]
  conv_rhs => rw [hk, ← sum_range_popcount_eq_sum_strictMono hc, ← hk]

/-! ### 3. Coordinate Slices, Half-Planes $\mathscr{H}_n$, $\mathrm{Type}(S)$, and
$\theta(n, k, t)$ -/

private lemma insertNth_inj {m : ℕ} (i : Fin (m + 1)) (b : Bool) :
    Function.Injective (i.insertNth (α := fun _ ↦ Bool) b) :=
  fun _ _ h ↦ funext fun q ↦ by simpa using congrFun h (i.succAbove q)

/-- Coordinate-slice preimage $g_{m+1, i, b}^{-1}(S)$ inserting bit `b` at `i : Fin (m + 1)`. -/
def coordSlicePreimage {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (S : Finset (Fin (m + 1) → Bool)) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun x ↦ i.insertNth b x ∈ S)

/-- Definitional expansion of `Papers.arxiv_2108_08177.coordSlicePreimage`. -/
theorem coordSlicePreimage_def {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (S : Finset (Fin (m + 1) → Bool)) :
    coordSlicePreimage i b S = Finset.univ.filter (fun x ↦ i.insertNth b x ∈ S) := by rfl

@[simp, grind =]
theorem mem_coordSlicePreimage_iff {m : ℕ} {i : Fin (m + 1)} {b : Bool}
    {S : Finset (Fin (m + 1) → Bool)} {x : Fin m → Bool} :
    x ∈ coordSlicePreimage i b S ↔ i.insertNth b x ∈ S := by
  simp [coordSlicePreimage_def]

/-- Cardinality of `coordSlicePreimage i b S` equals `(S ∩ Subcube.hypercubeSlice i b).card`. -/
theorem card_coordSlicePreimage_eq_card_inter_hypercubeSlice {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (S : Finset (Fin (m + 1) → Bool)) :
    (coordSlicePreimage i b S).card = (S ∩ Subcube.hypercubeSlice i b).card := by
  refine Finset.card_bij (fun x _ ↦ i.insertNth b x)
    (fun x hx ↦ mem_inter.mpr ⟨mem_coordSlicePreimage_iff.mp hx, by simp⟩)
    (fun _ _ _ _ h ↦ insertNth_inj i b h) ?_
  intro y hy
  obtain ⟨hyS, hyb⟩ := mem_inter.mp hy
  rw [Subcube.mem_hypercubeSlice_iff] at hyb
  have hrec : i.insertNth b (fun j ↦ y (i.succAbove j)) = y := by
    ext q; rcases Fin.eq_self_or_eq_succAbove i q with rfl | ⟨j, rfl⟩ <;> simp [hyb]
  exact ⟨fun j ↦ y (i.succAbove j), mem_coordSlicePreimage_iff.mpr (by rwa [hrec]), hrec⟩

/-- Every subset `S` of $Q_{m + 1}$ splits in cardinality across its `false` and `true` slices. -/
theorem card_coordSlicePreimage_false_add_true {m : ℕ} (i : Fin (m + 1))
    (S : Finset (Fin (m + 1) → Bool)) :
    (coordSlicePreimage i false S).card + (coordSlicePreimage i true S).card = S.card := by
  rw [card_coordSlicePreimage_eq_card_inter_hypercubeSlice,
    card_coordSlicePreimage_eq_card_inter_hypercubeSlice, ← card_union_of_disjoint]
  · congr 1; ext x; cases hx : x i <;> simp [hx]
  · rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [mem_inter, Subcube.mem_hypercubeSlice_iff] at hx0 hx1
    exact Bool.false_ne_true (hx0.2.symm.trans hx1.2)

/-- The family $\mathscr{H}_n$ of all $2n$ coordinate half-planes `Subcube.hypercubeSlice i b`. -/
noncomputable def halfPlanes (n : ℕ) : Finset (Finset (Fin n → Bool)) :=
  (Finset.univ : Finset (Fin n × Bool)).image (fun p ↦ Subcube.hypercubeSlice p.1 p.2)

/-- Definitional expansion of `Papers.arxiv_2108_08177.halfPlanes`. -/
theorem halfPlanes_def (n : ℕ) :
    halfPlanes n =
      (Finset.univ : Finset (Fin n × Bool)).image
        (fun p ↦ Subcube.hypercubeSlice p.1 p.2) := by rfl

@[simp, grind =]
theorem mem_halfPlanes_iff {n : ℕ} {H : Finset (Fin n → Bool)} :
    H ∈ halfPlanes n ↔ ∃ (i : Fin n) (b : Bool), Subcube.hypercubeSlice i b = H := by
  simp [halfPlanes_def, Prod.exists]

/-- For `1 ≤ n`, the family `halfPlanes n` of coordinate half-planes is nonempty. -/
theorem halfPlanes_nonempty {n : ℕ} (hn : 1 ≤ n) : (halfPlanes n).Nonempty :=
  ⟨Subcube.hypercubeSlice ⟨0, hn⟩ false, mem_halfPlanes_iff.mpr ⟨⟨0, hn⟩, false, rfl⟩⟩

/-- Complement of a coordinate half-plane `Subcube.hypercubeSlice i b` is
`Subcube.hypercubeSlice i (!b)`. -/
@[simp]
theorem hypercubeSlice_compl {n : ℕ} (i : Fin n) (b : Bool) :
    (Subcube.hypercubeSlice i b)ᶜ = Subcube.hypercubeSlice i (!b) := by
  ext x; simp only [mem_compl, Subcube.mem_hypercubeSlice_iff]; cases x i <;> cases b <;> simp

/-- The family `halfPlanes n` of coordinate half-planes is closed under complementation. -/
theorem compl_mem_halfPlanes {n : ℕ} {H : Finset (Fin n → Bool)} (hH : H ∈ halfPlanes n) :
    Hᶜ ∈ halfPlanes n := by
  obtain ⟨i, b, rfl⟩ := mem_halfPlanes_iff.mp hH
  rw [hypercubeSlice_compl]
  exact mem_halfPlanes_iff.mpr ⟨i, !b, rfl⟩

/-- Every coordinate half-plane `Subcube.hypercubeSlice i b` in $Q_n$ has cardinality
`2 ^ (n - 1)`. -/
theorem card_hypercubeSlice {n : ℕ} (i : Fin n) (b : Bool) :
    (Subcube.hypercubeSlice i b).card = 2 ^ (n - 1) := by
  have hn : 1 ≤ n := by have := i.2; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have huniv : Subcube.hypercubeSlice i b = Finset.univ ∩ Subcube.hypercubeSlice i b := by simp
  rw [huniv, ← card_coordSlicePreimage_eq_card_inter_hypercubeSlice]
  have hall : coordSlicePreimage i b Finset.univ = Finset.univ := by ext x; simp
  rw [hall]; simp

/-- Every coordinate half-plane `H ∈ halfPlanes n` in $Q_n$ has cardinality `2 ^ (n - 1)`. -/
theorem card_of_mem_halfPlanes {n : ℕ} {H : Finset (Fin n → Bool)} (hH : H ∈ halfPlanes n) :
    H.card = 2 ^ (n - 1) := by
  obtain ⟨i, b, rfl⟩ := mem_halfPlanes_iff.mp hH; exact card_hypercubeSlice i b

/-- Guu's half-plane type index $\mathrm{Type}(S) = \min_{H \in \mathscr{H}_n} |S \cap H|$. -/
noncomputable def hypercubeType {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ :=
  sInf ((fun H : Finset (Fin n → Bool) ↦ (S ∩ H).card) '' (halfPlanes n : Set _))

/-- Definitional expansion of `Papers.arxiv_2108_08177.hypercubeType`. -/
theorem hypercubeType_def {n : ℕ} (S : Finset (Fin n → Bool)) :
    hypercubeType S =
      sInf ((fun H : Finset (Fin n → Bool) ↦ (S ∩ H).card) '' (halfPlanes n : Set _)) := by rfl

/-- For every half-plane `H ∈ halfPlanes n`, `hypercubeType S ≤ (S ∩ H).card`. -/
theorem hypercubeType_le_card_inter {n : ℕ} {S H : Finset (Fin n → Bool)}
    (hH : H ∈ halfPlanes n) : hypercubeType S ≤ (S ∩ H).card :=
  Nat.sInf_le ⟨H, hH, rfl⟩

/-- Attainment of `hypercubeType S` on `halfPlanes n` when `1 ≤ n`. -/
theorem exists_mem_halfPlanes_card_inter_eq {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) :
    ∃ H ∈ halfPlanes n, (S ∩ H).card = hypercubeType S := by
  obtain ⟨H₀, hH₀⟩ := halfPlanes_nonempty hn
  obtain ⟨H, hH, hcard⟩ := Nat.sInf_mem
    (s := (fun H : Finset (Fin n → Bool) ↦ (S ∩ H).card) '' (halfPlanes n : Set _))
    ⟨_, ⟨H₀, hH₀, rfl⟩⟩
  exact ⟨H, hH, hcard⟩

/-- Upper bound `2 * hypercubeType S ≤ S.card` for `1 ≤ n`. -/
theorem two_mul_hypercubeType_le_card {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) :
    2 * hypercubeType S ≤ S.card := by
  let i : Fin n := ⟨0, hn⟩
  have h0 := hypercubeType_le_card_inter (S := S) (mem_halfPlanes_iff.mpr ⟨i, false, rfl⟩)
  have h1 := hypercubeType_le_card_inter (S := S) (mem_halfPlanes_iff.mpr ⟨i, true, rfl⟩)
  have hsum : (S ∩ Subcube.hypercubeSlice i false).card +
      (S ∩ Subcube.hypercubeSlice i true).card = S.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext x; cases hx : x i <;> simp [hx]
    · rw [Finset.disjoint_left]
      intro x hx0 hx1
      rw [mem_inter, Subcube.mem_hypercubeSlice_iff] at hx0 hx1
      exact Bool.false_ne_true (hx0.2.symm.trans hx1.2)
  omega

@[simp]
theorem hypercubeType_empty {n : ℕ} (hn : 1 ≤ n) :
    hypercubeType (∅ : Finset (Fin n → Bool)) = 0 := by
  have h := two_mul_hypercubeType_le_card hn ∅
  rw [card_empty] at h
  omega

/-- Type-constrained minimum edge boundary $\theta(n, k, t)$ over all $k$-element subsets `S` of
$Q_n$ with `hypercubeType S = t`. -/
noncomputable def minHypercubeThetaOfType (n k t : ℕ) : ℕ :=
  sInf (hypercubeTheta n '' {S : Finset (Fin n → Bool) | S.card = k ∧ hypercubeType S = t})

/-- Definitional expansion of `Papers.arxiv_2108_08177.minHypercubeThetaOfType`. -/
theorem minHypercubeThetaOfType_def (n k t : ℕ) :
    minHypercubeThetaOfType n k t =
      sInf (hypercubeTheta n ''
        {S : Finset (Fin n → Bool) | S.card = k ∧ hypercubeType S = t}) := by rfl

/-- Every subset `S` with `S.card = k` and `hypercubeType S = t` has edge boundary at least
`minHypercubeThetaOfType n k t`. -/
theorem minHypercubeThetaOfType_le {n k t : ℕ} {S : Finset (Fin n → Bool)}
    (hk : S.card = k) (ht : hypercubeType S = t) :
    minHypercubeThetaOfType n k t ≤ hypercubeTheta n S :=
  Nat.sInf_le ⟨S, ⟨hk, ht⟩, rfl⟩

/-- Nonemptiness of `{S | S.card = k ∧ hypercubeType S = t}` when `1 ≤ n`, `2 * t ≤ k`, and
`k ≤ 2 ^ (n - 1)`. -/
theorem exists_card_eq_and_hypercubeType_eq {n k t : ℕ} (hn : 1 ≤ n) (ht : 2 * t ≤ k)
    (hk : k ≤ 2 ^ (n - 1)) :
    ∃ S : Finset (Fin n → Bool), S.card = k ∧ hypercubeType S = t := by
  let i₀ : Fin n := ⟨0, hn⟩
  let H₀ := Subcube.hypercubeSlice i₀ false
  let H₁ := Subcube.hypercubeSlice i₀ true
  have hH₀_card : H₀.card = 2 ^ (n - 1) := card_hypercubeSlice i₀ false
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (s := H₀) (n := t) (by omega)
  let antipode : (Fin n → Bool) → (Fin n → Bool) := fun x j ↦ !x j
  have hant_inj : Function.Injective antipode := fun _ _ h ↦
    funext fun j ↦ Bool.not_inj (congrFun h j)
  let A_bar := A.image antipode
  have hAbar_card : A_bar.card = t := (Finset.card_image_of_injective A hant_inj).trans hA_card
  have hAbar_sub : A_bar ⊆ H₁ := fun y hy ↦ by
    obtain ⟨x, hxA, rfl⟩ := mem_image.mp hy
    have hxi₀ : x i₀ = false := Subcube.mem_hypercubeSlice_iff.mp (hA_sub hxA)
    simp [H₁, antipode, hxi₀]
  have hsdiff_card : (H₀ \ A).card = 2 ^ (n - 1) - t := by
    have hs := Finset.card_sdiff_add_card_inter H₀ A
    rw [Finset.inter_eq_right.mpr hA_sub, hH₀_card, hA_card] at hs; omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq
    (s := H₀ \ A) (n := k - 2 * t) (by omega)
  let S := (A ∪ A_bar) ∪ B
  have hdisj_H : Disjoint H₀ H₁ := Finset.disjoint_left.mpr fun x hx0 hx1 ↦
    Bool.false_ne_true ((Subcube.mem_hypercubeSlice_iff.mp hx0).symm.trans
      (Subcube.mem_hypercubeSlice_iff.mp hx1))
  have hB_H₀ : B ⊆ H₀ := hB_sub.trans sdiff_subset
  have hdisj_AB : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ hxA hxB ↦ (mem_sdiff.mp (hB_sub hxB)).2 hxA
  have hScard : S.card = k := by
    rw [card_union_of_disjoint
        (disjoint_union_left.mpr ⟨hdisj_AB, hdisj_H.symm.mono hAbar_sub hB_H₀⟩),
      card_union_of_disjoint (hdisj_H.mono hA_sub hAbar_sub), hA_card, hAbar_card, hB_card]
    omega
  have hSH₁ : S ∩ H₁ = A_bar := by
    ext x; simp only [S, mem_inter, mem_union]
    refine ⟨?_, fun hx ↦ ⟨Or.inl (Or.inr hx), hAbar_sub hx⟩⟩
    rintro ⟨(hxA | hxAbar) | hxB, hxH₁⟩
    · exact (Finset.disjoint_left.mp hdisj_H (hA_sub hxA) hxH₁).elim
    · exact hxAbar
    · exact (Finset.disjoint_left.mp hdisj_H (hB_H₀ hxB) hxH₁).elim
  have htype_le : hypercubeType S ≤ t := by
    have h := hypercubeType_le_card_inter (S := S) (mem_halfPlanes_iff.mpr ⟨i₀, true, rfl⟩)
    rwa [show Subcube.hypercubeSlice i₀ true = H₁ from rfl, hSH₁, hAbar_card] at h
  have htype_ge : t ≤ hypercubeType S := by
    obtain ⟨H, hH, hH_eq⟩ := exists_mem_halfPlanes_card_inter_eq hn S
    rw [← hH_eq]; obtain ⟨i, b, rfl⟩ := mem_halfPlanes_iff.mp hH
    rw [← hA_card]
    refine Finset.card_le_card_of_injOn (fun x ↦ if x i = b then x else antipode x) ?_ ?_
    · intro x hxA; simp only [mem_coe] at hxA ⊢
      split_ifs with hxb
      · exact mem_inter.mpr ⟨mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hxA))),
          Subcube.mem_hypercubeSlice_iff.mpr hxb⟩
      · have hnotb : antipode x i = b := by
          dsimp only [antipode]; cases hxi : x i <;> cases b <;> simp_all
        exact mem_inter.mpr
          ⟨mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image_of_mem antipode hxA)))),
            Subcube.mem_hypercubeSlice_iff.mpr hnotb⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁0 : x₁ i₀ = false := Subcube.mem_hypercubeSlice_iff.mp (hA_sub hx₁)
      have hx₂0 : x₂ i₀ = false := Subcube.mem_hypercubeSlice_iff.mp (hA_sub hx₂)
      dsimp only at heq
      split_ifs at heq with h1 h2
      · exact heq
      · have h := congrFun heq i₀; simp [antipode, hx₁0, hx₂0] at h
      · have h := congrFun heq i₀; simp [antipode, hx₁0, hx₂0] at h
      · exact hant_inj heq
  exact ⟨S, hScard, le_antisymm htype_le htype_ge⟩

/-- Attainment of `minHypercubeThetaOfType n k t` when `1 ≤ n`, `2 * t ≤ k`, and
`k ≤ 2 ^ (n - 1)`. -/
theorem exists_minHypercubeThetaOfType_eq {n k t : ℕ} (hn : 1 ≤ n) (ht : 2 * t ≤ k)
    (hk : k ≤ 2 ^ (n - 1)) :
    ∃ S : Finset (Fin n → Bool),
      S.card = k ∧ hypercubeType S = t ∧ hypercubeTheta n S = minHypercubeThetaOfType n k t := by
  obtain ⟨S₀, hS₀k, hS₀t⟩ := exists_card_eq_and_hypercubeType_eq hn ht hk
  obtain ⟨S, ⟨hSk, hSt⟩, htheta⟩ := Nat.sInf_mem
    (s := hypercubeTheta n '' {S : Finset (Fin n → Bool) | S.card = k ∧ hypercubeType S = t})
    ⟨_, ⟨S₀, ⟨hS₀k, hS₀t⟩, rfl⟩⟩
  exact ⟨S, hSk, hSt, htheta⟩

/-! ### 4. Coordinate-Cut Decompositions, Type Lower Bounds, and Slice-Type Lemmas -/

private lemma adj_insertNth_false_true {m : ℕ} (i : Fin (m + 1)) (x : Fin m → Bool) :
    (SimpleGraph.hypercubeGraph (m + 1)).Adj (i.insertNth false x) (i.insertNth true x) :=
  ⟨i, by simp, fun j hj ↦ by
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨_, rfl⟩
    · exact (hj rfl).elim
    · simp⟩

private lemma exists_insertNth_of_adj {m : ℕ} {u v : Fin (m + 1) → Bool} {i : Fin (m + 1)}
    (hne : u i ≠ v i) (heq : ∀ j, j ≠ i → u j = v j) :
    ∃ x : Fin m → Bool, s(u, v) = s(i.insertNth false x, i.insertNth true x) := by
  let x : Fin m → Bool := fun q ↦ u (i.succAbove q)
  refine ⟨x, ?_⟩
  cases hui : u i <;> cases hvi : v i
  · exact absurd (hui.trans hvi.symm) hne
  · congr 1
    · ext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨q, rfl⟩ <;> simp [x, hui]
    · ext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨q, rfl⟩
      · simp [hvi]
      · simp [x, (heq (i.succAbove q) (Fin.succAbove_ne i q)).symm]
  · rw [Sym2.eq_swap]; congr 1
    · ext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨q, rfl⟩
      · simp [hvi]
      · simp [x, (heq (i.succAbove q) (Fin.succAbove_ne i q)).symm]
    · ext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨q, rfl⟩ <;> simp [x, hui]
  · exact absurd (hui.trans hvi.symm) hne

private lemma card_edgeBoundaryFinset_coord {m : ℕ} (S : Finset (Fin (m + 1) → Bool))
    (i : Fin (m + 1)) :
    #(((SimpleGraph.hypercubeGraph (m + 1)).cutEdgeFinset S).filter
        (fun e ↦ ∃ x : Fin m → Bool, e = s(i.insertNth false x, i.insertNth true x))) =
      (symmDiff (coordSlicePreimage i false S) (coordSlicePreimage i true S)).card := by
  refine (Finset.card_bij (fun (x : Fin m → Bool) _ ↦ s(i.insertNth false x, i.insertNth true x))
    ?_ ?_ ?_).symm
  · intro x hx
    refine mem_filter.mpr
      ⟨(SimpleGraph.mk_mem_edgeBoundaryFinset (SimpleGraph.hypercubeGraph (m + 1))).mpr
        ⟨adj_insertNth_false_true i x, ?_⟩, ⟨x, rfl⟩⟩
    rw [mem_symmDiff, mem_coordSlicePreimage_iff, mem_coordSlicePreimage_iff] at hx
    tauto
  · intro _ _ _ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact insertNth_inj i false h1
    · have hi := congrFun h1 i; simp at hi
  · intro e he
    obtain ⟨he_bd, x, rfl⟩ := mem_filter.mp he
    obtain ⟨-, hmem⟩ :=
      (SimpleGraph.mk_mem_edgeBoundaryFinset (SimpleGraph.hypercubeGraph (m + 1))).mp he_bd
    refine ⟨x, ?_, rfl⟩
    rw [mem_symmDiff, mem_coordSlicePreimage_iff, mem_coordSlicePreimage_iff]
    tauto

private lemma card_edgeBoundaryFinset_slice {m : ℕ} (S : Finset (Fin (m + 1) → Bool))
    (i : Fin (m + 1)) (b : Bool) :
    #(((SimpleGraph.hypercubeGraph (m + 1)).cutEdgeFinset S).filter
        (fun e ↦ ∀ w ∈ e, w i = b)) =
      hypercubeTheta m (coordSlicePreimage i b S) := by
  rw [hypercubeTheta_def]
  refine (Finset.card_bij (fun e _ ↦ e.map (i.insertNth b)) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective (insertNth_inj i b) h) ?_).symm
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨⟨q, hne, heq⟩, hbd⟩ :=
      (SimpleGraph.mk_mem_edgeBoundaryFinset (SimpleGraph.hypercubeGraph m)).mp he
    have hadj' :
        (SimpleGraph.hypercubeGraph (m + 1)).Adj (i.insertNth b u) (i.insertNth b v) :=
      ⟨i.succAbove q, by simpa using hne, fun j hj ↦ by
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨r, rfl⟩
        · simp
        · simp [heq r fun h ↦ hj (congrArg i.succAbove h)]⟩
    refine mem_filter.mpr
      ⟨(SimpleGraph.mk_mem_edgeBoundaryFinset (SimpleGraph.hypercubeGraph (m + 1))).mpr
        ⟨hadj', by simpa [mem_coordSlicePreimage_iff] using hbd⟩,
      fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
  · intro e he
    obtain ⟨he_bd, hall⟩ := mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
    have hui : u i = b := hall u (Sym2.mem_mk_left u v)
    have hvi : v i = b := hall v (Sym2.mem_mk_right u v)
    let u' : Fin m → Bool := fun q ↦ u (i.succAbove q)
    let v' : Fin m → Bool := fun q ↦ v (i.succAbove q)
    have hu_eq : i.insertNth b u' = u := by
      ext j; rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨_, rfl⟩ <;> simp [u', hui]
    have hv_eq : i.insertNth b v' = v := by
      ext j; rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨_, rfl⟩ <;> simp [v', hvi]
    obtain ⟨⟨j, hne, heq⟩, hbd⟩ :=
      (SimpleGraph.mk_mem_edgeBoundaryFinset (SimpleGraph.hypercubeGraph (m + 1))).mp he_bd
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨q, rfl⟩
    · exact absurd (hui.trans hvi.symm) hne
    · refine ⟨s(u', v'),
        (SimpleGraph.mk_mem_edgeBoundaryFinset (SimpleGraph.hypercubeGraph m)).mpr
          ⟨⟨q, hne, fun r hr ↦ heq (i.succAbove r) (i.succAbove_right_injective.ne hr)⟩,
            by simpa [mem_coordSlicePreimage_iff, hu_eq, hv_eq] using hbd⟩,
        by simp [hu_eq, hv_eq]⟩

/-- Multi-cut symmetric-difference formula for `hypercubeTheta (m + 1) S` across all coordinates. -/
theorem hypercubeTheta_eq_sum_card_symmDiff {m : ℕ} (S : Finset (Fin (m + 1) → Bool)) :
    hypercubeTheta (m + 1) S =
      ∑ i : Fin (m + 1),
        (symmDiff (coordSlicePreimage i false S) (coordSlicePreimage i true S)).card := by
  let Θ := (SimpleGraph.hypercubeGraph (m + 1)).cutEdgeFinset S
  let E : Fin (m + 1) → Finset (Sym2 (Fin (m + 1) → Bool)) := fun i ↦
    Θ.filter (fun e ↦ ∃ x : Fin m → Bool, e = s(i.insertNth false x, i.insertNth true x))
  have hunion : Θ = Finset.univ.biUnion E := by
    ext e; simp only [E, mem_biUnion, mem_univ, true_and, mem_filter]
    refine ⟨fun he ↦ ?_, fun ⟨_, he, _⟩ ↦ he⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨⟨i, hne, heq⟩, -⟩ :=
      (SimpleGraph.mk_mem_edgeBoundaryFinset (SimpleGraph.hypercubeGraph (m + 1))).mp he
    exact ⟨i, he, exists_insertNth_of_adj hne heq⟩
  have hpdisj :
      (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint E := by
    intro i₁ _ i₂ _ hne
    change Disjoint (E i₁) (E i₂)
    rw [Finset.disjoint_left]; rintro e he₁ he₂
    obtain ⟨-, x₁, rfl⟩ := mem_filter.mp he₁
    obtain ⟨-, x₂, heq⟩ := mem_filter.mp he₂
    rcases Fin.eq_self_or_eq_succAbove i₁ i₂ with rfl | ⟨q, rfl⟩
    · exact hne rfl
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a := congrFun h1 (i₁.succAbove q); have b := congrFun h2 (i₁.succAbove q)
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at a b
        exact Bool.false_ne_true (a.symm.trans b)
      · have a := congrFun h1 (i₁.succAbove q); have b := congrFun h2 (i₁.succAbove q)
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at a b
        exact Bool.false_ne_true (b.symm.trans a)
  rw [hypercubeTheta_def,
    show (SimpleGraph.hypercubeGraph (m + 1)).cutEdgeFinset S = Θ from rfl,
    hunion, Finset.card_biUnion hpdisj]
  exact sum_congr rfl fun i _ ↦ card_edgeBoundaryFinset_coord S i

/-- Single-coordinate cut decomposition of `hypercubeTheta (m + 1) S` along `i : Fin (m + 1)`. -/
theorem hypercubeTheta_eq_add_card_symmDiff {m : ℕ} (S : Finset (Fin (m + 1) → Bool))
    (i : Fin (m + 1)) :
    hypercubeTheta (m + 1) S =
      hypercubeTheta m (coordSlicePreimage i false S) +
        hypercubeTheta m (coordSlicePreimage i true S) +
        (symmDiff (coordSlicePreimage i false S) (coordSlicePreimage i true S)).card := by
  let Θ := (SimpleGraph.hypercubeGraph (m + 1)).cutEdgeFinset S
  let E₀ := Θ.filter (fun e ↦ ∀ w ∈ e, w i = false)
  let E₁ := Θ.filter (fun e ↦ ∀ w ∈ e, w i = true)
  let E_c :=
    Θ.filter (fun e ↦ ∃ x : Fin m → Bool, e = s(i.insertNth false x, i.insertNth true x))
  have hunion : Θ = (E₀ ∪ E₁) ∪ E_c := by
    ext e; simp only [E₀, E₁, E_c, mem_union, mem_filter]
    refine ⟨fun he ↦ ?_, ?_⟩
    · induction e using Sym2.ind with | _ u v =>
      obtain ⟨⟨j, hne, heq⟩, -⟩ :=
        (SimpleGraph.mk_mem_edgeBoundaryFinset (SimpleGraph.hypercubeGraph (m + 1))).mp he
      by_cases hij : j = i
      · subst hij; exact Or.inr ⟨he, exists_insertNth_of_adj hne heq⟩
      · have hvi : v i = u i := (heq i (Ne.symm hij)).symm
        cases hui : u i
        · exact Or.inl (Or.inl ⟨he, fun w hw ↦ by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp [hui, hvi]⟩)
        · exact Or.inl (Or.inr ⟨he, fun w hw ↦ by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp [hui, hvi]⟩)
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hd1 : Disjoint E₀ E₁ := Finset.disjoint_left.mpr fun e h0 h1 ↦ by
    induction e using Sym2.ind with | _ u v =>
    exact Bool.false_ne_true (((mem_filter.mp h0).2 u (Sym2.mem_mk_left u v)).symm.trans
      ((mem_filter.mp h1).2 u (Sym2.mem_mk_left u v)))
  have hd2 : Disjoint (E₀ ∪ E₁) E_c := Finset.disjoint_left.mpr fun e h01 hc ↦ by
    obtain ⟨-, x, rfl⟩ := mem_filter.mp hc
    rcases mem_union.mp h01 with h0 | h1
    · have h := (mem_filter.mp h0).2 (i.insertNth true x) (Sym2.mem_mk_right _ _); simp at h
    · have h := (mem_filter.mp h1).2 (i.insertNth false x) (Sym2.mem_mk_left _ _); simp at h
  rw [hypercubeTheta_def,
    show (SimpleGraph.hypercubeGraph (m + 1)).cutEdgeFinset S = Θ from rfl,
    hunion, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
    card_edgeBoundaryFinset_slice S i false, card_edgeBoundaryFinset_slice S i true,
    card_edgeBoundaryFinset_coord S i]

private lemma card_sub_le_card_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    B.card - A.card ≤ (symmDiff A B).card := by
  have hsdiff : B.card - A.card ≤ (B \ A).card := by
    have h := Finset.card_sdiff_add_card_inter B A
    have hinter : (B ∩ A).card ≤ A.card := Finset.card_le_card inter_subset_right
    omega
  exact hsdiff.trans (Finset.card_le_card fun _ hx ↦ mem_symmDiff.mpr (Or.inr (mem_sdiff.mp hx)))

/-- Set-level type lower bound on `hypercubeTheta n S` for `1 ≤ n`. -/
theorem hypercubeTheta_ge_of_hypercubeType {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) :
    minHypercubeTheta (n - 1) (hypercubeType S) +
        minHypercubeTheta (n - 1) (S.card - hypercubeType S) +
        (S.card - 2 * hypercubeType S) ≤
      hypercubeTheta n S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  obtain ⟨H, hH, hHcard⟩ := exists_mem_halfPlanes_card_inter_eq (by omega) S
  obtain ⟨i, b, rfl⟩ := mem_halfPlanes_iff.mp hH
  rw [← card_coordSlicePreimage_eq_card_inter_hypercubeSlice] at hHcard
  have hsum := card_coordSlicePreimage_false_add_true i S
  rw [hypercubeTheta_eq_add_card_symmDiff S i]
  cases b
  · have hc1 : (coordSlicePreimage i true S).card = S.card - hypercubeType S := by omega
    have h1 := minHypercubeTheta_le_hypercubeTheta hHcard
    have h2 := minHypercubeTheta_le_hypercubeTheta hc1
    have h3 := card_sub_le_card_symmDiff (coordSlicePreimage i false S)
      (coordSlicePreimage i true S)
    rw [hHcard, hc1] at h3; omega
  · have hc0 : (coordSlicePreimage i false S).card = S.card - hypercubeType S := by omega
    have h1 := minHypercubeTheta_le_hypercubeTheta hc0
    have h2 := minHypercubeTheta_le_hypercubeTheta hHcard
    have h3 := card_sub_le_card_symmDiff (coordSlicePreimage i true S)
      (coordSlicePreimage i false S)
    rw [symmDiff_comm, hHcard, hc0] at h3; omega

/-- Slice lower bound on `minHypercubeThetaOfType n k t` for `1 ≤ n`, `2 * t ≤ k`, and
`k ≤ 2 ^ (n - 1)`. -/
theorem minHypercubeThetaOfType_ge {n k t : ℕ} (hn : 1 ≤ n) (ht : 2 * t ≤ k)
    (hk : k ≤ 2 ^ (n - 1)) :
    minHypercubeTheta (n - 1) t + minHypercubeTheta (n - 1) (k - t) + (k - 2 * t) ≤
      minHypercubeThetaOfType n k t := by
  obtain ⟨S, rfl, rfl, hStheta⟩ := exists_minHypercubeThetaOfType_eq hn ht hk
  rw [← hStheta]; exact hypercubeTheta_ge_of_hypercubeType hn S

/-- Small-type half-cube lower bound `2 * minHypercubeTheta (n - 2) t + 2 ^ (n - 1) ≤
minHypercubeThetaOfType n (2 ^ (n - 1)) t` for `3 ≤ n` and `t ≤ 2 ^ (n - 3)`. -/
theorem minHypercubeThetaOfType_half_ge {n t : ℕ} (hn : 3 ≤ n) (ht : t ≤ 2 ^ (n - 3)) :
    2 * minHypercubeTheta (n - 2) t + 2 ^ (n - 1) ≤
      minHypercubeThetaOfType n (2 ^ (n - 1)) t := by
  have ht2 : t ≤ 2 ^ (n - 2) := ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2t : 2 * t ≤ 2 ^ (n - 1) := by
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    omega
  have hge := minHypercubeThetaOfType_ge (by omega : 1 ≤ n) h2t le_rfl
  have hsub := minHypercubeTheta_sub (n := n - 1) (k := t) (by omega)
  have hhalf : minHypercubeTheta (n - 1) t = minHypercubeTheta (n - 2) t + t := by
    have h := minHypercubeTheta_of_le_half (n := n - 1) (by omega)
      (by simpa [show n - 1 - 1 = n - 2 by omega] using ht2)
    simpa [show n - 1 - 1 = n - 2 by omega] using h
  omega

private lemma coordSlicePreimage_inter_hypercubeSlice_succAbove {m : ℕ}
    (S : Finset (Fin (m + 2) → Bool)) (i : Fin (m + 2)) (d : Bool) (j : Fin (m + 1)) (c : Bool) :
    coordSlicePreimage i d (S ∩ Subcube.hypercubeSlice (i.succAbove j) c) =
      coordSlicePreimage i d S ∩ Subcube.hypercubeSlice j c := by ext x; simp

private lemma hypercubeType_le_two_mul_add_sdiff {m : ℕ} (S : Finset (Fin (m + 2) → Bool))
    (i : Fin (m + 2)) (b : Bool) :
    hypercubeType S ≤
      2 * hypercubeType (coordSlicePreimage i b S) +
        (coordSlicePreimage i (!b) S \ coordSlicePreimage i b S).card := by
  obtain ⟨H', hH', hAH'⟩ := exists_mem_halfPlanes_card_inter_eq (by omega : 1 ≤ m + 1)
    (coordSlicePreimage i b S)
  obtain ⟨j, c, rfl⟩ := mem_halfPlanes_iff.mp hH'
  let H := Subcube.hypercubeSlice (i.succAbove j) c
  have hle : hypercubeType S ≤ (S ∩ H).card :=
    hypercubeType_le_card_inter (mem_halfPlanes_iff.mpr ⟨i.succAbove j, c, rfl⟩)
  have hsplit_card : (S ∩ H).card =
      (coordSlicePreimage i b (S ∩ H)).card + (coordSlicePreimage i (!b) (S ∩ H)).card := by
    have h := card_coordSlicePreimage_false_add_true i (S ∩ H)
    cases b <;> simpa [Nat.add_comm] using h.symm
  rw [coordSlicePreimage_inter_hypercubeSlice_succAbove,
    coordSlicePreimage_inter_hypercubeSlice_succAbove] at hsplit_card
  have hBH' : (coordSlicePreimage i (!b) S ∩ Subcube.hypercubeSlice j c).card ≤
      (coordSlicePreimage i b S ∩ Subcube.hypercubeSlice j c).card +
        (coordSlicePreimage i (!b) S \ coordSlicePreimage i b S).card := by
    have hsub : coordSlicePreimage i (!b) S ∩ Subcube.hypercubeSlice j c ⊆
        (coordSlicePreimage i b S ∩ Subcube.hypercubeSlice j c) ∪
          (coordSlicePreimage i (!b) S \ coordSlicePreimage i b S) := fun x hx ↦ by
      obtain ⟨hxB, hxc⟩ := mem_inter.mp hx
      by_cases hxA : x ∈ coordSlicePreimage i b S
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxA, hxc⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hxB, hxA⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Left slice-type subadditivity bound `hypercubeType S ≤ 2 * hypercubeType S₀ + |S₁ \ S₀|`
in $Q_{m + 2}$. -/
theorem hypercubeType_le_two_mul_add_sdiff_left {m : ℕ} (S : Finset (Fin (m + 2) → Bool))
    (i : Fin (m + 2)) :
    hypercubeType S ≤
      2 * hypercubeType (coordSlicePreimage i false S) +
        (coordSlicePreimage i true S \ coordSlicePreimage i false S).card :=
  hypercubeType_le_two_mul_add_sdiff S i false

/-- Right slice-type subadditivity bound `hypercubeType S ≤ 2 * hypercubeType S₁ + |S₀ \ S₁|`
in $Q_{m + 2}$. -/
theorem hypercubeType_le_two_mul_add_sdiff_right {m : ℕ} (S : Finset (Fin (m + 2) → Bool))
    (i : Fin (m + 2)) :
    hypercubeType S ≤
      2 * hypercubeType (coordSlicePreimage i true S) +
        (coordSlicePreimage i false S \ coordSlicePreimage i true S).card :=
  hypercubeType_le_two_mul_add_sdiff S i true

private lemma card_compl_inter_add_card {n : ℕ} {H : Finset (Fin n → Bool)}
    (hH : H ∈ halfPlanes n) (S : Finset (Fin n → Bool)) :
    (Sᶜ ∩ H).card + S.card = (S ∩ Hᶜ).card + 2 ^ (n - 1) := by
  have h1 : (Sᶜ ∩ H).card + (S ∩ H).card = H.card := by
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr
      fun _ hx1 hx2 ↦ (mem_compl.mp (mem_inter.mp hx1).1) (mem_inter.mp hx2).1)]
    congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
  have h2 : (S ∩ H).card + (S ∩ Hᶜ).card = S.card := by
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr
      fun _ hx1 hx2 ↦ (mem_compl.mp (mem_inter.mp hx2).2) (mem_inter.mp hx1).2)]
    congr 1; ext x; by_cases hx : x ∈ H <;> simp
  rw [card_of_mem_halfPlanes hH] at h1
  omega

/-- Unconditional complement-type sum law
`hypercubeType Sᶜ + S.card = hypercubeType S + 2 ^ (n - 1)` for `1 ≤ n`. -/
theorem hypercubeType_compl_add_card {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) :
    hypercubeType Sᶜ + S.card = hypercubeType S + 2 ^ (n - 1) := by
  apply le_antisymm
  · obtain ⟨H, hH, hSH⟩ := exists_mem_halfPlanes_card_inter_eq hn S
    have hle := hypercubeType_le_card_inter (S := Sᶜ) (compl_mem_halfPlanes hH)
    have hident := card_compl_inter_add_card (compl_mem_halfPlanes hH) S
    rw [compl_compl, hSH] at hident; omega
  · obtain ⟨H, hH, hScH⟩ := exists_mem_halfPlanes_card_inter_eq hn Sᶜ
    have hle := hypercubeType_le_card_inter (S := S) (compl_mem_halfPlanes hH)
    have hident := card_compl_inter_add_card hH S
    rw [hScH] at hident; omega

/-- For `1 ≤ n`, every subset `S` of $Q_n$ satisfies `S.card ≤ hypercubeType S + 2 ^ (n - 1)`. -/
theorem card_le_hypercubeType_add_two_pow {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) :
    S.card ≤ hypercubeType S + 2 ^ (n - 1) := by
  have h := hypercubeType_compl_add_card hn S; omega

/-- When `1 ≤ n` and `2 ^ (n - 1) ≤ S.card`,
`hypercubeType S = hypercubeType Sᶜ + (S.card - 2 ^ (n - 1))`. -/
theorem hypercubeType_eq_hypercubeType_compl_add_sub {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n → Bool)} (hS : 2 ^ (n - 1) ≤ S.card) :
    hypercubeType S = hypercubeType Sᶜ + (S.card - 2 ^ (n - 1)) := by
  have h := hypercubeType_compl_add_card hn S; omega

/-- Complement-type formula `hypercubeType Sᶜ = hypercubeType S + 2 ^ (n - 1) - S.card` for
`1 ≤ n` and `2 ^ (n - 1) ≤ S.card`. -/
theorem hypercubeType_compl {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n → Bool)}
    (hS : 2 ^ (n - 1) ≤ S.card) :
    hypercubeType Sᶜ = hypercubeType S + 2 ^ (n - 1) - S.card := by
  rw [hypercubeType_eq_hypercubeType_compl_add_sub hn hS, Nat.add_assoc,
    Nat.sub_add_cancel hS, Nat.add_sub_cancel]

end Papers.arxiv_2108_08177

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen L. Petersen and
   James A. Sellers, "Partitions Associated to Class Groups of Imaginary Quadratic
   Number Fields", arXiv:2111.12031 (v1), https://arxiv.org/abs/2111.12031.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2111_12031.Defs

import Mathlib.Tactic.Positivity

/-!
# Maximal Length and Part Bounds of Attainable Partitions

Part-size bounds, the sharp maximal length `r = ⌊(√(4n + 1) + 1) / 2⌋` for attainable
partitions of `n`, explicit realization `(n - r + 1, 1, ..., 1)` with `0 ≤ c(λ) < √(4n + 1)`,
non-uniqueness at `n = 14`, and exact characterization of when `r` equals `⌊√n⌋` or `⌊√n⌋ + 1`
(`arXiv:2111.12031v1`).

## Main declarations

* **Part Bounds for Attainable Partitions**:
  - `Papers.arxiv_2111_12031.part_mul_le_of_isAttainable`: for an attainable partition `lam :
  n.Partition`
    and index `0 < i`, `((i : ℕ) + 1) * (i : ℕ) * (sortedParts lam)[i] ≤ n`.
  - `Papers.arxiv_2111_12031.sortedParts_le_div_of_isAttainable` and
    `Papers.arxiv_2111_12031.cast_sortedParts_le_div_of_isAttainable`: 1-indexed `ℕ` and `ℝ`
    division forms
    `nₖ ≤ n / (k * (k - 1))` for `1 < k ≤ r`.
* **Maximal Attainable Length**:
  - `Papers.arxiv_2111_12031.maxAttainableLength`: `⌊(√(4n + 1) + 1) / 2⌋₊`, with
    `maxAttainableLength_def`, `maxAttainableLength_eq_floor_sqrt_add_quarter`,
    `le_maxAttainableLength_iff`, `maxAttainableLength_eq_iff`,
    `maxAttainableLength_mul_pred_le`, `lt_succ_mul_maxAttainableLength`,
    `one_le_maxAttainableLength`, `maxAttainableLength_le`, and values at `0`, `1`, `14`.
* **Maximal-Length Theorem and Realization**:
  - `Papers.arxiv_2111_12031.length_sortedParts_le_of_isAttainable`: every attainable partition of
  `n`
    has length at most `maxAttainableLength n`.
  - `Papers.arxiv_2111_12031.longestAttainablePartition`: for `1 ≤ n`, the partition
    `(n - r + 1, 1, ..., 1)` of length `r = maxAttainableLength n`, with
    `sortedParts_longestAttainablePartition`, `length_longestAttainablePartition`,
    `cyclicityIndex_longestAttainablePartition_eq`, `isAttainable_longestAttainablePartition`,
    `cyclicityIndex_longestAttainablePartition_lt_sqrt`, and
    `exists_isAttainable_length_eq_maxAttainableLength`.
  - `Papers.arxiv_2111_12031.example_fourteen_length_four`: non-uniqueness of maximal-length
  attainable
    partitions at `n = 14`, via `(11, 1, 1, 1)` (`c = 2`) and `(10, 2, 1, 1)` (`c = 0`).
* **Square-Root Interval Bounds and Characterization**:
  - `Papers.arxiv_2111_12031.floor_sqrt_le_maxAttainableLength` and
    `Papers.arxiv_2111_12031.maxAttainableLength_le_floor_sqrt_add_one`:
    `⌊√n⌋₊ ≤ maxAttainableLength n ≤ ⌊√n⌋₊ + 1`.
  - `Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_iff`,
    `Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_iff_lt`,
    `Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_add_one_iff`, and
    `Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_add_one_iff_le`: exact
    characterizations
    via `Int.fract √(n + 1 / 4)` and `⌊√n⌋₊² + ⌊√n⌋₊`.
  - `Papers.arxiv_2111_12031.maxAttainableLength_sq`,
    `Papers.arxiv_2111_12031.maxAttainableLength_sq_eq_floor_sqrt`,
    `Papers.arxiv_2111_12031.maxAttainableLength_sq_sub_one`, and
    `Papers.arxiv_2111_12031.maxAttainableLength_sq_sub_one_eq_floor_sqrt_add_one`: exact values
    at `k²`
    and `k² - 1`.

## Source correspondence

* Section 4, `` (`Papers.arxiv_2111_12031.part_mul_le_of_isAttainable`,
  `Papers.arxiv_2111_12031.sortedParts_le_div_of_isAttainable`,
  `Papers.arxiv_2111_12031.cast_sortedParts_le_div_of_isAttainable`).
* Section 1 & Section 4, ``
  (`Papers.arxiv_2111_12031.maxAttainableLength`,
  `Papers.arxiv_2111_12031.length_sortedParts_le_of_isAttainable`,
  `Papers.arxiv_2111_12031.longestAttainablePartition`,
  `Papers.arxiv_2111_12031.cyclicityIndex_longestAttainablePartition_lt_sqrt`,
  `Papers.arxiv_2111_12031.exists_isAttainable_length_eq_maxAttainableLength`).
* Section 4 non-uniqueness example (`Papers.arxiv_2111_12031.example_fourteen_length_four`).
* Section 1 & Section 4 square-root interval characterization
  (`Papers.arxiv_2111_12031.floor_sqrt_le_maxAttainableLength`,
  `Papers.arxiv_2111_12031.maxAttainableLength_le_floor_sqrt_add_one`,
  `Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_iff`,
  `Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_add_one_iff`,
  `Papers.arxiv_2111_12031.maxAttainableLength_sq`,
  `Papers.arxiv_2111_12031.maxAttainableLength_sq_sub_one`).

## Formalization Notes

* Statement discrepancy (Section 4, fractional-part condition for `r = ⌊√n⌋` vs `⌊√n⌋ + 1` in
  `arXiv:2111.12031v1`): the source states the boundary in terms of the fractional part of
  `√n + 1/4` rather than `√(n + 1/4)`. For example, at `n = 15 = 4² - 1` (one less than a
  perfect square, which the source itself cites for the upper bound `⌊√n⌋ + 1`),
  `maxAttainableLength 15 = 4 = ⌊√15⌋₊ + 1` while `Int.fract (√15 + 1 / 4) < 1 / 2`
  (`Papers.arxiv_2111_12031.example_fifteen_fract_source_note`). The repaired equivalences use
  `Int.fract (√((n : ℝ) + 1 / 4))`
  (`Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_iff` and
  `Papers.arxiv_2111_12031.maxAttainableLength_eq_floor_sqrt_add_one_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2111_12031

open Nat.Partition

/-! ### 1. Part-size bounds for attainable partitions -/

private theorem two_mul_sum_Icc_one (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, 2 * m = (k + 1) * k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- For an attainable partition `lam : n.Partition` and any index `i` with `0 < (i : ℕ)`,
`((i : ℕ) + 1) * (i : ℕ) * (sortedParts lam)[i] ≤ n`. -/
theorem part_mul_le_of_isAttainable {n : ℕ} {lam : n.Partition} (h : (IsAttainable lam))
    (i : Fin (sortedParts lam).length) (hi : 0 < (i : ℕ)) :
    ((i : ℕ) + 1) * (i : ℕ) * (sortedParts lam)[i] ≤ n := by
  have hr : 0 < (sortedParts lam).length := lt_trans hi i.isLt
  let sAll : Finset (Fin (sortedParts lam).length) :=
    Finset.univ.filter fun j ↦ 0 < (j : ℕ)
  let sPos : Finset (Fin (sortedParts lam).length) :=
    Finset.univ.filter fun j ↦ 0 < (j : ℕ) ∧ (j : ℕ) ≤ i
  have hsub : sPos ⊆ sAll := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPos, sAll] at hj ⊢
    exact hj.1
  have hcZ : 0 ≤ (cyclicityIndex lam) := zero_le_cyclicityIndex_of_isAttainable h
  rw [cyclicityIndex_eq_head_sub_sum_filter lam hr] at hcZ
  have hsAllZ :
      ∑ j ∈ sAll, (2 * (j : ℤ) - 1) * ((sortedParts lam)[j] : ℤ) ≤
        ((sortedParts lam)[0] : ℤ) := by
    dsimp only [sAll]
    linarith
  have hsPosZ :
      ∑ j ∈ sPos, (2 * (j : ℤ) - 1) * ((sortedParts lam)[j] : ℤ) ≤
        ((sortedParts lam)[0] : ℤ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ ?_) hsAllZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sAll] at hj
    have hjZ : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
    exact Int.mul_nonneg (by linarith) (Int.natCast_nonneg _)
  have hsPos_le_head :
      ∑ j ∈ sPos, (2 * (j : ℕ) - 1) * (sortedParts lam)[j] ≤ (sortedParts lam)[0] := by
    have hcastEq :
        ((∑ j ∈ sPos, (2 * (j : ℕ) - 1) * (sortedParts lam)[j] : ℕ) : ℤ) =
          ∑ j ∈ sPos, (2 * (j : ℤ) - 1) * ((sortedParts lam)[j] : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPos] at hj
      have hj1 : 1 ≤ (j : ℕ) := hj.1
      have h2j : 1 ≤ 2 * (j : ℕ) := by omega
      rw [Nat.cast_sub h2j]
      push_cast
      rfl
    exact_mod_cast hcastEq ▸ hsPosZ
  have hsum_n : ∑ j : Fin (sortedParts lam).length, (sortedParts lam)[j] = n := by
    simp [Fin.sum_univ_getElem]
  have h0not : (⟨0, hr⟩ : Fin (sortedParts lam).length) ∉ sPos := by
    simp [sPos]
  have hhead_add_le_n :
      (sortedParts lam)[0] + ∑ j ∈ sPos, (sortedParts lam)[j] ≤ n := by
    calc
      (sortedParts lam)[0] + ∑ j ∈ sPos, (sortedParts lam)[j]
        = ∑ j ∈ insert ⟨0, hr⟩ sPos, (sortedParts lam)[j] := (Finset.sum_insert h0not).symm
      _ ≤ ∑ j : Fin (sortedParts lam).length, (sortedParts lam)[j] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      _ = n := hsum_n
  have hcoeff_sum : ∑ j ∈ sPos, 2 * (j : ℕ) = ((i : ℕ) + 1) * (i : ℕ) := by
    rw [← two_mul_sum_Icc_one (i : ℕ)]
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, sPos] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ hEq
      exact Fin.ext hEq
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPos]
      exact hm
    · intro j _
      rfl
  calc
    ((i : ℕ) + 1) * (i : ℕ) * (sortedParts lam)[i]
      = (∑ j ∈ sPos, 2 * (j : ℕ)) * (sortedParts lam)[i] := by rw [hcoeff_sum]
    _ = ∑ j ∈ sPos, (2 * (j : ℕ)) * (sortedParts lam)[i] := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ sPos, (2 * (j : ℕ)) * (sortedParts lam)[j] := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPos] at hj
        exact Nat.mul_le_mul_left _ ((sortedParts_antitone lam) hj.2)
    _ = ∑ j ∈ sPos, ((2 * (j : ℕ) - 1) * (sortedParts lam)[j] + (sortedParts lam)[j]) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sPos] at hj
        have hj1 : 1 ≤ (j : ℕ) := hj.1
        have h2j : 2 * (j : ℕ) = (2 * (j : ℕ) - 1) + 1 := by omega
        calc
          2 * (j : ℕ) * (sortedParts lam)[j]
            = ((2 * (j : ℕ) - 1) + 1) * (sortedParts lam)[j] := by rw [← h2j]
          _ = (2 * (j : ℕ) - 1) * (sortedParts lam)[j] + (sortedParts lam)[j] := by
              rw [Nat.add_mul, Nat.one_mul]
    _ = (∑ j ∈ sPos, (2 * (j : ℕ) - 1) * (sortedParts lam)[j]) +
          ∑ j ∈ sPos, (sortedParts lam)[j] := Finset.sum_add_distrib
    _ ≤ (sortedParts lam)[0] + ∑ j ∈ sPos, (sortedParts lam)[j] :=
        Nat.add_le_add_right hsPos_le_head _
    _ ≤ n := hhead_add_le_n

/-- 1-indexed natural-number division form of the part bound: for an attainable partition
`lam : n.Partition` and `1 < k ≤ (sortedParts lam).length`, `nₖ ≤ n / (k * (k - 1))`. -/
theorem sortedParts_le_div_of_isAttainable {n : ℕ} {lam : n.Partition}
    (h : (IsAttainable lam)) {k : ℕ} (hk₁ : 1 < k)
    (hk : k - 1 < (sortedParts lam).length) :
    (sortedParts lam)[k - 1] ≤ n / (k * (k - 1)) := by
  have hmul := part_mul_le_of_isAttainable h ⟨k - 1, hk⟩ (Nat.sub_pos_of_lt hk₁)
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  refine (Nat.le_div_iff_mul_le hpos).mpr ?_
  rw [mul_comm]
  simpa [Fin.getElem_fin, show k - 1 + 1 = k by omega] using hmul

/-- Real division form of the part bound: for an attainable partition `lam : n.Partition` and
`1 < k ≤ (sortedParts lam).length`, `(nₖ : ℝ) ≤ (n : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))`. -/
theorem cast_sortedParts_le_div_of_isAttainable {n : ℕ} {lam : n.Partition}
    (h : (IsAttainable lam)) {k : ℕ} (hk₁ : 1 < k)
    (hk : k - 1 < (sortedParts lam).length) :
    ((sortedParts lam)[k - 1] : ℝ) ≤ (n : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hmul := part_mul_le_of_isAttainable h ⟨k - 1, hk⟩ (Nat.sub_pos_of_lt hk₁)
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk₁
  have hpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  refine (le_div_iff₀ hpos).mpr ?_
  have hcast :
      ((sortedParts lam)[k - 1] : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) =
        (((k - 1 + 1) * (k - 1) * (sortedParts lam)[k - 1] : ℕ) : ℝ) := by
    have hk_ge : 1 ≤ k := by omega
    rw [show k - 1 + 1 = k by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk_ge, Nat.cast_one]
    ring
  rw [hcast]
  exact_mod_cast hmul

/-! ### 2. Maximal attainable length function -/

/-- The maximal length `⌊(√(4n + 1) + 1) / 2⌋₊` of an attainable partition of `n`. -/
noncomputable def maxAttainableLength (n : ℕ) : ℕ :=
  Nat.floor ((Real.sqrt (4 * (n : ℝ) + 1) + 1) / 2)

/-- Definitional unfolding of `Nat.Partition.maxAttainableLength`. -/
theorem maxAttainableLength_def (n : ℕ) :
    maxAttainableLength n = Nat.floor ((Real.sqrt (4 * (n : ℝ) + 1) + 1) / 2) :=
  rfl

private theorem sqrt_four_mul_add_one_add_one_div_two (n : ℕ) :
    (Real.sqrt (4 * (n : ℝ) + 1) + 1) / 2 = Real.sqrt ((n : ℝ) + 1 / 4) + 1 / 2 := by
  have h4 : (4 : ℝ) * (n : ℝ) + 1 = 2 ^ 2 * ((n : ℝ) + 1 / 4) := by ring
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- Completing the square inside `Nat.Partition.maxAttainableLength`:
`maxAttainableLength n = ⌊√(n + 1 / 4) + 1 / 2⌋₊`. -/
theorem maxAttainableLength_eq_floor_sqrt_add_quarter (n : ℕ) :
    maxAttainableLength n = Nat.floor (Real.sqrt ((n : ℝ) + 1 / 4) + 1 / 2) := by
  rw [maxAttainableLength_def, sqrt_four_mul_add_one_add_one_div_two]

/-- For all `r n : ℕ`, `r ≤ maxAttainableLength n ↔ r * (r - 1) ≤ n`. -/
theorem le_maxAttainableLength_iff (r n : ℕ) :
    r ≤ maxAttainableLength n ↔ r * (r - 1) ≤ n := by
  rw [maxAttainableLength_eq_floor_sqrt_add_quarter]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hnonneg : 0 ≤ Real.sqrt ((n : ℝ) + 1 / 4) + 1 / 2 := by positivity
  rw [Nat.le_floor_iff hnonneg]
  have hsub_nonneg : 0 ≤ (r : ℝ) - 1 / 2 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hiff :
      (r : ℝ) ≤ Real.sqrt ((n : ℝ) + 1 / 4) + 1 / 2 ↔
        ((r : ℝ) - 1 / 2) ^ 2 ≤ (n : ℝ) + 1 / 4 := by
    rw [← sub_le_iff_le_add, Real.le_sqrt hsub_nonneg (by positivity)]
  rw [hiff]
  have hid : ((r : ℝ) - 1 / 2) ^ 2 = ((r * (r - 1) : ℕ) : ℝ) + 1 / 4 := by
    rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
    ring
  rw [hid, add_le_add_iff_right, Nat.cast_le]

/-- Exact characterization of `maxAttainableLength n = r` in terms of
`r * (r - 1) ≤ n < (r + 1) * r`. -/
theorem maxAttainableLength_eq_iff (n r : ℕ) :
    maxAttainableLength n = r ↔ r * (r - 1) ≤ n ∧ n < (r + 1) * r := by
  have h1 : r ≤ maxAttainableLength n ↔ r * (r - 1) ≤ n := le_maxAttainableLength_iff r n
  have h2 : maxAttainableLength n ≤ r ↔ n < (r + 1) * r := by
    rw [← Nat.lt_add_one_iff, ← not_le, le_maxAttainableLength_iff, Nat.add_sub_cancel, not_le]
  rw [le_antisymm_iff, and_comm, h1, h2]

/-- `maxAttainableLength n * (maxAttainableLength n - 1) ≤ n`. -/
theorem maxAttainableLength_mul_pred_le (n : ℕ) :
    maxAttainableLength n * (maxAttainableLength n - 1) ≤ n :=
  (le_maxAttainableLength_iff (maxAttainableLength n) n).mp le_rfl

/-- `n < (maxAttainableLength n + 1) * maxAttainableLength n`. -/
theorem lt_succ_mul_maxAttainableLength (n : ℕ) :
    n < (maxAttainableLength n + 1) * maxAttainableLength n := by
  by_contra! h
  have hle : maxAttainableLength n + 1 ≤ maxAttainableLength n :=
    (le_maxAttainableLength_iff (maxAttainableLength n + 1) n).mpr (by simpa using h)
  omega

/-- Every `n : ℕ` satisfies `1 ≤ maxAttainableLength n`. -/
theorem one_le_maxAttainableLength (n : ℕ) : 1 ≤ maxAttainableLength n :=
  (le_maxAttainableLength_iff 1 n).mpr (by simp)

/-- For `1 ≤ n`, `maxAttainableLength n ≤ n`. -/
theorem maxAttainableLength_le {n : ℕ} (hn : 1 ≤ n) : maxAttainableLength n ≤ n := by
  rcases le_or_gt (maxAttainableLength n) 1 with h1 | h2
  · omega
  · have hpred : 1 ≤ maxAttainableLength n - 1 := by omega
    calc
      maxAttainableLength n = maxAttainableLength n * 1 := (Nat.mul_one _).symm
      _ ≤ maxAttainableLength n * (maxAttainableLength n - 1) := Nat.mul_le_mul_left _ hpred
      _ ≤ n := maxAttainableLength_mul_pred_le n

/-- At `n = 0`, `maxAttainableLength 0 = 1`. -/
@[simp]
theorem maxAttainableLength_zero : maxAttainableLength 0 = 1 :=
  (maxAttainableLength_eq_iff 0 1).mpr (by norm_num)

/-- At `n = 1`, `maxAttainableLength 1 = 1`. -/
@[simp]
theorem maxAttainableLength_one : maxAttainableLength 1 = 1 :=
  (maxAttainableLength_eq_iff 1 1).mpr (by norm_num)

/-- At `n = 14`, the maximal attainable partition length is `4`. -/
theorem maxAttainableLength_fourteen : maxAttainableLength 14 = 4 :=
  (maxAttainableLength_eq_iff 14 4).mpr (by norm_num)

/-! ### 3. Maximal-length theorem and realization -/

/-- The length of an attainable partition of `n` is at most `maxAttainableLength n`. -/
theorem length_sortedParts_le_of_isAttainable {n : ℕ} {lam : n.Partition}
    (h : (IsAttainable lam)) :
    (sortedParts lam).length ≤ maxAttainableLength n := by
  rw [le_maxAttainableLength_iff]
  rcases le_or_gt (sortedParts lam).length 1 with hle | hgt
  · have hsub : (sortedParts lam).length - 1 = 0 := by omega
    rw [hsub, mul_zero]
    exact Nat.zero_le _
  · let i : Fin (sortedParts lam).length := ⟨(sortedParts lam).length - 1, by omega⟩
    have hmul := part_mul_le_of_isAttainable h i (by dsimp [i]; omega)
    have hpos : 1 ≤ (sortedParts lam)[i] :=
      pos_of_mem_sortedParts (List.getElem_mem i.isLt)
    have hi_eq : (i : ℕ) + 1 = (sortedParts lam).length := by dsimp [i]; omega
    calc
      (sortedParts lam).length * ((sortedParts lam).length - 1)
        = ((i : ℕ) + 1) * (i : ℕ) * 1 := by rw [hi_eq, Nat.mul_one]
      _ ≤ ((i : ℕ) + 1) * (i : ℕ) * (sortedParts lam)[i] := Nat.mul_le_mul_left _ hpos
      _ ≤ n := hmul

private theorem longestList_head_pos {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ n - maxAttainableLength n + 1 := by
  have hle := maxAttainableLength_le hn
  omega

private theorem longestList_pairwise {n : ℕ} (hn : 1 ≤ n) :
    ((n - maxAttainableLength n + 1) :: List.replicate (maxAttainableLength n - 1) 1).Pairwise
      (· ≥ ·) := by
  simp only [List.pairwise_cons, List.mem_replicate, ne_eq]
  refine ⟨fun x hx ↦ ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
  rcases hx with ⟨_, rfl⟩
  exact longestList_head_pos hn

/-- For `1 ≤ n`, the partition `(n - r + 1, 1, ..., 1)` of `n` where `r = maxAttainableLength n`. -/
noncomputable def longestAttainablePartition {n : ℕ} (hn : 1 ≤ n) : n.Partition :=
  Equiv.cast
    (congrArg Nat.Partition
      (by
        have hr1 : 1 ≤ maxAttainableLength n := one_le_maxAttainableLength n
        have hrn : maxAttainableLength n ≤ n := maxAttainableLength_le hn
        simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]
        omega))
    (ofPosList
      ((n - maxAttainableLength n + 1) :: List.replicate (maxAttainableLength n - 1) 1)
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_replicate] at hx
        rcases hx with rfl | ⟨_, rfl⟩
        · have hrn : maxAttainableLength n ≤ n := maxAttainableLength_le hn
          omega
        · exact zero_lt_one))

/-- The decreasingly sorted parts of `longestAttainablePartition hn` are
`[n - r + 1, 1, ..., 1]` with `r = maxAttainableLength n`. -/
theorem sortedParts_longestAttainablePartition {n : ℕ} (hn : 1 ≤ n) :
    (sortedParts (longestAttainablePartition hn)) =
      (n - maxAttainableLength n + 1) :: List.replicate (maxAttainableLength n - 1) 1 := by
  dsimp only [longestAttainablePartition]
  rw [sortedParts_equivCast, sortedParts_ofPosList _ (longestList_pairwise hn)]
  have hr1 : 1 ≤ maxAttainableLength n := one_le_maxAttainableLength n
  have hrn : maxAttainableLength n ≤ n := maxAttainableLength_le hn
  simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]
  omega

/-- The length of `longestAttainablePartition hn` equals `maxAttainableLength n`. -/
theorem length_longestAttainablePartition {n : ℕ} (hn : 1 ≤ n) :
    (sortedParts (longestAttainablePartition hn)).length = maxAttainableLength n := by
  have hr1 : 1 ≤ maxAttainableLength n := one_le_maxAttainableLength n
  rw [sortedParts_longestAttainablePartition hn, List.length_cons, List.length_replicate]
  omega

private theorem sum_two_mul_add_one (k : ℕ) :
    ∑ i : Fin k, (2 * (i : ℤ) + 1) = (k : ℤ) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- The cyclicity index of `longestAttainablePartition hn` equals `n - r * (r - 1)` where
`r = maxAttainableLength n`. -/
theorem cyclicityIndex_longestAttainablePartition_eq {n : ℕ} (hn : 1 ≤ n) :
    (cyclicityIndex (longestAttainablePartition hn)) =
      (n : ℤ) - (maxAttainableLength n : ℤ) * ((maxAttainableLength n : ℤ) - 1) := by
  rw [cyclicityIndex_eq_head_sub_tail (sortedParts_longestAttainablePartition hn)]
  have hlen : (List.replicate (maxAttainableLength n - 1) (1 : ℕ)).length =
      maxAttainableLength n - 1 :=
    List.length_replicate
  have hsum :
      (∑ i : Fin (List.replicate (maxAttainableLength n - 1) (1 : ℕ)).length,
          (2 * (i : ℤ) + 1) *
            ((List.replicate (maxAttainableLength n - 1) (1 : ℕ))[i] : ℤ)) =
        ((maxAttainableLength n - 1 : ℕ) : ℤ) ^ 2 := by
    rw [← sum_two_mul_add_one (maxAttainableLength n - 1)]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
    simp
  rw [hsum]
  have hr1 : 1 ≤ maxAttainableLength n := one_le_maxAttainableLength n
  have hrn : maxAttainableLength n ≤ n := maxAttainableLength_le hn
  simp only [Nat.cast_add, Nat.cast_sub hrn, Nat.cast_sub hr1, Nat.cast_one]
  ring

/-- The partition `longestAttainablePartition hn` is attainable. -/
theorem isAttainable_longestAttainablePartition {n : ℕ} (hn : 1 ≤ n) :
    (IsAttainable (longestAttainablePartition hn)) := by
  rw [isAttainable_iff, cyclicityIndex_longestAttainablePartition_eq hn]
  have hmul : maxAttainableLength n * (maxAttainableLength n - 1) ≤ n :=
    maxAttainableLength_mul_pred_le n
  have hr1 : 1 ≤ maxAttainableLength n := one_le_maxAttainableLength n
  have hmulZ : (maxAttainableLength n : ℤ) * ((maxAttainableLength n : ℤ) - 1) ≤ (n : ℤ) := by
    have : ((maxAttainableLength n * (maxAttainableLength n - 1) : ℕ) : ℤ) =
        (maxAttainableLength n : ℤ) * ((maxAttainableLength n : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
    exact this ▸ (Int.ofNat_le.mpr hmul)
  linarith

/-- The cyclicity index of `longestAttainablePartition hn` satisfies `0 ≤ c(λ) < √(4n + 1)`. -/
theorem cyclicityIndex_longestAttainablePartition_lt_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) ≤ ((cyclicityIndex (longestAttainablePartition hn)) : ℝ) ∧
      ((cyclicityIndex (longestAttainablePartition hn)) : ℝ) < Real.sqrt (4 * (n : ℝ) + 1) := by
  have hc_nonneg : 0 ≤ (cyclicityIndex (longestAttainablePartition hn)) :=
    zero_le_cyclicityIndex_of_isAttainable (isAttainable_longestAttainablePartition hn)
  refine ⟨by exact_mod_cast hc_nonneg, ?_⟩
  rw [cyclicityIndex_longestAttainablePartition_eq hn]
  set r := maxAttainableLength n
  have hr1 : 1 ≤ r := one_le_maxAttainableLength n
  have hmul : r * (r - 1) ≤ n := maxAttainableLength_mul_pred_le n
  have hlt : n < (r + 1) * r := lt_succ_mul_maxAttainableLength n
  rcases eq_or_lt_of_le hmul with heq | hstrict
  · have hzero : (((n : ℤ) - (r : ℤ) * ((r : ℤ) - 1) : ℤ) : ℝ) = 0 := by
      have hcast : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
      rw [← hcast, heq, sub_self, Int.cast_zero]
    rw [hzero]
    positivity
  · refine Real.lt_sqrt_of_sq_lt ?_
    have hdiff_le : (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) ≤ 2 * (r : ℝ) - 1 := by
      have hsucc : (r + 1) * r = r * (r - 1) + 2 * r := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
        ring
      have hn_le : n ≤ r * (r - 1) + 2 * r - 1 := by omega
      have hn_leR : (n : ℝ) ≤ ((r * (r - 1) : ℕ) : ℝ) + 2 * (r : ℝ) - 1 := by
        have h1 : n + 1 ≤ r * (r - 1) + 2 * r := by omega
        have h1R : (n : ℝ) + 1 ≤ ((r * (r - 1) : ℕ) : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h1
        linarith
      have hcast : ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
      rw [hcast] at hn_leR
      linarith
    have hdiff_nonneg : 0 ≤ (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) := by
      have hcast : ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
      have : ((r * (r - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
      linarith
    have hsq_le :
        ((n : ℝ) - (r : ℝ) * ((r : ℝ) - 1)) ^ 2 ≤ (2 * (r : ℝ) - 1) ^ 2 := by
      have hr2 : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      nlinarith
    have hstrictR : 4 * (r : ℝ) * ((r : ℝ) - 1) + 1 < 4 * (n : ℝ) + 1 := by
      have hcast : ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
      have hltR : ((r * (r - 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hstrict
      rw [hcast] at hltR
      linarith
    have hid : (2 * (r : ℝ) - 1) ^ 2 = 4 * (r : ℝ) * ((r : ℝ) - 1) + 1 := by ring
    push_cast
    linarith

/-- For every `n ≥ 1`, there exists an attainable partition of `n` of length
`maxAttainableLength n` with cyclicity index in `[0, √(4n + 1))`. -/
theorem exists_isAttainable_length_eq_maxAttainableLength {n : ℕ} (hn : 1 ≤ n) :
    ∃ lam : n.Partition,
      (IsAttainable lam) ∧
        (sortedParts lam).length = maxAttainableLength n ∧
        (0 : ℝ) ≤ ((cyclicityIndex lam) : ℝ) ∧
        ((cyclicityIndex lam) : ℝ) < Real.sqrt (4 * (n : ℝ) + 1) :=
  ⟨longestAttainablePartition hn,
    isAttainable_longestAttainablePartition hn,
    length_longestAttainablePartition hn,
    (cyclicityIndex_longestAttainablePartition_lt_sqrt hn).1,
    (cyclicityIndex_longestAttainablePartition_lt_sqrt hn).2⟩

/-- Non-uniqueness at `n = 14`: both `(11, 1, 1, 1)` (the partition `longestAttainablePartition`,
with `c = 2`) and `(10, 2, 1, 1)` (with `c = 0`) are attainable partitions realizing the maximal
length `maxAttainableLength 14 = 4`. -/
theorem example_fourteen_length_four :
    ∃ lam₁ lam₂ : (14 : ℕ).Partition,
      lam₁ = longestAttainablePartition (Nat.le_add_left 1 13) ∧
      (sortedParts lam₁) = [11, 1, 1, 1] ∧
      (sortedParts lam₂) = [10, 2, 1, 1] ∧
      (IsAttainable lam₁) ∧
      (IsAttainable lam₂) ∧
      (sortedParts lam₁).length = 4 ∧
      (sortedParts lam₂).length = 4 ∧
      maxAttainableLength 14 = 4 ∧
      (cyclicityIndex lam₁) = 2 ∧
      (cyclicityIndex lam₂) = 0 := by
  have h14 : (1 : ℕ) ≤ 14 := Nat.le_add_left 1 13
  let lam₁ : (14 : ℕ).Partition := longestAttainablePartition h14
  let lam₂ : (14 : ℕ).Partition :=
    Equiv.cast (congrArg Nat.Partition (by norm_num : [10, 2, 1, 1].sum = 14))
      (ofPosList [10, 2, 1, 1] (by simp))
  have hs₁ : (sortedParts lam₁) = [11, 1, 1, 1] := by
    dsimp [lam₁]
    rw [sortedParts_longestAttainablePartition h14, maxAttainableLength_fourteen]
    decide
  have hs₂ : (sortedParts lam₂) = [10, 2, 1, 1] := by
    dsimp only [lam₂]
    rw [sortedParts_equivCast, sortedParts_ofPosList _ (by simp)]
    norm_num
  have hc₁ : (cyclicityIndex lam₁) = 2 := by
    rw [cyclicityIndex_eq_head_sub_tail hs₁]
    simp [Fin.sum_univ_three]
  have hc₂ : (cyclicityIndex lam₂) = 0 := by
    rw [cyclicityIndex_eq_head_sub_tail hs₂]
    simp [Fin.sum_univ_three]
  have hatt₁ : (IsAttainable lam₁) := (isAttainable_iff lam₁).mpr (by omega)
  have hatt₂ : (IsAttainable lam₂) := (isAttainable_iff lam₂).mpr (by omega)
  have hlen₁ : (sortedParts lam₁).length = 4 := by rw [hs₁]; rfl
  have hlen₂ : (sortedParts lam₂).length = 4 := by rw [hs₂]; rfl
  exact ⟨lam₁, lam₂, rfl, hs₁, hs₂, hatt₁, hatt₂, hlen₁, hlen₂,
    maxAttainableLength_fourteen, hc₁, hc₂⟩

/-! ### 4. Square-root interval bounds and characterization -/

/-- For every `n : ℕ`, `⌊√n⌋₊ ≤ maxAttainableLength n`. -/
theorem floor_sqrt_le_maxAttainableLength (n : ℕ) :
    Nat.floor (Real.sqrt (n : ℝ)) ≤ maxAttainableLength n := by
  rw [le_maxAttainableLength_iff, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  calc
    Nat.sqrt n * (Nat.sqrt n - 1)
      ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = (Nat.sqrt n) ^ 2 := (sq (Nat.sqrt n)).symm
    _ ≤ n := Nat.sqrt_le' n

/-- For every `n : ℕ`, `maxAttainableLength n ≤ ⌊√n⌋₊ + 1`. -/
theorem maxAttainableLength_le_floor_sqrt_add_one (n : ℕ) :
    maxAttainableLength n ≤ Nat.floor (Real.sqrt (n : ℝ)) + 1 := by
  by_contra! h
  have hge : Nat.floor (Real.sqrt (n : ℝ)) + 2 ≤ maxAttainableLength n := h
  rw [le_maxAttainableLength_iff, Real.nat_floor_real_sqrt_eq_nat_sqrt] at hge
  have hlt : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hquad : (Nat.sqrt n + 1) ^ 2 ≤ (Nat.sqrt n + 2) * (Nat.sqrt n + 2 - 1) := by
    have : Nat.sqrt n + 2 - 1 = Nat.sqrt n + 1 := by omega
    rw [this, sq]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- `maxAttainableLength n = ⌊√n⌋₊ + 1` if and only if `⌊√n⌋₊² + ⌊√n⌋₊ ≤ n`. -/
theorem maxAttainableLength_eq_floor_sqrt_add_one_iff_le (n : ℕ) :
    maxAttainableLength n = Nat.floor (Real.sqrt (n : ℝ)) + 1 ↔
      (Nat.floor (Real.sqrt (n : ℝ))) ^ 2 + Nat.floor (Real.sqrt (n : ℝ)) ≤ n := by
  have hle := maxAttainableLength_le_floor_sqrt_add_one n
  rw [le_antisymm_iff, and_iff_right hle, le_maxAttainableLength_iff, Nat.add_sub_cancel]
  have hid :
      (Nat.floor (Real.sqrt (n : ℝ)) + 1) * Nat.floor (Real.sqrt (n : ℝ)) =
        (Nat.floor (Real.sqrt (n : ℝ))) ^ 2 + Nat.floor (Real.sqrt (n : ℝ)) := by
    ring
  rw [hid]

/-- `maxAttainableLength n = ⌊√n⌋₊` if and only if `n < ⌊√n⌋₊² + ⌊√n⌋₊`. -/
theorem maxAttainableLength_eq_floor_sqrt_iff_lt (n : ℕ) :
    maxAttainableLength n = Nat.floor (Real.sqrt (n : ℝ)) ↔
      n < (Nat.floor (Real.sqrt (n : ℝ))) ^ 2 + Nat.floor (Real.sqrt (n : ℝ)) := by
  have h1 := floor_sqrt_le_maxAttainableLength n
  have h2 := maxAttainableLength_le_floor_sqrt_add_one n
  have hiff :
      maxAttainableLength n = Nat.floor (Real.sqrt (n : ℝ)) ↔
        maxAttainableLength n ≠ Nat.floor (Real.sqrt (n : ℝ)) + 1 := by
    omega
  rw [hiff, ne_eq, maxAttainableLength_eq_floor_sqrt_add_one_iff_le, not_le]

private theorem fract_sqrt_add_quarter (n : ℕ) :
    Int.fract (Real.sqrt ((n : ℝ) + 1 / 4)) =
      Real.sqrt ((n : ℝ) + 1 / 4) - (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) := by
  let s := Nat.floor (Real.sqrt (n : ℝ))
  have hs : s = Nat.sqrt n := Real.nat_floor_real_sqrt_eq_nat_sqrt
  have h1 : s ^ 2 ≤ n := by rw [hs]; exact Nat.sqrt_le' n
  have h2 : n < (s + 1) ^ 2 := by rw [hs]; exact Nat.lt_succ_sqrt' n
  have hle : ((s : ℤ) : ℝ) ≤ Real.sqrt ((n : ℝ) + 1 / 4) := by
    rw [Int.cast_natCast]
    refine (Real.le_sqrt (Nat.cast_nonneg s) (by positivity)).mpr ?_
    have h1R : (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hlt : Real.sqrt ((n : ℝ) + 1 / 4) < ((s : ℤ) : ℝ) + 1 := by
    rw [Int.cast_natCast]
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have h2' : n ≤ s ^ 2 + 2 * s := by
      have : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      omega
    have h2R : (n : ℝ) ≤ (s : ℝ) ^ 2 + 2 * (s : ℝ) := by exact_mod_cast h2'
    linarith [show ((s : ℝ) + 1) ^ 2 = (s : ℝ) ^ 2 + 2 * (s : ℝ) + 1 by ring]
  have hfloor : ⌊Real.sqrt ((n : ℝ) + 1 / 4)⌋ = (s : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hle, hlt⟩
  rw [← Int.self_sub_floor, hfloor, Int.cast_natCast]

private theorem half_le_fract_sqrt_add_quarter_iff (n : ℕ) :
    1 / 2 ≤ Int.fract (Real.sqrt ((n : ℝ) + 1 / 4)) ↔
      (Nat.floor (Real.sqrt (n : ℝ))) ^ 2 + Nat.floor (Real.sqrt (n : ℝ)) ≤ n := by
  rw [fract_sqrt_add_quarter]
  let s := Nat.floor (Real.sqrt (n : ℝ))
  have hiff :
      1 / 2 ≤ Real.sqrt ((n : ℝ) + 1 / 4) - (s : ℝ) ↔
        ((s : ℝ) + 1 / 2) ^ 2 ≤ (n : ℝ) + 1 / 4 := by
    rw [le_sub_iff_add_le', Real.le_sqrt (by positivity) (by positivity)]
  rw [hiff]
  have hid : ((s : ℝ) + 1 / 2) ^ 2 = ((s ^ 2 + s : ℕ) : ℝ) + 1 / 4 := by
    push_cast
    ring
  rw [hid, add_le_add_iff_right, Nat.cast_le]

/-- `maxAttainableLength n = ⌊√n⌋₊ + 1` if and only if `1 / 2 ≤ Int.fract (√(n + 1 / 4))`. -/
theorem maxAttainableLength_eq_floor_sqrt_add_one_iff (n : ℕ) :
    maxAttainableLength n = Nat.floor (Real.sqrt (n : ℝ)) + 1 ↔
      1 / 2 ≤ Int.fract (Real.sqrt ((n : ℝ) + 1 / 4)) := by
  rw [maxAttainableLength_eq_floor_sqrt_add_one_iff_le, half_le_fract_sqrt_add_quarter_iff]

/-- `maxAttainableLength n = ⌊√n⌋₊` if and only if `Int.fract (√(n + 1 / 4)) < 1 / 2`. -/
theorem maxAttainableLength_eq_floor_sqrt_iff (n : ℕ) :
    maxAttainableLength n = Nat.floor (Real.sqrt (n : ℝ)) ↔
      Int.fract (Real.sqrt ((n : ℝ) + 1 / 4)) < 1 / 2 := by
  rw [maxAttainableLength_eq_floor_sqrt_iff_lt, ← not_le, ← half_le_fract_sqrt_add_quarter_iff,
    not_le]

/-- For `1 ≤ k`, `maxAttainableLength (k ^ 2) = k`. -/
theorem maxAttainableLength_sq {k : ℕ} (hk : 1 ≤ k) :
    maxAttainableLength (k ^ 2) = k := by
  refine (maxAttainableLength_eq_iff (k ^ 2) k).mpr ⟨?_, ?_⟩
  · calc
      k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      _ = k ^ 2 := (sq k).symm
  · have h : (k + 1) * k = k ^ 2 + k := by ring
    omega

/-- For `1 ≤ k`, `maxAttainableLength (k ^ 2) = ⌊√(k ^ 2)⌋₊`. -/
theorem maxAttainableLength_sq_eq_floor_sqrt {k : ℕ} (hk : 1 ≤ k) :
    maxAttainableLength (k ^ 2) = Nat.floor (Real.sqrt ((k ^ 2 : ℕ) : ℝ)) := by
  rw [maxAttainableLength_sq hk, Real.nat_floor_real_sqrt_eq_nat_sqrt, Nat.sqrt_eq']

/-- For `2 ≤ k`, `maxAttainableLength (k ^ 2 - 1) = k`. -/
theorem maxAttainableLength_sq_sub_one {k : ℕ} (hk : 2 ≤ k) :
    maxAttainableLength (k ^ 2 - 1) = k := by
  refine (maxAttainableLength_eq_iff (k ^ 2 - 1) k).mpr ⟨?_, ?_⟩
  · have h1 : k * (k - 1) = k ^ 2 - k := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← sq]
    omega
  · have h : (k + 1) * k = k ^ 2 + k := by ring
    omega

/-- For `2 ≤ k`, `maxAttainableLength (k ^ 2 - 1) = ⌊√(k ^ 2 - 1)⌋₊ + 1`. -/
theorem maxAttainableLength_sq_sub_one_eq_floor_sqrt_add_one {k : ℕ} (hk : 2 ≤ k) :
    maxAttainableLength (k ^ 2 - 1) = Nat.floor (Real.sqrt ((k ^ 2 - 1 : ℕ) : ℝ)) + 1 := by
  rw [maxAttainableLength_sq_sub_one hk, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  have hsqrt : Nat.sqrt (k ^ 2 - 1) = k - 1 := by
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.sqrt_lt']
      have hk1 : 1 ≤ k ^ 2 := by nlinarith
      have hsucc : (k - 1).succ = k := by omega
      rw [hsucc]
      omega
    · rw [Nat.le_sqrt']
      have h2k : 2 * k ≤ k ^ 2 + 1 := by nlinarith
      have hsub : (k - 1) ^ 2 = k ^ 2 + 1 - 2 * k := by
        zify [show 1 ≤ k by omega, h2k]
        ring
      omega
  rw [hsqrt]
  omega

/-- Concrete check at `n = 15 = 4 ^ 2 - 1` demonstrating the Section 4 source erratum:
`maxAttainableLength 15 = ⌊√15⌋₊ + 1`, whereas `Int.fract (√15 + 1 / 4) < 1 / 2` (so the
literal `√n + 1 / 4` expression in the source disagrees with `√(n + 1 / 4)`). -/
theorem example_fifteen_fract_source_note :
    maxAttainableLength 15 = Nat.floor (Real.sqrt (15 : ℝ)) + 1 ∧
      Int.fract (Real.sqrt (15 : ℝ) + 1 / 4) < 1 / 2 := by
  have hlen : maxAttainableLength 15 = Nat.floor (Real.sqrt (15 : ℝ)) + 1 := by
    simpa using maxAttainableLength_sq_sub_one_eq_floor_sqrt_add_one (k := 4) (by norm_num)
  have hlo : (4 : ℝ) ≤ Real.sqrt (15 : ℝ) + 1 / 4 := by
    have hsq : (15 : ℝ) / 4 ≤ Real.sqrt (15 : ℝ) := by
      refine (Real.le_sqrt (by norm_num) (by norm_num)).mpr ?_
      norm_num
    linarith
  have hhi : Real.sqrt (15 : ℝ) + 1 / 4 < (4 : ℝ) + 1 / 2 := by
    have hsq : Real.sqrt (15 : ℝ) < 4 := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      norm_num
    linarith
  have hfloor : ⌊Real.sqrt (15 : ℝ) + 1 / 4⌋ = 4 :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by linarith⟩
  have hfract : Int.fract (Real.sqrt (15 : ℝ) + 1 / 4) < 1 / 2 := by
    rw [← Int.self_sub_floor, hfloor]
    linarith
  exact ⟨hlen, hfract⟩

end Papers.arxiv_2111_12031

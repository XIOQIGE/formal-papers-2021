module

/- Source paper attribution (adapted work):
Hartosh Singh Bal and Gaurav Bhatnagar, "Stanley--Elder--Fine theorems for colored partitions",
arXiv:2102.03486 (submitted 2021-02-05, updated 2021-03-04), https://arxiv.org/abs/2102.03486.
Copyright © 2021 Hartosh Singh Bal and Gaurav Bhatnagar.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2102_03486.OddDistinctCount
public import Papers.arxiv_2102_03486.ColoredAtLeast

/-!
# Odd-Part and Distinct-Part Colored Partition Frequencies and Stanley--Elder--Fine Theorems

Formalization of the frequency, at-least-`k` occurrence, recurrence, Stanley--Elder--Fine, `b = 1`
specialization, concrete evaluation, and counterexample results from Section 4 (``)
of Hartosh Singh Bal and Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for colored partitions*
(`arXiv:2102.03486`, revised 2021-03-04).

## Main declarations

- $b$-colored odd-part frequencies and at-least-`k` occurrences (`Combinatorics.ColoredPartition`):
  - `Papers.arxiv_2102_03486.bOddTotalFreq`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_even`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_rec`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_eq_mul_sum`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_eq_ite_mul_sum`.
  - `Papers.arxiv_2102_03486.bOddTotalAtLeast`,
    `Papers.arxiv_2102_03486.bOddTotalAtLeast_eq_sum_filter_odd`,
    `Papers.arxiv_2102_03486.bOddTotalAtLeast_eq_sum`,
    `Papers.arxiv_2102_03486.bOddTotalAtLeast_eq_mul_sum`,
    `Papers.arxiv_2102_03486.bOddTotalAtLeast_sub_eq_sum_filter_even`,
    `Papers.arxiv_2102_03486.bOddTotalAtLeast_sub_eq_sum`.
  - `Papers.arxiv_2102_03486.stanleyElderFine_bOdd`,
    `Papers.arxiv_2102_03486.ordOddTotalFreq`,
    `Papers.arxiv_2102_03486.ordOddTotalAtLeast`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_one`,
    `Papers.arxiv_2102_03486.bOddTotalAtLeast_one`,
    `Papers.arxiv_2102_03486.stanleyElderFine_ordOdd`.
- $b$-colored distinct-part frequencies and odd-vs-distinct Stanley--Elder--Fine theorems:
  - `Papers.arxiv_2102_03486.bDistinctPartFreq`,
    `Papers.arxiv_2102_03486.bDistinctPartFreq_eq_card_filter`,
    `Papers.arxiv_2102_03486.bDistinctPartFreq_rec`,
    `Papers.arxiv_2102_03486.bDistinctPartFreq_eq_sub`.
  - `Papers.arxiv_2102_03486.bDistinctTotalFreq`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_eq_sum_bDistinctPartFreq`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_rec`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_eq_sub`.
  - `Papers.arxiv_2102_03486.stanleyElderFine_bDistinct`,
    `Papers.arxiv_2102_03486.intCast_stanleyElderFine_bDistinct`,
    `Papers.arxiv_2102_03486.bOddTotalAtLeast_sub_le`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_eq_bOddTotalAtLeast_sub`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_add_even_eq_odd`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_eq_sum_odd_sub_even`,
    `Papers.arxiv_2102_03486.natCast_bDistinctTotalFreq_eq_alternating_sum`.
- Specializations at $b = 1$ (`Nat.Partition.distincts`, `Nat.Partition.odds`):
  - `Papers.arxiv_2102_03486.ordDistinctTotalFreq`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_one`,
    `Papers.arxiv_2102_03486.stanleyElderFine_ordDistinct`,
    `Papers.arxiv_2102_03486.intCast_stanleyElderFine_ordDistinct`,
    `Papers.arxiv_2102_03486.ordDistinctTotalFreq_eq_sub`.
- Concrete non-vacuity, evaluation, and sharpness/counterexample witnesses:
  - `Papers.arxiv_2102_03486.exampleColoredDistinct11`,
    `Papers.arxiv_2102_03486.exampleColoredDistinct11_spec`,
    `Papers.arxiv_2102_03486.bOddCount_const_two_small`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_two_three_eleven`,
    `Papers.arxiv_2102_03486.odd_distinct_witness_four`,
    `Papers.arxiv_2102_03486.not_stanleyElderFine_bOdd_even`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_eq_sum_missing_b_counterexample`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_ne_sum_of_two_le`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 4 (``, `lines 502-567`):
  - ``: `Papers.arxiv_2102_03486.bOddTotalFreq_even`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_rec`.
  - `` (with missing factor $b$ restored):
    `Papers.arxiv_2102_03486.bOddTotalFreq_eq_mul_sum`,
    `Papers.arxiv_2102_03486.bOddTotalFreq_eq_ite_mul_sum`.
  - Unlabelled theorem on odd parts (`lines 521-525`):
    `Papers.arxiv_2102_03486.stanleyElderFine_bOdd`;
    $b = 1$ remark (`lines 526-528`): `Papers.arxiv_2102_03486.stanleyElderFine_ordOdd`.
  - ``: `Papers.arxiv_2102_03486.bOddTotalAtLeast_eq_sum`,
    `Papers.arxiv_2102_03486.bOddTotalAtLeast_eq_mul_sum`.
  - Example `3_1 + 3_2 + 5_2` (`lines 546-547`):
    `Papers.arxiv_2102_03486.exampleColoredDistinct11`,
    `Papers.arxiv_2102_03486.exampleColoredDistinct11_spec`.
  - ``: `Papers.arxiv_2102_03486.bDistinctPartFreq_rec`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_rec`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_eq_sub`.
  - ``:
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_eq_sum_odd_sub_even`,
    `Papers.arxiv_2102_03486.natCast_bDistinctTotalFreq_eq_alternating_sum`.
  - ``: `Papers.arxiv_2102_03486.stanleyElderFine_bDistinct`,
    `Papers.arxiv_2102_03486.intCast_stanleyElderFine_bDistinct`,
    `Papers.arxiv_2102_03486.bDistinctTotalFreq_eq_bOddTotalAtLeast_sub`;
    $b = 1$ remark (`lines 565-566`): `Papers.arxiv_2102_03486.stanleyElderFine_ordDistinct`,
    `Papers.arxiv_2102_03486.intCast_stanleyElderFine_ordDistinct`.

## Formalization notes

- In `main.tex` (`arXiv:2102.03486`, `line 513`,
  `\eqref{freq-odd-h-b}`), the odd-case display for `F_k^o(n)` omits the leading factor `b`:
  it prints `h(n - k) + h(n - 2k) + h(n - 3k) + \cdots` rather than
  `b(h(n - k) + h(n - 2k) + h(n - 3k) + \cdots)`. Whenever `b ≥ 2`, `k` is odd, and `k ≤ n`,
  the printed sum is strictly smaller than `F_k^o(n)` (proved in general by
  `Papers.arxiv_2102_03486.bOddTotalFreq_ne_sum_of_two_le`, and concretely at
  `b = 2, k = 1, n = 1`, where `F_1^o(1) = 2 ≠ 1 = h(0)`, verified in
  `Papers.arxiv_2102_03486.bOddTotalFreq_eq_sum_missing_b_counterexample`). The repaired
  identities are proved in `Papers.arxiv_2102_03486.bOddTotalFreq_eq_mul_sum` and
  `Papers.arxiv_2102_03486.bOddTotalFreq_eq_ite_mul_sum`, and all downstream theorems in
  Section 4 (`lines 521-525` and `561-564`) hold as stated.
- Minor typographical omissions in intermediate lines of Section 4 (`F^o(n-k)` missing subscript
  `k` on `line 507`, `G_k^o + G_k^o(n-k)` missing `(n)` on `line 541`, and `F_{k_c}(n)` instead
  of `F_{k_c}^d(n-k)` on `line 557`) have unambiguous intended meanings matching the surrounding
  text.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics

private lemma count_map_fst_eq_count_zero {s : Multiset (ℕ × ℕ)} (hs : ∀ p ∈ s, p.2 = 0)
    (m : ℕ) : (s.map Prod.fst).count m = s.count (m, 0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a.2 = 0 := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih']
    rcases a with ⟨a1, a2⟩
    dsimp only at ha
    subst ha
    simp [Prod.ext_iff]

/-! ### Part 1: b-Colored Odd-Part Frequencies, At-Least Counts, and Stanley--Elder--Fine -/

/-- Total frequency `F_k^o(n)` of part size `k` across all `b`-colored partitions of `n` into odd
parts. -/
noncomputable def bOddTotalFreq (b k n : ℕ) : ℕ :=
  coloredTotalFreq (oddColorBounds b) k n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bOddTotalFreq`. -/
theorem bOddTotalFreq_def (b k n : ℕ) :
    bOddTotalFreq b k n = coloredTotalFreq (oddColorBounds b) k n :=
  rfl

/-- At `n = 0`, `bOddTotalFreq b k 0 = 0`. -/
@[simp, grind =] theorem bOddTotalFreq_zero_right (b k : ℕ) :
    bOddTotalFreq b k 0 = 0 := by
  rw [bOddTotalFreq_def, coloredTotalFreq_zero_right]

/-- At `k = 0`, `bOddTotalFreq b 0 n = 0`. -/
@[simp, grind =] theorem bOddTotalFreq_zero_mid (b n : ℕ) :
    bOddTotalFreq b 0 n = 0 := by
  rw [bOddTotalFreq_def, coloredTotalFreq_zero_left]

/-- At `b = 0`, `bOddTotalFreq 0 k n = 0`. -/
@[simp, grind =] theorem bOddTotalFreq_zero_left (k n : ℕ) :
    bOddTotalFreq 0 k n = 0 := by
  rw [bOddTotalFreq_def, coloredTotalFreq_eq_sum_coloredTotalPartFreq]
  simp

/-- If `n < k`, then `bOddTotalFreq b k n = 0`. -/
theorem bOddTotalFreq_eq_zero_of_lt {b k n : ℕ} (h : n < k) :
    bOddTotalFreq b k n = 0 := by
  rw [bOddTotalFreq_def]
  exact coloredTotalFreq_eq_zero_of_lt h

/-- When `k` is even, no part of size `k` occurs in any odd-part partition, so
`bOddTotalFreq b k n = 0`. -/
theorem bOddTotalFreq_even (b : ℕ) {k : ℕ} (hk : Even k) (n : ℕ) :
    bOddTotalFreq b k n = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact bOddTotalFreq_zero_mid b n
  · rw [bOddTotalFreq_def, coloredTotalFreq_eq_mul_sum _ hkpos n,
      oddColorBounds_of_even hk, zero_mul]

/-- Insertion-erasure recurrence for `bOddTotalFreq`: when `k` is odd and `k ≤ n`,
`bOddTotalFreq b k n = bOddTotalFreq b k (n - k) + b * bOddCount b (n - k)`. -/
theorem bOddTotalFreq_rec (b : ℕ) {k n : ℕ} (hk : Odd k) (hkn : k ≤ n) :
    bOddTotalFreq b k n = bOddTotalFreq b k (n - k) + b * bOddCount b (n - k) := by
  rw [bOddTotalFreq_def, bOddTotalFreq_def, bOddCount_def,
    coloredTotalFreq_rec (oddColorBounds b) hk.pos hkn, oddColorBounds_of_odd hk]

/-- Sum formula for `bOddTotalFreq`: when `k` is odd,
`bOddTotalFreq b k n = b * ∑ j ∈ Finset.Icc 1 (n / k), bOddCount b (n - j * k)`. -/
theorem bOddTotalFreq_eq_mul_sum (b : ℕ) {k : ℕ} (hk : Odd k) (n : ℕ) :
    bOddTotalFreq b k n = b * ∑ j ∈ Finset.Icc 1 (n / k), bOddCount b (n - j * k) := by
  rw [bOddTotalFreq_def, coloredTotalFreq_eq_mul_sum (oddColorBounds b) hk.pos n,
    oddColorBounds_of_odd hk]
  rfl

/-- Piecewise repaired formula for `bOddTotalFreq` matching `\eqref{freq-odd-h-b}` (`main.tex`
lines 511-517) with the missing leading factor `b` restored. -/
theorem bOddTotalFreq_eq_ite_mul_sum (b k n : ℕ) :
    bOddTotalFreq b k n =
      if Odd k then b * ∑ j ∈ Finset.Icc 1 (n / k), bOddCount b (n - j * k) else 0 := by
  by_cases hk : Odd k
  · rw [ite_eq_left hk, bOddTotalFreq_eq_mul_sum b hk n]
  · rw [ite_eq_right hk, bOddTotalFreq_even b (Nat.not_odd_iff_even.mp hk) n]

/-- Total count `G_k^o(n)` of odd colored parts appearing at least `k` times across all
`b`-colored partitions of `n` into odd parts. -/
noncomputable def bOddTotalAtLeast (b k n : ℕ) : ℕ :=
  coloredTotalAtLeast (oddColorBounds b) k n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bOddTotalAtLeast`. -/
theorem bOddTotalAtLeast_def (b k n : ℕ) :
    bOddTotalAtLeast b k n = coloredTotalAtLeast (oddColorBounds b) k n :=
  rfl

/-- At `n = 0`, `bOddTotalAtLeast b k 0 = 0`. -/
@[simp, grind =] theorem bOddTotalAtLeast_zero_right (b k : ℕ) :
    bOddTotalAtLeast b k 0 = 0 := by
  rw [bOddTotalAtLeast_def, coloredTotalAtLeast_zero_right]

/-- At `b = 0`, `bOddTotalAtLeast 0 k n = 0`. -/
@[simp, grind =] theorem bOddTotalAtLeast_zero_left (k n : ℕ) :
    bOddTotalAtLeast 0 k n = 0 := by
  rw [bOddTotalAtLeast_def, coloredTotalAtLeast_def]
  refine Finset.sum_eq_zero fun Λ _ ↦ ?_
  rw [coloredAtLeast_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exfalso
  have hc := Λ.parts_color (Multiset.mem_toFinset.mp hp)
  simp at hc

/-- If `n < k`, then `bOddTotalAtLeast b k n = 0`. -/
theorem bOddTotalAtLeast_eq_zero_of_lt {b k n : ℕ} (h : n < k) :
    bOddTotalAtLeast b k n = 0 := by
  rw [bOddTotalAtLeast_def]
  exact coloredTotalAtLeast_eq_zero_of_lt h

/-- Odd-filtered sum form of `bOddTotalAtLeast`: for all `1 ≤ k`,
`bOddTotalAtLeast b k n = ∑ m ∈ (Finset.Icc 1 (n / k)).filter Odd, b * bOddCount b (n - m * k)`.
-/
theorem bOddTotalAtLeast_eq_sum_filter_odd (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bOddTotalAtLeast b k n =
      ∑ m ∈ (Finset.Icc 1 (n / k)).filter Odd, b * bOddCount b (n - m * k) := by
  rw [bOddTotalAtLeast_def, coloredTotalAtLeast_eq_sum (oddColorBounds b) hk n, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : Odd m
  · rw [ite_eq_left hm, oddColorBounds_of_odd hm, bOddCount_def]
  · rw [ite_eq_right hm, oddColorBounds_of_even (Nat.not_odd_iff_even.mp hm), zero_mul]

/-- Explicit odd-index sum formula for `bOddTotalAtLeast`: for all `1 ≤ k` (even or odd) and `n`,
`bOddTotalAtLeast b k n` equals
`∑ j ∈ Finset.Icc 1 ((n / k + 1) / 2), b * bOddCount b (n - (2 * j - 1) * k)`. -/
theorem bOddTotalAtLeast_eq_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bOddTotalAtLeast b k n =
      ∑ j ∈ Finset.Icc 1 ((n / k + 1) / 2), b * bOddCount b (n - (2 * j - 1) * k) := by
  rw [bOddTotalAtLeast_eq_sum_filter_odd b hk n]
  refine (Finset.sum_bij (fun j _ ↦ 2 * j - 1) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j - 1, by omega⟩⟩
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨t, rfl⟩ := hm.2
    exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Factored odd-index sum formula for `bOddTotalAtLeast` when `1 ≤ k`. -/
theorem bOddTotalAtLeast_eq_mul_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bOddTotalAtLeast b k n =
      b * ∑ j ∈ Finset.Icc 1 ((n / k + 1) / 2), bOddCount b (n - (2 * j - 1) * k) := by
  rw [bOddTotalAtLeast_eq_sum b hk n, ← Finset.mul_sum]

/-- Even-filtered sum form of `bOddTotalAtLeast b k (n - k)` for `1 ≤ k ≤ n`. -/
theorem bOddTotalAtLeast_sub_eq_sum_filter_even (b : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bOddTotalAtLeast b k (n - k) =
      ∑ m ∈ (Finset.Icc 1 (n / k)).filter Even, b * bOddCount b (n - m * k) := by
  rw [bOddTotalAtLeast_eq_sum_filter_odd b hk (n - k)]
  have hdiv : (n - k) / k + 1 = n / k := by
    rw [← Nat.add_div_right (n - k) hk, Nat.sub_add_cancel hkn]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm.2.add_one⟩
  · intro _ _ _ _ h; omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    have hr2 : 2 ≤ r := by
      rcases hr.2 with ⟨t, ht⟩
      omega
    refine ⟨r - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    obtain ⟨t, rfl⟩ := hr.2
    exact ⟨t - 1, by omega⟩
  · intro m _
    rw [Nat.sub_sub, add_mul, one_mul, add_comm k]

/-- Even-index sum formula for `bOddTotalAtLeast b k (n - k)` valid for all `1 ≤ k` and `n`. -/
theorem bOddTotalAtLeast_sub_eq_sum (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bOddTotalAtLeast b k (n - k) =
      ∑ j ∈ Finset.Icc 1 ((n / k) / 2), b * bOddCount b (n - (2 * j) * k) := by
  rcases lt_or_ge n k with hlt | hle
  · have hdiv : n / k = 0 := Nat.div_eq_of_lt hlt
    rw [Nat.sub_eq_zero_of_le hlt.le, bOddTotalAtLeast_zero_right, hdiv]
    simp
  · rw [bOddTotalAtLeast_sub_eq_sum_filter_even b hk hle]
    refine (Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
    · intro _ _ _ _ h; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨t, rfl⟩ := hm.2
      exact ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro _ _; rfl

/-- **Stanley--Elder--Fine theorem for `b`-colored odd-part partitions**: for every odd `k` and
all `b, n : ℕ`, `bOddTotalFreq b k n = bOddTotalAtLeast b k n + bOddTotalAtLeast b k (n - k)`. -/
theorem stanleyElderFine_bOdd (b : ℕ) {k : ℕ} (hk : Odd k) (n : ℕ) :
    bOddTotalFreq b k n = bOddTotalAtLeast b k n + bOddTotalAtLeast b k (n - k) := by
  have hk1 : 1 ≤ k := hk.pos
  rcases lt_or_ge n k with hlt | hle
  · rw [bOddTotalFreq_eq_zero_of_lt hlt, bOddTotalAtLeast_eq_zero_of_lt hlt,
      Nat.sub_eq_zero_of_le hlt.le, bOddTotalAtLeast_zero_right]
  · rw [bOddTotalFreq_eq_mul_sum b hk n, Finset.mul_sum,
      bOddTotalAtLeast_eq_sum_filter_odd b hk1 n,
      bOddTotalAtLeast_sub_eq_sum_filter_even b hk1 hle]
    have heven :
        (Finset.Icc 1 (n / k)).filter Even = (Finset.Icc 1 (n / k)).filter (fun m ↦ ¬ Odd m) :=
      Finset.filter_congr fun m _ ↦ Nat.not_odd_iff_even.symm
    rw [heven, Finset.sum_filter_add_sum_filter_not]

/-- Total frequency of part size `k` summed over all ordinary odd-part integer partitions
`Nat.Partition.odds n`. -/
noncomputable def ordOddTotalFreq (k n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.odds n, ordFreq p k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordOddTotalFreq`. -/
theorem ordOddTotalFreq_def (k n : ℕ) :
    ordOddTotalFreq k n = ∑ p ∈ Nat.Partition.odds n, ordFreq p k :=
  rfl

/-- At `n = 0`, `ordOddTotalFreq k 0 = 0`. -/
@[simp, grind =] theorem ordOddTotalFreq_zero_right (k : ℕ) :
    ordOddTotalFreq k 0 = 0 := by
  simp [ordOddTotalFreq_def]

/-- At `k = 0`, `ordOddTotalFreq 0 n = 0`. -/
@[simp, grind =] theorem ordOddTotalFreq_zero_left (n : ℕ) :
    ordOddTotalFreq 0 n = 0 := by
  simp [ordOddTotalFreq_def]

/-- Total count of part sizes occurring at least `k` times across all ordinary odd-part integer
partitions `Nat.Partition.odds n`. -/
noncomputable def ordOddTotalAtLeast (k n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.odds n, ordAtLeast p k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordOddTotalAtLeast`. -/
theorem ordOddTotalAtLeast_def (k n : ℕ) :
    ordOddTotalAtLeast k n = ∑ p ∈ Nat.Partition.odds n, ordAtLeast p k :=
  rfl

/-- At `n = 0`, `ordOddTotalAtLeast k 0 = 0`. -/
@[simp, grind =] theorem ordOddTotalAtLeast_zero_right (k : ℕ) :
    ordOddTotalAtLeast k 0 = 0 := by
  simp [ordOddTotalAtLeast_def]

private lemma bOddOneEquiv_all_color_zero {n : ℕ}
    (Λ : ColoredPartition (oddColorBounds 1) n) {p : ℕ × ℕ} (hp : p ∈ Λ.parts) : p.2 = 0 := by
  have hc := Λ.parts_color hp
  rw [oddColorBounds_of_odd (odd_of_mem_oddColorBounds hp)] at hc
  exact Nat.lt_one_iff.mp hc

/-- Bridge at `b = 1`: `bOddTotalFreq 1 k n = ordOddTotalFreq k n`. -/
theorem bOddTotalFreq_one (k n : ℕ) :
    bOddTotalFreq 1 k n = ordOddTotalFreq k n := by
  rw [bOddTotalFreq_def, coloredTotalFreq_def, ordOddTotalFreq_def,
    ← Finset.sum_coe_sort (Nat.Partition.odds n)]
  refine Fintype.sum_equiv (bOddOneEquiv n) _ _ fun Λ ↦ ?_
  rw [coloredSizeFreq_eq_card_filter, ordFreq_def, bOddOneEquiv_apply_parts]
  have hzero : ∀ p ∈ Λ.parts, p.2 = 0 := fun p hp ↦ bOddOneEquiv_all_color_zero Λ hp
  have hfilt : Λ.parts.filter (fun p ↦ p.1 = k) =
      Multiset.replicate (Λ.parts.count (k, 0)) (k, 0) := by
    rw [Multiset.ext]
    intro p
    rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hp : p = (k, 0)
    · subst hp; simp
    · simp only [Ne.symm hp, ↓reduceIte, ite_eq_right_iff]
      intro hpk
      rw [Multiset.count_eq_zero]
      intro hmem
      exact hp (Prod.ext hpk (hzero p hmem))
  rw [hfilt, Multiset.card_replicate, count_map_fst_eq_count_zero hzero k]

/-- Bridge at `b = 1`: `bOddTotalAtLeast 1 k n = ordOddTotalAtLeast k n`. -/
theorem bOddTotalAtLeast_one (k n : ℕ) :
    bOddTotalAtLeast 1 k n = ordOddTotalAtLeast k n := by
  rw [bOddTotalAtLeast_def, coloredTotalAtLeast_def, ordOddTotalAtLeast_def,
    ← Finset.sum_coe_sort (Nat.Partition.odds n)]
  refine Fintype.sum_equiv (bOddOneEquiv n) _ _ fun Λ ↦ ?_
  rw [coloredAtLeast_def, ordAtLeast_def, bOddOneEquiv_apply_parts]
  have hzero : ∀ p ∈ Λ.parts, p.2 = 0 := fun p hp ↦ bOddOneEquiv_all_color_zero Λ hp
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp ⊢
    have hp0 : p.2 = 0 := hzero p hp.1
    refine ⟨Multiset.mem_map_of_mem Prod.fst hp.1, ?_⟩
    rw [count_map_fst_eq_count_zero hzero p.1]
    simpa [← hp0] using hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hp₁ hp₂
    exact Prod.ext heq ((hzero p₁ hp₁.1).trans (hzero p₂ hp₂.1).symm)
  · intro m hm
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_map] at hm
    obtain ⟨⟨p, hp_mem, hp1⟩, hm_cnt⟩ := hm
    have hp0 : p.2 = 0 := hzero p hp_mem
    have hm_mem : (m, 0) ∈ Λ.parts := by
      have hp_eq : p = (m, 0) := Prod.ext hp1 hp0
      rwa [← hp_eq]
    rw [count_map_fst_eq_count_zero hzero m] at hm_cnt
    exact ⟨(m, 0), Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hm_mem, hm_cnt⟩, rfl⟩

/-- Specialization at `b = 1`: for odd `k` and all `n`,
`ordOddTotalFreq k n = ordOddTotalAtLeast k n + ordOddTotalAtLeast k (n - k)`. -/
theorem stanleyElderFine_ordOdd {k : ℕ} (hk : Odd k) (n : ℕ) :
    ordOddTotalFreq k n = ordOddTotalAtLeast k n + ordOddTotalAtLeast k (n - k) := by
  simpa only [bOddTotalFreq_one, bOddTotalAtLeast_one] using stanleyElderFine_bOdd 1 hk n

/-! ### Part 2: Distinct-Part Frequencies and Odd-vs-Distinct Theorem -/

/-- Frequency `F_{k_c}^d(n)` of colored part `(k, c)` summed over all `b`-colored partitions of `n`
into distinct colored parts. -/
noncomputable def bDistinctPartFreq (b k c n : ℕ) : ℕ :=
  ∑ Λ ∈ distinctColoredPartitions (fun _ ↦ b) n, coloredPartFreq Λ k c

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bDistinctPartFreq`. -/
theorem bDistinctPartFreq_def (b k c n : ℕ) :
    bDistinctPartFreq b k c n =
      ∑ Λ ∈ distinctColoredPartitions (fun _ ↦ b) n, coloredPartFreq Λ k c :=
  rfl

/-- At `n = 0`, `bDistinctPartFreq b k c 0 = 0`. -/
@[simp, grind =] theorem bDistinctPartFreq_zero_right (b k c : ℕ) :
    bDistinctPartFreq b k c 0 = 0 := by
  simp [bDistinctPartFreq_def]

/-- At `k = 0`, `bDistinctPartFreq b 0 c n = 0`. -/
@[simp, grind =] theorem bDistinctPartFreq_zero_mid (b c n : ℕ) :
    bDistinctPartFreq b 0 c n = 0 := by
  simp [bDistinctPartFreq_def]

/-- At `b = 0`, `bDistinctPartFreq 0 k c n = 0`. -/
@[simp, grind =] theorem bDistinctPartFreq_zero_left (k c n : ℕ) :
    bDistinctPartFreq 0 k c n = 0 := by
  rw [bDistinctPartFreq_def]
  exact Finset.sum_eq_zero fun Λ _ ↦ coloredPartFreq_eq_zero_of_ge Λ (Nat.zero_le c)

/-- If `n < k`, then `bDistinctPartFreq b k c n = 0`. -/
theorem bDistinctPartFreq_eq_zero_of_lt {b k c n : ℕ} (h : n < k) :
    bDistinctPartFreq b k c n = 0 := by
  rw [bDistinctPartFreq_def]
  exact Finset.sum_eq_zero fun Λ _ ↦ coloredPartFreq_eq_zero_of_lt Λ h

/-- If `b ≤ c`, then `bDistinctPartFreq b k c n = 0`. -/
theorem bDistinctPartFreq_eq_zero_of_ge {b k c : ℕ} (hc : b ≤ c) (n : ℕ) :
    bDistinctPartFreq b k c n = 0 := by
  rw [bDistinctPartFreq_def]
  exact Finset.sum_eq_zero fun Λ _ ↦ coloredPartFreq_eq_zero_of_ge Λ hc

/-- In distinct-part colored partitions, `bDistinctPartFreq b k c n` equals the number of distinct
`b`-colored partitions of `n` containing `(k, c)` as a part. -/
theorem bDistinctPartFreq_eq_card_filter (b k c n : ℕ) :
    bDistinctPartFreq b k c n =
      ((distinctColoredPartitions (fun _ ↦ b) n).filter fun Λ ↦ (k, c) ∈ Λ.parts).card := by
  rw [bDistinctPartFreq_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  have hnodup : Λ.parts.Nodup := mem_distinctColoredPartitions.mp hΛ
  rw [coloredPartFreq_def]
  by_cases hmem : (k, c) ∈ Λ.parts
  · rw [ite_eq_left hmem]
    exact Multiset.nodup_iff_count_eq_one.mp hnodup (k, c) hmem
  · rw [ite_eq_right hmem, Multiset.count_eq_zero.mpr hmem]

private def distinctInsertOneEquiv (b : ℕ) {n k c : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : c < b) :
    {Λ : distinctColoredPartitions (fun _ ↦ b) n // (k, c) ∈ Λ.1.parts} ≃
      {Λ' : distinctColoredPartitions (fun _ ↦ b) (n - k) // (k, c) ∉ Λ'.1.parts} where
  toFun Λ :=
    ⟨⟨Λ.1.1.erasePart k c Λ.2,
      mem_distinctColoredPartitions.mpr
        ((mem_distinctColoredPartitions.mp Λ.1.2).erase (k, c))⟩,
     by
       dsimp only
       rw [ColoredPartition.erasePart_parts]
       exact (mem_distinctColoredPartitions.mp Λ.1.2).notMem_erase⟩
  invFun Λ' :=
    ⟨⟨(Λ'.1.1.insertPart k c hk hc).cast (Nat.sub_add_cancel hkn), by
        rw [mem_distinctColoredPartitions, ColoredPartition.cast_parts,
          ColoredPartition.insertPart_parts, Multiset.nodup_cons]
        exact ⟨Λ'.2, mem_distinctColoredPartitions.mp Λ'.1.2⟩⟩,
     by simp⟩
  left_inv Λ := by
    ext1; ext1; ext1
    simp [Multiset.cons_erase Λ.2]
  right_inv Λ' := by
    ext1; ext1; ext1
    simp [Multiset.erase_cons_head]

/-- Single-color insertion-erasure recurrence for `bDistinctPartFreq`: for `1 ≤ k ≤ n` and
`c < b`, `bDistinctPartFreq b k c n + bDistinctPartFreq b k c (n - k)` equals
`bDistinctCount b (n - k)`. -/
theorem bDistinctPartFreq_rec (b : ℕ) {k c n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c < b) :
    bDistinctPartFreq b k c n + bDistinctPartFreq b k c (n - k) = bDistinctCount b (n - k) := by
  rw [bDistinctPartFreq_eq_card_filter, bDistinctPartFreq_eq_card_filter, bDistinctCount_def]
  have hbij :
      ((distinctColoredPartitions (fun _ ↦ b) n).filter fun Λ ↦ (k, c) ∈ Λ.parts).card =
        ((distinctColoredPartitions (fun _ ↦ b) (n - k)).filter
          fun Λ' ↦ (k, c) ∉ Λ'.parts).card := by
    have h1 :
        Fintype.card {Λ : ColoredPartition (fun _ ↦ b) n //
          Λ ∈ distinctColoredPartitions (fun _ ↦ b) n ∧ (k, c) ∈ Λ.parts} =
          Fintype.card {Λ : distinctColoredPartitions (fun _ ↦ b) n // (k, c) ∈ Λ.1.parts} :=
      Fintype.card_congr
        { toFun := fun Λ ↦ ⟨⟨Λ.1, Λ.2.1⟩, Λ.2.2⟩
          invFun := fun Λ ↦ ⟨Λ.1.1, Λ.1.2, Λ.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have h2 :
        Fintype.card {Λ' : ColoredPartition (fun _ ↦ b) (n - k) //
          Λ' ∈ distinctColoredPartitions (fun _ ↦ b) (n - k) ∧ (k, c) ∉ Λ'.parts} =
          Fintype.card {Λ' : distinctColoredPartitions (fun _ ↦ b) (n - k) //
            (k, c) ∉ Λ'.1.parts} :=
      Fintype.card_congr
        { toFun := fun Λ' ↦ ⟨⟨Λ'.1, Λ'.2.1⟩, Λ'.2.2⟩
          invFun := fun Λ' ↦ ⟨Λ'.1.1, Λ'.1.2, Λ'.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hf1 :
        ((distinctColoredPartitions (fun _ ↦ b) n).filter fun Λ ↦ (k, c) ∈ Λ.parts).card =
          Fintype.card {Λ : ColoredPartition (fun _ ↦ b) n //
            Λ ∈ distinctColoredPartitions (fun _ ↦ b) n ∧ (k, c) ∈ Λ.parts} := by
      rw [Fintype.card_subtype]
      congr 1; ext Λ; simp [Finset.mem_filter]
    have hf2 :
        ((distinctColoredPartitions (fun _ ↦ b) (n - k)).filter fun Λ' ↦ (k, c) ∉ Λ'.parts).card =
          Fintype.card {Λ' : ColoredPartition (fun _ ↦ b) (n - k) //
            Λ' ∈ distinctColoredPartitions (fun _ ↦ b) (n - k) ∧ (k, c) ∉ Λ'.parts} := by
      rw [Fintype.card_subtype]
      congr 1; ext Λ'; simp [Finset.mem_filter]
    rw [hf1, hf2, h1, h2]
    exact Fintype.card_congr (distinctInsertOneEquiv b hk hkn hc)
  rw [hbij, add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- Subtraction form of `bDistinctPartFreq_rec` for `1 ≤ k ≤ n` and `c < b`. -/
theorem bDistinctPartFreq_eq_sub (b : ℕ) {k c n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hc : c < b) :
    bDistinctPartFreq b k c n = bDistinctCount b (n - k) - bDistinctPartFreq b k c (n - k) := by
  have h := bDistinctPartFreq_rec b hk hkn hc
  omega

/-- Total frequency `F_k^d(n)` of part size `k` across all colors, summed over all `b`-colored
partitions of `n` into distinct colored parts. -/
noncomputable def bDistinctTotalFreq (b k n : ℕ) : ℕ :=
  ∑ Λ ∈ distinctColoredPartitions (fun _ ↦ b) n, coloredSizeFreq Λ k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.bDistinctTotalFreq`. -/
theorem bDistinctTotalFreq_def (b k n : ℕ) :
    bDistinctTotalFreq b k n =
      ∑ Λ ∈ distinctColoredPartitions (fun _ ↦ b) n, coloredSizeFreq Λ k :=
  rfl

/-- Decomposition of `bDistinctTotalFreq` as the sum of `bDistinctPartFreq` over all colors
`c < b`. -/
theorem bDistinctTotalFreq_eq_sum_bDistinctPartFreq (b k n : ℕ) :
    bDistinctTotalFreq b k n = ∑ c ∈ Finset.range b, bDistinctPartFreq b k c n := by
  rw [bDistinctTotalFreq_def]
  simp_rw [coloredSizeFreq_eq_sum_coloredPartFreq, bDistinctPartFreq_def]
  exact Finset.sum_comm

/-- At `n = 0`, `bDistinctTotalFreq b k 0 = 0`. -/
@[simp, grind =] theorem bDistinctTotalFreq_zero_right (b k : ℕ) :
    bDistinctTotalFreq b k 0 = 0 := by
  simp [bDistinctTotalFreq_def]

/-- At `k = 0`, `bDistinctTotalFreq b 0 n = 0`. -/
@[simp, grind =] theorem bDistinctTotalFreq_zero_mid (b n : ℕ) :
    bDistinctTotalFreq b 0 n = 0 := by
  simp [bDistinctTotalFreq_def]

/-- At `b = 0`, `bDistinctTotalFreq 0 k n = 0`. -/
@[simp, grind =] theorem bDistinctTotalFreq_zero_left (k n : ℕ) :
    bDistinctTotalFreq 0 k n = 0 := by
  simp [bDistinctTotalFreq_eq_sum_bDistinctPartFreq]

/-- If `n < k`, then `bDistinctTotalFreq b k n = 0`. -/
theorem bDistinctTotalFreq_eq_zero_of_lt {b k n : ℕ} (h : n < k) :
    bDistinctTotalFreq b k n = 0 := by
  rw [bDistinctTotalFreq_def]
  exact Finset.sum_eq_zero fun Λ _ ↦ coloredSizeFreq_eq_zero_of_lt Λ h

/-- Recurrence for `bDistinctTotalFreq`: for `1 ≤ k ≤ n`,
`bDistinctTotalFreq b k n + bDistinctTotalFreq b k (n - k) = b * bDistinctCount b (n - k)`. -/
theorem bDistinctTotalFreq_rec (b : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bDistinctTotalFreq b k n + bDistinctTotalFreq b k (n - k) = b * bDistinctCount b (n - k) := by
  rw [bDistinctTotalFreq_eq_sum_bDistinctPartFreq, bDistinctTotalFreq_eq_sum_bDistinctPartFreq,
    ← Finset.sum_add_distrib]
  calc ∑ c ∈ Finset.range b, (bDistinctPartFreq b k c n + bDistinctPartFreq b k c (n - k))
      = ∑ _c ∈ Finset.range b, bDistinctCount b (n - k) :=
        Finset.sum_congr rfl fun c hc ↦ bDistinctPartFreq_rec b hk hkn (Finset.mem_range.mp hc)
    _ = b * bDistinctCount b (n - k) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Subtraction form of `bDistinctTotalFreq_rec`: for `1 ≤ k ≤ n`,
`bDistinctTotalFreq b k n = b * bDistinctCount b (n - k) - bDistinctTotalFreq b k (n - k)`. -/
theorem bDistinctTotalFreq_eq_sub (b : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bDistinctTotalFreq b k n = b * bDistinctCount b (n - k) - bDistinctTotalFreq b k (n - k) := by
  have h := bDistinctTotalFreq_rec b hk hkn
  omega

private lemma bOddTotalAtLeast_step (b : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bOddTotalAtLeast b k n = b * bOddCount b (n - k) + bOddTotalAtLeast b k ((n - k) - k) := by
  rcases lt_or_ge (n - k) k with hlt | hle
  · have hdiv1 : n / k = 1 := by
      have h1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkn)
      have h2 : n < 2 * k := by omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr h2)) h1
    have hsub0 : (n - k) - k = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [bOddTotalAtLeast_eq_sum b hk n, hdiv1, hsub0, bOddTotalAtLeast_zero_right, add_zero]
    simp
  · have h2k : 2 * k ≤ n := by omega
    have hsub : (n - k) - k = n - 2 * k := by omega
    rw [hsub, bOddTotalAtLeast_eq_sum b hk n, bOddTotalAtLeast_eq_sum b hk (n - 2 * k)]
    have hdiv_pos : 1 ≤ (n / k + 1) / 2 := by
      have h1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkn)
      omega
    have hdiv_sub : (n - 2 * k) / k + 2 = n / k := by
      have h2 : n - 2 * k + 2 * k = n := Nat.sub_add_cancel h2k
      calc (n - 2 * k) / k + 2 = (n - 2 * k + 2 * k) / k := (Nat.add_mul_div_right _ _ hk).symm
        _ = n / k := by rw [h2]
    have hIcc :
        Finset.Icc 1 ((n / k + 1) / 2) = insert 1 (Finset.Icc 2 ((n / k + 1) / 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.mul_one,
      show (2 : ℕ) - 1 = 1 by decide, one_mul]
    congr 1
    refine (Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro _ _ _ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [Nat.sub_sub]
      congr 2
      have hmul : 2 * k + (2 * (t + 1) - 1) * k = (2 * (t + 1 + 1) - 1) * k := by
        rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
          show 2 * (t + 1 + 1) - 1 = 2 * t + 3 by omega]
        ring
      rw [hmul]

/-- **Stanley--Elder--Fine theorem for `b`-colored distinct-part partitions**: for `b, k, n : ℕ`,
`bDistinctTotalFreq b k n + bOddTotalAtLeast b k (n - k) = bOddTotalAtLeast b k n`. -/
theorem stanleyElderFine_bDistinct (b k n : ℕ) :
    bDistinctTotalFreq b k n + bOddTotalAtLeast b k (n - k) = bOddTotalAtLeast b k n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n k with hlt | hle
      · rw [bDistinctTotalFreq_eq_zero_of_lt hlt, bOddTotalAtLeast_eq_zero_of_lt hlt,
          Nat.sub_eq_zero_of_le hlt.le, bOddTotalAtLeast_zero_right]
      · have ih' := ih (n - k) (Nat.sub_lt (lt_of_lt_of_le hk hle) hk)
        have hrec := bDistinctTotalFreq_rec b hk hle
        rw [bDistinctCount_eq_bOddCount] at hrec
        have hstep := bOddTotalAtLeast_step b hk hle
        omega

/-- Signed subtraction form of `stanleyElderFine_bDistinct` in `ℤ`:
`(bDistinctTotalFreq b k n : ℤ)` equals
`(bOddTotalAtLeast b k n : ℤ) - (bOddTotalAtLeast b k (n - k) : ℤ)`. -/
theorem intCast_stanleyElderFine_bDistinct (b k n : ℕ) :
    (bDistinctTotalFreq b k n : ℤ) =
      (bOddTotalAtLeast b k n : ℤ) - (bOddTotalAtLeast b k (n - k) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (stanleyElderFine_bDistinct b k n)
  rw [Nat.cast_add] at h
  omega

/-- Monotonicity of `bOddTotalAtLeast b k` under shifting by `k`: for all `b, k, n : ℕ`,
`bOddTotalAtLeast b k (n - k) ≤ bOddTotalAtLeast b k n`. -/
theorem bOddTotalAtLeast_sub_le (b k n : ℕ) :
    bOddTotalAtLeast b k (n - k) ≤ bOddTotalAtLeast b k n := by
  have h := stanleyElderFine_bDistinct b k n
  omega

/-- Subtraction form of `stanleyElderFine_bDistinct`: for all `b, k, n : ℕ`,
`bDistinctTotalFreq b k n = bOddTotalAtLeast b k n - bOddTotalAtLeast b k (n - k)`. -/
theorem bDistinctTotalFreq_eq_bOddTotalAtLeast_sub (b k n : ℕ) :
    bDistinctTotalFreq b k n = bOddTotalAtLeast b k n - bOddTotalAtLeast b k (n - k) := by
  have h := stanleyElderFine_bDistinct b k n
  omega

/-- Natural-number odd-vs-even sum identity for `bDistinctTotalFreq`: for all `1 ≤ k` and `n`,
`bDistinctTotalFreq b k n` plus the sum over even multiples of `k` equals the sum over odd
multiples of `k`. -/
theorem bDistinctTotalFreq_add_even_eq_odd (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bDistinctTotalFreq b k n +
        ∑ j ∈ Finset.Icc 1 ((n / k) / 2), b * bOddCount b (n - (2 * j) * k) =
      ∑ j ∈ Finset.Icc 1 ((n / k + 1) / 2), b * bOddCount b (n - (2 * j - 1) * k) := by
  rw [← bOddTotalAtLeast_sub_eq_sum b hk n, ← bOddTotalAtLeast_eq_sum b hk n]
  exact stanleyElderFine_bDistinct b k n

/-- Natural-number difference of odd-index and even-index positive sums for `bDistinctTotalFreq`. -/
theorem bDistinctTotalFreq_eq_sum_odd_sub_even (b : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bDistinctTotalFreq b k n =
      (∑ j ∈ Finset.Icc 1 ((n / k + 1) / 2), b * bOddCount b (n - (2 * j - 1) * k)) -
        ∑ j ∈ Finset.Icc 1 ((n / k) / 2), b * bOddCount b (n - (2 * j) * k) := by
  have h := bDistinctTotalFreq_add_even_eq_odd b hk n
  omega

/-- Alternating sum formula for `bDistinctTotalFreq` over any ring `R`: for `1 ≤ k` and `n`,
`(bDistinctTotalFreq b k n : R)` equals
`∑ j ∈ Finset.Icc 1 (n / k), (-1 : R) ^ (j - 1) * ((b * bOddCount b (n - j * k) : ℕ) : R)`. -/
theorem natCast_bDistinctTotalFreq_eq_alternating_sum (R : Type*) [Ring R] (b : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    (bDistinctTotalFreq b k n : R) =
      ∑ j ∈ Finset.Icc 1 (n / k),
        (-1 : R) ^ (j - 1) * ((b * bOddCount b (n - j * k) : ℕ) : R) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n / k)) Odd
    (fun j ↦ (-1 : R) ^ (j - 1) * ((b * bOddCount b (n - j * k) : ℕ) : R))).symm
  have hodd :
      (∑ j ∈ (Finset.Icc 1 (n / k)).filter Odd,
          (-1 : R) ^ (j - 1) * ((b * bOddCount b (n - j * k) : ℕ) : R)) =
        (∑ j ∈ Finset.Icc 1 ((n / k + 1) / 2),
          ((b * bOddCount b (n - (2 * j - 1) * k) : ℕ) : R)) := by
    refine (Finset.sum_bij (fun j _ ↦ 2 * j - 1) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j - 1, by omega⟩⟩
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨t, rfl⟩ := hm.2
      exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have hpow : (2 * j - 1) - 1 = 2 * (j - 1) := by omega
      rw [hpow, pow_mul, neg_one_sq, one_pow, one_mul]
  have heven :
      (∑ j ∈ (Finset.Icc 1 (n / k)).filter (fun j ↦ ¬ Odd j),
          (-1 : R) ^ (j - 1) * ((b * bOddCount b (n - j * k) : ℕ) : R)) =
        -((∑ j ∈ Finset.Icc 1 ((n / k) / 2),
          ((b * bOddCount b (n - (2 * j) * k) : ℕ) : R))) := by
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.not_odd_iff_even.mpr ⟨j, by ring⟩⟩
    · intro _ _ _ _ h; omega
    · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hm.2
      exact ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have hpow : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
      rw [hpow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have hcast := congrArg (Nat.cast (R := R)) (bDistinctTotalFreq_add_even_eq_odd b hk n)
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hcast
  rw [hsplit, hodd, heven, eq_sub_of_add_eq hcast, sub_eq_add_neg]

/-- Total frequency of part size `k` summed over all ordinary distinct-part integer partitions
`Nat.Partition.distincts n`. -/
noncomputable def ordDistinctTotalFreq (k n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.distincts n, ordFreq p k

/-- Definitional unfolding of `Papers.arxiv_2102_03486.ordDistinctTotalFreq`. -/
theorem ordDistinctTotalFreq_def (k n : ℕ) :
    ordDistinctTotalFreq k n = ∑ p ∈ Nat.Partition.distincts n, ordFreq p k :=
  rfl

/-- At `n = 0`, `ordDistinctTotalFreq k 0 = 0`. -/
@[simp, grind =] theorem ordDistinctTotalFreq_zero_right (k : ℕ) :
    ordDistinctTotalFreq k 0 = 0 := by
  simp [ordDistinctTotalFreq_def]

/-- At `k = 0`, `ordDistinctTotalFreq 0 n = 0`. -/
@[simp, grind =] theorem ordDistinctTotalFreq_zero_left (n : ℕ) :
    ordDistinctTotalFreq 0 n = 0 := by
  simp [ordDistinctTotalFreq_def]

/-- Bridge at `b = 1`: `bDistinctTotalFreq 1 k n = ordDistinctTotalFreq k n`. -/
theorem bDistinctTotalFreq_one (k n : ℕ) :
    bDistinctTotalFreq 1 k n = ordDistinctTotalFreq k n := by
  rw [bDistinctTotalFreq_def, ordDistinctTotalFreq_def,
    ← Finset.sum_coe_sort (distinctColoredPartitions (fun _ ↦ 1) n),
    ← Finset.sum_coe_sort (Nat.Partition.distincts n)]
  exact Fintype.sum_equiv (distinctColoredOneEquiv n) _ _ fun Λ ↦ by
    rw [coloredSizeFreq_constOneEquiv Λ.1 k]; rfl

/-- Specialization at `b = 1`: for all `k, n : ℕ`,
`ordDistinctTotalFreq k n + ordOddTotalAtLeast k (n - k) = ordOddTotalAtLeast k n`. -/
theorem stanleyElderFine_ordDistinct (k n : ℕ) :
    ordDistinctTotalFreq k n + ordOddTotalAtLeast k (n - k) = ordOddTotalAtLeast k n := by
  simpa only [bDistinctTotalFreq_one, bOddTotalAtLeast_one] using
    stanleyElderFine_bDistinct 1 k n

/-- Signed subtraction form of `stanleyElderFine_ordDistinct` in `ℤ`:
`(ordDistinctTotalFreq k n : ℤ)` equals
`(ordOddTotalAtLeast k n : ℤ) - (ordOddTotalAtLeast k (n - k) : ℤ)`. -/
theorem intCast_stanleyElderFine_ordDistinct (k n : ℕ) :
    (ordDistinctTotalFreq k n : ℤ) =
      (ordOddTotalAtLeast k n : ℤ) - (ordOddTotalAtLeast k (n - k) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (stanleyElderFine_ordDistinct k n)
  rw [Nat.cast_add] at h
  omega

/-- Subtraction form of `stanleyElderFine_ordDistinct`. -/
theorem ordDistinctTotalFreq_eq_sub (k n : ℕ) :
    ordDistinctTotalFreq k n = ordOddTotalAtLeast k n - ordOddTotalAtLeast k (n - k) := by
  have h := stanleyElderFine_ordDistinct k n
  omega

/-! ### Part 3: Concrete Non-Vacuity, Evaluation, and Sharpness Witnesses -/

/-- Explicit `2`-colored distinct-part partition `3_0 + 3_1 + 5_1` of `11` (corresponding to
`3₁ + 3₂ + 5₂` in 1-based color indexing): its parts are distinct colored pairs and it contributes
`2` to `bDistinctTotalFreq 2 3 11`. -/
def exampleColoredDistinct11 : ColoredPartition (fun _ ↦ 2) 11 where
  parts := {(3, 0), (3, 1), (5, 1)}
  parts_pos := by decide
  parts_color := by decide
  parts_sum := by decide

/-- Verification of the example `3₁ + 3₂ + 5₂` of `11`: it belongs to
`distinctColoredPartitions (fun _ ↦ 2) 11`, has `coloredSizeFreq exampleColoredDistinct11 3 = 2`,
and `2 ≤ bDistinctTotalFreq 2 3 11`. -/
theorem exampleColoredDistinct11_spec :
    exampleColoredDistinct11 ∈ distinctColoredPartitions (fun _ ↦ 2) 11 ∧
      IsDistinctColored exampleColoredDistinct11 ∧
      coloredSizeFreq exampleColoredDistinct11 3 = 2 ∧
      2 ≤ bDistinctTotalFreq 2 3 11 := by
  have hmem : exampleColoredDistinct11 ∈ distinctColoredPartitions (fun _ ↦ 2) 11 := by
    rw [mem_distinctColoredPartitions]
    decide
  have hfreq : coloredSizeFreq exampleColoredDistinct11 3 = 2 := by
    rw [coloredSizeFreq_def]
    decide
  have hle : 2 ≤ bDistinctTotalFreq 2 3 11 := by
    rw [bDistinctTotalFreq_def]
    conv_lhs => rw [← hfreq]
    exact Finset.single_le_sum (f := fun Λ : ColoredPartition (fun _ ↦ 2) 11 ↦ coloredSizeFreq Λ 3)
      (fun _ _ ↦ Nat.zero_le _) hmem
  exact ⟨hmem, mem_distinctColoredPartitions_iff.mp hmem, hfreq, hle⟩

/-- Computable small values of `bOddCount 2 n` for `0 ≤ n ≤ 8` via `weightedPartitionCompute`. -/
theorem bOddCount_const_two_small :
    bOddCount 2 0 = 1 ∧ bOddCount 2 1 = 2 ∧ bOddCount 2 2 = 3 ∧ bOddCount 2 3 = 6 ∧
      bOddCount 2 4 = 9 ∧ bOddCount 2 5 = 14 ∧ bOddCount 2 6 = 22 ∧
      bOddCount 2 7 = 32 ∧ bOddCount 2 8 = 46 := by
  simp only [bOddCount_def, ← weightedPartitionCompute_eq]
  decide

/-- Exact evaluation of `bDistinctTotalFreq 2 3 11 = 70` (which receives contribution `2` from
`exampleColoredDistinct11`). -/
theorem bDistinctTotalFreq_two_three_eleven :
    bDistinctTotalFreq 2 3 11 = 70 := by
  have h := bDistinctTotalFreq_eq_sum_odd_sub_even 2 (by decide : 1 ≤ 3) 11
  rw [show (11 : ℕ) / 3 = 3 by decide, show (3 + 1) / 2 = 2 by decide,
    show (3 : ℕ) / 2 = 1 by decide] at h
  rw [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 1 = {1} by decide,
    Finset.sum_pair (by decide), Finset.sum_singleton] at h
  simp only [Nat.reduceMul, Nat.reduceSub, bOddCount_const_two_small] at h
  exact h

/-- Small concrete verification at `n = 4, b = 2`: verifies `bDistinctCount 2 4 = bOddCount 2 4 = 9`
and exact values of `bOddTotalFreq`, `bOddTotalAtLeast`, and `bDistinctTotalFreq` at `k = 1` and
`k = 2`. -/
theorem odd_distinct_witness_four :
    bDistinctCount 2 4 = 9 ∧ bOddCount 2 4 = 9 ∧
      bOddTotalFreq 2 1 4 = 24 ∧ bOddTotalAtLeast 2 1 4 = 16 ∧ bOddTotalAtLeast 2 1 3 = 8 ∧
      bDistinctTotalFreq 2 1 4 = 8 ∧
      bOddTotalFreq 2 2 4 = 0 ∧ bOddTotalAtLeast 2 2 4 = 6 ∧ bOddTotalAtLeast 2 2 2 = 2 ∧
      bDistinctTotalFreq 2 2 4 = 4 := by
  have hc4 : bOddCount 2 4 = 9 := bOddCount_const_two_small.2.2.2.2.1
  have hd4 : bDistinctCount 2 4 = 9 := (bDistinctCount_eq_bOddCount 2 4).trans hc4
  have hf14 : bOddTotalFreq 2 1 4 = 24 := by
    rw [bOddTotalFreq_eq_mul_sum 2 odd_one 4, show (4 : ℕ) / 1 = 4 by decide,
      show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      mul_one, Nat.reduceSub, bOddCount_const_two_small]
    norm_num
  have hg14 : bOddTotalAtLeast 2 1 4 = 16 := by
    rw [bOddTotalAtLeast_eq_sum 2 le_rfl 4, show (4 : ℕ) / 1 = 4 by decide,
      show (4 + 1) / 2 = 2 by decide, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp only [Nat.reduceMul, Nat.reduceSub, bOddCount_const_two_small]
  have hg13 : bOddTotalAtLeast 2 1 3 = 8 := by
    rw [bOddTotalAtLeast_eq_sum 2 le_rfl 3, show (3 : ℕ) / 1 = 3 by decide,
      show (3 + 1) / 2 = 2 by decide, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp only [Nat.reduceMul, Nat.reduceSub, bOddCount_const_two_small]
  have hfd14 : bDistinctTotalFreq 2 1 4 = 8 := by
    have h := stanleyElderFine_bDistinct 2 1 4
    rw [show (4 : ℕ) - 1 = 3 by decide] at h
    omega
  have hf24 : bOddTotalFreq 2 2 4 = 0 := bOddTotalFreq_even 2 even_two 4
  have hg24 : bOddTotalAtLeast 2 2 4 = 6 := by
    rw [bOddTotalAtLeast_eq_sum 2 (by decide : 1 ≤ 2) 4, show (4 : ℕ) / 2 = 2 by decide,
      show (2 + 1) / 2 = 1 by decide, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    simp only [Nat.reduceMul, Nat.reduceSub, bOddCount_const_two_small]
  have hg22 : bOddTotalAtLeast 2 2 2 = 2 := by
    rw [bOddTotalAtLeast_eq_sum 2 (by decide : 1 ≤ 2) 2, show (2 : ℕ) / 2 = 1 by decide,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    simp only [Nat.reduceMul, Nat.reduceSub, bOddCount_const_two_small]
  have hfd24 : bDistinctTotalFreq 2 2 4 = 4 := by
    have h := stanleyElderFine_bDistinct 2 2 4
    rw [show (4 : ℕ) - 2 = 2 by decide] at h
    omega
  exact ⟨hd4, hc4, hf14, hg14, hg13, hfd14, hf24, hg24, hg22, hfd24⟩

/-- Sharpness witness for the oddness hypothesis `Odd k` in `stanleyElderFine_bOdd`: at
`b = 2, k = 2, n = 4`, `bOddTotalFreq 2 2 4 = 0 ≠ 8`, whereas
`bOddTotalAtLeast 2 2 4 + bOddTotalAtLeast 2 2 (4 - 2) = 8`. -/
theorem not_stanleyElderFine_bOdd_even :
    bOddTotalFreq 2 2 4 ≠ bOddTotalAtLeast 2 2 4 + bOddTotalAtLeast 2 2 (4 - 2) := by
  have hw := odd_distinct_witness_four
  rw [hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, show (4 : ℕ) - 2 = 2 by decide,
    hw.2.2.2.2.2.2.2.2.1]
  decide

/-- Counterexample witness showing the necessity of the factor `b` in the odd-part sum formula:
at `b = 2, k = 1, n = 1`, `bOddTotalFreq 2 1 1 = 2` whereas
`∑ j ∈ Finset.Icc 1 (1 / 1), bOddCount 2 (1 - j * 1) = 1`. -/
theorem bOddTotalFreq_eq_sum_missing_b_counterexample :
    bOddTotalFreq 2 1 1 ≠ ∑ j ∈ Finset.Icc 1 (1 / 1), bOddCount 2 (1 - j * 1) := by
  rw [bOddTotalFreq_eq_mul_sum 2 odd_one 1, show (1 : ℕ) / 1 = 1 by decide,
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, one_mul, Nat.sub_self,
    bOddCount_zero_right]
  decide

/-- Universal counterexample showing the necessity of the factor `b` in the odd-part sum formula:
for all `b ≥ 2`, odd `k`, and `k ≤ n`, `∑ j ∈ Finset.Icc 1 (n / k), bOddCount b (n - j * k)` is
strictly smaller than `bOddTotalFreq b k n`. -/
theorem bOddTotalFreq_ne_sum_of_two_le {b k n : ℕ} (hb : 2 ≤ b) (hk : Odd k) (hkn : k ≤ n) :
    bOddTotalFreq b k n ≠ ∑ j ∈ Finset.Icc 1 (n / k), bOddCount b (n - j * k) := by
  rw [bOddTotalFreq_eq_mul_sum b hk n]
  set S := ∑ j ∈ Finset.Icc 1 (n / k), bOddCount b (n - j * k)
  have hdiv : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk.pos).mpr (by rw [one_mul]; exact hkn)
  have hmem : 1 ∈ Finset.Icc 1 (n / k) := Finset.mem_Icc.mpr ⟨le_rfl, hdiv⟩
  have h1 : 1 ≤ oddColorBounds b 1 := by
    rw [oddColorBounds_of_odd odd_one]
    omega
  have hpos : 0 < bOddCount b (n - 1 * k) := by
    rw [bOddCount_def]
    exact weightedPartitionCount_pos h1 (n - 1 * k)
  have hle : bOddCount b (n - 1 * k) ≤ S :=
    Finset.single_le_sum (f := fun j ↦ bOddCount b (n - j * k)) (fun _ _ ↦ Nat.zero_le _) hmem
  have hSpos : 0 < S := lt_of_lt_of_le hpos hle
  exact Nat.ne_of_gt ((Nat.lt_mul_iff_one_lt_left hSpos).mpr (by omega))

end Papers.arxiv_2102_03486

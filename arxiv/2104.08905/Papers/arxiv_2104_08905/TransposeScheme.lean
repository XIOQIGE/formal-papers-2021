module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Chain
public import Papers.arxiv_2104_08905.CyclicScheme

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Transpose Cyclic Scheme, Optimality, and Cohort Separation

This module formalizes Section 5 (`Theorem 5.1`, `Lemma 5.2`, `Proposition 5.3`, and
`Example 5.4`) of *The Biker-Hiker Problem* (`arXiv:2104.08905`), analyzing the transpose
cyclic matrix `(cyclicMatrix n k)ᵀ`:

1. **Entry characterizations, duality, and adjacent-column disjointness**: explicit cyclic-block
   and modular-difference characterizations for `(cyclicMatrix n k)ᵀ`, the binary dual identity
   `dualMatrix_transpose_cyclicMatrix` (`dualMatrix (cyclicMatrix n k)ᵀ = colRevMatrix
   (cyclicMatrix n (n - k))ᵀ = rowPermMatrix Fin.revPerm (cyclicMatrix n (n - k))ᵀ`), and
   disjointness of consecutive columns when `2 * k ≤ n`
   (`transpose_cyclicMatrix_adjacent_col_disjoint`).
2. **Closed-form partial row sums (`Lemma 5.2`)**: exact formula
   `partialRowSum_transpose_cyclicMatrix` for all `k ≤ n`, antitonicity in the row index
   (`partialRowSum_transpose_cyclicMatrix_antitone`), and the two-level step structure at
   `i(j) = ((j.val + 1) * k - 1) % n` (`partialRowSum_transpose_cyclicMatrix_two_levels`).
3. **Optimality (`Theorem 5.1`)**: `isOptimalKMatrix_transpose_cyclicMatrix` and
   `isOptimalKScheme_transpose_cyclicScheme` for all `k ≤ n`, proved directly on `partSet10` and
   `partSet01` when `2 * k ≤ n` and via binary duality and row reversal when `n < 2 * k`.
4. **Cohort count and separation bounds (`Proposition 5.3`)**: when `2 * k ≤ n` (`[NeZero n]`,
   `0 < vw < vc`), at every time `t : ℝ` there are at most `3` distinct traveller positions
   (`transpose_cyclicMatrix_cohort_card_le_three`), adjacent cohorts are strictly less than `1`
   unit apart (`transpose_cyclicMatrix_adjacent_cohort_dist_lt_one`,
   `transpose_cyclicMatrix_sorted_cohorts_isChain`), and total spread is strictly less than `2`
   units (`transpose_cyclicMatrix_spread_lt_two`).
5. **Large-separation example (`Example 5.4`)**: explicit trajectory evaluation for
   `M = (cyclicMatrix n (n - 1))ᵀ` at `t = (n - 1) / vc` when `(n - 1) * vw < vc`
   (`example5_4_positions`, `example5_4_positions_card`), showing separation exceeds `1` for
   `3 ≤ n` (`example5_4_separation_gt_one`) and approaches `n - 1`
   (`example5_4_separation_tendsto`).

## Main declarations

- `transpose_cyclicMatrix_eq_one_iff`, `transpose_cyclicMatrix_eq_one_iff_mod_sub`,
  `dualMatrix_transpose_cyclicMatrix`, `transpose_cyclicMatrix_adjacent_col_disjoint`
- `partialRowSum_transpose_cyclicMatrix`, `partialRowSum_transpose_cyclicMatrix_antitone`,
  `partialRowSum_transpose_cyclicMatrix_two_levels`
- `isOptimalKMatrix_transpose_cyclicMatrix`, `isOptimalKScheme_transpose_cyclicScheme`,
  `isOptimalMatrix_transpose_cyclicMatrix`
- `transpose_cyclicMatrix_cohort_card_le_three`,
  `transpose_cyclicMatrix_adjacent_cohort_dist_lt_one`,
  `transpose_cyclicMatrix_sorted_cohorts_isChain`, `transpose_cyclicMatrix_spread_lt_two`
- `example5_4_positions`, `example5_4_positions_card`, `example5_4_separation_eq`,
  `example5_4_separation_gt_one`, `example5_4_separation_tendsto`

## Source correspondence

- `main.tex`:
  - Dual reduction -> `dualMatrix_transpose_cyclicMatrix`,
    `dualMatrix_transpose_cyclicMatrix_eq_rowPermMatrix`
  - Adjacent-column disjointness -> `transpose_cyclicMatrix_adjacent_col_disjoint`
  - Lemma 5.2 -> `partialRowSum_transpose_cyclicMatrix`,
    `partialRowSum_transpose_cyclicMatrix_antitone`,
    `partialRowSum_transpose_cyclicMatrix_two_levels`
  - Theorem 5.1 -> `isOptimalKMatrix_transpose_cyclicMatrix`,
    `isOptimalKScheme_transpose_cyclicScheme`, `isOptimalMatrix_transpose_cyclicMatrix`
  - Proposition 5.3 -> `transpose_cyclicMatrix_cohort_card_le_three`,
    `transpose_cyclicMatrix_adjacent_cohort_dist_lt_one`,
    `transpose_cyclicMatrix_sorted_cohorts_isChain`, `transpose_cyclicMatrix_spread_lt_two`
  - Example 5.4 -> `example5_4_positions`, `example5_4_positions_card`,
    `example5_4_separation_eq`, `example5_4_separation_gt_one`,
    `example5_4_separation_tendsto`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

open scoped Matrix

/-! ### Elementary modular helpers -/

private lemma mod_eq_ite_of_lt_two_mul {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma mod_succ_sub_one (x k n : ℕ) (hx : 0 < x) :
    (x * k) % n = (((x - 1) * k) % n + k) % n := by
  rw [Nat.mod_add_mod, show (x - 1) * k + k = x * k by zify [hx]; ring]

private lemma add_lt_of_add_mod_lt {s k n : ℕ} (hk : 2 * k ≤ n) (hs : s < n)
    (hwrap : n < (s + k) % n + k) : s + k < n := by
  by_contra hge
  have hs_le : n ≤ s + k := not_lt.mp hge
  have heq : (s + k) % n = s + k - n := by
    rw [mod_eq_ite_of_lt_two_mul (by omega), ite_eq_right (not_lt.mpr hs_le)]
  omega

private lemma nat_mod_eq_fin_val_iff_dvd {n a : ℕ} (b : Fin n) :
    a % n = b.val ↔ (n : ℤ) ∣ (a : ℤ) - (b.val : ℤ) := by
  rw [← Int.natCast_inj, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.sub_emod]
  have hb : (b.val : ℤ) % (n : ℤ) = b.val :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast b.isLt)
  rw [hb]
  have ha0 : 0 ≤ (a : ℤ) % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast b.pos.ne')
  have han : (a : ℤ) % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast b.pos)
  constructor
  · intro h; rw [h, sub_self, Int.zero_emod]
  · intro h
    rcases Int.dvd_of_emod_eq_zero h with ⟨t, ht⟩
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast b.pos
    have h0 : t = 0 := by
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · have : (n : ℤ) * t ≤ -(n : ℤ) := by nlinarith
        omega
      · rfl
      · have : (n : ℤ) ≤ (n : ℤ) * t := by nlinarith
        omega
    rw [h0, mul_zero] at ht
    omega

/-! ### Entry characterizations, duality, and adjacent-column disjointness -/

/-- Entrywise evaluation of `(cyclicMatrix n k)ᵀ`. -/
theorem transpose_cyclicMatrix_apply (n k : ℕ) (i j : Fin n) :
    (cyclicMatrix n k)ᵀ i j = if ∃ a < k, (j.val * k + a) % n = i.val then 1 else 0 := rfl

/-- The transpose cyclic matrix `(cyclicMatrix n k)ᵀ` is a binary `0`/`1` matrix. -/
theorem isBinaryMatrix_transpose_cyclicMatrix (n k : ℕ) :
    IsBinaryMatrix (cyclicMatrix n k)ᵀ :=
  (isBinaryMatrix_cyclicMatrix n k).transpose

/-- Every transpose cyclic matrix `(cyclicMatrix n k)ᵀ` with `k ≤ n` is `k`-uniform. -/
theorem isKUniform_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    IsKUniform k (cyclicMatrix n k)ᵀ :=
  (isKUniform_cyclicMatrix hk).transpose

/-- Characterization of `1`-entries in `(cyclicMatrix n k)ᵀ`. -/
theorem transpose_cyclicMatrix_eq_one_iff (n k : ℕ) (i j : Fin n) :
    (cyclicMatrix n k)ᵀ i j = 1 ↔ ∃ a < k, (j.val * k + a) % n = i.val :=
  cyclicMatrix_eq_one_iff n k j i

/-- Characterization of `0`-entries in `(cyclicMatrix n k)ᵀ`. -/
theorem transpose_cyclicMatrix_eq_zero_iff (n k : ℕ) (i j : Fin n) :
    (cyclicMatrix n k)ᵀ i j = 0 ↔ ¬ ∃ a < k, (j.val * k + a) % n = i.val :=
  cyclicMatrix_eq_zero_iff n k j i

/-- Difference modulo `n` characterization of `1`-entries in `(cyclicMatrix n k)ᵀ` for
`k ≤ n`. -/
theorem transpose_cyclicMatrix_eq_one_iff_mod_sub {n k : ℕ} (hk : k ≤ n) (i j : Fin n) :
    (cyclicMatrix n k)ᵀ i j = 1 ↔ (i.val + n - (j.val * k) % n) % n < k :=
  cyclicMatrix_eq_one_iff_mod_sub hk j i

private lemma transpose_cyclicMatrix_eq_one_iff_interval {n k : ℕ} (hk : k ≤ n) (i j : Fin n) :
    (cyclicMatrix n k)ᵀ i j = 1 ↔
      if (j.val * k) % n + k ≤ n then
        (j.val * k) % n ≤ i.val ∧ i.val < (j.val * k) % n + k
      else i.val < (j.val * k) % n + k - n ∨ (j.val * k) % n ≤ i.val := by
  rw [transpose_cyclicMatrix_eq_one_iff_mod_sub hk]
  have hs : (j.val * k) % n < n := Nat.mod_lt _ i.pos
  rw [mod_eq_ite_of_lt_two_mul (by omega)]
  split_ifs <;> omega

private lemma m_eq_zero_of_nonwrap {n k : ℕ} (hk : k ≤ n) (i j : Fin n)
    (hs : (j.val * k) % n + k ≤ n)
    (hi : i.val < (j.val * k) % n ∨ (j.val * k) % n + k ≤ i.val) :
    (cyclicMatrix n k)ᵀ i j = 0 := by
  refine ((isBinaryMatrix_transpose_cyclicMatrix n k).eq_zero_iff_ne_one i j).mpr fun h1 ↦ ?_
  have h1' := (transpose_cyclicMatrix_eq_one_iff_interval hk i j).mp h1
  simp only [hs, ↓reduceIte] at h1'
  omega

private lemma m_eq_one_of_nonwrap {n k : ℕ} (hk : k ≤ n) (i j : Fin n)
    (hs : (j.val * k) % n + k ≤ n)
    (hi₁ : (j.val * k) % n ≤ i.val) (hi₂ : i.val < (j.val * k) % n + k) :
    (cyclicMatrix n k)ᵀ i j = 1 :=
  (transpose_cyclicMatrix_eq_one_iff_interval hk i j).mpr (by simp [hs, hi₁, hi₂])

private lemma m_eq_zero_of_wrap {n k : ℕ} (hk : k ≤ n) (i j : Fin n)
    (hs : n < (j.val * k) % n + k)
    (hi₁ : (j.val * k) % n + k - n ≤ i.val) (hi₂ : i.val < (j.val * k) % n) :
    (cyclicMatrix n k)ᵀ i j = 0 := by
  refine ((isBinaryMatrix_transpose_cyclicMatrix n k).eq_zero_iff_ne_one i j).mpr fun h1 ↦ ?_
  have h1' := (transpose_cyclicMatrix_eq_one_iff_interval hk i j).mp h1
  simp only [not_le.mpr hs, ↓reduceIte] at h1'
  omega

private lemma m_eq_one_of_wrap {n k : ℕ} (hk : k ≤ n) (i j : Fin n)
    (hs : n < (j.val * k) % n + k)
    (hi : i.val < (j.val * k) % n + k - n ∨ (j.val * k) % n ≤ i.val) :
    (cyclicMatrix n k)ᵀ i j = 1 :=
  (transpose_cyclicMatrix_eq_one_iff_interval hk i j).mpr
    (by simp only [not_le.mpr hs, ↓reduceIte]; exact hi)

/-- The binary dual of `(cyclicMatrix n k)ᵀ` (`k ≤ n`) equals `colRevMatrix` of
`(cyclicMatrix n (n - k))ᵀ`. -/
theorem dualMatrix_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    dualMatrix (cyclicMatrix n k)ᵀ = colRevMatrix (cyclicMatrix n (n - k))ᵀ := by
  rw [← dualMatrix_transpose, dualMatrix_cyclicMatrix_eq_rowRevMatrix hk, rowRevMatrix_transpose]

/-- The binary dual of `(cyclicMatrix n k)ᵀ` (`k ≤ n`) also equals `rowRevMatrix` of
`(cyclicMatrix n (n - k))ᵀ`. -/
theorem dualMatrix_transpose_cyclicMatrix_eq_rowRevMatrix {n k : ℕ} (hk : k ≤ n) :
    dualMatrix (cyclicMatrix n k)ᵀ = rowRevMatrix (cyclicMatrix n (n - k))ᵀ := by
  rw [dualMatrix_transpose_cyclicMatrix hk, colRevMatrix_transpose_cyclicMatrix,
    colRevMatrix_cyclicMatrix_eq_rowRevMatrix, ← rowRevMatrix_transpose_cyclicMatrix]

/-- The binary dual of `(cyclicMatrix n k)ᵀ` (`k ≤ n`) is the row permutation `Fin.revPerm`
of `(cyclicMatrix n (n - k))ᵀ`. -/
theorem dualMatrix_transpose_cyclicMatrix_eq_rowPermMatrix {n k : ℕ} (hk : k ≤ n) :
    dualMatrix (cyclicMatrix n k)ᵀ =
      rowPermMatrix Fin.revPerm (cyclicMatrix n (n - k))ᵀ := by
  rw [dualMatrix_transpose_cyclicMatrix hk]; ext i j; rfl

/-- When `2 * k ≤ n`, no two adjacent columns `j` and `j + 1` of `(cyclicMatrix n k)ᵀ` both
contain a `1` in the same row `i`. -/
theorem transpose_cyclicMatrix_adjacent_col_disjoint {n k : ℕ} (hk : 2 * k ≤ n) (i : Fin n)
    {j : Fin n} (hj : j.val + 1 < n) :
    ¬ ((cyclicMatrix n k)ᵀ i j = 1 ∧ (cyclicMatrix n k)ᵀ i ⟨j.val + 1, hj⟩ = 1) := by
  rintro ⟨h1, h2⟩
  rw [transpose_cyclicMatrix_eq_one_iff] at h1 h2
  rcases h1 with ⟨a, ha_lt, ha_eq⟩
  rcases h2 with ⟨b, hb_lt, hb_eq⟩
  have hdvd1 := (nat_mod_eq_fin_val_iff_dvd i).mp ha_eq
  have hdvd2 := (nat_mod_eq_fin_val_iff_dvd i).mp hb_eq
  have hdvd : (n : ℤ) ∣ (((j.val + 1) * k + b : ℕ) : ℤ) - ((j.val * k + a : ℕ) : ℤ) := by
    have hsub := dvd_sub hdvd2 hdvd1
    rwa [show (((j.val + 1) * k + b : ℕ) : ℤ) - (i.val : ℤ) -
        (((j.val * k + a : ℕ) : ℤ) - (i.val : ℤ)) =
        (((j.val + 1) * k + b : ℕ) : ℤ) - ((j.val * k + a : ℕ) : ℤ) by ring] at hsub
  have hid : (((j.val + 1) * k + b : ℕ) : ℤ) - ((j.val * k + a : ℕ) : ℤ) =
      ((k + b - a : ℕ) : ℤ) := by
    zify [show a ≤ k + b by omega]; ring
  rw [hid] at hdvd
  rcases hdvd with ⟨t, ht⟩
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast i.pos
  have hpos : (0 : ℤ) < ((k + b - a : ℕ) : ℤ) := by omega
  have hlt : ((k + b - a : ℕ) : ℤ) < (n : ℤ) := by omega
  have ht0 : t ≤ 0 ∨ 1 ≤ t := by omega
  rcases ht0 with ht0 | ht1
  · have : (n : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le ht0
    omega
  · have : (n : ℤ) ≤ (n : ℤ) * t := le_mul_of_one_le_right hn_pos.le ht1
    omega

/-- When `2 * k ≤ n`, `partSet11 (cyclicMatrix n k)ᵀ j hj` is empty at every intermediate
handover `(j, j + 1)`. -/
theorem partSet11_transpose_cyclicMatrix_eq_empty {n k : ℕ} (hk : 2 * k ≤ n) (j : Fin n)
    (hj : j.val + 1 < n) : partSet11 (cyclicMatrix n k)ᵀ j hj = ∅ := by
  ext i
  simp only [mem_partSet11, Finset.notMem_empty, iff_false]
  exact transpose_cyclicMatrix_adjacent_col_disjoint hk i hj

/-! ### Partial row sums and two-level structure (`Lemma 5.2`) -/

/-- Closed-form formula for the partial row sums of `(cyclicMatrix n k)ᵀ`: for all `k ≤ n`,
`partialRowSum (cyclicMatrix n k)ᵀ i j` equals `((j + 1) * k) / n + [i < ((j + 1) * k) % n]`. -/
theorem partialRowSum_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n) (i j : Fin n) :
    partialRowSum (cyclicMatrix n k)ᵀ i j =
      ((((j.val + 1) * k) / n : ℕ) : ℤ) +
        if i.val < ((j.val + 1) * k) % n then 1 else 0 := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin n).val = 0 := rfl
    rw [partialRowSum_zero _ i h0]
    simp only [zero_add, one_mul, transpose_cyclicMatrix_apply]
    have hdiv : k / n = if k < n then 0 else 1 := by
      rcases lt_or_eq_of_le hk with hlt | rfl
      · simp [hlt, Nat.div_eq_of_lt hlt]
      · simp [Nat.div_self hm]
    have hmod : k % n = if k < n then k else 0 := by
      rcases lt_or_eq_of_le hk with hlt | rfl
      · simp [hlt, Nat.mod_eq_of_lt hlt]
      · simp
    rw [hdiv, hmod]
    rcases lt_or_eq_of_le hk with hlt | rfl
    · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_add]
      have hiff : (∃ a < k, (0 * k + a) % n = i.val) ↔ i.val < k := by
        constructor
        · rintro ⟨a, ha, ha_eq⟩
          rw [zero_mul, zero_add, Nat.mod_eq_of_lt (lt_trans ha hlt)] at ha_eq
          omega
        · intro hi
          exact ⟨i.val, hi, by rw [zero_mul, zero_add, Nat.mod_eq_of_lt i.isLt]⟩
      by_cases hi : i.val < k
      · rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi]
      · rw [ite_eq_right (mt hiff.mp hi), ite_eq_right hi]
    · simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_one, Nat.not_lt_zero, add_zero]
      exact ite_eq_left ⟨i.val, i.isLt, by rw [zero_mul, zero_add, Nat.mod_eq_of_lt i.isLt]⟩
  | succ m ih =>
    have hm0 : m < n := Nat.lt_of_succ_lt hm
    have hstep := partialRowSum_step (cyclicMatrix n k)ᵀ i (j := ⟨m, hm0⟩) hm
    change partialRowSum (cyclicMatrix n k)ᵀ i ⟨m + 1, hm⟩ =
      partialRowSum (cyclicMatrix n k)ᵀ i ⟨m, hm0⟩ +
        (cyclicMatrix n k)ᵀ i ⟨m + 1, hm⟩ at hstep
    rw [hstep, ih hm0]
    set s := ((m + 1) * k) % n
    set q := ((m + 1) * k) / n
    have hdivmod : q * n + s = (m + 1) * k := by
      rw [mul_comm]; exact Nat.div_add_mod ((m + 1) * k) n
    have hs_lt : s < n := Nat.mod_lt _ i.pos
    have hnext_eq : (m + 1 + 1) * k = q * n + (s + k) := by
      calc (m + 1 + 1) * k = (m + 1) * k + k := by ring
        _ = q * n + (s + k) := by linarith [hdivmod]
    have hcol : (cyclicMatrix n k)ᵀ i ⟨m + 1, hm⟩ =
        if (if s + k ≤ n then s ≤ i.val ∧ i.val < s + k
          else i.val < s + k - n ∨ s ≤ i.val) then 1 else 0 := by
      have hbin := isBinaryMatrix_transpose_cyclicMatrix n k i ⟨m + 1, hm⟩
      have hiff := transpose_cyclicMatrix_eq_one_iff_interval hk i ⟨m + 1, hm⟩
      change _ ↔ if s + k ≤ n then s ≤ i.val ∧ i.val < s + k
        else i.val < s + k - n ∨ s ≤ i.val at hiff
      rcases hbin with h0 | h1
      · rw [h0]; symm; refine ite_eq_right_iff.mpr fun hc ↦ ?_
        have := hiff.mpr hc; omega
      · rw [h1]; symm; refine ite_eq_left_iff.mpr fun hc ↦ ?_
        exact absurd (hiff.mp h1) hc
    rw [hcol]
    by_cases hwrap : s + k < n
    · have hle : s + k ≤ n := hwrap.le
      have hq' : (m + 1 + 1) * k / n = q := by
        rw [hnext_eq, add_comm (q * n), mul_comm q n,
          Nat.add_mul_div_left _ _ i.pos, Nat.div_eq_of_lt hwrap, zero_add]
      have hs' : (m + 1 + 1) * k % n = s + k := by
        rw [hnext_eq, add_comm (q * n), mul_comm q n,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
      rw [hq', hs']
      simp only [hle, ↓reduceIte]
      split_ifs <;> omega
    · have hge : n ≤ s + k := not_lt.mp hwrap
      have hrem_lt : s + k - n < n := by omega
      have hnext_eq' : (m + 1 + 1) * k = (q + 1) * n + (s + k - n) := by
        rw [hnext_eq]; zify [hge]; ring
      have hq' : (m + 1 + 1) * k / n = q + 1 := by
        rw [hnext_eq', add_comm ((q + 1) * n), mul_comm (q + 1) n,
          Nat.add_mul_div_left _ _ i.pos, Nat.div_eq_of_lt hrem_lt, zero_add]
      have hs' : (m + 1 + 1) * k % n = s + k - n := by
        rw [hnext_eq', add_comm ((q + 1) * n), mul_comm (q + 1) n,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
      rw [hq', hs']
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hle : s + k ≤ n := heq.symm.le
        have hs0 : s + k - n = 0 := by omega
        simp only [hle, ↓reduceIte, hs0]
        split_ifs <;> omega
      · have hnle : ¬ s + k ≤ n := not_le.mpr hlt
        simp only [hnle, ↓reduceIte]
        have hlt_s : s + k - n ≤ s := by omega
        split_ifs <;> omega

/-- Partial row sums of `(cyclicMatrix n k)ᵀ` (`k ≤ n`) are antitone (non-increasing) in the
row index `i`. -/
theorem partialRowSum_transpose_cyclicMatrix_antitone {n k : ℕ} (hk : k ≤ n) {i₁ i₂ : Fin n}
    (hi : i₁ ≤ i₂) (j : Fin n) :
    partialRowSum (cyclicMatrix n k)ᵀ i₂ j ≤ partialRowSum (cyclicMatrix n k)ᵀ i₁ j := by
  rw [partialRowSum_transpose_cyclicMatrix hk, partialRowSum_transpose_cyclicMatrix hk]
  have hi' : i₁.val ≤ i₂.val := hi
  split_ifs <;> omega

/-- At column `j`, when `1 ≤ k ≤ n` and `((j + 1) * k) % n ≠ 0`, `i(j) = ((j + 1) * k - 1) % n`
is a `1`-entry of column `j` immediately followed by a `0`-entry at `i(j) + 1`. -/
theorem transpose_cyclicMatrix_initial_block_end {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (j : Fin n) (hmod : ((j.val + 1) * k) % n ≠ 0) :
    let ij := ((j.val + 1) * k - 1) % n
    ∃ hij : ij + 1 < n,
      (cyclicMatrix n k)ᵀ ⟨ij, Nat.mod_lt _ j.pos⟩ j = 1 ∧
      (cyclicMatrix n k)ᵀ ⟨ij + 1, hij⟩ j = 0 := by
  set m := (j.val + 1) * k
  have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos j.val) hk1
  set r := m % n
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hmod
  have hr_lt : r < n := Nat.mod_lt _ j.pos
  have hdiv : m / n * n + r = m := by rw [mul_comm]; exact Nat.div_add_mod m n
  have hij_eq : (m - 1) % n = r - 1 := by
    have hm1 : m - 1 = (m / n) * n + (r - 1) := by omega
    rw [hm1, add_comm ((m / n) * n), mul_comm (m / n) n, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have hij : (m - 1) % n + 1 < n := by omega
  refine ⟨hij, ?_, ?_⟩
  · rw [transpose_cyclicMatrix_eq_one_iff]
    refine ⟨k - 1, by omega, ?_⟩
    have hm_split : m = j.val * k + k := by dsimp [m]; ring
    have heq : j.val * k + (k - 1) = m - 1 := by omega
    change (j.val * k + (k - 1)) % n = (m - 1) % n
    rw [heq]
  · rw [transpose_cyclicMatrix_eq_zero_iff]
    rintro ⟨a, ha_lt, ha_eq⟩
    have hkne : k < n := by
      rcases lt_or_eq_of_le hk with hlt | hkeq
      · exact hlt
      · exfalso; apply hmod; change ((j.val + 1) * k) % n = 0
        rw [hkeq]; exact Nat.mul_mod_left _ _
    have hdvd1 := (nat_mod_eq_fin_val_iff_dvd ⟨(m - 1) % n + 1, hij⟩).mp ha_eq
    have hdvd2 : (n : ℤ) ∣ (m : ℤ) - (((m - 1) % n + 1 : ℕ) : ℤ) := by
      rw [← nat_mod_eq_fin_val_iff_dvd ⟨(m - 1) % n + 1, hij⟩]
      change r = (m - 1) % n + 1
      rw [hij_eq]; omega
    have hdvd := dvd_sub hdvd2 hdvd1
    have hid : ((m : ℤ) - (((m - 1) % n + 1 : ℕ) : ℤ)) -
        (((j.val * k + a : ℕ) : ℤ) - (((m - 1) % n + 1 : ℕ) : ℤ)) =
        ((k - a : ℕ) : ℤ) := by
      dsimp [m]; zify [ha_lt.le]; ring
    rw [hid] at hdvd
    rcases hdvd with ⟨t, ht⟩
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast j.pos
    have h0 : t = 0 := by
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · have : (n : ℤ) * t ≤ -(n : ℤ) := by nlinarith
        omega
      · rfl
      · have : (n : ℤ) ≤ (n : ℤ) * t := by nlinarith
        omega
    rw [h0, mul_zero] at ht
    omega

/-- Two-level characterization of partial row sums of `(cyclicMatrix n k)ᵀ`: for `1 ≤ k ≤ n`
and `i(j) = ((j + 1) * k - 1) % n`, either `((j + 1) * k) % n = 0` and all row sums at column `j`
are equal, or `i(j) + 1 < n` with `S_{p, j} = S_{i(j)+1, j} + 1` for `p ≤ i(j)` and
`S_{p, j} = S_{i(j)+1, j}` for `i(j) + 1 ≤ p`. -/
theorem partialRowSum_transpose_cyclicMatrix_two_levels {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (j : Fin n) :
    let M := (cyclicMatrix n k)ᵀ
    let ij := ((j.val + 1) * k - 1) % n
    if ((j.val + 1) * k) % n = 0 then
      ij = n - 1 ∧ ∀ p : Fin n, partialRowSum M p j = partialRowSum M ⟨0, j.pos⟩ j
    else
      ∃ hij : ij + 1 < n,
        (∀ p : Fin n, p.val ≤ ij →
          partialRowSum M p j = partialRowSum M ⟨ij + 1, hij⟩ j + 1) ∧
        (∀ p : Fin n, ij + 1 ≤ p.val →
          partialRowSum M p j = partialRowSum M ⟨ij + 1, hij⟩ j) := by
  set m := (j.val + 1) * k
  have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos j.val) hk1
  by_cases hmod : m % n = 0
  · rw [ite_eq_left hmod]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := Nat.eq_zero_of_not_pos hq0
      rw [this, mul_zero] at hq; omega
    have hij_eq : (m - 1) % n = n - 1 := by
      have h1 : 1 ≤ q * n := by rw [mul_comm, ← hq]; exact hm_pos
      have hm1 : m - 1 = (q - 1) * n + (n - 1) := by
        rw [hq, mul_comm n q]; zify [j.pos, hq_pos, h1]; ring
      rw [hm1, add_comm ((q - 1) * n), mul_comm (q - 1) n, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.sub_lt j.pos Nat.one_pos)]
    refine ⟨hij_eq, fun p ↦ ?_⟩
    rw [partialRowSum_transpose_cyclicMatrix hk, partialRowSum_transpose_cyclicMatrix hk]
    change _ + (if p.val < m % n then 1 else 0) = _ + (if 0 < m % n then 1 else 0)
    simp [hmod]
  · rw [ite_eq_right hmod]
    set r := m % n
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hmod
    have hr_lt : r < n := Nat.mod_lt _ j.pos
    have hdiv : m / n * n + r = m := by rw [mul_comm]; exact Nat.div_add_mod m n
    have hij_eq : (m - 1) % n = r - 1 := by
      have hm1 : m - 1 = (m / n) * n + (r - 1) := by omega
      rw [hm1, add_comm ((m / n) * n), mul_comm (m / n) n, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    have hij : (m - 1) % n + 1 < n := by omega
    refine ⟨hij, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [partialRowSum_transpose_cyclicMatrix hk, partialRowSum_transpose_cyclicMatrix hk]
      change _ + (if p.val < r then 1 else 0) = _ + (if (m - 1) % n + 1 < r then 1 else 0) + 1
      have h1 : p.val < r := by omega
      have h2 : ¬ (m - 1) % n + 1 < r := by omega
      rw [ite_eq_left h1, ite_eq_right h2]
      ring
    · rw [partialRowSum_transpose_cyclicMatrix hk, partialRowSum_transpose_cyclicMatrix hk]
      change _ + (if p.val < r then 1 else 0) = _ + (if (m - 1) % n + 1 < r then 1 else 0)
      have h1 : ¬ p.val < r := by omega
      have h2 : ¬ (m - 1) % n + 1 < r := by omega
      rw [ite_eq_right h1, ite_eq_right h2]

/-! ### Optimality of `(cyclicMatrix n k)ᵀ` (`Theorem 5.1`) -/

private lemma partialRowSum_transpose_cyclicMatrix_partSet01_le_partSet10 {n k : ℕ}
    (hk : 2 * k ≤ n) {j : Fin n} (hj : j.val + 1 < n) {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ partSet10 (cyclicMatrix n k)ᵀ j hj)
    (hi₂ : i₂ ∈ partSet01 (cyclicMatrix n k)ᵀ j hj) :
    partialRowSum (cyclicMatrix n k)ᵀ i₂ j ≤ partialRowSum (cyclicMatrix n k)ᵀ i₁ j := by
  have hk_le : k ≤ n := by omega
  rw [mem_partSet10] at hi₁
  rw [mem_partSet01] at hi₂
  rw [partialRowSum_transpose_cyclicMatrix hk_le, partialRowSum_transpose_cyclicMatrix hk_le]
  set s_next := ((j.val + 1) * k) % n
  have hi₂_one := (transpose_cyclicMatrix_eq_one_iff_interval hk_le i₂ ⟨j.val + 1, hj⟩).mp hi₂.2
  change if s_next + k ≤ n then s_next ≤ i₂.val ∧ i₂.val < s_next + k
    else i₂.val < s_next + k - n ∨ s_next ≤ i₂.val at hi₂_one
  by_cases hwrap_next : s_next + k ≤ n
  · simp only [hwrap_next, ↓reduceIte] at hi₂_one
    have hnot : ¬ i₂.val < s_next := not_lt.mpr hi₂_one.1
    rw [ite_eq_right hnot]
    split_ifs <;> omega
  · simp only [hwrap_next, ↓reduceIte] at hi₂_one
    have hs_next_gt : n < s_next + k := not_le.mp hwrap_next
    set s_cur := (j.val * k) % n
    have hsc_lt : s_cur < n := Nat.mod_lt _ j.pos
    have hs_next_eq : s_next = (s_cur + k) % n := by
      dsimp [s_next, s_cur]
      rw [Nat.add_mul, one_mul, Nat.mod_add_mod]
    have hcur_lt : s_cur + k < n := by
      by_contra hge
      have hs_le : n ≤ s_cur + k := not_lt.mp hge
      have hcur_lt2 : s_cur + k < 2 * n := by omega
      have hs_eq : s_next = s_cur + k - n := by
        rw [hs_next_eq, mod_eq_ite_of_lt_two_mul hcur_lt2, ite_eq_right (not_lt.mpr hs_le)]
      omega
    have hs_eq : s_next = s_cur + k := by
      rw [hs_next_eq, Nat.mod_eq_of_lt hcur_lt]
    have hi₁_one := (transpose_cyclicMatrix_eq_one_iff_interval hk_le i₁ j).mp hi₁.1
    change if s_cur + k ≤ n then s_cur ≤ i₁.val ∧ i₁.val < s_cur + k
      else i₁.val < s_cur + k - n ∨ s_cur ≤ i₁.val at hi₁_one
    rw [ite_eq_left hcur_lt.le] at hi₁_one
    have hi₁_lt : i₁.val < s_next := by omega
    rw [ite_eq_left hi₁_lt]
    split_ifs <;> omega

/-- The transpose `(cyclicMatrix n k)ᵀ` of every cyclic `(n, k)`-matrix (`k ≤ n`) is
`k`-optimal. -/
theorem isOptimalKMatrix_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    IsOptimalKMatrix k (cyclicMatrix n k)ᵀ := by
  have hAux : ∀ m : ℕ, 2 * m ≤ n → IsOptimalKMatrix m (cyclicMatrix n m)ᵀ := by
    intro m hm
    have hm_le : m ≤ n := by omega
    have hK := isKUniform_transpose_cyclicMatrix hm_le
    refine (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hm_le).mpr ⟨hK, fun j hj ↦ ?_⟩
    rw [exists_optimalAssignment_iff_forall_card_le hK.isColKUniform hj]
    intro s
    by_cases hne : ((partSet01 (cyclicMatrix n m)ᵀ j hj).filter
        fun i ↦ s ≤ partialRowSum (cyclicMatrix n m)ᵀ i j).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_f := Finset.mem_filter.mp hi₀
      have h10 : ((partSet10 (cyclicMatrix n m)ᵀ j hj).filter
            fun i ↦ s ≤ partialRowSum (cyclicMatrix n m)ᵀ i j) =
          partSet10 (cyclicMatrix n m)ᵀ j hj := by
        ext i
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hi
        exact le_trans hi₀_f.2
          (partialRowSum_transpose_cyclicMatrix_partSet01_le_partSet10 hm hj hi hi₀_f.1)
      rw [h10, card_partSet10_eq_card_partSet01 hK.isColKUniform j hj]
      exact Finset.card_filter_le _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  by_cases hhalf : 2 * k ≤ n
  · exact hAux k hhalf
  · have hcomp : 2 * (n - k) ≤ n := by omega
    have hopt_comp : IsOptimalKMatrix (n - k) (cyclicMatrix n (n - k))ᵀ := hAux (n - k) hcomp
    have hopt_perm := isOptimalKMatrix_rowPermMatrix Fin.revPerm hopt_comp
    rw [← dualMatrix_transpose_cyclicMatrix_eq_rowPermMatrix hk] at hopt_perm
    exact (isOptimalKMatrix_dualMatrix_iff hk (cyclicMatrix n k)ᵀ).mp hopt_perm

/-- The transpose cyclic scheme `schemeOfMatrix (cyclicMatrix n k)ᵀ` is `k`-optimal for all
`k ≤ n`. -/
theorem isOptimalKScheme_transpose_cyclicScheme {n k : ℕ} (hk : k ≤ n) :
    IsOptimalKScheme k (schemeOfMatrix (cyclicMatrix n k)ᵀ) :=
  (isOptimalKMatrix_transpose_cyclicMatrix hk).2

/-- Every transpose cyclic matrix `(cyclicMatrix n k)ᵀ` (`k ≤ n`) is optimal. -/
theorem isOptimalMatrix_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    IsOptimalMatrix (cyclicMatrix n k)ᵀ :=
  (isOptimalKMatrix_transpose_cyclicMatrix hk).isOptimalMatrix

/-! ### Continuous-time cohort count and separation bounds (`Proposition 5.3`) -/

private lemma unstalledArrival_transpose_cyclicMatrix_eq {n k : ℕ} (hk : k ≤ n) (vw vc : ℝ)
    (i : Fin n) (p : Fin (n + 1)) :
    unstalledArrival vw vc (cyclicMatrix n k)ᵀ i p =
      unstalledArrival vw vc (cyclicMatrix n k)ᵀ ⟨0, i.pos⟩ p +
        if 0 < (p.val * k) % n ∧ (p.val * k) % n ≤ i.val then 1 / vw - 1 / vc else 0 := by
  by_cases hp0 : p.val = 0
  · have hpz : p = 0 := Fin.ext hp0
    simp [hpz]
  · have hj_lt : p.val - 1 < n := by have := p.isLt; omega
    let j : Fin n := ⟨p.val - 1, hj_lt⟩
    have hp_succ : p = j.succ := by ext; simp [j]; omega
    have hj_val : j.val + 1 = p.val := by simp [j]; omega
    rw [hp_succ, unstalledArrival_succ, unstalledArrival_succ,
      partialRowSum_transpose_cyclicMatrix hk i j,
      partialRowSum_transpose_cyclicMatrix hk ⟨0, i.pos⟩ j, Fin.val_succ, hj_val]
    set s := (p.val * k) % n
    by_cases hs0 : s = 0
    · simp [hs0]
    · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      rw [ite_eq_left hs_pos]
      by_cases his : i.val < s
      · have hnle : ¬ (0 < s ∧ s ≤ i.val) := by omega
        rw [ite_eq_left his, ite_eq_right hnle]
        ring
      · have hle : 0 < s ∧ s ≤ i.val := ⟨hs_pos, not_lt.mp his⟩
        rw [ite_eq_right his, ite_eq_left hle]
        push_cast; ring

private lemma unstalledArrival_transpose_cyclicMatrix_zero_le {n k : ℕ} (hk : k ≤ n) {vw vc : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) (i : Fin n) (p : Fin (n + 1)) :
    unstalledArrival vw vc (cyclicMatrix n k)ᵀ ⟨0, i.pos⟩ p ≤
      unstalledArrival vw vc (cyclicMatrix n k)ᵀ i p := by
  rw [unstalledArrival_transpose_cyclicMatrix_eq hk vw vc i p]
  have hd : 0 ≤ 1 / vw - 1 / vc := by
    have : 1 / vc < 1 / vw := one_div_lt_one_div_of_lt hvw hvc
    linarith
  split_ifs <;> linarith

private lemma exists_stage_of_mem_Ico {n : ℕ} [NeZero n] (vw vc : ℝ)
    (M : Matrix (Fin n) (Fin n) ℤ) {t : ℝ}
    (ht0 : 0 < t) (htn : t < unstalledArrival vw vc M 0 (Fin.last n)) :
    ∃ j : Fin n,
      unstalledArrival vw vc M 0 j.castSucc ≤ t ∧ t < unstalledArrival vw vc M 0 j.succ := by
  have hne :
      (Finset.univ.filter fun j : Fin n ↦ t < unstalledArrival vw vc M 0 j.succ).Nonempty := by
    refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpos : 0 < n := NeZero.pos n
    have hlast : (⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin n).succ = Fin.last n := by
      ext; simp; omega
    rwa [hlast]
  let j := (Finset.univ.filter fun j : Fin n ↦ t < unstalledArrival vw vc M 0 j.succ).min' hne
  refine ⟨j, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
  by_cases hj0 : j.val = 0
  · have hcast : j.castSucc = 0 := by ext; simpa using hj0
    rw [hcast, unstalledArrival_zero]; exact ht0.le
  · let j₀ : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hj₀_not : j₀ ∉ Finset.univ.filter fun l : Fin n ↦
        t < unstalledArrival vw vc M 0 l.succ := fun hm ↦
      not_le_of_gt (show j₀ < j from show j₀.val < j.val by dsimp [j₀]; omega)
        (Finset.min'_le _ _ hm)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₀_not
    rwa [show j.castSucc = j₀.succ by ext; simp [j₀]; omega]

private lemma travellerPos_eq_of_stage_zero {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i l : Fin n) {t a b : ℝ}
    (ha : unstalledArrival vw vc M i l.castSucc = a)
    (hb : unstalledArrival vw vc M i l.succ = b) (ht₁ : a ≤ t) (ht₂ : t ≤ b) (hm : M i l = 0) :
    travellerPos vw vc M i t = (l.val : ℝ) + vw * (t - a) := by
  have hpos := travellerPos_eq_of_mem_Icc hvw hvc hM i l (t := t) (ha ▸ ht₁) (hb ▸ ht₂)
  rw [hpos, ha, ite_eq_right (by rw [hm]; norm_num)]

private lemma travellerPos_eq_of_stage_one {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsBinaryMatrix M) (i l : Fin n) {t a b : ℝ}
    (ha : unstalledArrival vw vc M i l.castSucc = a)
    (hb : unstalledArrival vw vc M i l.succ = b) (ht₁ : a ≤ t) (ht₂ : t ≤ b) (hm : M i l = 1) :
    travellerPos vw vc M i t = (l.val : ℝ) + vc * (t - a) := by
  have hpos := travellerPos_eq_of_mem_Icc hvw hvc hM i l (t := t) (ha ▸ ht₁) (hb ▸ ht₂)
  rw [hpos, ha, ite_eq_left hm]

private lemma posB_of_stage_jm1_zero {n k : ℕ} {vw vc t Tj t2 : ℝ}
    (hvw : 0 < vw) (hvc : vw < vc) (i jm1 : Fin n)
    (htj : Tj ≤ t) (ht2 : t < t2) (ht2_eq : t2 = Tj + (1 / vw - 1 / vc))
    (hi_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm1.succ = t2)
    (hM0 : (cyclicMatrix n k)ᵀ i jm1 = 0) :
    travellerPos vw vc (cyclicMatrix n k)ᵀ i t = (jm1.val : ℝ) + vw * (t - (Tj - 1 / vc)) := by
  have hvc_pos : 0 < vc := lt_trans hvw hvc
  have hbin := isBinaryMatrix_transpose_cyclicMatrix n k
  have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm1.castSucc = Tj - 1 / vc := by
    have hstep := unstalledArrival_succ_eq_add vw vc hbin i jm1
    rw [hi_succ, ite_eq_right (by rw [hM0]; norm_num)] at hstep
    linarith
  have hle1 : Tj - 1 / vc ≤ t := by
    have : 0 < 1 / vc := one_div_pos.mpr hvc_pos; linarith
  exact travellerPos_eq_of_stage_zero hvw hvc_pos hbin i jm1 hi_cast hi_succ hle1 ht2.le hM0

private lemma transpose_cyclicMatrix_two_cohort_bridge {n : ℕ} [NeZero n]
    (f : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b) (hba : b - a < 1)
    (hf : ∀ i : Fin n, f i = a ∨ f i = b) :
    ∃ x y z : ℝ,
      x ≤ y ∧ y ≤ z ∧ y - x < 1 ∧ z - y < 1 ∧ z - x < 2 ∧
        (∃ i : Fin n, f i = y) ∧ ∀ i : Fin n, f i = x ∨ f i = y ∨ f i = z := by
  rcases hf 0 with h0 | h0
  · exact ⟨a, a, b, le_rfl, hab, by linarith, hba, by linarith, ⟨0, h0⟩,
      fun i ↦ (hf i).elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr h))⟩
  · exact ⟨a, b, b, hab, le_rfl, hba, by linarith, by linarith, ⟨0, h0⟩,
      fun i ↦ (hf i).elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩

private lemma mul_sub_lt_one_of_le_inv {vw vc u : ℝ} (hvw : 0 < vw) (hvc : vw < vc)
    (hu : u ≤ 1 / vc) : (vc - vw) * u < 1 := by
  have hvc_pos : 0 < vc := lt_trans hvw hvc
  have hmul : (vc - vw) * u ≤ (vc - vw) * (1 / vc) :=
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hvc.le)
  have hfrac : (vc - vw) * (1 / vc) = 1 - vw / vc := by field_simp
  have hdiv : 0 < vw / vc := div_pos hvw hvc_pos
  linarith

private lemma one_sub_div_bounds {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) :
    0 < 1 - vw / vc ∧ 1 - vw / vc < 1 := by
  have hvc_pos : 0 < vc := lt_trans hvw hvc
  exact ⟨sub_pos.mpr ((div_lt_one hvc_pos).mpr hvc), by linarith [div_pos hvw hvc_pos]⟩

private lemma three_cohorts_case_sj_zero {n k : ℕ} [NeZero n] (hk_pos : 0 < k) (hk_le : k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) {t : ℝ} (j : Fin n)
    (hj1 : unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc ≤ t)
    (hj2 : t < unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ)
    (hsj0 : (j.val * k) % n = 0) :
    ∃ a b c : ℝ,
      a ≤ b ∧ b ≤ c ∧ b - a < 1 ∧ c - b < 1 ∧ c - a < 2 ∧
        (∃ i : Fin n, travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b) ∧
        ∀ i : Fin n,
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = a ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = c := by
  have hbin := isBinaryMatrix_transpose_cyclicMatrix n k
  have hvc_pos : 0 < vc := lt_trans hvw hvc
  let Tj := unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc
  have hj1' : Tj ≤ t := hj1
  have hM0j : (cyclicMatrix n k)ᵀ 0 j = 1 :=
    m_eq_one_of_nonwrap hk_le 0 j (by rw [hsj0, zero_add]; exact hk_le)
      (by rw [hsj0]; exact Nat.zero_le _) (by rw [hsj0, zero_add]; exact hk_pos)
  have hTj_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ = Tj + 1 / vc := by
    change unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ =
      unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc + 1 / vc
    rw [unstalledArrival_succ_eq_add vw vc hbin 0 j, ite_eq_left hM0j]
  have hpos_le : (j.val : ℝ) + vw * (t - Tj) ≤ (j.val : ℝ) + vc * (t - Tj) := by
    have : 0 ≤ t - Tj := sub_nonneg.mpr hj1'; nlinarith
  have hpos_diff : ((j.val : ℝ) + vc * (t - Tj)) - ((j.val : ℝ) + vw * (t - Tj)) < 1 := by
    have hid : ((j.val : ℝ) + vc * (t - Tj)) - ((j.val : ℝ) + vw * (t - Tj)) =
        (vc - vw) * (t - Tj) := by ring
    rw [hid]; exact mul_sub_lt_one_of_le_inv hvw hvc (by linarith [hj2, hTj_succ])
  refine transpose_cyclicMatrix_two_cohort_bridge
    (fun i ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t) hpos_le hpos_diff fun i ↦ ?_
  have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.castSucc = Tj := by
    simpa [Tj, Fin.val_castSucc, hsj0] using
      unstalledArrival_transpose_cyclicMatrix_eq hk_le vw vc i j.castSucc
  have hi_succ_lt : t < unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.succ :=
    lt_of_lt_of_le hj2 (unstalledArrival_transpose_cyclicMatrix_zero_le hk_le hvw hvc i j.succ)
  rcases hbin i j with h0 | h1
  · exact Or.inl (travellerPos_eq_of_stage_zero hvw hvc_pos hbin i j hi_cast rfl hj1'
      hi_succ_lt.le h0)
  · exact Or.inr (travellerPos_eq_of_stage_one hvw hvc_pos hbin i j hi_cast rfl hj1'
      hi_succ_lt.le h1)

private lemma castSucc_arrival_transpose_eq {n k : ℕ} [NeZero n] (hk : k ≤ n) (vw vc : ℝ)
    (j i : Fin n) :
    unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.castSucc =
      unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc +
        if 0 < (j.val * k) % n ∧ (j.val * k) % n ≤ i.val then 1 / vw - 1 / vc else 0 := by
  simpa [Fin.val_castSucc] using
    unstalledArrival_transpose_cyclicMatrix_eq hk vw vc i j.castSucc

private lemma j_pos_of_sj_pos {n k : ℕ} (j : Fin n) (hsj_pos : 0 < (j.val * k) % n) :
    0 < j.val := by
  by_contra hj0
  rw [Nat.eq_zero_of_not_pos hj0, zero_mul, Nat.zero_mod] at hsj_pos; omega

private lemma three_cohorts_case_sj_nonwrap_lt {n k : ℕ} [NeZero n] (hk : 2 * k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) {t : ℝ} (j : Fin n)
    (hj1 : unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc ≤ t)
    (hsj_pos : 0 < (j.val * k) % n) (ht_lt_t2 : t < unstalledArrival vw vc (cyclicMatrix n k)ᵀ
      0 j.castSucc + (1 / vw - 1 / vc))
    (hposA_val : ∀ i : Fin n, i.val < (j.val * k) % n →
      travellerPos vw vc (cyclicMatrix n k)ᵀ i t =
        (j.val : ℝ) + vw * (t - unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc)) :
    ∃ a b c : ℝ,
      a ≤ b ∧ b ≤ c ∧ b - a < 1 ∧ c - b < 1 ∧ c - a < 2 ∧
        (∃ i : Fin n, travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b) ∧
        ∀ i : Fin n,
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = a ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = c := by
  have hvc_pos : 0 < vc := lt_trans hvw hvc
  have hk_le : k ≤ n := by omega
  have hbin := isBinaryMatrix_transpose_cyclicMatrix n k
  let Tj := unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc
  have hj1' : Tj ≤ t := hj1
  set sj := (j.val * k) % n
  have hsj_lt : sj < n := Nat.mod_lt _ j.pos
  have hj_pos : 0 < j.val := j_pos_of_sj_pos j hsj_pos
  let jm1 : Fin n := ⟨j.val - 1, by omega⟩
  have hjm1_succ : jm1.succ = j.castSucc := by ext; simp [jm1]; omega
  let t2 : ℝ := Tj + (1 / vw - 1 / vc)
  have ht2_eq : t2 = Tj + (1 / vw - 1 / vc) := rfl
  have harr_j_eq := castSucc_arrival_transpose_eq hk_le vw vc j
  let posA := (j.val : ℝ) + vw * (t - Tj)
  let posB := (jm1.val : ℝ) + vw * (t - (Tj - 1 / vc))
  have hj_eq : (j.val : ℝ) = (jm1.val : ℝ) + 1 := by
    have : j.val = jm1.val + 1 := by simp [jm1]; omega
    exact_mod_cast this
  have hAB_id : posA - posB = 1 - vw / vc := by dsimp [posA, posB]; rw [hj_eq]; field_simp; ring
  have ⟨h0_div, h1_div⟩ := one_sub_div_bounds hvw hvc
  have hposB_lt_A : posB < posA := by linarith
  have hposAB_diff : posA - posB < 1 := by linarith
  set sjm1 := (jm1.val * k) % n
  have hsjm1_lt : sjm1 < n := Nat.mod_lt _ j.pos
  have hs_next_eq : sj = (sjm1 + k) % n := mod_succ_sub_one j.val k n hj_pos
  by_cases hwrap_jm1 : sjm1 + k ≤ n
  · have hs_eq : sjm1 + k = sj := by
      rw [hs_next_eq, mod_eq_ite_of_lt_two_mul (by omega)]
      rcases lt_or_eq_of_le hwrap_jm1 with hlt | heq
      · rw [ite_eq_left hlt]
      · exfalso; rw [heq, Nat.mod_self] at hs_next_eq; omega
    refine transpose_cyclicMatrix_two_cohort_bridge
      (fun i ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t) hposB_lt_A.le hposAB_diff fun i ↦ ?_
    by_cases hi_sj : i.val < sj
    · exact Or.inr (hposA_val i hi_sj)
    · have hi_ge : sj ≤ i.val := not_lt.mp hi_sj
      have hMjm1_0 := m_eq_zero_of_nonwrap hk_le i jm1 hwrap_jm1 (Or.inr (by omega))
      have hi_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm1.succ = t2 := by
        rw [hjm1_succ, harr_j_eq i, ite_eq_left ⟨hsj_pos, hi_ge⟩]
      exact Or.inl (posB_of_stage_jm1_zero hvw hvc i jm1 hj1' ht_lt_t2 ht2_eq hi_succ hMjm1_0)
  · have hwrap_jm1_gt : n < sjm1 + k := not_le.mp hwrap_jm1
    have hs_eq : sj = sjm1 + k - n := by
      rw [hs_next_eq, mod_eq_ite_of_lt_two_mul (by omega), ite_eq_right (by omega)]
    have hs_lt_sjm1 : sj < sjm1 := by omega
    have hposB_mid : ∀ i : Fin n, sj ≤ i.val → i.val < sjm1 →
        travellerPos vw vc (cyclicMatrix n k)ᵀ i t = posB := by
      intro i hi_ge hi_sjm1
      have hMjm1_0 := m_eq_zero_of_wrap hk_le i jm1 hwrap_jm1_gt (by omega) hi_sjm1
      have hi_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm1.succ = t2 := by
        rw [hjm1_succ, harr_j_eq i, ite_eq_left ⟨hsj_pos, hi_ge⟩]
      exact posB_of_stage_jm1_zero hvw hvc i jm1 hj1' ht_lt_t2 ht2_eq hi_succ hMjm1_0
    have hposB_sj : travellerPos vw vc (cyclicMatrix n k)ᵀ ⟨sj, hsj_lt⟩ t = posB :=
      hposB_mid ⟨sj, hsj_lt⟩ le_rfl hs_lt_sjm1
    let t1 : ℝ := Tj + (1 / vw - 2 / vc)
    by_cases ht1 : t1 ≤ t
    · let posC := (jm1.val : ℝ) + vc * (t - t1)
      have hidB : posB = (j.val : ℝ) - vw * (t2 - t) := by
        dsimp [posB, t2]; rw [hj_eq]; field_simp; ring
      have hidC : posC = (j.val : ℝ) - vc * (t2 - t) := by
        dsimp [posC, t1, t2]; rw [hj_eq]; field_simp; ring
      have hposC_lt_B : posC < posB := by
        have hv : 0 < t2 - t := sub_pos.mpr ht_lt_t2; rw [hidB, hidC]; nlinarith
      have hposBC_diff : posB - posC < 1 := by
        have ht12 : t2 - t1 = 1 / vc := by dsimp [t1, t2]; ring
        have hdiff : posB - posC = (vc - vw) * (t2 - t) := by rw [hidB, hidC]; ring
        rw [hdiff]; exact mul_sub_lt_one_of_le_inv hvw hvc (by linarith [ht1, ht12])
      refine ⟨posC, posB, posA, hposC_lt_B.le, hposB_lt_A.le, hposBC_diff, hposAB_diff,
        by linarith, ⟨⟨sj, hsj_lt⟩, hposB_sj⟩, fun i ↦ ?_⟩
      by_cases hi_sj : i.val < sj
      · exact Or.inr (Or.inr (hposA_val i hi_sj))
      · have hi_ge : sj ≤ i.val := not_lt.mp hi_sj
        by_cases hi_sjm1 : i.val < sjm1
        · exact Or.inr (Or.inl (hposB_mid i hi_ge hi_sjm1))
        · have hi_ge_sjm1 : sjm1 ≤ i.val := not_lt.mp hi_sjm1
          have hMjm1_1 := m_eq_one_of_wrap hk_le i jm1 hwrap_jm1_gt (Or.inr hi_ge_sjm1)
          have hi_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm1.succ = t2 := by
            rw [hjm1_succ, harr_j_eq i, ite_eq_left ⟨hsj_pos, hi_ge⟩]
          have ht12 : t2 - 1 / vc = t1 := by dsimp [t1, t2]; ring
          have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm1.castSucc = t1 := by
            have hstep := unstalledArrival_succ_eq_add vw vc hbin i jm1
            rw [hi_succ, ite_eq_left hMjm1_1] at hstep; linarith
          exact Or.inl (travellerPos_eq_of_stage_one hvw hvc_pos hbin i jm1
            hi_cast hi_succ ht1 ht_lt_t2.le hMjm1_1)
    · have ht_lt_t1 : t < t1 := lt_of_not_ge ht1
      have hjm1_pos : 0 < jm1.val := by
        by_contra h0
        have : jm1.val = 0 := Nat.eq_zero_of_not_pos h0
        dsimp [sjm1] at hwrap_jm1_gt; rw [this, zero_mul, Nat.zero_mod] at hwrap_jm1_gt; omega
      let jm2 : Fin n := ⟨jm1.val - 1, by omega⟩
      have hjm2_succ : jm2.succ = jm1.castSucc := by ext; simp [jm2]; omega
      set sjm2 := (jm2.val * k) % n
      have hsjm2_lt : sjm2 < n := Nat.mod_lt _ j.pos
      have hsjm1_eq_mod : sjm1 = (sjm2 + k) % n := mod_succ_sub_one jm1.val k n hjm1_pos
      have hwrap_jm2 : sjm2 + k < n := by
        by_contra hge
        have hs_le : n ≤ sjm2 + k := not_lt.mp hge
        have hcur_lt2 : sjm2 + k < 2 * n := by omega
        have heq : sjm1 = sjm2 + k - n := by
          rw [hsjm1_eq_mod, mod_eq_ite_of_lt_two_mul hcur_lt2, ite_eq_right (not_lt.mpr hs_le)]
        omega
      have hsjm2_eq : sjm2 + k = sjm1 := by rw [hsjm1_eq_mod, Nat.mod_eq_of_lt hwrap_jm2]
      let posC := (jm2.val : ℝ) + vw * (t - (Tj - 2 / vc))
      have hjm1_eq : (jm1.val : ℝ) = (jm2.val : ℝ) + 1 := by
        have : jm1.val = jm2.val + 1 := by simp [jm2]; omega
        exact_mod_cast this
      have hBC_id : posB - posC = 1 - vw / vc := by
        dsimp [posB, posC]; rw [hjm1_eq]; field_simp; ring
      have hposC_lt_B : posC < posB := by linarith
      have hposBC_diff : posB - posC < 1 := by linarith
      refine ⟨posC, posB, posA, hposC_lt_B.le, hposB_lt_A.le, hposBC_diff, hposAB_diff,
        by linarith, ⟨⟨sj, hsj_lt⟩, hposB_sj⟩, fun i ↦ ?_⟩
      by_cases hi_sj : i.val < sj
      · exact Or.inr (Or.inr (hposA_val i hi_sj))
      · have hi_ge : sj ≤ i.val := not_lt.mp hi_sj
        by_cases hi_sjm1 : i.val < sjm1
        · exact Or.inr (Or.inl (hposB_mid i hi_ge hi_sjm1))
        · have hi_ge_sjm1 : sjm1 ≤ i.val := not_lt.mp hi_sjm1
          have hMjm1_1 := m_eq_one_of_wrap hk_le i jm1 hwrap_jm1_gt (Or.inr hi_ge_sjm1)
          have hi_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm1.succ = t2 := by
            rw [hjm1_succ, harr_j_eq i, ite_eq_left ⟨hsj_pos, hi_ge⟩]
          have ht12 : t2 - 1 / vc = t1 := by dsimp [t1, t2]; ring
          have hi_jm2_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm2.succ = t1 := by
            have hstep := unstalledArrival_succ_eq_add vw vc hbin i jm1
            rw [hi_succ, ite_eq_left hMjm1_1] at hstep; rw [hjm2_succ]; linarith
          have hMjm2_0 := m_eq_zero_of_nonwrap hk_le i jm2 hwrap_jm2.le (Or.inr (by omega))
          have hi_jm2_cast :
              unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm2.castSucc = Tj - 2 / vc := by
            have hstep := unstalledArrival_succ_eq_add vw vc hbin i jm2
            rw [hi_jm2_succ, ite_eq_right (by rw [hMjm2_0]; norm_num)] at hstep
            have ht1_sub : t1 - 1 / vw = Tj - 2 / vc := by dsimp [t1]; ring
            linarith
          have hle1 : Tj - 2 / vc ≤ t := by
            have : 0 < 2 / vc := div_pos zero_lt_two hvc_pos; linarith
          exact Or.inl (travellerPos_eq_of_stage_zero hvw hvc_pos hbin i jm2
            hi_jm2_cast hi_jm2_succ hle1 ht_lt_t1.le hMjm2_0)

private lemma three_cohorts_case_sj_nonwrap {n k : ℕ} [NeZero n] (hk_pos : 0 < k)
    (hk : 2 * k ≤ n) {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) {t : ℝ} (j : Fin n)
    (hj1 : unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc ≤ t)
    (hj2 : t < unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ)
    (hsj_pos : 0 < (j.val * k) % n) (hwrap_j : (j.val * k) % n + k ≤ n) :
    ∃ a b c : ℝ,
      a ≤ b ∧ b ≤ c ∧ b - a < 1 ∧ c - b < 1 ∧ c - a < 2 ∧
        (∃ i : Fin n, travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b) ∧
        ∀ i : Fin n,
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = a ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = c := by
  have hk_le : k ≤ n := by omega
  let Tj := unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc
  have hj1' : Tj ≤ t := hj1
  have hbin := isBinaryMatrix_transpose_cyclicMatrix n k
  have hvc_pos : 0 < vc := lt_trans hvw hvc
  set sj := (j.val * k) % n
  have hsj_lt : sj < n := Nat.mod_lt _ j.pos
  let t2 : ℝ := Tj + (1 / vw - 1 / vc)
  have harr_j_eq := castSucc_arrival_transpose_eq hk_le vw vc j
  have hi_succ_lt : ∀ i : Fin n,
      t < unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.succ := fun i ↦
    lt_of_lt_of_le hj2 (unstalledArrival_transpose_cyclicMatrix_zero_le hk_le hvw hvc i j.succ)
  have hM0j : (cyclicMatrix n k)ᵀ 0 j = 0 :=
    m_eq_zero_of_nonwrap hk_le 0 j hwrap_j (Or.inl hsj_pos)
  have hTj_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ = Tj + 1 / vw := by
    change unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ =
      unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc + 1 / vw
    rw [unstalledArrival_succ_eq_add vw vc hbin 0 j, ite_eq_right (by rw [hM0j]; norm_num)]
  have ht_sub_vw : t - Tj < 1 / vw := by linarith [hj2, hTj_succ]
  have hposA_val : ∀ i : Fin n, i.val < sj →
      travellerPos vw vc (cyclicMatrix n k)ᵀ i t = (j.val : ℝ) + vw * (t - Tj) := by
    intro i hi
    have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.castSucc = Tj := by
      rw [harr_j_eq i, ite_eq_right (by omega), add_zero]
    have hMij := m_eq_zero_of_nonwrap hk_le i j hwrap_j (Or.inl hi)
    exact travellerPos_eq_of_stage_zero hvw hvc_pos hbin i j hi_cast rfl hj1'
      (hi_succ_lt i).le hMij
  by_cases ht2 : t2 ≤ t
  · let posA := (j.val : ℝ) + vw * (t - Tj)
    let posB1 := (j.val : ℝ) + vc * (t - t2)
    let posB2 := (j.val : ℝ) + vw * (t - t2)
    have hposB2_le_B1 : posB2 ≤ posB1 := by
      have : 0 ≤ t - t2 := sub_nonneg.mpr ht2; dsimp [posB2, posB1]; nlinarith
    have hposB1_lt_A : posB1 < posA := by
      have hu : 0 < Tj + 1 / vw - t := by linarith
      have hid1 : posA = (j.val : ℝ) + 1 - vw * (Tj + 1 / vw - t) := by
        dsimp [posA]; field_simp; ring
      have hid2 : posB1 = (j.val : ℝ) + 1 - vc * (Tj + 1 / vw - t) := by
        dsimp [posB1, t2]; field_simp; ring
      rw [hid1, hid2]; nlinarith
    have hposB2_ge : (j.val : ℝ) ≤ posB2 := by
      have : 0 ≤ t - t2 := sub_nonneg.mpr ht2; dsimp [posB2]; nlinarith
    have hposA_lt : posA < (j.val : ℝ) + 1 := by
      have hmul := mul_lt_mul_of_pos_left ht_sub_vw hvw
      have hvw1 : vw * (1 / vw) = 1 := by field_simp
      dsimp [posA]; linarith
    refine ⟨posB2, posB1, posA, hposB2_le_B1, hposB1_lt_A.le, by linarith, by linarith,
      by linarith, ⟨⟨sj, hsj_lt⟩, ?_⟩, fun i ↦ ?_⟩
    · have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ ⟨sj, hsj_lt⟩ j.castSucc = t2 := by
        rw [harr_j_eq ⟨sj, hsj_lt⟩, ite_eq_left ⟨hsj_pos, le_rfl⟩]
      have hM1 := m_eq_one_of_nonwrap hk_le ⟨sj, hsj_lt⟩ j hwrap_j le_rfl (by simp; omega)
      exact travellerPos_eq_of_stage_one hvw hvc_pos hbin ⟨sj, hsj_lt⟩ j hi_cast rfl ht2
        (hi_succ_lt ⟨sj, hsj_lt⟩).le hM1
    · by_cases hi_sj : i.val < sj
      · exact Or.inr (Or.inr (hposA_val i hi_sj))
      · have hi_ge : sj ≤ i.val := not_lt.mp hi_sj
        have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.castSucc = t2 := by
          rw [harr_j_eq i, ite_eq_left ⟨hsj_pos, hi_ge⟩]
        by_cases hi_sk : i.val < sj + k
        · have hM1 := m_eq_one_of_nonwrap hk_le i j hwrap_j hi_ge hi_sk
          exact Or.inr (Or.inl (travellerPos_eq_of_stage_one hvw hvc_pos hbin i j hi_cast rfl
            ht2 (hi_succ_lt i).le hM1))
        · have hM0 := m_eq_zero_of_nonwrap hk_le i j hwrap_j (Or.inr (not_lt.mp hi_sk))
          exact Or.inl (travellerPos_eq_of_stage_zero hvw hvc_pos hbin i j hi_cast rfl
            ht2 (hi_succ_lt i).le hM0)
  · exact three_cohorts_case_sj_nonwrap_lt hk hvw hvc j hj1' hsj_pos (lt_of_not_ge ht2) hposA_val

private lemma three_cohorts_case_sj_wrap {n k : ℕ} [NeZero n] (hk : 2 * k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) {t : ℝ} (j : Fin n)
    (hj1 : unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc ≤ t)
    (hj2 : t < unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ)
    (hsj_pos : 0 < (j.val * k) % n) (hwrap_j : n < (j.val * k) % n + k) :
    ∃ a b c : ℝ,
      a ≤ b ∧ b ≤ c ∧ b - a < 1 ∧ c - b < 1 ∧ c - a < 2 ∧
        (∃ i : Fin n, travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b) ∧
        ∀ i : Fin n,
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = a ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = c := by
  have hk_le : k ≤ n := Nat.le_of_mul_le_mul_left (le_trans hk (by omega : n ≤ 2 * n)) zero_lt_two
  have hvc_pos : 0 < vc := lt_trans hvw hvc
  have hbin := isBinaryMatrix_transpose_cyclicMatrix n k
  let Tj := unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc
  have hj1' : Tj ≤ t := hj1
  set sj := (j.val * k) % n
  have hsj_lt : sj < n := Nat.mod_lt _ j.pos
  have hj_pos : 0 < j.val := j_pos_of_sj_pos j hsj_pos
  let jm1 : Fin n := ⟨j.val - 1, by omega⟩
  have hjm1_succ : jm1.succ = j.castSucc := by ext; simp [jm1]; omega
  let t2 : ℝ := Tj + (1 / vw - 1 / vc)
  have ht2_eq : t2 = Tj + (1 / vw - 1 / vc) := rfl
  have harr_j_eq := castSucc_arrival_transpose_eq hk_le vw vc j
  have hi_succ_lt : ∀ i : Fin n,
      t < unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.succ := fun i ↦
    lt_of_lt_of_le hj2 (unstalledArrival_transpose_cyclicMatrix_zero_le hk_le hvw hvc i j.succ)
  set s' := sj + k - n
  have hs'_pos : 0 < s' := by omega
  have hs'_lt_sj : s' < sj := by omega
  have hM0j : (cyclicMatrix n k)ᵀ 0 j = 1 :=
    m_eq_one_of_wrap hk_le 0 j hwrap_j (Or.inl hs'_pos)
  have hTj_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ = Tj + 1 / vc := by
    change unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.succ =
      unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 j.castSucc + 1 / vc
    rw [unstalledArrival_succ_eq_add vw vc hbin 0 j, ite_eq_left hM0j]
  have ht_sub_vc : t - Tj < 1 / vc := by linarith [hj2, hTj_succ]
  let posA := (j.val : ℝ) + vc * (t - Tj)
  let posB := (j.val : ℝ) + vw * (t - Tj)
  have hposB_le_A : posB ≤ posA := by
    have : 0 ≤ t - Tj := sub_nonneg.mpr hj1'; dsimp [posB, posA]; nlinarith
  have hposAB_diff : posA - posB < 1 := by
    have hid : posA - posB = (vc - vw) * (t - Tj) := by dsimp [posA, posB]; ring
    rw [hid]; exact mul_sub_lt_one_of_le_inv hvw hvc ht_sub_vc.le
  have hposA_lt : posA < (j.val : ℝ) + 1 := by
    have hmul := mul_lt_mul_of_pos_left ht_sub_vc hvc_pos
    have hvc1 : vc * (1 / vc) = 1 := by field_simp
    dsimp [posA]; linarith
  have hposB_ge : (j.val : ℝ) ≤ posB := by
    have : 0 ≤ t - Tj := sub_nonneg.mpr hj1'; dsimp [posB]; nlinarith
  have hposA_lt_s' : ∀ i : Fin n, i.val < s' →
      travellerPos vw vc (cyclicMatrix n k)ᵀ i t = posA := by
    intro i hi_s'
    have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.castSucc = Tj := by
      rw [harr_j_eq i, ite_eq_right (by omega), add_zero]
    have hM1 := m_eq_one_of_wrap hk_le i j hwrap_j (Or.inl hi_s')
    exact travellerPos_eq_of_stage_one hvw hvc_pos hbin i j hi_cast rfl hj1'
      (hi_succ_lt i).le hM1
  have hposB_s'_sj : ∀ i : Fin n, s' ≤ i.val → i.val < sj →
      travellerPos vw vc (cyclicMatrix n k)ᵀ i t = posB := by
    intro i hi_s' hi_sj
    have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.castSucc = Tj := by
      rw [harr_j_eq i, ite_eq_right (by omega), add_zero]
    have hM0 := m_eq_zero_of_wrap hk_le i j hwrap_j hi_s' hi_sj
    exact travellerPos_eq_of_stage_zero hvw hvc_pos hbin i j hi_cast rfl hj1'
      (hi_succ_lt i).le hM0
  have hposB_s' : travellerPos vw vc (cyclicMatrix n k)ᵀ ⟨s', by omega⟩ t = posB :=
    hposB_s'_sj ⟨s', by omega⟩ le_rfl hs'_lt_sj
  by_cases ht2 : t2 ≤ t
  · let posC := (j.val : ℝ) + vc * (t - t2)
    have hposC_ge : (j.val : ℝ) ≤ posC := by
      have : 0 ≤ t - t2 := sub_nonneg.mpr ht2; dsimp [posC]; nlinarith
    have hposC_lt_A : posC < posA := by
      have ht_d : t - t2 < t - Tj := by
        have : 0 < 1 / vw - 1 / vc := by
          have := one_div_lt_one_div_of_lt hvw hvc; linarith
        dsimp [t2]; linarith
      dsimp [posC, posA]; nlinarith
    let lo := min posB posC
    let mid := max posB posC
    have hlo_le_mid : lo ≤ mid := min_le_max
    have hmid_le_A : mid ≤ posA := max_le hposB_le_A hposC_lt_A.le
    have hlo_ge : (j.val : ℝ) ≤ lo := le_min hposB_ge hposC_ge
    have hmid_lt : mid < (j.val : ℝ) + 1 := lt_of_le_of_lt hmid_le_A hposA_lt
    have h_inh : ∃ i : Fin n, travellerPos vw vc (cyclicMatrix n k)ᵀ i t = mid := by
      rcases le_total posB posC with hBC | hCB
      · dsimp [mid]; rw [max_eq_right hBC]
        refine ⟨⟨sj, hsj_lt⟩, ?_⟩
        have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ ⟨sj, hsj_lt⟩ j.castSucc = t2 := by
          rw [harr_j_eq ⟨sj, hsj_lt⟩, ite_eq_left ⟨hsj_pos, le_rfl⟩]
        have hM1 := m_eq_one_of_wrap hk_le ⟨sj, hsj_lt⟩ j hwrap_j (Or.inr le_rfl)
        exact travellerPos_eq_of_stage_one hvw hvc_pos hbin ⟨sj, hsj_lt⟩ j hi_cast rfl ht2
          (hi_succ_lt ⟨sj, hsj_lt⟩).le hM1
      · dsimp [mid]; rw [max_eq_left hCB]; exact ⟨⟨s', by omega⟩, hposB_s'⟩
    refine ⟨lo, mid, posA, hlo_le_mid, hmid_le_A, by linarith, by linarith, by linarith,
      h_inh, fun i ↦ ?_⟩
    by_cases hi_sj : i.val < sj
    · by_cases hi_s' : i.val < s'
      · exact Or.inr (Or.inr (hposA_lt_s' i hi_s'))
      · have hpos := hposB_s'_sj i (not_lt.mp hi_s') hi_sj
        rcases le_total posB posC with hBC | hCB
        · rw [hpos, show lo = posB from min_eq_left hBC]; exact Or.inl rfl
        · rw [hpos, show mid = posB from max_eq_left hCB]; exact Or.inr (Or.inl rfl)
    · have hi_ge : sj ≤ i.val := not_lt.mp hi_sj
      have hi_cast : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i j.castSucc = t2 := by
        rw [harr_j_eq i, ite_eq_left ⟨hsj_pos, hi_ge⟩]
      have hM1 := m_eq_one_of_wrap hk_le i j hwrap_j (Or.inr hi_ge)
      have hpos := travellerPos_eq_of_stage_one hvw hvc_pos hbin i j hi_cast rfl ht2
        (hi_succ_lt i).le hM1
      rcases le_total posB posC with hBC | hCB
      · rw [hpos, show mid = posC from max_eq_right hBC]; exact Or.inr (Or.inl rfl)
      · rw [hpos, show lo = posC from min_eq_right hCB]; exact Or.inl rfl
  · have ht_lt_t2 : t < t2 := lt_of_not_ge ht2
    set sjm1 := (jm1.val * k) % n
    have hsjm1_lt : sjm1 < n := Nat.mod_lt _ j.pos
    have hs_next_eq : sj = (sjm1 + k) % n := mod_succ_sub_one j.val k n hj_pos
    have hwrap_jm1 : sjm1 + k < n := by
      by_contra hge
      have hs_le : n ≤ sjm1 + k := not_lt.mp hge
      have hcur_lt2 : sjm1 + k < 2 * n := by omega
      have heq : sj = sjm1 + k - n := by
        rw [hs_next_eq, mod_eq_ite_of_lt_two_mul hcur_lt2, ite_eq_right (not_lt.mpr hs_le)]
      omega
    have hsjm1_eq : sjm1 + k = sj := by rw [hs_next_eq, Nat.mod_eq_of_lt hwrap_jm1]
    let posC := (jm1.val : ℝ) + vw * (t - (Tj - 1 / vc))
    have hj_eq : (j.val : ℝ) = (jm1.val : ℝ) + 1 := by
      have : j.val = jm1.val + 1 := by simp [jm1]; omega
      exact_mod_cast this
    have hBC_id : posB - posC = 1 - vw / vc := by dsimp [posB, posC]; rw [hj_eq]; field_simp; ring
    have ⟨h0_div, h1_div⟩ := one_sub_div_bounds hvw hvc
    have hposC_lt_B : posC < posB := by linarith
    have hposBC_diff : posB - posC < 1 := by linarith
    refine ⟨posC, posB, posA, hposC_lt_B.le, hposB_le_A, hposBC_diff, hposAB_diff,
      by linarith, ⟨⟨s', by omega⟩, hposB_s'⟩, fun i ↦ ?_⟩
    by_cases hi_sj : i.val < sj
    · by_cases hi_s' : i.val < s'
      · exact Or.inr (Or.inr (hposA_lt_s' i hi_s'))
      · exact Or.inr (Or.inl (hposB_s'_sj i (not_lt.mp hi_s') hi_sj))
    · have hi_ge : sj ≤ i.val := not_lt.mp hi_sj
      have hi_succ : unstalledArrival vw vc (cyclicMatrix n k)ᵀ i jm1.succ = t2 := by
        rw [hjm1_succ, harr_j_eq i, ite_eq_left ⟨hsj_pos, hi_ge⟩]
      have hMjm1_0 := m_eq_zero_of_nonwrap hk_le i jm1 hwrap_jm1.le (Or.inr (by omega))
      exact Or.inl (posB_of_stage_jm1_zero hvw hvc i jm1 hj1' ht_lt_t2 ht2_eq hi_succ hMjm1_0)

private lemma transpose_cyclicMatrix_three_cohort_bounds {n k : ℕ} [NeZero n] (hk : 2 * k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) (t : ℝ) :
    ∃ a b c : ℝ,
      a ≤ b ∧ b ≤ c ∧ b - a < 1 ∧ c - b < 1 ∧ c - a < 2 ∧
        (∃ i : Fin n, travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b) ∧
        ∀ i : Fin n,
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = a ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = b ∨
          travellerPos vw vc (cyclicMatrix n k)ᵀ i t = c := by
  have hk_le : k ≤ n := by omega
  have hbin := isBinaryMatrix_transpose_cyclicMatrix n k
  have hK := isKUniform_transpose_cyclicMatrix hk_le
  have hvc_pos : 0 < vc := lt_trans hvw hvc
  by_cases ht0 : t ≤ 0
  · refine ⟨0, 0, 0, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, ⟨0, ?_⟩, fun i ↦ ?_⟩
    · exact travellerPos_of_nonpos hvw.le hvc_pos.le hbin 0 ht0
    · exact Or.inl (travellerPos_of_nonpos hvw.le hvc_pos.le hbin i ht0)
  have ht_pos : 0 < t := lt_of_not_ge ht0
  by_cases htn : optimalTime n k vw vc ≤ t
  · refine ⟨n, n, n, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, ⟨0, ?_⟩, fun i ↦ ?_⟩
    · exact travellerPos_of_last_le hvw hvc_pos hbin 0
        (by rwa [unstalledArrival_last vw vc hK.isRowKUniform 0])
    · exact Or.inl (travellerPos_of_last_le hvw hvc_pos hbin i
        (by rwa [unstalledArrival_last vw vc hK.isRowKUniform i]))
  have ht_lt_opt : t < unstalledArrival vw vc (cyclicMatrix n k)ᵀ 0 (Fin.last n) := by
    rw [unstalledArrival_last vw vc hK.isRowKUniform 0]; exact lt_of_not_ge htn
  rcases eq_or_ne k 0 with rfl | hk0
  · have hM0 : ∀ i : Fin n, (cyclicMatrix n 0)ᵀ i = (cyclicMatrix n 0)ᵀ 0 := fun i ↦ by
      ext l; simp only [transpose_cyclicMatrix_apply]
      have hno : ∀ x : Fin n, ¬ ∃ a < 0, (l.val * 0 + a) % n = x.val := fun _ ⟨_, ha, _⟩ ↦ by
        omega
      rw [ite_eq_right (hno i), ite_eq_right (hno 0)]
    have hpos_eq : ∀ i : Fin n,
        travellerPos vw vc (cyclicMatrix n 0)ᵀ i t =
          travellerPos vw vc (cyclicMatrix n 0)ᵀ 0 t := by
      intro i
      have harr_eq : ∀ p : Fin (n + 1),
          unstalledArrival vw vc (cyclicMatrix n 0)ᵀ i p =
            unstalledArrival vw vc (cyclicMatrix n 0)ᵀ 0 p := by
        intro p; by_cases hp0 : p.val = 0
        · have hpz : p = 0 := Fin.ext hp0; simp [hpz]
        · let l : Fin n := ⟨p.val - 1, by have := p.isLt; omega⟩
          have hp_succ : p = l.succ := by ext; simp [l]; omega
          rw [hp_succ, unstalledArrival_succ, unstalledArrival_succ]
          have hps :
              partialRowSum (cyclicMatrix n 0)ᵀ i l = partialRowSum (cyclicMatrix n 0)ᵀ 0 l := by
            simp only [partialRowSum_def, hM0 i]
          rw [hps]
      simp only [travellerPos_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [congrFun (hM0 i) l, harr_eq l.castSucc]
    exact ⟨travellerPos vw vc (cyclicMatrix n 0)ᵀ 0 t,
      travellerPos vw vc (cyclicMatrix n 0)ᵀ 0 t,
      travellerPos vw vc (cyclicMatrix n 0)ᵀ 0 t,
      le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, ⟨0, rfl⟩,
      fun i ↦ Or.inl (hpos_eq i)⟩
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  obtain ⟨j, hj1, hj2⟩ := exists_stage_of_mem_Ico vw vc (cyclicMatrix n k)ᵀ ht_pos ht_lt_opt
  by_cases hsj0 : (j.val * k) % n = 0
  · exact three_cohorts_case_sj_zero hk_pos hk_le hvw hvc j hj1 hj2 hsj0
  · have hsj_pos : 0 < (j.val * k) % n := Nat.pos_of_ne_zero hsj0
    by_cases hwrap_j : (j.val * k) % n + k ≤ n
    · exact three_cohorts_case_sj_nonwrap hk_pos hk hvw hvc j hj1 hj2 hsj_pos hwrap_j
    · exact three_cohorts_case_sj_wrap hk hvw hvc j hj1 hj2 hsj_pos (not_le.mp hwrap_j)

/-- When `2 * k ≤ n`, at every time `t : ℝ` there are at most `3` distinct traveller positions
under unstalled execution of `(cyclicMatrix n k)ᵀ`. -/
theorem transpose_cyclicMatrix_cohort_card_le_three {n k : ℕ} [NeZero n] (hk : 2 * k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) (t : ℝ) :
    (Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t).card ≤ 3 := by
  classical
  obtain ⟨a, b, c, _, _, _, _, _, _, hmem⟩ :=
    transpose_cyclicMatrix_three_cohort_bounds hk hvw hvc t
  have hsub : (Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t) ⊆
      ({a, b, c} : Finset ℝ) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hmem i
  calc (Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t).card
      ≤ ({a, b, c} : Finset ℝ).card := Finset.card_le_card hsub
    _ ≤ 3 := by
      have h1 : ({a, b, c} : Finset ℝ).card ≤ ({b, c} : Finset ℝ).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : ({b, c} : Finset ℝ).card ≤ ({c} : Finset ℝ).card + 1 :=
        Finset.card_insert_le _ _
      have h3 : ({c} : Finset ℝ).card = 1 := Finset.card_singleton c
      omega

/-- When `2 * k ≤ n`, any two adjacent distinct traveller positions `x < y` at time `t : ℝ`
under unstalled execution of `(cyclicMatrix n k)ᵀ` satisfy `y - x < 1`. -/
theorem transpose_cyclicMatrix_adjacent_cohort_dist_lt_one {n k : ℕ} [NeZero n] (hk : 2 * k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) (t : ℝ) {x y : ℝ}
    (hx : x ∈ Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t)
    (hy : y ∈ Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t)
    (hxy : x < y)
    (hadj : ∀ z ∈ Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t,
      z ≤ x ∨ y ≤ z) :
    y - x < 1 := by
  obtain ⟨a, b, c, hab, hbc, hba, hcb, _, ⟨ib, hib⟩, hmem⟩ :=
    transpose_cyclicMatrix_three_cohort_bounds hk hvw hvc t
  have hx_mem : x = a ∨ x = b ∨ x = c := by
    rw [Finset.mem_image] at hx; obtain ⟨ix, _, rfl⟩ := hx; exact hmem ix
  have hy_mem : y = a ∨ y = b ∨ y = c := by
    rw [Finset.mem_image] at hy; obtain ⟨iy, _, rfl⟩ := hy; exact hmem iy
  have hb_in : b ∈ Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t :=
    Finset.mem_image.mpr ⟨ib, Finset.mem_univ ib, hib⟩
  rcases hadj b hb_in with hbx | hyb
  · rcases hx_mem with rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl <;> linarith
  · rcases hx_mem with rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl <;> linarith

/-- When `2 * k ≤ n`, consecutive elements of the sorted cohort position list of
`(cyclicMatrix n k)ᵀ` at time `t : ℝ` are strictly less than `1` unit apart. -/
theorem transpose_cyclicMatrix_sorted_cohorts_isChain {n k : ℕ} [NeZero n] (hk : 2 * k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) (t : ℝ) :
    let positions := Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t
    List.IsChain (fun x y : ℝ ↦ y - x < 1) (positions.sort (· ≤ ·)) := by
  intro positions
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l₁ l₂ heq
  have ha_mem : a ∈ positions := (Finset.mem_sort (· ≤ ·)).mp (heq ▸ by simp)
  have hb_mem : b ∈ positions := (Finset.mem_sort (· ≤ ·)).mp (heq ▸ by simp)
  have hpair := positions.pairwise_sort (· ≤ ·)
  have hnodup := positions.sort_nodup (· ≤ ·)
  rw [heq] at hpair hnodup
  have hab_le : a ≤ b := by
    have h1 := (List.pairwise_append.mp hpair).2.1
    exact ((List.pairwise_cons.mp h1).1 b (by simp))
  have hab_ne : a ≠ b := by
    have h1 := (List.nodup_append.mp hnodup).2.1
    exact fun h ↦ ((List.nodup_cons.mp h1).1 (h ▸ by simp))
  have hab_lt : a < b := lt_of_le_of_ne hab_le hab_ne
  refine transpose_cyclicMatrix_adjacent_cohort_dist_lt_one hk hvw hvc t ha_mem hb_mem hab_lt ?_
  intro z hz
  have hz_list : z ∈ l₁ ++ a :: b :: l₂ := heq ▸ (Finset.mem_sort (· ≤ ·)).mpr hz
  simp only [List.mem_append, List.mem_cons] at hz_list
  rcases hz_list with hz1 | rfl | rfl | hz2
  · left
    exact (List.pairwise_append.mp hpair).2.2 z hz1 a (by simp)
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl
  · right
    have h1 := (List.pairwise_append.mp hpair).2.1
    have h2 := (List.pairwise_cons.mp h1).2
    exact (List.pairwise_cons.mp h2).1 z hz2

/-- When `2 * k ≤ n`, the separation between any two traveller positions of
`(cyclicMatrix n k)ᵀ` at time `t : ℝ` is strictly less than `2` units. -/
theorem transpose_cyclicMatrix_spread_lt_two {n k : ℕ} [NeZero n] (hk : 2 * k ≤ n)
    {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) (t : ℝ) {x y : ℝ}
    (hx : x ∈ Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t)
    (hy : y ∈ Finset.univ.image fun i : Fin n ↦ travellerPos vw vc (cyclicMatrix n k)ᵀ i t) :
    |x - y| < 2 := by
  obtain ⟨a, b, c, hab, hbc, _, _, hca, _, hmem⟩ :=
    transpose_cyclicMatrix_three_cohort_bounds hk hvw hvc t
  have hx_mem : x = a ∨ x = b ∨ x = c := by
    rw [Finset.mem_image] at hx; obtain ⟨ix, _, rfl⟩ := hx; exact hmem ix
  have hy_mem : y = a ∨ y = b ∨ y = c := by
    rw [Finset.mem_image] at hy; obtain ⟨iy, _, rfl⟩ := hy; exact hmem iy
  rw [abs_sub_lt_iff]
  rcases hx_mem with rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl <;>
    constructor <;> linarith

/-! ### Large separation when `2 * k > n` (`Example 5.4`) -/

/-- For `2 ≤ n`, `(cyclicMatrix n (n - 1))ᵀ` has zeros precisely along the anti-diagonal
`i + j = n - 1` and ones everywhere else. -/
theorem transpose_cyclicMatrix_sub_one_apply {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (cyclicMatrix n (n - 1))ᵀ i j = if i.val + j.val = n - 1 then 0 else 1 := by
  have hk_le : n - 1 ≤ n := Nat.sub_le n 1
  have hbin := isBinaryMatrix_transpose_cyclicMatrix n (n - 1) i j
  have hiff := transpose_cyclicMatrix_eq_one_iff_mod_sub hk_le i j
  have hmod_jk : (j.val * (n - 1)) % n = (n - j.val) % n := by
    rcases eq_or_ne j.val 0 with hj0 | hjne
    · simp [hj0]
    · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hjne
      have hmul' : j.val * (n - 1) = (n - j.val) + (j.val - 1) * n := by
        zify [show 1 ≤ n by omega, show j.val ≤ n by omega, hj1]; ring
      rw [hmul', Nat.add_mul_mod_self_right]
  have hiff2 : (i.val + n - (j.val * (n - 1)) % n) % n < n - 1 ↔ i.val + j.val ≠ n - 1 := by
    rw [hmod_jk]
    rcases eq_or_ne j.val 0 with hj0 | hjne
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
      omega
    · have hj_lt : n - j.val < n := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hjne)
      rw [Nat.mod_eq_of_lt hj_lt]
      have hsum_lt : i.val + n - (n - j.val) < 2 * n := by omega
      rw [mod_eq_ite_of_lt_two_mul hsum_lt]
      split_ifs <;> omega
  by_cases heq : i.val + j.val = n - 1
  · rw [ite_eq_left heq]
    rcases hbin with h0 | h1
    · exact h0
    · exfalso; exact (hiff2.mp (hiff.mp h1)) heq
  · rw [ite_eq_right heq]
    exact hiff.mpr (hiff2.mpr heq)

/-- Partial row sums of `(cyclicMatrix n (n - 1))ᵀ` (`2 ≤ n`). -/
theorem partialRowSum_transpose_cyclicMatrix_sub_one {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    partialRowSum (cyclicMatrix n (n - 1))ᵀ i j =
      (j.val : ℤ) + if i.val + j.val < n - 1 then 1 else 0 := by
  rw [partialRowSum_transpose_cyclicMatrix (Nat.sub_le n 1) i j]
  have hj1 : j.val ≤ n - 1 := by omega
  have hmul : (j.val + 1) * (n - 1) = (n - 1 - j.val) + j.val * n := by
    zify [show 1 ≤ n by omega, hj1]; ring
  have hrem : n - 1 - j.val < n := by omega
  have hdiv : ((j.val + 1) * (n - 1)) / n = j.val := by
    rw [hmul, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrem, zero_add]
  have hmod : ((j.val + 1) * (n - 1)) % n = n - 1 - j.val := by
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
  rw [hdiv, hmod]
  by_cases h : i.val + j.val < n - 1
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- For `M = (cyclicMatrix n (n - 1))ᵀ` (`2 ≤ n`), `0 < vw`, and `(n - 1) * vw < vc`, at time
`t = (n - 1) / vc` traveller `i` sits at `(n - 1 - i) + i * (vw / vc)`. -/
theorem example5_4_positions {n : ℕ} (hn : 2 ≤ n) {vw vc : ℝ} (hvw : 0 < vw)
    (hvc : ((n : ℝ) - 1) * vw < vc) (i : Fin n) :
    travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ i (((n : ℝ) - 1) / vc) =
      ((n - 1 - i.val : ℕ) : ℝ) + (i.val : ℝ) * (vw / vc) := by
  let M := (cyclicMatrix n (n - 1))ᵀ
  have hbin : IsBinaryMatrix M := isBinaryMatrix_transpose_cyclicMatrix n (n - 1)
  have hvc_pos : 0 < vc := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
    linarith [mul_pos hn1 hvw]
  have hn_sub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsum : ((n - 1 - i.val : ℕ) : ℝ) + (i.val : ℝ) = (n : ℝ) - 1 := by
    have h2 : ((n - 1 - i.val : ℕ) : ℝ) + (i.val : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 1 - i.val + i.val = n - 1)
    rwa [hn_sub_cast] at h2
  let j₀ : Fin n := ⟨n - 1 - i.val, by omega⟩
  have hMj₀ : M i j₀ = 0 := by
    rw [show M i j₀ = (cyclicMatrix n (n - 1))ᵀ i j₀ from rfl,
      transpose_cyclicMatrix_sub_one_apply hn i j₀, ite_eq_left (by dsimp [j₀]; omega)]
  have hcast : unstalledArrival vw vc M i j₀.castSucc = ((n - 1 - i.val : ℕ) : ℝ) / vc := by
    by_cases hj0 : j₀.val = 0
    · have hz : j₀.castSucc = 0 := by ext; simpa using hj0
      have hi_eq : n - 1 - i.val = 0 := by simpa [j₀] using hj0
      rw [hz, unstalledArrival_zero]; simp [hi_eq]
    · have hj₀_pos : 0 < n - 1 - i.val := Nat.pos_of_ne_zero hj0
      let jp : Fin n := ⟨j₀.val - 1, by omega⟩
      have hcast_eq : j₀.castSucc = jp.succ := by ext; simp [jp]; omega
      rw [hcast_eq, unstalledArrival_succ, partialRowSum_transpose_cyclicMatrix_sub_one hn,
        ite_eq_left (by show i.val + jp.val < n - 1; dsimp [jp, j₀]; omega)]
      have hjp1 : (jp.val : ℝ) + 1 = ((n - 1 - i.val : ℕ) : ℝ) := by
        exact_mod_cast (show jp.val + 1 = n - 1 - i.val by dsimp [jp, j₀]; omega)
      push_cast; rw [hjp1]; ring
  have hsucc : unstalledArrival vw vc M i j₀.succ =
      ((n - 1 - i.val : ℕ) : ℝ) / vc + 1 / vw := by
    rw [unstalledArrival_succ_eq_add vw vc hbin i j₀, hcast, ite_eq_right (by rw [hMj₀]; norm_num)]
  have hle1 : unstalledArrival vw vc M i j₀.castSucc ≤ ((n : ℝ) - 1) / vc := by
    rw [hcast]
    exact div_le_div_of_nonneg_right
      (by rw [← hn_sub_cast]; exact_mod_cast Nat.sub_le (n - 1) i.val) hvc_pos.le
  have hle2 : ((n : ℝ) - 1) / vc ≤ unstalledArrival vw vc M i j₀.succ := by
    rw [hsucc]
    have hi_le : (i.val : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← hn_sub_cast]; exact_mod_cast (by omega : i.val ≤ n - 1)
    have hi_div : (i.val : ℝ) / vc < 1 / vw := by
      rw [div_lt_div_iff₀ hvc_pos hvw, one_mul]; nlinarith
    linarith [show ((n : ℝ) - 1) / vc = ((n - 1 - i.val : ℕ) : ℝ) / vc + (i.val : ℝ) / vc by
      rw [← hsum, add_div]]
  rw [travellerPos_eq_of_stage_zero hvw hvc_pos hbin i j₀ hcast hsucc
    (hcast ▸ hle1) (hsucc ▸ hle2) hMj₀]
  change ((n - 1 - i.val : ℕ) : ℝ) + vw * (((n : ℝ) - 1) / vc -
      ((n - 1 - i.val : ℕ) : ℝ) / vc) = _
  rw [← sub_div, show ((n : ℝ) - 1) - ((n - 1 - i.val : ℕ) : ℝ) = (i.val : ℝ) by linarith]; ring

/-- For `2 ≤ n`, `0 < vw`, and `(n - 1) * vw < vc`, all `n` travellers under
`(cyclicMatrix n (n - 1))ᵀ` occupy distinct positions at `t = (n - 1) / vc`. -/
theorem example5_4_positions_card {n : ℕ} (hn : 2 ≤ n) {vw vc : ℝ} (hvw : 0 < vw)
    (hvc : ((n : ℝ) - 1) * vw < vc) :
    (Finset.univ.image fun i : Fin n ↦
      travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ i (((n : ℝ) - 1) / vc)).card = n := by
  have hinj : Function.Injective (fun i : Fin n ↦
      travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ i (((n : ℝ) - 1) / vc)) := by
    intro i₁ i₂ heq; dsimp only at heq
    rw [example5_4_positions hn hvw hvc i₁, example5_4_positions hn hvw hvc i₂] at heq
    wlog hle : i₁.val ≤ i₂.val
    · exact (this hn hvw hvc heq.symm (le_of_not_ge hle)).symm
    by_contra hne
    have hlt : i₁.val < i₂.val := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
    have hvc_pos : 0 < vc := by nlinarith
    have hvw_lt_vc : vw < vc := by nlinarith
    have hdiff_pos : (0 : ℝ) < ((i₂.val - i₁.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < i₂.val - i₁.val)
    have h1 : ((n - 1 - i₁.val : ℕ) : ℝ) - ((n - 1 - i₂.val : ℕ) : ℝ) =
        ((i₂.val - i₁.val : ℕ) : ℝ) := by
      linarith [show ((n - 1 - i₁.val : ℕ) : ℝ) = ((n - 1 - i₂.val : ℕ) : ℝ) +
          ((i₂.val - i₁.val : ℕ) : ℝ) by
        exact_mod_cast (by omega : n - 1 - i₁.val = (n - 1 - i₂.val) + (i₂.val - i₁.val))]
    have h2 : (i₂.val : ℝ) - (i₁.val : ℝ) = ((i₂.val - i₁.val : ℕ) : ℝ) := by
      linarith [show (i₂.val : ℝ) = (i₁.val : ℝ) + ((i₂.val - i₁.val : ℕ) : ℝ) by
        exact_mod_cast (by omega : i₂.val = i₁.val + (i₂.val - i₁.val))]
    have hmul : ((i₂.val - i₁.val : ℕ) : ℝ) * (1 - vw / vc) = 0 := by
      have : ((n - 1 - i₁.val : ℕ) : ℝ) - ((n - 1 - i₂.val : ℕ) : ℝ) =
          ((i₂.val : ℝ) - (i₁.val : ℝ)) * (vw / vc) := by linarith
      rw [h1, h2] at this; linarith
    exact absurd hmul (mul_pos hdiff_pos (by rw [sub_pos, div_lt_one hvc_pos]; exact hvw_lt_vc)).ne'
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- For `(cyclicMatrix n (n - 1))ᵀ` (`2 ≤ n`, `0 < vw`, `(n - 1) * vw < vc`) at
`t = (n - 1) / vc`, the separation between traveller `0` and traveller `n - 1` equals
`(n - 1) * (1 - vw / vc)`. -/
theorem example5_4_separation_eq {n : ℕ} (hn : 2 ≤ n) {vw vc : ℝ} (hvw : 0 < vw)
    (hvc : ((n : ℝ) - 1) * vw < vc) :
    travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ ⟨0, by omega⟩ (((n : ℝ) - 1) / vc) -
        travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ ⟨n - 1, by omega⟩ (((n : ℝ) - 1) / vc) =
      ((n : ℝ) - 1) * (1 - vw / vc) := by
  rw [example5_4_positions hn hvw hvc ⟨0, by omega⟩,
    example5_4_positions hn hvw hvc ⟨n - 1, by omega⟩]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, zero_add]
  rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]; ring

/-- When `3 ≤ n`, `0 < vw`, and `(n - 1) * vw < vc`, the separation between traveller `0` and
traveller `n - 1` under `(cyclicMatrix n (n - 1))ᵀ` at `t = (n - 1) / vc` strictly exceeds `1`
unit. -/
theorem example5_4_separation_gt_one {n : ℕ} (hn : 3 ≤ n) {vw vc : ℝ} (hvw : 0 < vw)
    (hvc : ((n : ℝ) - 1) * vw < vc) :
    1 < travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ ⟨0, by omega⟩ (((n : ℝ) - 1) / vc) -
      travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ ⟨n - 1, by omega⟩ (((n : ℝ) - 1) / vc) := by
  rw [example5_4_separation_eq (by omega) hvw hvc]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hvc_pos : 0 < vc := by nlinarith
  have hdiv : ((n : ℝ) - 1) * vw / vc < 1 := (div_lt_one hvc_pos).mpr hvc
  linarith [show ((n : ℝ) - 1) * (1 - vw / vc) = ((n : ℝ) - 1) - ((n : ℝ) - 1) * vw / vc by ring]

/-- For `2 ≤ n` and any `ε > 0`, there exist speeds `0 < vw < vc` and a time `t` at which the
separation between traveller `0` and traveller `n - 1` under `(cyclicMatrix n (n - 1))ᵀ`
exceeds `(n - 1) - ε`. -/
theorem example5_4_separation_tendsto {n : ℕ} (hn : 2 ≤ n) :
    ∀ ε > 0, ∃ vw vc t : ℝ, 0 < vw ∧ vw < vc ∧
      ((n : ℝ) - 1) - ε <
        travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ ⟨0, by omega⟩ t -
          travellerPos vw vc (cyclicMatrix n (n - 1))ᵀ ⟨n - 1, by omega⟩ t := by
  intro ε hε
  let vc : ℝ := max (n : ℝ) ((n : ℝ) / ε) + 1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hvc_gt_n : (n : ℝ) < vc := by linarith [le_max_left (n : ℝ) ((n : ℝ) / ε)]
  have hvc_gt_div : (n : ℝ) / ε < vc := by linarith [le_max_right (n : ℝ) ((n : ℝ) / ε)]
  have hvc_pos : 0 < vc := by linarith
  refine ⟨1, vc, ((n : ℝ) - 1) / vc, zero_lt_one, by linarith, ?_⟩
  rw [example5_4_separation_eq hn zero_lt_one (by linarith)]
  have hlt_eps : ((n : ℝ) - 1) / vc < ε := by
    rw [div_lt_iff₀ hvc_pos]; linarith [(div_lt_iff₀ hε).mp hvc_gt_div]
  linarith [show ((n : ℝ) - 1) * (1 - 1 / vc) = ((n : ℝ) - 1) - ((n : ℝ) - 1) / vc by ring]

end Papers.arxiv_2104_08905

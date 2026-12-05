module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, Kenneth Edwards,
   "Connections between two classes of generalized Fibonacci numbers squared and permanents of
   (0,1) Toeplitz matrices", arXiv:2107.02589, https://arxiv.org/abs/2107.02589, DOI:
   https://doi.org/10.1080/03081087.2022.2107979. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02589.AdjacentFences
public import Papers.arxiv_2107_02589.CombDecomposition

/-!
# Convolution Identities for `(m + 1, m + 2)` Generalized Fibonacci Squares

This module completes Section 4 of Michael A. Allen and Kenneth Edwards,
*Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1)
Toeplitz matrices* (`arXiv:2107.02589`, `GenFibSqr_04.tex`),
deriving Identities 4.5 and 4.6 for
`s_n^{(m + 1, m + 2)} = genFibPair (m + 1) (m + 2) n` (`1 ≤ m`), refuting and sharply repairing
the Section 4 OEIS A080013 note (`GenFibSqr_04.tex:688`), and providing concrete non-vacuity and
`m = 0` sharpness checks.

## Main declarations

* `genFibPair_succ_add_two_recurrence_of_one_le`, `genFibPair_succ_add_two_recurrence`,
  `genFibPair_succ_add_two_eq_zero_of_lt`, `genFibPair_succ_add_two_add_one`,
  `genFibPair_succ_add_two_add_two`, `genFibPair_succ_add_two_eq_zero_of_gt_lt`,
  `genFibPair_succ_add_two_two_mul_add_two`, `genFibPair_succ_add_two_le_one_of_lt`,
  `genFibPair_succ_add_two_sq_eq_self_of_lt`: recurrences and initial evaluations for
  `genFibPair (m + 1) (m + 2)`.
* `genFibPair_succ_add_two_sq_eq`: Identity 4.5, expanding
  `(genFibPair (m + 1) (m + 2) n)^2` (`1 ≤ m`) in terms of `restrictedPermCount {-2, m - 1, m}`.
* `genFibPair_succ_add_two_sq_eq_self_add`, `genFibPair_succ_add_two_sq_eq_self_add_ite`,
  `genFibPair_succ_add_two_sq_eq_self_add_Icc`: Identity 4.6, double-sum identity for `s_n^2 -
  s_n` (`1 ≤ m`).
* `oeis_a080013_note_disproof_one_four_zero`, `oeis_a080013_note_disproof_one_four`,
  `oeis_a080013_note_disproof_three_four`, `oeis_a080013_note_disproof_at_three`,
  `mixedCombMetatileCount_one_four_one`, `mixedCombMetatileCount_one_four_succ`,
  `mixedCombMetatileCount_three_four_add_seven`: refutation and sharp repair of the Section 4
  OEIS A080013 note (`GenFibSqr_04.tex:688`).
* `adjacentIdentities_witness_one`, `adjacentIdentities_witness_two`,
  `adjacentIdentities_sharpness`: non-vacuity checks (`m = 1, 2`) and `m = 0` / factor-`2`
  sharpness witnesses.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`, Section 4):
* Identity 4.5: `genFibPair_succ_add_two_sq_eq`.
* Identity 4.6: `genFibPair_succ_add_two_sq_eq_self_add`,
  `genFibPair_succ_add_two_sq_eq_self_add_ite`, `genFibPair_succ_add_two_sq_eq_self_add_Icc`.

## Formalization Notes

* In Section 4 (`GenFibSqr_04.tex:688`), the displayed note
  `\mu^{(1,4)}_{n+1} = \mu^{(3,4)}_{n+7} = P_n^{\{-2,-1,2\}}` omits the factor of `2` on
  `P_n^{\{-2,-1,2\}}` and misses the `n = 0` boundary `\mu^{(1,4)}_1 = 0`. Refuted in
  `oeis_a080013_note_disproof_one_four` and `oeis_a080013_note_disproof_three_four`, and
  repaired in `mixedCombMetatileCount_one_four_one`, `mixedCombMetatileCount_one_four_succ`, and
  `mixedCombMetatileCount_three_four_add_seven`.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Generalized Fibonacci Sequence `s_n^{(m + 1, m + 2)}` Basic Properties -/

section GenFibSuccAddTwo

/-- Linear recurrence for `genFibPair (m + 1) (m + 2)` at integer indices `1 ≤ k`. -/
theorem genFibPair_succ_add_two_recurrence_of_one_le (m : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    genFibPair (m + 1) (m + 2) k =
      genFibPair (m + 1) (m + 2) (k - ((m + 1 : ℕ) : ℤ)) +
        genFibPair (m + 1) (m + 2) (k - ((m + 2 : ℕ) : ℤ)) := by
  have hrec := genFibPair_recurrence (by omega : 0 < m + 1) (by omega : 0 < m + 2)
    (by omega : m + 1 ≠ m + 2) (n := k) (by omega)
  simpa [show k ≠ 0 by omega] using hrec

/-- Linear recurrence for `genFibPair (m + 1) (m + 2)` on `ℕ` with `δ_{n, 0}` initial term. -/
theorem genFibPair_succ_add_two_recurrence (m n : ℕ) :
    genFibPair (m + 1) (m + 2) n =
      (if n = 0 then 1 else 0) +
        genFibPair (m + 1) (m + 2) ((n : ℤ) - ((m + 1 : ℕ) : ℤ)) +
        genFibPair (m + 1) (m + 2) ((n : ℤ) - ((m + 2 : ℕ) : ℤ)) := by
  have hrec := genFibPair_recurrence (by omega : 0 < m + 1) (by omega : 0 < m + 2)
    (by omega : m + 1 ≠ m + 2) (n := (n : ℤ)) (Nat.cast_nonneg n)
  simp only [Nat.cast_eq_zero] at hrec
  omega

/-- For `0 < n ≤ m`, neither `m + 1` nor `m + 2` fits on an `n`-board, so
`genFibPair (m + 1) (m + 2) n = 0`. -/
theorem genFibPair_succ_add_two_eq_zero_of_lt {m n : ℕ} (hn0 : 0 < n) (hnm : n ≤ m) :
    genFibPair (m + 1) (m + 2) n = 0 := by
  have hrec := genFibPair_succ_add_two_recurrence_of_one_le m (k := (n : ℤ)) (by omega)
  rw [genFibPair_of_neg _ _ (by omega : (n : ℤ) - ((m + 1 : ℕ) : ℤ) < 0),
    genFibPair_of_neg _ _ (by omega : (n : ℤ) - ((m + 2 : ℕ) : ℤ) < 0)] at hrec
  exact hrec

/-- At `n = m + 1`, `genFibPair (m + 1) (m + 2) (m + 1) = 1`. -/
theorem genFibPair_succ_add_two_add_one (m : ℕ) :
    genFibPair (m + 1) (m + 2) (m + 1 : ℕ) = 1 := by
  have hrec :=
    genFibPair_succ_add_two_recurrence_of_one_le m (k := ((m + 1 : ℕ) : ℤ)) (by omega)
  rw [sub_self, genFibPair_zero,
    genFibPair_of_neg _ _ (by omega : ((m + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) < 0),
    add_zero] at hrec
  exact hrec

/-- For `1 ≤ m`, `genFibPair (m + 1) (m + 2) (m + 2) = 1`. -/
theorem genFibPair_succ_add_two_add_two {m : ℕ} (hm : 1 ≤ m) :
    genFibPair (m + 1) (m + 2) (m + 2 : ℕ) = 1 := by
  have hrec :=
    genFibPair_succ_add_two_recurrence_of_one_le m (k := ((m + 2 : ℕ) : ℤ)) (by omega)
  rw [show ((m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by omega,
    sub_self, genFibPair_succ_add_two_eq_zero_of_lt Nat.zero_lt_one hm,
    genFibPair_zero, zero_add] at hrec
  exact hrec

/-- For `m + 2 < n < 2 * m + 2`, `genFibPair (m + 1) (m + 2) n = 0`. -/
theorem genFibPair_succ_add_two_eq_zero_of_gt_lt {m n : ℕ}
    (h1 : m + 2 < n) (h2 : n < 2 * m + 2) :
    genFibPair (m + 1) (m + 2) n = 0 := by
  have hrec := genFibPair_succ_add_two_recurrence_of_one_le m (k := (n : ℤ)) (by omega)
  rw [show (n : ℤ) - ((m + 1 : ℕ) : ℤ) = ((n - (m + 1) : ℕ) : ℤ) by omega,
    show (n : ℤ) - ((m + 2 : ℕ) : ℤ) = ((n - (m + 2) : ℕ) : ℤ) by omega,
    genFibPair_succ_add_two_eq_zero_of_lt (n := n - (m + 1)) (by omega) (by omega),
    genFibPair_succ_add_two_eq_zero_of_lt (n := n - (m + 2)) (by omega) (by omega)] at hrec
  exact hrec

/-- For `1 ≤ m`, `genFibPair (m + 1) (m + 2) (2 * m + 2) = 1`. -/
theorem genFibPair_succ_add_two_two_mul_add_two {m : ℕ} (hm : 1 ≤ m) :
    genFibPair (m + 1) (m + 2) (2 * m + 2 : ℕ) = 1 := by
  have hrec :=
    genFibPair_succ_add_two_recurrence_of_one_le m (k := ((2 * m + 2 : ℕ) : ℤ)) (by omega)
  rw [show ((2 * m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by omega,
    show ((2 * m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) = (m : ℤ) by omega,
    genFibPair_succ_add_two_add_one m,
    genFibPair_succ_add_two_eq_zero_of_lt hm (le_refl m), add_zero] at hrec
  exact hrec

/-- For `1 ≤ m` and `n < 2 * m + 3`, `genFibPair (m + 1) (m + 2) n ≤ 1`. -/
theorem genFibPair_succ_add_two_le_one_of_lt {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (hn : n < 2 * m + 3) :
    genFibPair (m + 1) (m + 2) n ≤ 1 := by
  rcases (show n = 0 ∨ (0 < n ∧ n ≤ m) ∨ n = m + 1 ∨ n = m + 2 ∨
      (m + 2 < n ∧ n < 2 * m + 2) ∨ n = 2 * m + 2 by omega) with
      rfl | ⟨h0, hnm⟩ | rfl | rfl | ⟨h1, h2⟩ | rfl
  · rw [Nat.cast_zero, genFibPair_zero]
  · rw [genFibPair_succ_add_two_eq_zero_of_lt h0 hnm]
    decide
  · rw [genFibPair_succ_add_two_add_one m]
  · rw [genFibPair_succ_add_two_add_two hm]
  · rw [genFibPair_succ_add_two_eq_zero_of_gt_lt h1 h2]
    decide
  · rw [genFibPair_succ_add_two_two_mul_add_two hm]

/-- For `1 ≤ m` and `n < 2 * m + 3`, `s_n^{(m + 1, m + 2)} ∈ {0, 1}` so `s_n^2 = s_n`. -/
theorem genFibPair_succ_add_two_sq_eq_self_of_lt {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (hn : n < 2 * m + 3) :
    (genFibPair (m + 1) (m + 2) n) ^ 2 = genFibPair (m + 1) (m + 2) n := by
  have h := genFibPair_succ_add_two_le_one_of_lt hm hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · simp [h0]
  · simp [h1]

end GenFibSuccAddTwo

/-! ### Identities 4.5 and 4.6 for `s_n^{(m + 1, m + 2)}` (`1 ≤ m`) -/

section AdjacentIdentities

/-- Last-metatile recurrence: for all `1 ≤ m` and `n : ℕ`,
`(genFibPair (m + 1) (m + 2) n)^2` equals `δ_{n, 0} + s_{n - m - 1}^2 + s_{n - m - 2}^2` plus
twice the convolution of `restrictedPermCount {-2, m - 1, m} (l - 2m - 3)` with `s_{n - l}^2`
over `l ∈ Finset.Icc (2 * m + 3) n`. -/
theorem genFibPair_succ_add_two_sq_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (genFibPair (m + 1) (m + 2) n) ^ 2 =
      (if n = 0 then 1 else 0) +
        (genFibPair (m + 1) (m + 2) ((n : ℤ) - ((m + 1 : ℕ) : ℤ))) ^ 2 +
        (genFibPair (m + 1) (m + 2) ((n : ℤ) - ((m + 2 : ℕ) : ℤ))) ^ 2 +
        2 * ∑ l ∈ Finset.Icc (2 * m + 3) n,
          restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((l : ℤ) - 2 * m - 3) *
            (genFibPair (m + 1) (m + 2) ((n : ℤ) - l)) ^ 2 := by
  have hsq := genFibPair_sq_eq_sum_combMetatiles (by omega : 0 < m + 1)
    (by omega : m + 1 < m + 2) n
  have hsplit :
      (∑ l ∈ Finset.Icc (m + 2) n,
          mixedCombMetatileCount (m + 1) (m + 2) l *
            (genFibPair (m + 1) (m + 2) ((n : ℤ) - l)) ^ 2) =
        2 * ∑ l ∈ Finset.Icc (2 * m + 3) n,
          restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((l : ℤ) - 2 * m - 3) *
            (genFibPair (m + 1) (m + 2) ((n : ℤ) - l)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (m + 2) n) (fun l ↦ l < 2 * m + 3)]
    have hzero :
        (∑ l ∈ (Finset.Icc (m + 2) n).filter (fun l ↦ l < 2 * m + 3),
            mixedCombMetatileCount (m + 1) (m + 2) l *
              (genFibPair (m + 1) (m + 2) ((n : ℤ) - l)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [mixedCombMetatileCount_succ_add_two_eq_zero_of_lt hm (Finset.mem_filter.mp hl).2,
          zero_mul]
    have hfilt :
        (Finset.Icc (m + 2) n).filter (fun l ↦ ¬ l < 2 * m + 3) = Finset.Icc (2 * m + 3) n := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hzero, zero_add, hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_ge : 2 * m + 3 ≤ l := (Finset.mem_Icc.mp hl).1
    rw [mixedCombMetatileCount_succ_add_two m hl_ge, mul_assoc]
  rw [hsq, hsplit]

private noncomputable def adjacentTailPermSum (m u : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc (2 * m + 3) u,
    restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 2 * m - 3) *
      (genFibPair (m + 1) (m + 2) ((u : ℤ) - r)) ^ 2

private noncomputable def adjacentPermMixedSum (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 0 n, ∑ r ∈ Finset.Icc (2 * m + 3) (n - k),
    restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 2 * m - 3) *
      genFibPair (m + 1) (m + 2) k *
      (genFibPair (m + 1) (m + 2) ((n : ℤ) - k - r)) ^ 2

private lemma adjacentPermMixedSum_eq_rev (m n : ℕ) :
    adjacentPermMixedSum m n =
      ∑ u ∈ Finset.Icc 0 n,
        genFibPair (m + 1) (m + 2) ((n : ℤ) - u) * adjacentTailPermSum m u := by
  dsimp only [adjacentPermMixedSum, adjacentTailPermSum]
  have h1 :
      (∑ k ∈ Finset.Icc 0 n, ∑ r ∈ Finset.Icc (2 * m + 3) (n - k),
          restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 2 * m - 3) *
            genFibPair (m + 1) (m + 2) k *
            (genFibPair (m + 1) (m + 2) ((n : ℤ) - k - r)) ^ 2) =
        ∑ k ∈ Finset.Icc 0 n, genFibPair (m + 1) (m + 2) k *
          ∑ r ∈ Finset.Icc (2 * m + 3) (n - k),
            restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 2 * m - 3) *
              (genFibPair (m + 1) (m + 2) (((n - k : ℕ) : ℤ) - r)) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show ((n - k : ℕ) : ℤ) - r = (n : ℤ) - k - r by omega]
    ring
  rw [h1]
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun u hu ↦ ⟨n - u, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hu; omega,
      by rw [Finset.mem_Icc] at hu; omega⟩, by rw [Finset.mem_Icc] at hu; omega⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [show (n : ℤ) - ((n - k : ℕ) : ℤ) = (k : ℤ) by omega])

private lemma adjacentTailPermSum_trim (m n d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (∑ u ∈ Finset.Icc 0 (n - 1),
        genFibPair (m + 1) (m + 2) ((n : ℤ) - (d : ℕ) - u) * adjacentTailPermSum m u) =
      ∑ u ∈ Finset.Icc 0 (n - d),
        genFibPair (m + 1) (m + 2) (((n - d : ℕ) : ℤ) - u) * adjacentTailPermSum m u := by
  have hsub : Finset.Icc 0 (n - d) ⊆ Finset.Icc 0 (n - 1) := fun u hu ↦ by
    rw [Finset.mem_Icc] at hu ⊢
    omega
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∀ u ∈ Finset.Icc 0 (n - 1) \ Finset.Icc 0 (n - d),
      genFibPair (m + 1) (m + 2) ((n : ℤ) - (d : ℕ) - u) * adjacentTailPermSum m u = 0 := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
    rw [Finset.mem_Icc] at hu1 hu2
    rw [genFibPair_of_neg _ _ (by omega : (n : ℤ) - (d : ℕ) - u < 0), zero_mul]
  rw [Finset.sum_eq_zero hzero, zero_add]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show (n : ℤ) - (d : ℕ) - u = ((n - d : ℕ) : ℤ) - u by omega]

private lemma adjacentPermMixedSum_recurrence (m : ℕ) {n : ℕ} (hn : m + 2 ≤ n) :
    adjacentPermMixedSum m n =
      adjacentTailPermSum m n + adjacentPermMixedSum m (n - (m + 1)) +
        adjacentPermMixedSum m (n - (m + 2)) := by
  rw [adjacentPermMixedSum_eq_rev, adjacentPermMixedSum_eq_rev, adjacentPermMixedSum_eq_rev]
  have htop :
      (∑ u ∈ Finset.Icc 0 n,
          genFibPair (m + 1) (m + 2) ((n : ℤ) - u) * adjacentTailPermSum m u) =
        (∑ u ∈ Finset.Icc 0 (n - 1),
          genFibPair (m + 1) (m + 2) ((n : ℤ) - u) * adjacentTailPermSum m u) +
          genFibPair (m + 1) (m + 2) ((n : ℤ) - n) * adjacentTailPermSum m n := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _)]
    simp only [show n - 1 + 1 = n by omega]
  rw [htop, sub_self, genFibPair_zero, one_mul]
  have hsplit :
      (∑ u ∈ Finset.Icc 0 (n - 1),
          genFibPair (m + 1) (m + 2) ((n : ℤ) - u) * adjacentTailPermSum m u) =
        ∑ u ∈ Finset.Icc 0 (n - 1),
          genFibPair (m + 1) (m + 2) ((n : ℤ) - ((m + 1 : ℕ) : ℤ) - u) *
            adjacentTailPermSum m u +
          ∑ u ∈ Finset.Icc 0 (n - 1),
            genFibPair (m + 1) (m + 2) ((n : ℤ) - ((m + 2 : ℕ) : ℤ) - u) *
              adjacentTailPermSum m u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    have hrec := genFibPair_succ_add_two_recurrence_of_one_le m (k := (n : ℤ) - u) (by omega)
    rw [show (n : ℤ) - u - ((m + 1 : ℕ) : ℤ) = (n : ℤ) - ((m + 1 : ℕ) : ℤ) - u by ring,
      show (n : ℤ) - u - ((m + 2 : ℕ) : ℤ) = (n : ℤ) - ((m + 2 : ℕ) : ℤ) - u by ring] at hrec
    rw [hrec, add_mul]
  have htrim1 := adjacentTailPermSum_trim m n (m + 1) (by omega) (by omega)
  have htrim2 := adjacentTailPermSum_trim m n (m + 2) (by omega) hn
  simp only [Nat.cast_add, Nat.cast_ofNat] at hsplit htrim1 htrim2
  rw [hsplit, htrim1, htrim2]
  ring

private lemma genFibPair_succ_add_two_sq_eq_self_add_permMixed {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (genFibPair (m + 1) (m + 2) n) ^ 2 =
      genFibPair (m + 1) (m + 2) n + 2 * adjacentPermMixedSum m n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n (2 * m + 3) with hn | hn
    · have hm0 : adjacentPermMixedSum m n = 0 := Finset.sum_eq_zero fun k _ ↦ by
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rw [hm0, mul_zero, add_zero, genFibPair_succ_add_two_sq_eq_self_of_lt hm hn]
    · have hrec := genFibPair_succ_add_two_recurrence_of_one_le m (k := (n : ℤ)) (by omega)
      have hsq := genFibPair_succ_add_two_sq_eq hm n
      have hmrec := adjacentPermMixedSum_recurrence m (by omega : m + 2 ≤ n)
      have ih1 := ih (n - (m + 1)) (by omega)
      have ih2 := ih (n - (m + 2)) (by omega)
      rw [show (n : ℤ) - ((m + 1 : ℕ) : ℤ) = ((n - (m + 1) : ℕ) : ℤ) by omega,
        show (n : ℤ) - ((m + 2 : ℕ) : ℤ) = ((n - (m + 2) : ℕ) : ℤ) by omega] at hrec hsq
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add] at hsq
      have htail : adjacentTailPermSum m n =
          ∑ l ∈ Finset.Icc (2 * m + 3) n,
            restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((l : ℤ) - 2 * m - 3) *
              (genFibPair (m + 1) (m + 2) ((n : ℤ) - l)) ^ 2 := rfl
      rw [← htail] at hsq
      linarith [hrec, hsq, hmrec, ih1, ih2]

private lemma sum_Icc_zero_eq_sum_range {n c : ℕ} (hc : c ≤ n + 1) (g : ℕ → ℕ)
    (hg : ∀ k, c ≤ k → g k = 0) :
    (∑ k ∈ Finset.Icc 0 n, g k) = ∑ k ∈ Finset.range c, g k := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 n) (fun k ↦ k < c)]
  have hzero : (∑ k ∈ (Finset.Icc 0 n).filter (fun k ↦ ¬ k < c), g k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hg k (not_lt.mp (Finset.mem_filter.mp hk).2)
  rw [hzero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  omega

private lemma sum_range_eq_ite_Icc {n d : ℕ} (g : ℕ → ℕ) :
    (∑ k ∈ Finset.range (n + 1 - d), g k) =
      if d ≤ n then ∑ k ∈ Finset.Icc 0 (n - d), g k else 0 := by
  by_cases hn : d ≤ n
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  · simp only [hn, ↓reduceIte, show n + 1 - d = 0 by omega, Finset.range_zero, Finset.sum_empty]

private lemma sum_ite_Icc_eq_Icc {n d : ℕ} (g : ℕ → ℕ) (hg : n < d → g 0 = 0) :
    (if d ≤ n then ∑ k ∈ Finset.Icc 0 (n - d), g k else 0) =
      ∑ k ∈ Finset.Icc 0 (n - d), g k := by
  split_ifs with hn
  · rfl
  · rw [show n - d = 0 by omega, Finset.Icc_self, Finset.sum_singleton, hg (not_le.mp hn)]

private lemma adjacentPermMixedSum_eq_sum_range (m n : ℕ) :
    adjacentPermMixedSum m n =
      ∑ k ∈ Finset.range (n - (2 * m + 2)), ∑ r ∈ Finset.Icc (2 * m + 3) (n - k),
        restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 2 * m - 3) *
          genFibPair (m + 1) (m + 2) k *
          (genFibPair (m + 1) (m + 2) ((n : ℤ) - k - r)) ^ 2 :=
  sum_Icc_zero_eq_sum_range (by omega) _ fun k hk ↦ by
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Double-sum first-mixed-metatile identity (`\label{I:s2-sII}`,
`Finset.range` outer domain): for all `1 ≤ m` and `n : ℕ`, `s_n^2 = s_n + 2 * ∑ k ∈ Finset.range
(n - (2 * m + 2)), ∑ r ∈ Finset.Icc (2 * m + 3) (n - k),
P_{r - 2m - 3}^{\{-2, m - 1, m\}} * s_k * s_{n - k - r}^2`. -/
theorem genFibPair_succ_add_two_sq_eq_self_add {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (genFibPair (m + 1) (m + 2) n) ^ 2 =
      genFibPair (m + 1) (m + 2) n +
        2 * ∑ k ∈ Finset.range (n - (2 * m + 2)), ∑ r ∈ Finset.Icc (2 * m + 3) (n - k),
          restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 2 * m - 3) *
            genFibPair (m + 1) (m + 2) k *
            (genFibPair (m + 1) (m + 2) ((n : ℤ) - k - r)) ^ 2 := by
  rw [genFibPair_succ_add_two_sq_eq_self_add_permMixed hm, adjacentPermMixedSum_eq_sum_range]

/-- Double-sum first-mixed-metatile identity (`\label{I:s2-sII}`, guarded
`if 2 * m + 3 ≤ n` form with `Finset.Icc 0 (n - 2 * m - 3)`): for all `1 ≤ m` and `n : ℕ`,
`s_n^2 = s_n + if 2 * m + 3 ≤ n then 2 * ∑ k ∈ Finset.Icc 0 (n - 2 * m - 3), ... else 0`. -/
theorem genFibPair_succ_add_two_sq_eq_self_add_ite {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (genFibPair (m + 1) (m + 2) n) ^ 2 =
      genFibPair (m + 1) (m + 2) n +
        if 2 * m + 3 ≤ n then
          2 * ∑ k ∈ Finset.Icc 0 (n - 2 * m - 3), ∑ r ∈ Finset.Icc (2 * m + 3) (n - k),
            restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 2 * m - 3) *
              genFibPair (m + 1) (m + 2) k *
              (genFibPair (m + 1) (m + 2) ((n : ℤ) - k - r)) ^ 2
        else 0 := by
  rw [genFibPair_succ_add_two_sq_eq_self_add hm,
    show n - (2 * m + 2) = n + 1 - (2 * m + 3) by omega, sum_range_eq_ite_Icc]
  split_ifs with hn
  · rw [show n - (2 * m + 3) = n - 2 * m - 3 by omega]
  · simp

/-- Double-sum first-mixed-metatile identity (`\label{I:s2-sII}`, unguarded
`Finset.Icc 0 (n - 2 * m - 3)` form): valid for all `1 ≤ m` and `n : ℕ` because when
`n < 2 * m + 3`, `n - 2 * m - 3 = 0` and the `k = 0` inner interval `Finset.Icc (2 * m + 3) n`
is empty. -/
theorem genFibPair_succ_add_two_sq_eq_self_add_Icc {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (genFibPair (m + 1) (m + 2) n) ^ 2 =
      genFibPair (m + 1) (m + 2) n +
        2 * ∑ k ∈ Finset.Icc 0 (n - 2 * m - 3), ∑ r ∈ Finset.Icc (2 * m + 3) (n - k),
          restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 2 * m - 3) *
            genFibPair (m + 1) (m + 2) k *
            (genFibPair (m + 1) (m + 2) ((n : ℤ) - k - r)) ^ 2 := by
  rw [genFibPair_succ_add_two_sq_eq_self_add hm,
    show n - (2 * m + 2) = n + 1 - (2 * m + 3) by omega,
    sum_range_eq_ite_Icc,
    sum_ite_Icc_eq_Icc _ fun h ↦ by rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty],
    show n - (2 * m + 3) = n - 2 * m - 3 by omega]

end AdjacentIdentities

/-! ### OEIS A080013 Note Discrepancy (`GenFibSqr_04.tex:688`): Disproofs and Repairs -/

section OeisA080013Erratum

/-- At `n = 0`, `mixedCombMetatileCount 1 4 1 = 0` whereas
`restrictedPermCount ({-2, -1, 2} : Set ℤ) 0 = 1`. -/
theorem oeis_a080013_note_disproof_one_four_zero :
    mixedCombMetatileCount 1 4 1 = 0 ∧
      restrictedPermCount ({-2, -1, 2} : Set ℤ) 0 = 1 :=
  ⟨mixedCombMetatileCount_one_add_two_of_one 2, restrictedPermCount_zero _⟩

/-- Sharp `n = 0` identity for `(1, 4)`-comb metatiles: `mixedCombMetatileCount 1 4 1 = 0`. -/
theorem mixedCombMetatileCount_one_four_one :
    mixedCombMetatileCount 1 4 1 = 0 :=
  mixedCombMetatileCount_one_add_two_of_one 2

/-- Sharp repaired identity for `(1, 4)`-comb metatiles (`1 ≤ n`):
`mixedCombMetatileCount 1 4 (n + 1) = 2 * restrictedPermCount ({-2, -1, 2} : Set ℤ) n`. -/
theorem mixedCombMetatileCount_one_four_succ {n : ℕ} (hn : 1 ≤ n) :
    mixedCombMetatileCount 1 4 (n + 1) =
      2 * restrictedPermCount ({-2, -1, 2} : Set ℤ) n := by
  have h := mixedCombMetatileCount_one_add_two 2 (l := n + 1) (by omega)
  simp only [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega] at h
  exact h

/-- Sharp repaired identity for `(3, 4)`-comb metatiles (`n : ℕ`):
`mixedCombMetatileCount 3 4 (n + 7) = 2 * restrictedPermCount ({-2, -1, 2} : Set ℤ) n`. -/
theorem mixedCombMetatileCount_three_four_add_seven (n : ℕ) :
    mixedCombMetatileCount 3 4 (n + 7) =
      2 * restrictedPermCount ({-2, -1, 2} : Set ℤ) n := by
  have h := mixedCombMetatileCount_succ_add_two 2 (l := n + 7) (by omega)
  have hset : ({-2, (2 : ℤ) - 1, (2 : ℤ)} : Set ℤ) =
      {x : ℤ | -x ∈ ({-2, -1, 2} : Set ℤ)} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    omega
  rw [show ((n + 7 : ℕ) : ℤ) - 2 * ((2 : ℕ) : ℤ) - 3 = (n : ℤ) by omega,
    show ((2 : ℕ) : ℤ) = 2 by rfl, hset, restrictedPermCount_neg_eq] at h
  exact h

/-- Refutation of the literal OEIS A080013 note equality
`\mu^{(1,4)}_{n+1} = P_n^{\{-2,-1,2\}}` (`GenFibSqr_04.tex:688`): it fails both at `n = 0`
(`0 ≠ 1`) and at `n = 3` (`2 ≠ 1`). -/
theorem oeis_a080013_note_disproof_one_four :
    ¬ (∀ n : ℕ,
      mixedCombMetatileCount 1 4 (n + 1) =
        restrictedPermCount ({-2, -1, 2} : Set ℤ) n) := by
  intro h
  have h0 := h 0
  rw [show 0 + 1 = 1 by decide, mixedCombMetatileCount_one_four_one,
    Nat.cast_zero, restrictedPermCount_zero] at h0
  omega

/-- Refutation of the literal OEIS A080013 note equality
`\mu^{(3,4)}_{n+7} = P_n^{\{-2,-1,2\}}` (`GenFibSqr_04.tex:688`): for all `n` it has a missing
factor of `2`, failing already at `n = 0` (`2 ≠ 1`) and `n = 3` (`2 ≠ 1`). -/
theorem oeis_a080013_note_disproof_three_four :
    ¬ (∀ n : ℕ,
      mixedCombMetatileCount 3 4 (n + 7) =
        restrictedPermCount ({-2, -1, 2} : Set ℤ) n) := by
  intro h
  have h0 := h 0
  rw [zero_add, show mixedCombMetatileCount 3 4 (0 + 7) = 2 from by
    rw [mixedCombMetatileCount_three_four_add_seven 0, Nat.cast_zero, restrictedPermCount_zero]]
    at h0
  rw [Nat.cast_zero, restrictedPermCount_zero] at h0
  omega

/-- Explicit `n = 3` failure (`2 ≠ 1`) of both equalities in the Section 4 OEIS A080013 note
(`GenFibSqr_04.tex:688`): `mixedCombMetatileCount 1 4 4 = 2` and
`mixedCombMetatileCount 3 4 10 = 2`, whereas `P_3^{\{-2,-1,2\}} = 1`. -/
theorem oeis_a080013_note_disproof_at_three :
    mixedCombMetatileCount 1 4 4 = 2 ∧
      mixedCombMetatileCount 3 4 10 = 2 ∧
      restrictedPermCount ({-2, -1, 2} : Set ℤ) 3 = 1 := by
  have hp3 : restrictedPermCount ({-2, -1, 2} : Set ℤ) 3 = 1 :=
    restrictedPermCount_neg_two_neg_one_two_three.1
  have h1 : mixedCombMetatileCount 1 4 (3 + 1) = 2 := by
    rw [mixedCombMetatileCount_one_four_succ (by decide), Nat.cast_ofNat, hp3]
  have h3 : mixedCombMetatileCount 3 4 (3 + 7) = 2 := by
    rw [mixedCombMetatileCount_three_four_add_seven 3, Nat.cast_ofNat, hp3]
  exact ⟨h1, h3, hp3⟩

end OeisA080013Erratum

/-! ### Concrete Non-Vacuity and Hypothesis-Sharpness Checks -/

section Witnesses

/-- Non-vacuity witness at `m = 1`: `s_5^{(2,3)} = 2`, `s_6^{(2,3)} = 2`, the Identity 4.5
convolution sum equals `1` at `n = 5` and `n = 6`, and the Identity 4.6 double sum equals `1` at
`n = 6`. -/
theorem adjacentIdentities_witness_one :
    genFibPair (1 + 1) (1 + 2) (5 : ℕ) = 2 ∧
      genFibPair (1 + 1) (1 + 2) (6 : ℕ) = 2 ∧
      (∑ l ∈ Finset.Icc (2 * 1 + 3 : ℕ) 5,
        restrictedPermCount ({-2, ((1 : ℕ) : ℤ) - 1, ((1 : ℕ) : ℤ)} : Set ℤ)
          ((l : ℤ) - 2 * 1 - 3) *
          (genFibPair (1 + 1) (1 + 2) (((5 : ℕ) : ℤ) - l)) ^ 2) = 1 ∧
      (∑ l ∈ Finset.Icc (2 * 1 + 3 : ℕ) 6,
        restrictedPermCount ({-2, ((1 : ℕ) : ℤ) - 1, ((1 : ℕ) : ℤ)} : Set ℤ)
          ((l : ℤ) - 2 * 1 - 3) *
          (genFibPair (1 + 1) (1 + 2) (((6 : ℕ) : ℤ) - l)) ^ 2) = 1 ∧
      (∑ k ∈ Finset.range (6 - (2 * 1 + 2)),
        ∑ r ∈ Finset.Icc (2 * 1 + 3 : ℕ) (6 - k),
          restrictedPermCount ({-2, ((1 : ℕ) : ℤ) - 1, ((1 : ℕ) : ℤ)} : Set ℤ)
            ((r : ℤ) - 2 * 1 - 3) *
            genFibPair (1 + 1) (1 + 2) k *
            (genFibPair (1 + 1) (1 + 2) (((6 : ℕ) : ℤ) - k - r)) ^ 2) = 1 := by
  have hs1 : genFibPair (1 + 1) (1 + 2) (1 : ℕ) = 0 :=
    genFibPair_succ_add_two_eq_zero_of_lt (m := 1) Nat.zero_lt_one (le_refl 1)
  have hs2 : genFibPair (1 + 1) (1 + 2) (2 : ℕ) = 1 := genFibPair_succ_add_two_add_one 1
  have hs3 : genFibPair (1 + 1) (1 + 2) (3 : ℕ) = 1 :=
    genFibPair_succ_add_two_add_two (by decide)
  have hs4 : genFibPair (1 + 1) (1 + 2) (4 : ℕ) = 1 :=
    genFibPair_succ_add_two_two_mul_add_two (by decide)
  have hs5 : genFibPair (1 + 1) (1 + 2) (5 : ℕ) = 2 := by
    have hrec := genFibPair_succ_add_two_recurrence_of_one_le 1 (k := (5 : ℤ)) (by decide)
    rw [show (5 : ℤ) - ((1 + 1 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by decide,
      show (5 : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by decide, hs3, hs2] at hrec
    exact hrec
  have hs6 : genFibPair (1 + 1) (1 + 2) (6 : ℕ) = 2 := by
    have hrec := genFibPair_succ_add_two_recurrence_of_one_le 1 (k := (6 : ℤ)) (by decide)
    rw [show (6 : ℤ) - ((1 + 1 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by decide,
      show (6 : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by decide, hs4, hs3] at hrec
    exact hrec
  refine ⟨hs5, hs6, ?_, ?_, ?_⟩
  · have h5 := genFibPair_succ_add_two_sq_eq (by decide : 1 ≤ 1) 5
    rw [show ((5 : ℕ) : ℤ) - ((1 + 1 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by decide,
      show ((5 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by decide,
      ite_eq_right_iff.mpr (by decide), hs5, hs3, hs2] at h5
    simp only [Nat.cast_one] at h5 ⊢
    omega
  · have h6 := genFibPair_succ_add_two_sq_eq (by decide : 1 ≤ 1) 6
    rw [show ((6 : ℕ) : ℤ) - ((1 + 1 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by decide,
      show ((6 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by decide,
      ite_eq_right_iff.mpr (by decide), hs6, hs4, hs3] at h6
    simp only [Nat.cast_one] at h6 ⊢
    omega
  · have h6 := genFibPair_succ_add_two_sq_eq_self_add (by decide : 1 ≤ 1) 6
    rw [hs6] at h6
    simp only [Nat.cast_one] at h6 ⊢
    omega

/-- Non-vacuity witness at `m = 2`: `s_7^{(3,4)} = 2`, `s_{10}^{(3,4)} = 3`,
`P_3^{\{-2, 1, 2\}} = 1`, the Identity 4.5 convolution sum equals `1` at `n = 7` and `2` at
`n = 10`, and the Identity 4.6 double sum equals `3` at `n = 10`. -/
theorem adjacentIdentities_witness_two :
    genFibPair (2 + 1) (2 + 2) (7 : ℕ) = 2 ∧
      genFibPair (2 + 1) (2 + 2) (10 : ℕ) = 3 ∧
      restrictedPermCount ({-2, ((2 : ℕ) : ℤ) - 1, ((2 : ℕ) : ℤ)} : Set ℤ) 3 = 1 ∧
      (∑ l ∈ Finset.Icc (2 * 2 + 3 : ℕ) 7,
        restrictedPermCount ({-2, ((2 : ℕ) : ℤ) - 1, ((2 : ℕ) : ℤ)} : Set ℤ)
          ((l : ℤ) - 2 * 2 - 3) *
          (genFibPair (2 + 1) (2 + 2) (((7 : ℕ) : ℤ) - l)) ^ 2) = 1 ∧
      (∑ l ∈ Finset.Icc (2 * 2 + 3 : ℕ) 10,
        restrictedPermCount ({-2, ((2 : ℕ) : ℤ) - 1, ((2 : ℕ) : ℤ)} : Set ℤ)
          ((l : ℤ) - 2 * 2 - 3) *
          (genFibPair (2 + 1) (2 + 2) (((10 : ℕ) : ℤ) - l)) ^ 2) = 2 ∧
      (∑ k ∈ Finset.range (10 - (2 * 2 + 2)),
        ∑ r ∈ Finset.Icc (2 * 2 + 3 : ℕ) (10 - k),
          restrictedPermCount ({-2, ((2 : ℕ) : ℤ) - 1, ((2 : ℕ) : ℤ)} : Set ℤ)
            ((r : ℤ) - 2 * 2 - 3) *
            genFibPair (2 + 1) (2 + 2) k *
            (genFibPair (2 + 1) (2 + 2) (((10 : ℕ) : ℤ) - k - r)) ^ 2) = 3 := by
  have hs3 : genFibPair (2 + 1) (2 + 2) (3 : ℕ) = 1 := genFibPair_succ_add_two_add_one 2
  have hs4 : genFibPair (2 + 1) (2 + 2) (4 : ℕ) = 1 :=
    genFibPair_succ_add_two_add_two (by decide)
  have hs6 : genFibPair (2 + 1) (2 + 2) (6 : ℕ) = 1 :=
    genFibPair_succ_add_two_two_mul_add_two (by decide)
  have hs7 : genFibPair (2 + 1) (2 + 2) (7 : ℕ) = 2 := by
    have hrec := genFibPair_succ_add_two_recurrence_of_one_le 2 (k := (7 : ℤ)) (by decide)
    rw [show (7 : ℤ) - ((2 + 1 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by decide,
      show (7 : ℤ) - ((2 + 2 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by decide, hs4, hs3] at hrec
    exact hrec
  have hs10 : genFibPair (2 + 1) (2 + 2) (10 : ℕ) = 3 := by
    have hrec := genFibPair_succ_add_two_recurrence_of_one_le 2 (k := (10 : ℤ)) (by decide)
    rw [show (10 : ℤ) - ((2 + 1 : ℕ) : ℤ) = ((7 : ℕ) : ℤ) by decide,
      show (10 : ℤ) - ((2 + 2 : ℕ) : ℤ) = ((6 : ℕ) : ℤ) by decide, hs7, hs6] at hrec
    exact hrec
  have hp3 : restrictedPermCount ({-2, ((2 : ℕ) : ℤ) - 1, ((2 : ℕ) : ℤ)} : Set ℤ) 3 = 1 := by
    have hset : ({-2, ((2 : ℕ) : ℤ) - 1, ((2 : ℕ) : ℤ)} : Set ℤ) =
        {x : ℤ | -x ∈ ({-2, -1, 2} : Set ℤ)} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      omega
    rw [hset, restrictedPermCount_neg_eq]
    exact restrictedPermCount_neg_two_neg_one_two_three.1
  refine ⟨hs7, hs10, hp3, ?_, ?_, ?_⟩
  · have h7 := genFibPair_succ_add_two_sq_eq (by decide : 1 ≤ 2) 7
    rw [show ((7 : ℕ) : ℤ) - ((2 + 1 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by decide,
      show ((7 : ℕ) : ℤ) - ((2 + 2 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by decide,
      ite_eq_right_iff.mpr (by decide), hs7, hs4, hs3] at h7
    simp only [Nat.cast_ofNat] at h7 ⊢
    omega
  · have h10 := genFibPair_succ_add_two_sq_eq (by decide : 1 ≤ 2) 10
    rw [show ((10 : ℕ) : ℤ) - ((2 + 1 : ℕ) : ℤ) = ((7 : ℕ) : ℤ) by decide,
      show ((10 : ℕ) : ℤ) - ((2 + 2 : ℕ) : ℤ) = ((6 : ℕ) : ℤ) by decide,
      ite_eq_right_iff.mpr (by decide), hs10, hs7, hs6] at h10
    simp only [Nat.cast_ofNat] at h10 ⊢
    omega
  · have h10 := genFibPair_succ_add_two_sq_eq_self_add (by decide : 1 ≤ 2) 10
    rw [hs10] at h10
    simp only [Nat.cast_ofNat] at h10 ⊢
    omega

/-- Sharpness witnesses for `1 ≤ m` and the factor `2` in Section 4 identities:
1. At `m = 0, n = 2`, Identity 4.5 (`genFibPair_succ_add_two_sq_eq`) fails (`4 ≠ 2`).
2. At `m = 0, n = 2`, Identity 4.6 (`genFibPair_succ_add_two_sq_eq_self_add`) fails (`4 ≠ 2`).
3. Dropping the factor `2` in Identity 4.5 fails at `m = 1, n = 5` (`4 ≠ 3`). -/
theorem adjacentIdentities_sharpness :
    (genFibPair (0 + 1) (0 + 2) (2 : ℕ)) ^ 2 ≠
        (if (2 : ℕ) = 0 then 1 else 0) +
          (genFibPair (0 + 1) (0 + 2) (((2 : ℕ) : ℤ) - ((0 + 1 : ℕ) : ℤ))) ^ 2 +
          (genFibPair (0 + 1) (0 + 2) (((2 : ℕ) : ℤ) - ((0 + 2 : ℕ) : ℤ))) ^ 2 +
          2 * ∑ l ∈ Finset.Icc (2 * 0 + 3 : ℕ) 2,
            restrictedPermCount ({-2, ((0 : ℕ) : ℤ) - 1, ((0 : ℕ) : ℤ)} : Set ℤ)
              ((l : ℤ) - 2 * 0 - 3) *
              (genFibPair (0 + 1) (0 + 2) (((2 : ℕ) : ℤ) - l)) ^ 2 ∧
      (genFibPair (0 + 1) (0 + 2) (2 : ℕ)) ^ 2 ≠
        genFibPair (0 + 1) (0 + 2) (2 : ℕ) +
          2 * ∑ k ∈ Finset.range (2 - (2 * 0 + 2)),
            ∑ r ∈ Finset.Icc (2 * 0 + 3 : ℕ) (2 - k),
              restrictedPermCount ({-2, ((0 : ℕ) : ℤ) - 1, ((0 : ℕ) : ℤ)} : Set ℤ)
                ((r : ℤ) - 2 * 0 - 3) *
                genFibPair (0 + 1) (0 + 2) k *
                (genFibPair (0 + 1) (0 + 2) (((2 : ℕ) : ℤ) - k - r)) ^ 2 ∧
      (genFibPair (1 + 1) (1 + 2) (5 : ℕ)) ^ 2 ≠
        (if (5 : ℕ) = 0 then 1 else 0) +
          (genFibPair (1 + 1) (1 + 2) (((5 : ℕ) : ℤ) - ((1 + 1 : ℕ) : ℤ))) ^ 2 +
          (genFibPair (1 + 1) (1 + 2) (((5 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ))) ^ 2 +
          ∑ l ∈ Finset.Icc (2 * 1 + 3 : ℕ) 5,
            restrictedPermCount ({-2, ((1 : ℕ) : ℤ) - 1, ((1 : ℕ) : ℤ)} : Set ℤ)
              ((l : ℤ) - 2 * 1 - 3) *
              (genFibPair (1 + 1) (1 + 2) (((5 : ℕ) : ℤ) - l)) ^ 2 := by
  have hs01 : genFibPair (0 + 1) (0 + 2) (1 : ℕ) = 1 :=
    genFibPair_succ_add_two_add_one 0
  have hs02 : genFibPair (0 + 1) (0 + 2) (2 : ℕ) = 2 := by
    have hrec := genFibPair_succ_add_two_recurrence_of_one_le 0 (k := (2 : ℤ)) (by decide)
    rw [show (2 : ℤ) - ((0 + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by decide,
      show (2 : ℤ) - ((0 + 2 : ℕ) : ℤ) = 0 by decide, hs01, genFibPair_zero] at hrec
    exact hrec
  refine ⟨?_, ?_, ?_⟩
  · rw [show Finset.Icc (2 * 0 + 3 : ℕ) 2 = ∅ by decide, Finset.sum_empty, mul_zero, add_zero,
      ite_eq_right_iff.mpr (by decide), zero_add,
      show ((2 : ℕ) : ℤ) - ((0 + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by decide,
      show ((2 : ℕ) : ℤ) - ((0 + 2 : ℕ) : ℤ) = 0 by decide,
      hs02, hs01, genFibPair_zero]
    decide
  · rw [show 2 - (2 * 0 + 2) = 0 by decide, Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero, hs02]
    decide
  · have hs12 : genFibPair (1 + 1) (1 + 2) (2 : ℕ) = 1 :=
      genFibPair_succ_add_two_add_one 1
    have hs13 : genFibPair (1 + 1) (1 + 2) (3 : ℕ) = 1 :=
      genFibPair_succ_add_two_add_two (by decide)
    rw [adjacentIdentities_witness_one.1, adjacentIdentities_witness_one.2.2.1,
      show ((5 : ℕ) : ℤ) - ((1 + 1 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by decide,
      show ((5 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by decide,
      ite_eq_right_iff.mpr (by decide), hs13, hs12]
    decide

end Witnesses

end Papers.arxiv_2107_02589

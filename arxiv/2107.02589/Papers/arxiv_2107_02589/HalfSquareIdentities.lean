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

public import Papers.arxiv_2107_02589.HalfSquareCombs
public import Papers.arxiv_2107_02589.CombDecomposition
public import Papers.arxiv_2107_02589.RestrictedPermRecurrences

/-!
# Convolution Identities for Half-Square and `(1/2, 1/2; m + 2)`-Comb Tilings

This module completes Section 3 of Michael A. Allen and Kenneth Edwards,
*Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1)
Toeplitz matrices* (`arXiv:2107.02589`, `GenFibSqr_04.tex`),
deriving all four convolution-type squared identities for the `(1, m + 2)` generalized Fibonacci
sequence `s_n^{(1, m + 2)} = genFibPair 1 (m + 2) n` (`m ≥ 0`), together with the `m = 0`
Fibonacci specializations (`s_n^{(1, 2)} = F_{n + 1}`, `P_n^{\{-2, -1, 0\}} = 1`), non-vacuity
witnesses, and sharpness checks.

## Main declarations

* `one_le_genFibPair_one_add_two`, `one_le_genFibPair_one_add_two_sq`,
  `genFibPair_one_add_two_recurrence_of_one_le`, `genFibPair_one_add_two_recurrence`,
  `genFibPair_one_add_two_eq_one_of_le`, `genFibPair_one_add_two_self`: positivity, linear
  recurrences, and initial evaluations for `genFibPair 1 (m + 2)`.
* `genFibPair_one_add_two_sq_eq`: Identity 3.4, expanding
  `(genFibPair 1 (m + 2) n)^2` in terms of `restrictedPermCount {-2, -1, m} (l - 1)`.
* `one_le_genFibPair_one_add_two_add_sq`, `genFibPair_one_add_two_add_sq_eq`,
  `genFibPair_one_add_two_add_sq_sub_one_eq`, `genFibPair_one_add_two_add_sq_sub_one_int`:
  Identity 3.5, cumulative identity for
  `s_{n + m + 2}^2 - 1` in additive, `ℕ`-subtraction, and `ℤ`-subtraction forms.
* `genFibPair_one_add_two_mul_add_sq_eq`, `genFibPair_one_add_two_mul_add_sq_eq_int`:
  Identity 3.6, residue-class cumulative identity
  for `s_{n(m + 2) + j}^2` (`j ≤ m + 1`).
* `genFibPair_one_add_two_sq_eq_self_add`, `genFibPair_one_add_two_sq_eq_self_add_ite`,
  `genFibPair_one_add_two_sq_eq_self_add_Icc`: Identity 3.7, double-sum identity for `s_n^2 - s_n`.
* `genFibPair_one_two_eq_fib`, `genFibPair_one_two_sub_one_eq_fib`,
  `genFibPair_one_two_sub_two_eq_fib`, `fib_succ_sq_eq`, `fib_add_three_sq_eq`,
  `fib_add_three_sq_sub_one_eq`, `fib_two_mul_add_two_sq_eq`, `fib_succ_sq_eq_self_add`,
  `fib_succ_sq_eq_self_add_Icc`: Section 3 closing remark recovering the four Fibonacci squared
  identities at `m = 0`.
* `halfSquareIdentities_witness_zero_four`, `halfSquareIdentities_witness_one_four`,
  `halfSquareIdentities_witness_two_five`, `halfSquareIdentities_sharpness`: concrete non-vacuity
  evaluations (`m = 0, 1, 2`) and hypothesis-sharpness counterexamples (`j ≤ m + 1` and factor `2`).

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`, Section 3):
* Lines 450–456 (`s_n^{(1, m + 2)}` recurrence): `genFibPair_one_add_two_recurrence`,
  `genFibPair_one_add_two_recurrence_of_one_le`.
* Identity 3.4: `genFibPair_one_add_two_sq_eq`.
* Identity 3.5: `one_le_genFibPair_one_add_two_add_sq`,
  `genFibPair_one_add_two_add_sq_eq`, `genFibPair_one_add_two_add_sq_sub_one_eq`,
  `genFibPair_one_add_two_add_sq_sub_one_int`.
* Identity 3.6:
  `genFibPair_one_add_two_mul_add_sq_eq`, `genFibPair_one_add_two_mul_add_sq_eq_int`.
* Identity 3.7: `genFibPair_one_add_two_sq_eq_self_add`,
  `genFibPair_one_add_two_sq_eq_self_add_ite`, `genFibPair_one_add_two_sq_eq_self_add_Icc`.
* Lines 563–567 (`m = 0` Fibonacci reductions): `genFibPair_one_two_eq_fib`, `fib_succ_sq_eq`,
  `fib_add_three_sq_eq`, `fib_add_three_sq_sub_one_eq`, `fib_two_mul_add_two_sq_eq`,
  `fib_succ_sq_eq_self_add`, `fib_succ_sq_eq_self_add_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Generalized Fibonacci Sequence `s_n^{(1, m + 2)}` Basic Properties -/

section GenFibOneAddTwo

/-- Positivity of `genFibPair 1 (m + 2) n` on `ℕ`: the all-`1` tiling always tiles `[n]`. -/
theorem one_le_genFibPair_one_add_two (m n : ℕ) : 1 ≤ genFibPair 1 (m + 2) n := by
  rw [genFibPair_def]
  exact Finpartition.one_le_boardTilingCount_of_one_mem (by simp) n

/-- Positivity `1 ≤ (genFibPair 1 (m + 2) n) ^ 2` for all `m, n : ℕ`. -/
theorem one_le_genFibPair_one_add_two_sq (m n : ℕ) : 1 ≤ (genFibPair 1 (m + 2) n) ^ 2 := by
  have h := one_le_genFibPair_one_add_two m n
  nlinarith

/-- Linear recurrence for `genFibPair 1 (m + 2)` at integer indices `1 ≤ k`. -/
theorem genFibPair_one_add_two_recurrence_of_one_le (m : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    genFibPair 1 (m + 2) k =
      genFibPair 1 (m + 2) (k - 1) + genFibPair 1 (m + 2) (k - ((m + 2 : ℕ) : ℤ)) := by
  have hrec := genFibPair_recurrence Nat.zero_lt_one (by omega : 0 < m + 2)
    (by omega : 1 ≠ m + 2) (n := k) (by omega)
  simpa [show k ≠ 0 by omega] using hrec

/-- Linear recurrence for `genFibPair 1 (m + 2)` on `ℕ` with `δ_{n, 0}` initial term. -/
theorem genFibPair_one_add_two_recurrence (m n : ℕ) :
    genFibPair 1 (m + 2) n =
      (if n = 0 then 1 else 0) + genFibPair 1 (m + 2) ((n : ℤ) - 1) +
        genFibPair 1 (m + 2) ((n : ℤ) - ((m + 2 : ℕ) : ℤ)) := by
  have hrec := genFibPair_recurrence Nat.zero_lt_one (by omega : 0 < m + 2)
    (by omega : 1 ≠ m + 2) (n := (n : ℤ)) (Nat.cast_nonneg n)
  simp only [Nat.cast_one, Nat.cast_eq_zero] at hrec
  omega

/-- For `n ≤ m + 1`, no tile of length `m + 2` fits on an `n`-board, so
`genFibPair 1 (m + 2) n = 1`. -/
theorem genFibPair_one_add_two_eq_one_of_le (m : ℕ) {n : ℕ} (hn : n ≤ m + 1) :
    genFibPair 1 (m + 2) n = 1 := by
  induction n with
  | zero => exact genFibPair_zero 1 (m + 2)
  | succ k ih =>
    have hrec := genFibPair_one_add_two_recurrence_of_one_le m (k := ((k + 1 : ℕ) : ℤ)) (by omega)
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ih (by omega),
      genFibPair_of_neg 1 (m + 2) (by omega : ((k + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) < 0),
      add_zero] at hrec
    exact hrec

/-- At `n = m + 2`, `genFibPair 1 (m + 2) (m + 2) = 2` (the all-`1` tiling and the single
`(m + 2)`-tile). -/
theorem genFibPair_one_add_two_self (m : ℕ) :
    genFibPair 1 (m + 2) (m + 2 : ℕ) = 2 := by
  have hrec := genFibPair_one_add_two_recurrence_of_one_le m (k := ((m + 2 : ℕ) : ℤ)) (by omega)
  rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega, sub_self,
    genFibPair_one_add_two_eq_one_of_le m (le_refl (m + 1)),
    genFibPair_zero 1 (m + 2)] at hrec
  exact hrec

end GenFibOneAddTwo

/-! ### Identities 3.4, 3.5, 3.6, and 3.7 for `s_n^{(1, m + 2)}` -/

section HalfSquareIdentities

/-- Last-metatile recurrence: for all `m, n : ℕ`,
`(genFibPair 1 (m + 2) n)^2` equals `δ_{n, 0} + s_{n - 1}^2 + s_{n - m - 2}^2` plus twice the
convolution of `restrictedPermCount {-2, -1, m} (l - 1)` with `s_{n - l}^2` over
`l ∈ Finset.Icc (m + 2) n`. -/
theorem genFibPair_one_add_two_sq_eq (m n : ℕ) :
    (genFibPair 1 (m + 2) n) ^ 2 =
      (if n = 0 then 1 else 0) +
        (genFibPair 1 (m + 2) ((n : ℤ) - 1)) ^ 2 +
        (genFibPair 1 (m + 2) ((n : ℤ) - ((m + 2 : ℕ) : ℤ))) ^ 2 +
        2 * ∑ l ∈ Finset.Icc (m + 2) n,
          restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((l : ℤ) - 1) *
            (genFibPair 1 (m + 2) ((n : ℤ) - l)) ^ 2 := by
  have hsq := genFibPair_sq_eq_sum_combMetatiles Nat.zero_lt_one
    (by omega : 1 < m + 2) n
  simp only [Nat.cast_one] at hsq
  rw [hsq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 < l := by
    have := (Finset.mem_Icc.mp hl).1
    omega
  rw [mixedCombMetatileCount_one_add_two m hl1, mul_assoc]

private lemma genFibPair_one_add_two_add_sq_step (m M : ℕ) :
    (genFibPair 1 (m + 2) (M + m + 2 : ℕ)) ^ 2 =
      (genFibPair 1 (m + 2) (M + m + 1 : ℕ)) ^ 2 +
        (genFibPair 1 (m + 2) M) ^ 2 +
        2 * ∑ i ∈ Finset.Icc 0 M,
          restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) (M + m + 1 - i : ℕ) *
            (genFibPair 1 (m + 2) i) ^ 2 := by
  have hsq := genFibPair_one_add_two_sq_eq m (M + m + 2)
  rw [ite_eq_right (fun h ↦ by omega), zero_add,
    show ((M + m + 2 : ℕ) : ℤ) - 1 = ((M + m + 1 : ℕ) : ℤ) by omega,
    show ((M + m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) = (M : ℤ) by omega] at hsq
  have hsum :
      (∑ l ∈ Finset.Icc (m + 2) (M + m + 2),
          restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((l : ℤ) - 1) *
            (genFibPair 1 (m + 2) (((M + m + 2 : ℕ) : ℤ) - l)) ^ 2) =
        ∑ i ∈ Finset.Icc 0 M,
          restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) (M + m + 1 - i : ℕ) *
            (genFibPair 1 (m + 2) i) ^ 2 := by
    refine Finset.sum_bij (fun l _ ↦ M + m + 2 - l)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun i hi ↦ ⟨M + m + 2 - i, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hi; omega,
        by rw [Finset.mem_Icc] at hi; omega⟩, by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        rw [show ((M + m + 1 - (M + m + 2 - l) : ℕ) : ℤ) = (l : ℤ) - 1 by omega,
          show ((M + m + 2 : ℕ) : ℤ) - (l : ℤ) = ((M + m + 2 - l : ℕ) : ℤ) by omega])
  rw [hsq, hsum]

/-- Positivity `1 ≤ (genFibPair 1 (m + 2) (n + m + 2)) ^ 2`, ensuring non-truncating `ℕ`
subtraction in `genFibPair_one_add_two_add_sq_sub_one_eq`. -/
theorem one_le_genFibPair_one_add_two_add_sq (m n : ℕ) :
    1 ≤ (genFibPair 1 (m + 2) (n + m + 2 : ℕ)) ^ 2 :=
  one_le_genFibPair_one_add_two_sq m (n + m + 2)

/-- Cumulative last-comb identity in additive form: for all
`m, n : ℕ`, `s_{n + m + 2}^2 = 1 + ∑ k ∈ Finset.Icc 0 n, (s_k^2 + 2 * ∑ i ∈ Finset.Icc 0 k,
P_{k + m + 1 - i}^{\{-2, -1, m\}} * s_i^2)`. -/
theorem genFibPair_one_add_two_add_sq_eq (m n : ℕ) :
    (genFibPair 1 (m + 2) (n + m + 2 : ℕ)) ^ 2 =
      1 + ∑ k ∈ Finset.Icc 0 n,
        ((genFibPair 1 (m + 2) k) ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 k,
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) (k + m + 1 - i : ℕ) *
              (genFibPair 1 (m + 2) i) ^ 2) := by
  induction n with
  | zero =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have h0 := genFibPair_one_add_two_add_sq_step m 0
    simp only [zero_add] at h0 ⊢
    rw [h0, genFibPair_one_add_two_eq_one_of_le m (le_refl (m + 1))]
    ring
  | succ n' ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (n' + 1))]
    have hn' := genFibPair_one_add_two_add_sq_step m (n' + 1)
    rw [show n' + 1 + m + 1 = n' + m + 2 by omega] at hn'
    have hsum :
        (∑ i ∈ Finset.Icc 0 (n' + 1),
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) (n' + m + 2 - i : ℕ) *
              (genFibPair 1 (m + 2) i) ^ 2) =
          ∑ i ∈ Finset.Icc 0 (n' + 1),
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) (n' + 1 + m + 1 - i : ℕ) *
              (genFibPair 1 (m + 2) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show n' + m + 2 - i = n' + 1 + m + 1 - i by omega]
    rw [hn', hsum, ih]
    ring

/-- Cumulative last-comb identity in `ℕ`-subtraction form:
for all `m, n : ℕ`, `s_{n + m + 2}^2 - 1 = ∑ k ∈ Finset.Icc 0 n, (s_k^2 + 2 *
∑ i ∈ Finset.Icc 0 k, P_{k + m + 1 - i}^{\{-2, -1, m\}} * s_i^2)`. -/
theorem genFibPair_one_add_two_add_sq_sub_one_eq (m n : ℕ) :
    (genFibPair 1 (m + 2) (n + m + 2 : ℕ)) ^ 2 - 1 =
      ∑ k ∈ Finset.Icc 0 n,
        ((genFibPair 1 (m + 2) k) ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 k,
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) (k + m + 1 - i : ℕ) *
              (genFibPair 1 (m + 2) i) ^ 2) := by
  rw [genFibPair_one_add_two_add_sq_eq]
  omega

/-- Cumulative last-comb identity in `ℤ`-subtraction form:
for all `m, n : ℕ`, `(s_{n + m + 2} : ℤ)^2 - 1` equals the integer-indexed cumulative sum over
`k ∈ Finset.Icc 0 n`. -/
theorem genFibPair_one_add_two_add_sq_sub_one_int (m n : ℕ) :
    (genFibPair 1 (m + 2) (n + m + 2 : ℕ) : ℤ) ^ 2 - 1 =
      ∑ k ∈ Finset.Icc 0 n,
        ((genFibPair 1 (m + 2) k : ℤ) ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 k,
            (restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ)
              ((k : ℤ) + m + 1 - i) : ℤ) *
              (genFibPair 1 (m + 2) i : ℤ) ^ 2) := by
  have h := congrArg (Nat.cast (R := ℤ)) (genFibPair_one_add_two_add_sq_eq m n)
  push_cast at h
  have hcast : (n : ℤ) + m + 2 = ((n + m + 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast] at h
  have hsum :
      (∑ x ∈ Finset.Icc 0 n,
          ((genFibPair 1 (m + 2) x : ℤ) ^ 2 +
            2 * ∑ i ∈ Finset.Icc 0 x,
              (restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ)
                ((x + m + 1 - i : ℕ) : ℤ) : ℤ) *
                (genFibPair 1 (m + 2) i : ℤ) ^ 2)) =
        ∑ k ∈ Finset.Icc 0 n,
          ((genFibPair 1 (m + 2) k : ℤ) ^ 2 +
            2 * ∑ i ∈ Finset.Icc 0 k,
              (restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ)
                ((k : ℤ) + m + 1 - i) : ℤ) *
                (genFibPair 1 (m + 2) i : ℤ) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show ((k + m + 1 - i : ℕ) : ℤ) = (k : ℤ) + m + 1 - i by omega]
  linarith [h, hsum]

/-- Residue-class cumulative last-half-square identity: for all `m, n : ℕ` and `j ≤ m + 1`,
`s_{n(m + 2) + j}^2` equals
`δ_{j, 0} + (1 - δ_{j, 0}) * s_{j - 1}^2` plus the sum over `k ∈ Finset.Icc 1 n` of
`s_{k(m + 2) + j - 1}^2 + 2 * ∑ i ∈ Finset.Icc 0 ((k - 1)(m + 2) + j),
P_{k(m + 2) + j - 1 - i}^{\{-2, -1, m\}} * s_i^2`. -/
theorem genFibPair_one_add_two_mul_add_sq_eq (m n : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    (genFibPair 1 (m + 2) (n * (m + 2) + j : ℕ)) ^ 2 =
      (if j = 0 then 1 else 0) +
        (if j = 0 then 0 else 1) * (genFibPair 1 (m + 2) ((j : ℤ) - 1)) ^ 2 +
        ∑ k ∈ Finset.Icc 1 n,
          ((genFibPair 1 (m + 2) (k * (m + 2) + j - 1 : ℕ)) ^ 2 +
            2 * ∑ i ∈ Finset.Icc 0 ((k - 1) * (m + 2) + j),
              restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ)
                (k * (m + 2) + j - 1 - i : ℕ) *
                (genFibPair 1 (m + 2) i) ^ 2) := by
  induction n with
  | zero =>
    rw [zero_mul, zero_add, Finset.Icc_eq_empty (by decide), Finset.sum_empty, add_zero,
      genFibPair_one_add_two_eq_one_of_le m hj]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega), zero_add, one_mul,
        show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
        genFibPair_one_add_two_eq_one_of_le m (by omega)]
  | succ n' ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n' + 1)]
    have hhead : (n' + 1) * (m + 2) + j = n' * (m + 2) + j + m + 2 := by ring
    have hsub1 : (n' + 1) * (m + 2) + j - 1 = n' * (m + 2) + j + m + 1 := by omega
    have hstep := genFibPair_one_add_two_add_sq_step m (n' * (m + 2) + j)
    have hsum :
        (∑ i ∈ Finset.Icc 0 (n' * (m + 2) + j),
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ)
              (n' * (m + 2) + j + m + 1 - i : ℕ) *
              (genFibPair 1 (m + 2) i) ^ 2) =
          ∑ i ∈ Finset.Icc 0 ((n' + 1 - 1) * (m + 2) + j),
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ)
              ((n' + 1) * (m + 2) + j - 1 - i : ℕ) *
              (genFibPair 1 (m + 2) i) ^ 2 := by
      rw [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsub1]
    conv_lhs => rw [hhead, hstep]
    rw [hsum, hsub1, ih]
    ring

/-- Integer-argument form of `genFibPair_one_add_two_mul_add_sq_eq`,
writing all displacement and board-length arguments directly in `ℤ` without `ℕ` subtraction. -/
theorem genFibPair_one_add_two_mul_add_sq_eq_int (m n : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    (genFibPair 1 (m + 2) ((n : ℤ) * ((m + 2 : ℕ) : ℤ) + j)) ^ 2 =
      (if j = 0 then 1 else 0) +
        (if j = 0 then 0 else 1) * (genFibPair 1 (m + 2) ((j : ℤ) - 1)) ^ 2 +
        ∑ k ∈ Finset.Icc 1 n,
          ((genFibPair 1 (m + 2) ((k : ℤ) * ((m + 2 : ℕ) : ℤ) + j - 1)) ^ 2 +
            2 * ∑ i ∈ Finset.Icc 0 ((k - 1) * (m + 2) + j),
              restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ)
                ((k : ℤ) * ((m + 2 : ℕ) : ℤ) + j - 1 - i) *
                (genFibPair 1 (m + 2) i) ^ 2) := by
  have hcast : (n : ℤ) * ((m + 2 : ℕ) : ℤ) + j = ((n * (m + 2) + j : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, genFibPair_one_add_two_mul_add_sq_eq m n hj]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkpos : 1 ≤ k * (m + 2) + j := by
    have : 2 ≤ k * (m + 2) := by
      calc 2 = 1 * 2 := by ring
        _ ≤ k * (m + 2) := Nat.mul_le_mul hk1 (by omega)
    omega
  have harg1 : ((k * (m + 2) + j - 1 : ℕ) : ℤ) = (k : ℤ) * ((m + 2 : ℕ) : ℤ) + j - 1 := by
    rw [Nat.cast_sub hkpos]
    push_cast
    rfl
  rw [harg1]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ (k - 1) * (m + 2) + j := (Finset.mem_Icc.mp hi).2
  have hk_decomp : k * (m + 2) = (k - 1) * (m + 2) + (m + 2) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  have hi_le' : i ≤ k * (m + 2) + j - 1 := by omega
  have harg2 : ((k * (m + 2) + j - 1 - i : ℕ) : ℤ) =
      (k : ℤ) * ((m + 2 : ℕ) : ℤ) + j - 1 - i := by
    rw [Nat.cast_sub hi_le', harg1]
  rw [harg2]

private noncomputable def halfSquareTailPermSum (m u : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc (m + 2) u,
    restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
      (genFibPair 1 (m + 2) ((u : ℤ) - r)) ^ 2

private noncomputable def halfSquarePermMixedSum (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 0 n, ∑ r ∈ Finset.Icc (m + 2) (n - k),
    restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
      genFibPair 1 (m + 2) k *
      (genFibPair 1 (m + 2) ((n : ℤ) - k - r)) ^ 2

private lemma halfSquarePermMixedSum_eq_rev (m n : ℕ) :
    halfSquarePermMixedSum m n =
      ∑ u ∈ Finset.Icc 0 n, genFibPair 1 (m + 2) ((n : ℤ) - u) * halfSquareTailPermSum m u := by
  unfold halfSquarePermMixedSum halfSquareTailPermSum
  have h1 :
      (∑ k ∈ Finset.Icc 0 n, ∑ r ∈ Finset.Icc (m + 2) (n - k),
          restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
            genFibPair 1 (m + 2) k *
            (genFibPair 1 (m + 2) ((n : ℤ) - k - r)) ^ 2) =
        ∑ k ∈ Finset.Icc 0 n, genFibPair 1 (m + 2) k *
          ∑ r ∈ Finset.Icc (m + 2) (n - k),
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
              (genFibPair 1 (m + 2) (((n - k : ℕ) : ℤ) - r)) ^ 2 := by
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

private lemma halfSquarePermMixedSum_recurrence (m : ℕ) {n : ℕ} (hn : m + 2 ≤ n) :
    halfSquarePermMixedSum m n =
      halfSquareTailPermSum m n + halfSquarePermMixedSum m (n - 1) +
        halfSquarePermMixedSum m (n - (m + 2)) := by
  rw [halfSquarePermMixedSum_eq_rev, halfSquarePermMixedSum_eq_rev, halfSquarePermMixedSum_eq_rev]
  have htop :
      (∑ u ∈ Finset.Icc 0 n, genFibPair 1 (m + 2) ((n : ℤ) - u) * halfSquareTailPermSum m u) =
        (∑ u ∈ Finset.Icc 0 (n - 1),
          genFibPair 1 (m + 2) ((n : ℤ) - u) * halfSquareTailPermSum m u) +
          genFibPair 1 (m + 2) ((n : ℤ) - n) * halfSquareTailPermSum m n := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _)]
    simp [show (n - 1) + 1 = n by omega]
  rw [htop, sub_self, genFibPair_zero, one_mul]
  have hsplit :
      (∑ u ∈ Finset.Icc 0 (n - 1),
          genFibPair 1 (m + 2) ((n : ℤ) - u) * halfSquareTailPermSum m u) =
        ∑ u ∈ Finset.Icc 0 (n - 1),
          genFibPair 1 (m + 2) (((n - 1 : ℕ) : ℤ) - u) * halfSquareTailPermSum m u +
          ∑ u ∈ Finset.Icc 0 (n - 1),
            genFibPair 1 (m + 2) ((n : ℤ) - ((m + 2 : ℕ) : ℤ) - u) *
              halfSquareTailPermSum m u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    have hrec := genFibPair_one_add_two_recurrence_of_one_le m (k := (n : ℤ) - u) (by omega)
    rw [show (n : ℤ) - u - 1 = ((n - 1 : ℕ) : ℤ) - u by omega,
      show (n : ℤ) - u - ((m + 2 : ℕ) : ℤ) = (n : ℤ) - ((m + 2 : ℕ) : ℤ) - u by ring] at hrec
    rw [hrec, add_mul]
  have htrim :
      (∑ u ∈ Finset.Icc 0 (n - 1),
          genFibPair 1 (m + 2) ((n : ℤ) - ((m + 2 : ℕ) : ℤ) - u) * halfSquareTailPermSum m u) =
        ∑ u ∈ Finset.Icc 0 (n - (m + 2)),
          genFibPair 1 (m + 2) (((n - (m + 2) : ℕ) : ℤ) - u) * halfSquareTailPermSum m u := by
    have hsub : Finset.Icc 0 (n - (m + 2)) ⊆ Finset.Icc 0 (n - 1) := fun u hu ↦ by
      rw [Finset.mem_Icc] at hu ⊢
      omega
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∀ u ∈ Finset.Icc 0 (n - 1) \ Finset.Icc 0 (n - (m + 2)),
        genFibPair 1 (m + 2) ((n : ℤ) - ((m + 2 : ℕ) : ℤ) - u) * halfSquareTailPermSum m u = 0 := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
      rw [Finset.mem_Icc] at hu1 hu2
      rw [genFibPair_of_neg 1 (m + 2) (by omega : (n : ℤ) - ((m + 2 : ℕ) : ℤ) - u < 0), zero_mul]
    rw [Finset.sum_eq_zero hzero, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show (n : ℤ) - ((m + 2 : ℕ) : ℤ) - u = ((n - (m + 2) : ℕ) : ℤ) - u by omega]
  rw [hsplit, htrim]
  ring

private lemma genFibPair_one_add_two_sq_eq_self_add_permMixed (m n : ℕ) :
    (genFibPair 1 (m + 2) n) ^ 2 = genFibPair 1 (m + 2) n + 2 * halfSquarePermMixedSum m n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n (m + 2) with hn | hn
    · have hm0 : halfSquarePermMixedSum m n = 0 := Finset.sum_eq_zero fun k _ ↦ by
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rw [hm0, mul_zero, add_zero, genFibPair_one_add_two_eq_one_of_le m (by omega)]
      rfl
    · have hrec := genFibPair_one_add_two_recurrence_of_one_le m (k := (n : ℤ)) (by omega)
      have hsq := genFibPair_one_add_two_sq_eq m n
      have hm := halfSquarePermMixedSum_recurrence m hn
      have ih1 := ih (n - 1) (by omega)
      have ihm := ih (n - (m + 2)) (by omega)
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
        show (n : ℤ) - ((m + 2 : ℕ) : ℤ) = ((n - (m + 2) : ℕ) : ℤ) by omega] at hrec hsq
      rw [ite_eq_right (fun h ↦ by omega), zero_add] at hsq
      have htail : halfSquareTailPermSum m n =
          ∑ l ∈ Finset.Icc (m + 2) n,
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((l : ℤ) - 1) *
              (genFibPair 1 (m + 2) ((n : ℤ) - l)) ^ 2 := rfl
      rw [← htail] at hsq
      linarith [hrec, hsq, hm, ih1, ihm]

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

private lemma halfSquarePermMixedSum_eq_sum_range (m n : ℕ) :
    halfSquarePermMixedSum m n =
      ∑ k ∈ Finset.range (n - (m + 1)), ∑ r ∈ Finset.Icc (m + 2) (n - k),
        restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
          genFibPair 1 (m + 2) k *
          (genFibPair 1 (m + 2) ((n : ℤ) - k - r)) ^ 2 :=
  sum_Icc_zero_eq_sum_range (by omega) _ fun k hk ↦ by
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Double-sum first-mixed-metatile identity (`\label{I:s2-sI}`,
`Finset.range` outer domain): for all `m, n : ℕ`, `s_n^2 = s_n + 2 * ∑ k ∈ Finset.range
(n - (m + 1)), ∑ r ∈ Finset.Icc (m + 2) (n - k), P_{r - 1}^{\{-2, -1, m\}} * s_k * s_{n - k - r}^2`.
-/
theorem genFibPair_one_add_two_sq_eq_self_add (m n : ℕ) :
    (genFibPair 1 (m + 2) n) ^ 2 =
      genFibPair 1 (m + 2) n +
        2 * ∑ k ∈ Finset.range (n - (m + 1)), ∑ r ∈ Finset.Icc (m + 2) (n - k),
          restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
            genFibPair 1 (m + 2) k *
            (genFibPair 1 (m + 2) ((n : ℤ) - k - r)) ^ 2 := by
  rw [genFibPair_one_add_two_sq_eq_self_add_permMixed, halfSquarePermMixedSum_eq_sum_range]

/-- Double-sum first-mixed-metatile identity (`\label{I:s2-sI}`, guarded
`if m + 2 ≤ n` form with `Finset.Icc 0 (n - m - 2)`): for all `m, n : ℕ`, `s_n^2 = s_n +
if m + 2 ≤ n then 2 * ∑ k ∈ Finset.Icc 0 (n - m - 2), ... else 0`. -/
theorem genFibPair_one_add_two_sq_eq_self_add_ite (m n : ℕ) :
    (genFibPair 1 (m + 2) n) ^ 2 =
      genFibPair 1 (m + 2) n +
        if m + 2 ≤ n then
          2 * ∑ k ∈ Finset.Icc 0 (n - m - 2), ∑ r ∈ Finset.Icc (m + 2) (n - k),
            restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
              genFibPair 1 (m + 2) k *
              (genFibPair 1 (m + 2) ((n : ℤ) - k - r)) ^ 2
        else 0 := by
  rw [genFibPair_one_add_two_sq_eq_self_add,
    show n - (m + 1) = n + 1 - (m + 2) by omega,
    sum_range_eq_ite_Icc]
  split_ifs with hn
  · rw [show n - (m + 2) = n - m - 2 by omega]
  · simp

/-- Double-sum first-mixed-metatile identity (`\label{I:s2-sI}`, unguarded
`Finset.Icc 0 (n - m - 2)` form): valid for all `m, n : ℕ` because when `n < m + 2`,
`n - m - 2 = 0` and the `k = 0` inner interval `Finset.Icc (m + 2) n` is empty. -/
theorem genFibPair_one_add_two_sq_eq_self_add_Icc (m n : ℕ) :
    (genFibPair 1 (m + 2) n) ^ 2 =
      genFibPair 1 (m + 2) n +
        2 * ∑ k ∈ Finset.Icc 0 (n - m - 2), ∑ r ∈ Finset.Icc (m + 2) (n - k),
          restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
            genFibPair 1 (m + 2) k *
            (genFibPair 1 (m + 2) ((n : ℤ) - k - r)) ^ 2 := by
  rw [genFibPair_one_add_two_sq_eq_self_add,
    show n - (m + 1) = n + 1 - (m + 2) by omega,
    sum_range_eq_ite_Icc,
    sum_ite_Icc_eq_Icc _ fun h ↦ by rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty],
    show n - (m + 2) = n - m - 2 by omega]

end HalfSquareIdentities

/-! ### Section 3 Remark: `m = 0` Fibonacci Specializations -/

section FibonacciSpecializations

/-- At `m = 0`, `genFibPair 1 2 n = Nat.fib (n + 1)` for all `n : ℕ`. -/
@[simp]
theorem genFibPair_one_two_eq_fib (n : ℕ) :
    genFibPair 1 2 n = Nat.fib (n + 1) := by
  rw [genFibPair_def, Finpartition.boardTilingCount_one_two]

/-- Shifted evaluation `genFibPair 1 2 ((n : ℤ) - 1) = Nat.fib n` for all `n : ℕ`
(including `n = 0`, where both sides vanish). -/
theorem genFibPair_one_two_sub_one_eq_fib (n : ℕ) :
    genFibPair 1 2 ((n : ℤ) - 1) = Nat.fib n := by
  rcases n with _ | k
  · simp
  · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, genFibPair_one_two_eq_fib]

/-- Shifted evaluation `genFibPair 1 2 ((n : ℤ) - 2) = if 2 ≤ n then Nat.fib (n - 1) else 0`
for all `n : ℕ`. -/
theorem genFibPair_one_two_sub_two_eq_fib (n : ℕ) :
    genFibPair 1 2 ((n : ℤ) - 2) = if 2 ≤ n then Nat.fib (n - 1) else 0 := by
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
  · simp
  · simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hn).elim),
      show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, genFibPair_one_two_eq_fib,
      show n - 2 + 1 = n - 1 by omega]

/-- `m = 0` Fibonacci specialization of `genFibPair_one_add_two_sq_eq`: for all `n : ℕ`,
`F_{n + 1}^2 = δ_{n, 0} + F_n^2 + (if 2 ≤ n then F_{n - 1}^2 else 0) +
2 * ∑ l ∈ Finset.Icc 2 n, F_{n + 1 - l}^2`. -/
theorem fib_succ_sq_eq (n : ℕ) :
    (Nat.fib (n + 1)) ^ 2 =
      (if n = 0 then 1 else 0) +
        (Nat.fib n) ^ 2 +
        (if 2 ≤ n then (Nat.fib (n - 1)) ^ 2 else 0) +
        2 * ∑ l ∈ Finset.Icc 2 n, (Nat.fib (n + 1 - l)) ^ 2 := by
  have h := genFibPair_one_add_two_sq_eq 0 n
  simp only [zero_add, Nat.cast_zero, genFibPair_one_two_eq_fib,
    genFibPair_one_two_sub_one_eq_fib] at h
  have hsub2 : (genFibPair 1 2 ((n : ℤ) - ((2 : ℕ) : ℤ))) ^ 2 =
      if 2 ≤ n then (Nat.fib (n - 1)) ^ 2 else 0 := by
    change (genFibPair 1 2 ((n : ℤ) - 2)) ^ 2 = _
    rw [genFibPair_one_two_sub_two_eq_fib]
    split_ifs <;> simp
  have hsum :
      (∑ l ∈ Finset.Icc 2 n,
          restrictedPermCount ({-2, -1, 0} : Set ℤ) ((l : ℤ) - 1) *
            (genFibPair 1 2 ((n : ℤ) - l)) ^ 2) =
        ∑ l ∈ Finset.Icc 2 n, (Nat.fib (n + 1 - l)) ^ 2 := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_Icc.mp hl with ⟨hl2, hln⟩
    rw [show (l : ℤ) - 1 = ((l - 1 : ℕ) : ℤ) by omega,
      restrictedPermCount_neg_two_neg_one_zero, one_mul,
      show (n : ℤ) - (l : ℤ) = ((n - l : ℕ) : ℤ) by omega,
      genFibPair_one_two_eq_fib, show n - l + 1 = n + 1 - l by omega]
  rw [h, hsub2, hsum]

/-- `m = 0` Fibonacci specialization of `genFibPair_one_add_two_add_sq_eq` (additive form):
for all `n : ℕ`, `F_{n + 3}^2 = 1 + ∑ k ∈ Finset.Icc 0 n, (F_{k + 1}^2 + 2 *
∑ i ∈ Finset.Icc 0 k, F_{i + 1}^2)`. -/
theorem fib_add_three_sq_eq (n : ℕ) :
    (Nat.fib (n + 3)) ^ 2 =
      1 + ∑ k ∈ Finset.Icc 0 n,
        ((Nat.fib (k + 1)) ^ 2 + 2 * ∑ i ∈ Finset.Icc 0 k, (Nat.fib (i + 1)) ^ 2) := by
  have h := genFibPair_one_add_two_add_sq_eq 0 n
  simp only [zero_add, Nat.cast_zero, add_zero, genFibPair_one_two_eq_fib,
    restrictedPermCount_neg_two_neg_one_zero, one_mul] at h
  exact h

/-- `m = 0` Fibonacci specialization of `genFibPair_one_add_two_add_sq_sub_one_eq` (`ℕ`-subtraction
form): for all `n : ℕ`, `F_{n + 3}^2 - 1 = ∑ k ∈ Finset.Icc 0 n, (F_{k + 1}^2 +
2 * ∑ i ∈ Finset.Icc 0 k, F_{i + 1}^2)`. -/
theorem fib_add_three_sq_sub_one_eq (n : ℕ) :
    (Nat.fib (n + 3)) ^ 2 - 1 =
      ∑ k ∈ Finset.Icc 0 n,
        ((Nat.fib (k + 1)) ^ 2 + 2 * ∑ i ∈ Finset.Icc 0 k, (Nat.fib (i + 1)) ^ 2) := by
  rw [fib_add_three_sq_eq]
  omega

/-- `m = 0, j = 1` Fibonacci specialization of `genFibPair_one_add_two_mul_add_sq_eq`:
for all `n : ℕ`, `F_{2n + 2}^2 = 1 + ∑ k ∈ Finset.Icc 1 n, (F_{2k + 1}^2 +
2 * ∑ i ∈ Finset.Icc 0 (2k - 1), F_{i + 1}^2)`. -/
theorem fib_two_mul_add_two_sq_eq (n : ℕ) :
    (Nat.fib (2 * n + 2)) ^ 2 =
      1 + ∑ k ∈ Finset.Icc 1 n,
        ((Nat.fib (2 * k + 1)) ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 (2 * k - 1), (Nat.fib (i + 1)) ^ 2) := by
  have h := genFibPair_one_add_two_mul_add_sq_eq 0 n (j := 1) (by decide)
  simp only [zero_add, Nat.cast_zero, one_ne_zero, ↓reduceIte, Nat.cast_one, sub_self,
    genFibPair_zero, one_pow, mul_one, genFibPair_one_two_eq_fib,
    restrictedPermCount_neg_two_neg_one_zero, one_mul] at h
  rw [show n * 2 + 1 + 1 = 2 * n + 2 by ring] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [show k * 2 + 1 - 1 + 1 = 2 * k + 1 by omega,
    show (k - 1) * 2 + 1 = 2 * k - 1 by omega]

/-- `m = 0` Fibonacci specialization of `genFibPair_one_add_two_sq_eq_self_add` (`Finset.range`
form): for all `n : ℕ`, `F_{n + 1}^2 = F_{n + 1} + 2 * ∑ k ∈ Finset.range (n - 1),
∑ r ∈ Finset.Icc 2 (n - k), F_{k + 1} * F_{n + 1 - k - r}^2`. -/
theorem fib_succ_sq_eq_self_add (n : ℕ) :
    (Nat.fib (n + 1)) ^ 2 =
      Nat.fib (n + 1) +
        2 * ∑ k ∈ Finset.range (n - 1), ∑ r ∈ Finset.Icc 2 (n - k),
          Nat.fib (k + 1) * (Nat.fib (n + 1 - k - r)) ^ 2 := by
  have h := genFibPair_one_add_two_sq_eq_self_add 0 n
  simp only [zero_add, Nat.cast_zero, genFibPair_one_two_eq_fib] at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hk_lt : k < n - 1 := Finset.mem_range.mp hk
  rcases Finset.mem_Icc.mp hr with ⟨hr2, hr_le⟩
  rw [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega,
    restrictedPermCount_neg_two_neg_one_zero, one_mul,
    show (n : ℤ) - (k : ℤ) - (r : ℤ) = ((n - k - r : ℕ) : ℤ) by omega,
    genFibPair_one_two_eq_fib, show n - k - r + 1 = n + 1 - k - r by omega]

/-- `m = 0` Fibonacci specialization of `genFibPair_one_add_two_sq_eq_self_add_Icc` (unguarded
`Finset.Icc 0 (n - 2)` form): valid for all `n : ℕ`. -/
theorem fib_succ_sq_eq_self_add_Icc (n : ℕ) :
    (Nat.fib (n + 1)) ^ 2 =
      Nat.fib (n + 1) +
        2 * ∑ k ∈ Finset.Icc 0 (n - 2), ∑ r ∈ Finset.Icc 2 (n - k),
          Nat.fib (k + 1) * (Nat.fib (n + 1 - k - r)) ^ 2 := by
  rw [fib_succ_sq_eq_self_add, show n - 1 = n + 1 - 2 by omega, sum_range_eq_ite_Icc,
    sum_ite_Icc_eq_Icc _ fun h ↦ by rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]]

end FibonacciSpecializations

/-! ### Concrete Non-Vacuity and Hypothesis-Sharpness Checks -/

section Witnesses

/-- Concrete non-vacuity check at `m = 0, n = 4`: `genFibPair 1 2 4 = F_5 = 5`, `F_5^2 = 25`,
and all four `(1, m + 2)` / Fibonacci squared identities evaluate with strictly positive
convolution sums. -/
theorem halfSquareIdentities_witness_zero_four :
    genFibPair 1 (0 + 2) (4 : ℕ) = 5 ∧
      (∑ l ∈ Finset.Icc (0 + 2 : ℕ) 4,
        restrictedPermCount ({-2, -1, ((0 : ℕ) : ℤ)} : Set ℤ) ((l : ℤ) - 1) *
          (genFibPair 1 (0 + 2) (((4 : ℕ) : ℤ) - l)) ^ 2) = 6 ∧
      (genFibPair 1 (0 + 2) (2 + 0 + 2 : ℕ)) ^ 2 - 1 = 24 ∧
      (genFibPair 1 (0 + 2) (2 * (0 + 2) + 1 : ℕ)) ^ 2 = 64 ∧
      (∑ k ∈ Finset.range (4 - (0 + 1)), ∑ r ∈ Finset.Icc (0 + 2 : ℕ) (4 - k),
        restrictedPermCount ({-2, -1, ((0 : ℕ) : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
          genFibPair 1 (0 + 2) k *
          (genFibPair 1 (0 + 2) (((4 : ℕ) : ℤ) - k - r)) ^ 2) = 10 := by
  have hs4 : genFibPair 1 (0 + 2) (4 : ℕ) = 5 := by
    simp only [zero_add, genFibPair_one_two_eq_fib]
    decide
  have hs5 : genFibPair 1 (0 + 2) (2 * (0 + 2) + 1 : ℕ) = 8 := by
    simp only [zero_add, show 2 * 2 + 1 = 5 by decide, genFibPair_one_two_eq_fib]
    decide
  refine ⟨hs4, ?_, ?_, ?_, ?_⟩
  · have h1 := genFibPair_one_add_two_sq_eq 0 4
    have hs3 : genFibPair 1 (0 + 2) (((4 : ℕ) : ℤ) - 1) = 3 := by
      rw [show ((4 : ℕ) : ℤ) - 1 = ((3 : ℕ) : ℤ) by decide]
      simp only [zero_add, genFibPair_one_two_eq_fib]
      decide
    have hs2 : genFibPair 1 (0 + 2) (((4 : ℕ) : ℤ) - ((0 + 2 : ℕ) : ℤ)) = 2 := by
      rw [show ((4 : ℕ) : ℤ) - ((0 + 2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by decide]
      simp only [zero_add, genFibPair_one_two_eq_fib]
      decide
    rw [hs4, hs3, hs2, ite_eq_right (by decide)] at h1
    omega
  · change (genFibPair 1 (0 + 2) (4 : ℕ)) ^ 2 - 1 = 24
    rw [hs4]
    decide
  · rw [hs5]
    decide
  · have h4 := genFibPair_one_add_two_sq_eq_self_add 0 4
    rw [hs4] at h4
    omega

/-- Concrete non-vacuity check at `m = 1, n = 4`: `genFibPair 1 3 4 = 3`, `3^2 = 9`, and
all four `(1, m + 2)` squared identities evaluate with strictly positive `{-2, -1, 1}`-restricted
permutation convolution sums. -/
theorem halfSquareIdentities_witness_one_four :
    genFibPair 1 (1 + 2) (4 : ℕ) = 3 ∧
      (∑ l ∈ Finset.Icc (1 + 2 : ℕ) 4,
        restrictedPermCount ({-2, -1, ((1 : ℕ) : ℤ)} : Set ℤ) ((l : ℤ) - 1) *
          (genFibPair 1 (1 + 2) (((4 : ℕ) : ℤ) - l)) ^ 2) = 2 ∧
      (genFibPair 1 (1 + 2) (1 + 1 + 2 : ℕ)) ^ 2 - 1 = 8 ∧
      (genFibPair 1 (1 + 2) (1 * (1 + 2) + 2 : ℕ)) ^ 2 = 16 ∧
      (∑ k ∈ Finset.range (4 - (1 + 1)), ∑ r ∈ Finset.Icc (1 + 2 : ℕ) (4 - k),
        restrictedPermCount ({-2, -1, ((1 : ℕ) : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
          genFibPair 1 (1 + 2) k *
          (genFibPair 1 (1 + 2) (((4 : ℕ) : ℤ) - k - r)) ^ 2) = 3 := by
  have hs1 : genFibPair 1 (1 + 2) (1 : ℕ) = 1 :=
    genFibPair_one_add_two_eq_one_of_le 1 (by decide)
  have hs2 : genFibPair 1 (1 + 2) (2 : ℕ) = 1 :=
    genFibPair_one_add_two_eq_one_of_le 1 (by decide)
  have hs3 : genFibPair 1 (1 + 2) (3 : ℕ) = 2 := genFibPair_one_add_two_self 1
  have hs4 : genFibPair 1 (1 + 2) (4 : ℕ) = 3 := by
    have hrec := genFibPair_one_add_two_recurrence_of_one_le 1 (k := ((4 : ℕ) : ℤ)) (by decide)
    rw [show ((4 : ℕ) : ℤ) - 1 = ((3 : ℕ) : ℤ) by decide,
      show ((4 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by decide, hs3, hs1] at hrec
    exact hrec
  have hs5 : genFibPair 1 (1 + 2) (1 * (1 + 2) + 2 : ℕ) = 4 := by
    have hrec := genFibPair_one_add_two_recurrence_of_one_le 1 (k := ((5 : ℕ) : ℤ)) (by decide)
    rw [show ((5 : ℕ) : ℤ) - 1 = ((4 : ℕ) : ℤ) by decide,
      show ((5 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by decide, hs4, hs2] at hrec
    simpa [show 1 * (1 + 2) + 2 = 5 by decide] using hrec
  refine ⟨hs4, ?_, ?_, ?_, ?_⟩
  · have h1 := genFibPair_one_add_two_sq_eq 1 4
    rw [show ((4 : ℕ) : ℤ) - 1 = ((3 : ℕ) : ℤ) by decide,
      show ((4 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by decide,
      hs4, hs3, hs1, ite_eq_right (by decide)] at h1
    omega
  · change (genFibPair 1 (1 + 2) (4 : ℕ)) ^ 2 - 1 = 8
    rw [hs4]
    decide
  · rw [hs5]
    decide
  · have h4 := genFibPair_one_add_two_sq_eq_self_add 1 4
    rw [hs4] at h4
    omega

/-- Concrete non-vacuity check at `m = 2, n = 5`: `genFibPair 1 4 5 = 3`, `s_5^2 = 9`, and the
`{-2, -1, 2}`-restricted permutation convolution sums in all four `(1, m + 2)` squared identities
are strictly positive (witnessed by `P_3^{\{-2, -1, 2\}} = 1`). -/
theorem halfSquareIdentities_witness_two_five :
    genFibPair 1 (2 + 2) (5 : ℕ) = 3 ∧
      (∑ l ∈ Finset.Icc (2 + 2 : ℕ) 5,
        restrictedPermCount ({-2, -1, ((2 : ℕ) : ℤ)} : Set ℤ) ((l : ℤ) - 1) *
          (genFibPair 1 (2 + 2) (((5 : ℕ) : ℤ) - l)) ^ 2) = 2 ∧
      (genFibPair 1 (2 + 2) (1 + 2 + 2 : ℕ)) ^ 2 - 1 = 8 ∧
      (genFibPair 1 (2 + 2) (1 * (2 + 2) + 1 : ℕ)) ^ 2 = 9 ∧
      (∑ k ∈ Finset.range (5 - (2 + 1)), ∑ r ∈ Finset.Icc (2 + 2 : ℕ) (5 - k),
        restrictedPermCount ({-2, -1, ((2 : ℕ) : ℤ)} : Set ℤ) ((r : ℤ) - 1) *
          genFibPair 1 (2 + 2) k *
          (genFibPair 1 (2 + 2) (((5 : ℕ) : ℤ) - k - r)) ^ 2) = 3 := by
  have hs4 : genFibPair 1 (2 + 2) (4 : ℕ) = 2 := genFibPair_one_add_two_self 2
  have hs1 : genFibPair 1 (2 + 2) (1 : ℕ) = 1 :=
    genFibPair_one_add_two_eq_one_of_le 2 (by decide)
  have hs5 : genFibPair 1 (2 + 2) (5 : ℕ) = 3 := by
    have hrec := genFibPair_one_add_two_recurrence_of_one_le 2 (k := ((5 : ℕ) : ℤ)) (by decide)
    rw [show ((5 : ℕ) : ℤ) - 1 = ((4 : ℕ) : ℤ) by decide,
      show ((5 : ℕ) : ℤ) - ((2 + 2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by decide, hs4, hs1] at hrec
    exact hrec
  refine ⟨hs5, ?_, ?_, ?_, ?_⟩
  · have h1 := genFibPair_one_add_two_sq_eq 2 5
    rw [show ((5 : ℕ) : ℤ) - 1 = ((4 : ℕ) : ℤ) by decide,
      show ((5 : ℕ) : ℤ) - ((2 + 2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by decide,
      hs5, hs4, hs1, ite_eq_right (by decide)] at h1
    omega
  · change (genFibPair 1 (2 + 2) (5 : ℕ)) ^ 2 - 1 = 8
    rw [hs5]
    decide
  · change (genFibPair 1 (2 + 2) (5 : ℕ)) ^ 2 = 9
    rw [hs5]
    decide
  · have h4 := genFibPair_one_add_two_sq_eq_self_add 2 5
    rw [hs5] at h4
    omega

/-- Sharpness witnesses for `(1, m + 2)` identity hypotheses and constants:
1. For every `m : ℕ`, the bound `j ≤ m + 1` in `genFibPair_one_add_two_mul_add_sq_eq` is sharp:
   at `n = 0, j = m + 2`, the LHS is `s_{m + 2}^2 = 4` whereas the RHS is `s_{m + 1}^2 = 1`.
2. The factor `2` in `genFibPair_one_add_two_sq_eq` is essential (dropping it fails at
   `m = 1, n = 4` where `9 ≠ 4 + 1 + 2 = 7` and at `m = 2, n = 5` where `9 ≠ 4 + 1 + 2 = 7`). -/
theorem halfSquareIdentities_sharpness (m : ℕ) :
    (genFibPair 1 (m + 2) (0 * (m + 2) + (m + 2) : ℕ)) ^ 2 ≠
      (if m + 2 = 0 then 1 else 0) +
        (if m + 2 = 0 then 0 else 1) * (genFibPair 1 (m + 2) (((m + 2 : ℕ) : ℤ) - 1)) ^ 2 +
        ∑ k ∈ Finset.Icc (1 : ℕ) 0,
          ((genFibPair 1 (m + 2) (k * (m + 2) + (m + 2) - 1 : ℕ)) ^ 2 +
            2 * ∑ i ∈ Finset.Icc 0 ((k - 1) * (m + 2) + (m + 2)),
              restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ)
                (k * (m + 2) + (m + 2) - 1 - i : ℕ) *
                (genFibPair 1 (m + 2) i) ^ 2) ∧
    (genFibPair 1 (1 + 2) (4 : ℕ)) ^ 2 ≠
      (if (4 : ℕ) = 0 then 1 else 0) +
        (genFibPair 1 (1 + 2) (((4 : ℕ) : ℤ) - 1)) ^ 2 +
        (genFibPair 1 (1 + 2) (((4 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ))) ^ 2 +
        ∑ l ∈ Finset.Icc (1 + 2 : ℕ) 4,
          restrictedPermCount ({-2, -1, ((1 : ℕ) : ℤ)} : Set ℤ) ((l : ℤ) - 1) *
            (genFibPair 1 (1 + 2) (((4 : ℕ) : ℤ) - l)) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [zero_mul, zero_add, Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty,
      add_zero, ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega), zero_add,
      one_mul, genFibPair_one_add_two_self m,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      genFibPair_one_add_two_eq_one_of_le m (le_refl (m + 1))]
    decide
  · rw [halfSquareIdentities_witness_one_four.1, halfSquareIdentities_witness_one_four.2.1]
    have hs3 : genFibPair 1 (1 + 2) (((4 : ℕ) : ℤ) - 1) = 2 := by
      rw [show ((4 : ℕ) : ℤ) - 1 = ((1 + 2 : ℕ) : ℤ) by decide]
      exact genFibPair_one_add_two_self 1
    have hs1 : genFibPair 1 (1 + 2) (((4 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ)) = 1 := by
      rw [show ((4 : ℕ) : ℤ) - ((1 + 2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by decide]
      exact genFibPair_one_add_two_eq_one_of_le 1 (by decide)
    rw [hs3, hs1, ite_eq_right (by decide)]
    decide

end Witnesses

end Papers.arxiv_2107_02589

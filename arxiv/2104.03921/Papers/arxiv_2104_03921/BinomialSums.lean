module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "A matrix with sums of
   Catalan numbers -- LU-decomposition and determinant", arXiv:2104.03921,
   https://arxiv.org/abs/2104.03921. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03921.Simplification

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Binomial-Sum Identities for the LU Matrix Product

This module proves the rational binomial-sum identities on the coefficients `aCoeff` and `bCoeff`
that evaluate the matrix product `L * U` in Section 2 of `arXiv:2104.03921` to
`C_{i+j-2} + x * C_{i+j-1}`. All results are proved under standard Lean axioms.

## Main declarations

* `catalan_eq_choose_sub`: the identity `(catalan n : ℤ) = choose (2n) n - choose (2n) (n + 1)`.
* `bCoeff_sub_aCoeff_eq_succ`: the key recurrence
  `bCoeff k j - aCoeff k j = aCoeff (k + 1) j + bCoeff (k + 1) j` for `1 ≤ j`.
* `sum_ab_telescoping`: telescoping evaluation
  `∑ k ∈ Icc 1 (min i j), (aCoeff k i * bCoeff k j + bCoeff k i * aCoeff k j)`
  `= (1 / 2) * aCoeff 0 i * aCoeff 0 j`.
* `sum_bCoeff_mul_bCoeff`: Vandermonde evaluation
  `4 * ∑ k ∈ Icc 1 (min i j), bCoeff k i * bCoeff k j = catalan (i + j - 1)`.
* `sum_aa_add_bb_eq_catalan`: Vandermonde evaluation
  `∑ k ∈ Icc 1 (min i j), (aCoeff k i * aCoeff k j + bCoeff k i * bCoeff k j)`
  `+ (1 / 2) * aCoeff 0 i * aCoeff 0 j = catalan (i + j - 2)`.

## Source correspondence

* `main.tex` (arXiv:2104.03921): Section 2 (evaluation of the
  partial-fraction sum for `(L * U)[i, j]` to `C_{i+j-2} + x * C_{i+j-1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03921

open Finset

section CatalanAndZChoose

/-- The Catalan number as a difference of central binomial coefficients:
`C_n = choose (2n) n - choose (2n) (n + 1)`. -/
theorem catalan_eq_choose_sub (n : ℕ) :
    (catalan n : ℤ) = ((2 * n).choose n : ℤ) - ((2 * n).choose (n + 1) : ℤ) := by
  have hcat : (n + 1) * catalan n = (2 * n).choose n := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have hnext : (n + 1) * (2 * n).choose (n + 1) = n * (2 * n).choose n := by
    have h := Nat.choose_succ_right_eq (2 * n) n
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hcatZ : ((n : ℤ) + 1) * (catalan n : ℤ) = ((2 * n).choose n : ℤ) := by
    exact_mod_cast hcat
  have hnextZ :
      ((n : ℤ) + 1) * ((2 * n).choose (n + 1) : ℤ) = (n : ℤ) * ((2 * n).choose n : ℤ) := by
    exact_mod_cast hnext
  have hmul :
      ((n : ℤ) + 1) * ((catalan n : ℤ) + ((2 * n).choose (n + 1) : ℤ)) =
        ((n : ℤ) + 1) * ((2 * n).choose n : ℤ) := by
    linarith
  have hne : (n : ℤ) + 1 ≠ 0 := by positivity
  linarith [mul_left_cancel₀ hne hmul]

private def zchoose (M : ℕ) (z : ℤ) : ℤ :=
  if 0 ≤ z then (M.choose z.toNat : ℤ) else 0

private theorem zchoose_of_nonneg (M : ℕ) (n : ℕ) : zchoose M (n : ℤ) = (M.choose n : ℤ) := by
  simp [zchoose]

private theorem zchoose_of_neg (M : ℕ) {z : ℤ} (hz : z < 0) : zchoose M z = 0 := by
  simp [zchoose, not_le.mpr hz]

private theorem zchoose_of_gt (M : ℕ) {z : ℤ} (hz : (M : ℤ) < z) : zchoose M z = 0 := by
  simp only [zchoose]
  split_ifs with h
  · have hlt : M < z.toNat := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · rfl

private theorem zchoose_symm (M : ℕ) (z : ℤ) : zchoose M ((M : ℤ) - z) = zchoose M z := by
  by_cases h0 : 0 ≤ z
  · by_cases hM : z ≤ M
    · lift z to ℕ using h0
      have hsub : (M : ℤ) - (z : ℤ) = ((M - z : ℕ) : ℤ) := by omega
      rw [hsub, zchoose_of_nonneg, zchoose_of_nonneg, Nat.choose_symm (by omega)]
    · rw [zchoose_of_neg M (by omega), zchoose_of_gt M (by omega)]
  · rw [zchoose_of_gt M (by omega), zchoose_of_neg M (by omega)]

private theorem sum_Icc_zchoose_mul (A B : ℕ) (S : ℤ) :
    ∑ r ∈ Finset.Icc (0 : ℤ) (A + 1), zchoose A r * zchoose B (S - r) = zchoose (A + B) S := by
  have hsub :
      ∑ r ∈ Finset.Icc (0 : ℤ) (A + 1), zchoose A r * zchoose B (S - r) =
        ∑ r ∈ Finset.range (A + 1), (A.choose r : ℤ) * zchoose B (S - (r : ℤ)) := by
    have hsplit :
        Finset.Icc (0 : ℤ) (A + 1) =
          insert ((A : ℤ) + 1) (Finset.Icc (0 : ℤ) (A : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [zchoose_of_gt A (by omega), zero_mul, zero_add]
    refine Finset.sum_bij (fun (r : ℤ) _ ↦ r.toNat) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      simp only [Finset.mem_range]
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro n hn
      simp only [Finset.mem_range] at hn
      refine ⟨(n : ℤ), ?_, by simp⟩
      simp only [Finset.mem_Icc]
      omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr.1
      simp only [zchoose, hr.1, ↓reduceIte, hcast]
  rw [hsub]
  by_cases hS : 0 ≤ S
  · lift S to ℕ using hS
    rw [zchoose_of_nonneg, Nat.add_choose_eq, Nat.cast_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ ((A.choose x * B.choose y : ℕ) : ℤ))]
    have h_eq :
        ∑ r ∈ Finset.range (A + 1), (A.choose r : ℤ) * zchoose B ((S : ℤ) - (r : ℤ)) =
          ∑ r ∈ Finset.range (max A S + 1), (A.choose r : ℤ) * zchoose B ((S : ℤ) - (r : ℤ)) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro r _ hr
      rw [Finset.mem_range, not_lt] at hr
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have h_eq2 :
        ∑ r ∈ Finset.range (S + 1), ((A.choose r * B.choose (S - r) : ℕ) : ℤ) =
          ∑ r ∈ Finset.range (max A S + 1), (A.choose r : ℤ) * zchoose B ((S : ℤ) - (r : ℤ)) := by
      symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right A S)))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hsr : (S : ℤ) - (r : ℤ) = ((S - r : ℕ) : ℤ) := by omega
        rw [hsr, zchoose_of_nonneg, Nat.cast_mul]
      · intro r _ hr
        rw [Finset.mem_range, not_lt] at hr
        rw [zchoose_of_neg B (by omega), mul_zero]
    rw [h_eq, ← h_eq2]
  · rw [zchoose_of_neg (A + B) (by omega)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [zchoose_of_neg B (by omega), mul_zero]

private theorem sum_Icc_zchoose_pred_mul (A B : ℕ) (S : ℤ) :
    ∑ r ∈ Finset.Icc (0 : ℤ) (A + 1), zchoose A (r - 1) * zchoose B (S - r) =
      zchoose (A + B) (S - 1) := by
  rw [← sum_Icc_zchoose_mul A B (S - 1)]
  have hsplitL :
      Finset.Icc (0 : ℤ) (A + 1) = insert (0 : ℤ) (Finset.Icc (1 : ℤ) (A + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsplitR :
      Finset.Icc (0 : ℤ) (A + 1) = insert ((A : ℤ) + 1) (Finset.Icc (0 : ℤ) (A : ℤ)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  conv_lhs => rw [hsplitL, Finset.sum_insert (by simp)]
  rw [zchoose_of_neg A (by omega), zero_mul, zero_add]
  conv_rhs => rw [hsplitR, Finset.sum_insert (by simp)]
  rw [zchoose_of_gt A (by omega), zero_mul, zero_add]
  refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  · intro r₁ _ r₂ _ h
    omega
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    refine ⟨t + 1, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro r _
    have harg : S - 1 - (r - 1) = S - r := by omega
    rw [harg]

/-- Unified finite-difference Vandermonde identity: for `A + B = 2 * N`, the inner product of
first differences of binomial coefficients evaluates to `2 * catalan N`. -/
private theorem sum_diff_zchoose_mul_diff_zchoose {A B N : ℕ} (hAB : A + B = 2 * N) :
    ∑ r ∈ Finset.Icc (0 : ℤ) (A + 1),
        (zchoose A r - zchoose A (r - 1)) *
          (zchoose B ((N : ℤ) - r) - zchoose B ((N : ℤ) + 1 - r)) =
      2 * (catalan N : ℤ) := by
  have hexp :
      ∀ r : ℤ,
        (zchoose A r - zchoose A (r - 1)) *
            (zchoose B ((N : ℤ) - r) - zchoose B ((N : ℤ) + 1 - r)) =
          zchoose A r * zchoose B ((N : ℤ) - r) -
            zchoose A r * zchoose B (((N : ℤ) + 1) - r) -
            zchoose A (r - 1) * zchoose B ((N : ℤ) - r) +
            zchoose A (r - 1) * zchoose B (((N : ℤ) + 1) - r) := by
    intro r
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_Icc_zchoose_mul A B (N : ℤ), sum_Icc_zchoose_mul A B ((N : ℤ) + 1),
    sum_Icc_zchoose_pred_mul A B (N : ℤ), sum_Icc_zchoose_pred_mul A B ((N : ℤ) + 1)]
  rw [add_sub_cancel_right, hAB]
  have hsymm : zchoose (2 * N) ((N : ℤ) - 1) = zchoose (2 * N) ((N : ℤ) + 1) := by
    rw [← zchoose_symm (2 * N) ((N : ℤ) - 1)]
    congr 1
    omega
  rw [hsymm, zchoose_of_nonneg (2 * N) N,
    show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by omega, zchoose_of_nonneg (2 * N) (N + 1)]
  rw [catalan_eq_choose_sub]
  ring

end CatalanAndZChoose

section CoeffIdentities

private theorem choose_two_mul_sub_two_identities {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hkj : k ≤ j) :
    (2 * j : ℤ) * (2 * j - 1) *
        (zchoose (2 * j - 2) ((j : ℤ) - k) - zchoose (2 * j - 2) ((j : ℤ) - k - 1)) =
      ((2 * j).choose (j - k) : ℤ) * ((2 * (k : ℤ) ^ 2 - j) + (k : ℤ) * (2 * j - 1)) := by
  have h1 :
      (2 * j : ℤ) * (2 * j - 1) * zchoose (2 * j - 2) ((j : ℤ) - k) =
        ((2 * j).choose (j - k) : ℤ) * ((j : ℤ) + k) * ((j : ℤ) + k - 1) := by
    have hjk : (j : ℤ) - (k : ℤ) = ((j - k : ℕ) : ℤ) := by omega
    rw [hjk, zchoose_of_nonneg]
    have hnat :
        (2 * j) * (2 * j - 1) * (2 * j - 2).choose (j - k) =
          (2 * j).choose (j - k) * (j + k) * (j + k - 1) := by
      have ha : (2 * j - 1) * (2 * j - 2).choose (j - k) =
          (j + k - 1) * (2 * j - 1).choose (j - k) := by
        have h := Nat.add_one_mul_choose_eq (2 * j - 2) (j + k - 2)
        have h2j1 : 2 * j - 2 + 1 = 2 * j - 1 := by omega
        have hjk1 : j + k - 2 + 1 = j + k - 1 := by omega
        have hsym1 : (2 * j - 2).choose (j + k - 2) = (2 * j - 2).choose (j - k) := by
          rw [← Nat.choose_symm (by omega : j - k ≤ 2 * j - 2)]
          congr 1
          omega
        have hsym2 : (2 * j - 1).choose (j + k - 1) = (2 * j - 1).choose (j - k) := by
          rw [← Nat.choose_symm (by omega : j - k ≤ 2 * j - 1)]
          congr 1
          omega
        rw [h2j1, hjk1, hsym1, hsym2, mul_comm] at h
        linarith
      have hb : (2 * j) * (2 * j - 1).choose (j - k) =
          (j + k) * (2 * j).choose (j - k) := by
        have h := Nat.add_one_mul_choose_eq (2 * j - 1) (j + k - 1)
        have h2j : 2 * j - 1 + 1 = 2 * j := by omega
        have hjk0 : j + k - 1 + 1 = j + k := by omega
        have hsym1 : (2 * j - 1).choose (j + k - 1) = (2 * j - 1).choose (j - k) := by
          rw [← Nat.choose_symm (by omega : j - k ≤ 2 * j - 1)]
          congr 1
          omega
        have hsym2 : (2 * j).choose (j + k) = (2 * j).choose (j - k) := by
          rw [← Nat.choose_symm (by omega : j - k ≤ 2 * j)]
          congr 1
          omega
        rw [h2j, hjk0, hsym1, hsym2, mul_comm] at h
        linarith
      calc
        2 * j * (2 * j - 1) * (2 * j - 2).choose (j - k)
            = 2 * j * ((2 * j - 1) * (2 * j - 2).choose (j - k)) := by ring
        _ = 2 * j * ((j + k - 1) * (2 * j - 1).choose (j - k)) := by rw [ha]
        _ = (2 * j * (2 * j - 1).choose (j - k)) * (j + k - 1) := by ring
        _ = ((j + k) * (2 * j).choose (j - k)) * (j + k - 1) := by rw [hb]
        _ = (2 * j).choose (j - k) * (j + k) * (j + k - 1) := by ring
    have hZ := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * j),
      Nat.cast_sub (by omega : 1 ≤ j + k)] at hZ
    linarith
  have h2 :
      (2 * j : ℤ) * (2 * j - 1) * zchoose (2 * j - 2) ((j : ℤ) - k - 1) =
        ((2 * j).choose (j - k) : ℤ) * ((j : ℤ) - k) * ((j : ℤ) + k) := by
    by_cases hlt : k < j
    · have hjk : (j : ℤ) - (k : ℤ) - 1 = ((j - k - 1 : ℕ) : ℤ) := by omega
      rw [hjk, zchoose_of_nonneg]
      have hnat :
          (2 * j) * (2 * j - 1) * (2 * j - 2).choose (j - k - 1) =
            (2 * j).choose (j - k) * (j - k) * (j + k) := by
        have ha : (2 * j - 1) * (2 * j - 2).choose (j - k - 1) =
            (j - k) * (2 * j - 1).choose (j - k) := by
          have h := Nat.add_one_mul_choose_eq (2 * j - 2) (j - k - 1)
          have h2j1 : 2 * j - 2 + 1 = 2 * j - 1 := by omega
          have hjk0 : j - k - 1 + 1 = j - k := by omega
          rw [h2j1, hjk0, mul_comm] at h
          linarith
        have hb : (2 * j) * (2 * j - 1).choose (j - k) =
            (j + k) * (2 * j).choose (j - k) := by
          have h := Nat.add_one_mul_choose_eq (2 * j - 1) (j + k - 1)
          have h2j : 2 * j - 1 + 1 = 2 * j := by omega
          have hjk0 : j + k - 1 + 1 = j + k := by omega
          have hsym1 : (2 * j - 1).choose (j + k - 1) = (2 * j - 1).choose (j - k) := by
            rw [← Nat.choose_symm (by omega : j - k ≤ 2 * j - 1)]
            congr 1
            omega
          have hsym2 : (2 * j).choose (j + k) = (2 * j).choose (j - k) := by
            rw [← Nat.choose_symm (by omega : j - k ≤ 2 * j)]
            congr 1
            omega
          rw [h2j, hjk0, hsym1, hsym2, mul_comm] at h
          linarith
        calc
          2 * j * (2 * j - 1) * (2 * j - 2).choose (j - k - 1)
              = 2 * j * ((2 * j - 1) * (2 * j - 2).choose (j - k - 1)) := by ring
          _ = 2 * j * ((j - k) * (2 * j - 1).choose (j - k)) := by rw [ha]
          _ = (2 * j * (2 * j - 1).choose (j - k)) * (j - k) := by ring
          _ = ((j + k) * (2 * j).choose (j - k)) * (j - k) := by rw [hb]
          _ = (2 * j).choose (j - k) * (j - k) * (j + k) := by ring
      have hZ := congrArg (Nat.cast (R := ℤ)) hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * j),
        Nat.cast_sub (by omega : k ≤ j)] at hZ
      linarith
    · have heq : k = j := by omega
      subst heq
      rw [show (k : ℤ) - (k : ℤ) - 1 = -1 by ring, zchoose_of_neg _ (by omega)]
      ring
  linarith [h1, h2]

/-- Expressing `aCoeff k j + bCoeff k j` as a first difference of binomial coefficients of row
`2j - 2` for `k ≥ 1` and `j ≥ 1`. -/
private theorem aCoeff_add_bCoeff_eq_zchoose_sub {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    aCoeff k j + bCoeff k j =
      ((zchoose (2 * j - 2) ((j : ℤ) - k) - zchoose (2 * j - 2) ((j : ℤ) - k - 1) : ℤ) : ℚ) := by
  by_cases hkj : k ≤ j
  · rw [aCoeff_def, bCoeff_def]
    simp only [hkj, ↓reduceIte]
    have hZ := choose_two_mul_sub_two_identities hj hk hkj
    have hQ :
        (2 * (j : ℚ)) * (2 * (j : ℚ) - 1) *
            ((zchoose (2 * j - 2) ((j : ℤ) - k) -
              zchoose (2 * j - 2) ((j : ℤ) - k - 1) : ℤ) : ℚ) =
          ((2 * j).choose (j - k) : ℚ) *
            ((2 * (k : ℚ) ^ 2 - j) + (k : ℚ) * (2 * (j : ℚ) - 1)) := by
      exact_mod_cast hZ
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2j1_ne : 2 * (j : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      linarith
    have hden : 2 * (j : ℚ) * (2 * (j : ℚ) - 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hden
    rw [hQ]
    field_simp [hj_ne, h2j1_ne]
  · have hlt : j < k := Nat.lt_of_not_ge hkj
    rw [aCoeff_eq_zero_of_lt hlt, bCoeff_eq_zero_of_lt hlt, add_zero]
    rw [zchoose_of_neg _ (by omega), zchoose_of_neg _ (by omega)]
    simp

/-- Expressing `2 * bCoeff k j` as a first difference of binomial coefficients of row `2j - 1`
for `k ≥ 1` and `j ≥ 1`. -/
private theorem two_mul_bCoeff_eq_zchoose_sub {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    2 * bCoeff k j =
      ((zchoose (2 * j - 1) ((j : ℤ) - k) - zchoose (2 * j - 1) ((j : ℤ) - k - 1) : ℤ) : ℚ) := by
  by_cases hkj : k ≤ j
  · rw [bCoeff_def]
    simp only [hkj, ↓reduceIte]
    have h1 :
        (2 * j : ℤ) * zchoose (2 * j - 1) ((j : ℤ) - k) =
          ((2 * j).choose (j - k) : ℤ) * ((j : ℤ) + k) := by
      have hjk : (j : ℤ) - (k : ℤ) = ((j - k : ℕ) : ℤ) := by omega
      rw [hjk, zchoose_of_nonneg]
      have hnat : (2 * j) * (2 * j - 1).choose (j - k) = (2 * j).choose (j - k) * (j + k) := by
        have h := Nat.add_one_mul_choose_eq (2 * j - 1) (j + k - 1)
        have h2j : 2 * j - 1 + 1 = 2 * j := by omega
        have hjk0 : j + k - 1 + 1 = j + k := by omega
        have hsym1 : (2 * j - 1).choose (j + k - 1) = (2 * j - 1).choose (j - k) := by
          rw [← Nat.choose_symm (by omega : j - k ≤ 2 * j - 1)]
          congr 1
          omega
        have hsym2 : (2 * j).choose (j + k) = (2 * j).choose (j - k) := by
          rw [← Nat.choose_symm (by omega : j - k ≤ 2 * j)]
          congr 1
          omega
        rw [h2j, hjk0, hsym1, hsym2, mul_comm] at h
        linarith
      exact_mod_cast hnat
    have h2 :
        (2 * j : ℤ) * zchoose (2 * j - 1) ((j : ℤ) - k - 1) =
          ((2 * j).choose (j - k) : ℤ) * ((j : ℤ) - k) := by
      by_cases hlt : k < j
      · have hjk : (j : ℤ) - (k : ℤ) - 1 = ((j - k - 1 : ℕ) : ℤ) := by omega
        rw [hjk, zchoose_of_nonneg]
        have hnat :
            (2 * j) * (2 * j - 1).choose (j - k - 1) = (2 * j).choose (j - k) * (j - k) := by
          have h := Nat.add_one_mul_choose_eq (2 * j - 1) (j - k - 1)
          have h2j : 2 * j - 1 + 1 = 2 * j := by omega
          have hjk0 : j - k - 1 + 1 = j - k := by omega
          rw [h2j, hjk0, mul_comm] at h
          linarith
        have hZ := congrArg (Nat.cast (R := ℤ)) hnat
        push_cast [Nat.cast_sub (by omega : k ≤ j)] at hZ
        linarith
      · have heq : k = j := by omega
        subst heq
        rw [show (k : ℤ) - (k : ℤ) - 1 = -1 by ring, zchoose_of_neg _ (by omega)]
        ring
    have hZ :
        (2 * j : ℤ) *
            (zchoose (2 * j - 1) ((j : ℤ) - k) - zchoose (2 * j - 1) ((j : ℤ) - k - 1)) =
          ((2 * j).choose (j - k) : ℤ) * (2 * (k : ℤ)) := by
      linarith
    have hQ :
        (2 * (j : ℚ)) *
            ((zchoose (2 * j - 1) ((j : ℤ) - k) - zchoose (2 * j - 1) ((j : ℤ) - k - 1) : ℤ) : ℚ) =
          ((2 * j).choose (j - k) : ℚ) * (2 * (k : ℚ)) := by
      exact_mod_cast hZ
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2j_ne : 2 * (j : ℚ) ≠ 0 := mul_ne_zero two_ne_zero hj_ne
    apply mul_left_cancel₀ h2j_ne
    rw [hQ]
    field_simp [hj_ne]
  · have hlt : j < k := Nat.lt_of_not_ge hkj
    rw [bCoeff_eq_zero_of_lt hlt, mul_zero]
    rw [zchoose_of_neg _ (by omega), zchoose_of_neg _ (by omega)]
    simp

/-- Key shift recurrence connecting the partial-fraction residues:
`bCoeff k j - aCoeff k j = aCoeff (k + 1) j + bCoeff (k + 1) j` for all `k` and `j ≥ 1`. -/
theorem bCoeff_sub_aCoeff_eq_succ (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    bCoeff k j - aCoeff k j = aCoeff (k + 1) j + bCoeff (k + 1) j := by
  by_cases hk : k = 0
  · subst hk
    rw [aCoeff_def, bCoeff_def, aCoeff_add_bCoeff_eq_zchoose_sub (by omega) hj]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_sub, zero_div, mul_zero, zero_sub]
    have hZ :
        2 * (2 * j - 1 : ℤ) *
            (zchoose (2 * j - 2) ((j : ℤ) - 1) - zchoose (2 * j - 2) ((j : ℤ) - 1 - 1)) =
          ((2 * j).choose j : ℤ) := by
      have hcat := catalan_eq_choose_sub (j - 1)
      have h2j2 : 2 * (j - 1) = 2 * j - 2 := by omega
      have hj1 : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by omega
      rw [hj1, zchoose_of_nonneg]
      have hsub2 :
          zchoose (2 * j - 2) (((j - 1 : ℕ) : ℤ) - 1) =
            ((2 * (j - 1)).choose ((j - 1) + 1) : ℤ) := by
        rw [← zchoose_symm (2 * j - 2)]
        have harg :
            ((2 * j - 2 : ℕ) : ℤ) - (((j - 1 : ℕ) : ℤ) - 1) = (((j - 1) + 1 : ℕ) : ℤ) := by
          omega
        rw [harg, zchoose_of_nonneg, h2j2]
      rw [hsub2, ← h2j2, ← hcat]
      have hnat : 2 * (2 * j - 1) * catalan (j - 1) = (2 * j).choose j := by
        have hmul := succ_mul_catalan_eq_centralBinom (j - 1)
        rw [Nat.centralBinom_eq_two_mul_choose, Nat.sub_add_cancel hj] at hmul
        have hc1 : (2 * j) * (2 * j - 1) * (2 * j - 2).choose (j - 1) =
            j * j * (2 * j).choose j := by
          have ha : (2 * j - 1) * (2 * j - 2).choose (j - 1) =
              j * (2 * j - 1).choose j := by
            have h := Nat.add_one_mul_choose_eq (2 * j - 2) (j - 1)
            have h2j1 : 2 * j - 2 + 1 = 2 * j - 1 := by omega
            have hj0 : j - 1 + 1 = j := by omega
            rw [h2j1, hj0, mul_comm] at h
            linarith
          have hb : (2 * j) * (2 * j - 1).choose j = j * (2 * j).choose j := by
            have h := Nat.add_one_mul_choose_eq (2 * j - 1) (j - 1)
            have h2j0 : 2 * j - 1 + 1 = 2 * j := by omega
            have hj0 : j - 1 + 1 = j := by omega
            have hsym : (2 * j - 1).choose (j - 1) = (2 * j - 1).choose j := by
              rw [← Nat.choose_symm (by omega : j ≤ 2 * j - 1)]
              congr 1
              omega
            rw [h2j0, hj0, hsym, mul_comm] at h
            linarith
          calc
            2 * j * (2 * j - 1) * (2 * j - 2).choose (j - 1)
                = 2 * j * ((2 * j - 1) * (2 * j - 2).choose (j - 1)) := by ring
            _ = 2 * j * (j * (2 * j - 1).choose j) := by rw [ha]
            _ = j * (2 * j * (2 * j - 1).choose j) := by ring
            _ = j * (j * (2 * j).choose j) := by rw [hb]
            _ = j * j * (2 * j).choose j := by ring
        rw [h2j2] at hmul
        have hmul2 :
            j * j * (2 * (2 * j - 1) * catalan (j - 1)) = j * j * (2 * j).choose j := by
          calc
            j * j * (2 * (2 * j - 1) * catalan (j - 1))
                = 2 * j * (2 * j - 1) * (j * catalan (j - 1)) := by ring
            _ = 2 * j * (2 * j - 1) * (2 * j - 2).choose (j - 1) := by rw [hmul]
            _ = j * j * (2 * j).choose j := hc1
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < j * j) hmul2
      have hZ' := congrArg (Nat.cast (R := ℤ)) hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * j)] at hZ'
      linarith
    have hQ :
        2 * (2 * (j : ℚ) - 1) *
            ((zchoose (2 * j - 2) ((j : ℤ) - 1) -
              zchoose (2 * j - 2) ((j : ℤ) - 1 - 1) : ℤ) : ℚ) =
          ((2 * j).choose j : ℚ) := by
      exact_mod_cast hZ
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2j1_ne : 2 * (j : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      linarith
    have hden : 2 * (2 * (j : ℚ) - 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hden
    simp only [Nat.zero_add, Nat.cast_one]
    rw [hQ]
    field_simp [hj_ne, h2j1_ne]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hsum := aCoeff_add_bCoeff_eq_zchoose_sub hk1 hj
    have h2b := two_mul_bCoeff_eq_zchoose_sub hk1 hj
    have hnext := aCoeff_add_bCoeff_eq_zchoose_sub (by omega : 1 ≤ k + 1) hj
    have hpascal :
        ∀ z : ℤ, zchoose (2 * j - 1) z = zchoose (2 * j - 2) z + zchoose (2 * j - 2) (z - 1) := by
      intro z
      by_cases h0 : 0 ≤ z
      · by_cases hz0 : z = 0
        · subst hz0
          simp [zchoose]
        · lift z to ℕ using h0
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
          have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
          have h2j1 : 2 * j - 1 = (2 * j - 2) + 1 := by omega
          rw [zchoose_of_nonneg, zchoose_of_nonneg, hsub, zchoose_of_nonneg, h2j1,
            Nat.choose_succ_succ, Nat.cast_add, add_comm]
      · rw [zchoose_of_neg _ (by omega), zchoose_of_neg _ (by omega),
          zchoose_of_neg _ (by omega), add_zero]
    have hnext_cast :
        aCoeff (k + 1) j + bCoeff (k + 1) j =
          ((zchoose (2 * j - 2) ((j : ℤ) - k - 1) -
            zchoose (2 * j - 2) ((j : ℤ) - k - 2) : ℤ) : ℚ) := by
      rw [hnext]
      have ha1 : (j : ℤ) - ((k + 1 : ℕ) : ℤ) = (j : ℤ) - k - 1 := by omega
      have ha2 : (j : ℤ) - k - 1 - 1 = (j : ℤ) - k - 2 := by ring
      rw [ha1, ha2]
    have hsub_eq : bCoeff k j - aCoeff k j = 2 * bCoeff k j - (aCoeff k j + bCoeff k j) := by ring
    rw [hsub_eq, h2b, hsum, hnext_cast]
    rw [hpascal ((j : ℤ) - k), hpascal ((j : ℤ) - k - 1)]
    push_cast
    have harg : (j : ℤ) - (k : ℤ) - 1 - 1 = (j : ℤ) - (k : ℤ) - 2 := by ring
    rw [harg]
    ring

/-- The diagonal boundary identity `bCoeff j j = aCoeff j j` for `j ≥ 1`. -/
theorem bCoeff_diag_eq_aCoeff_diag {j : ℕ} (hj : 1 ≤ j) : bCoeff j j = aCoeff j j := by
  have h := bCoeff_sub_aCoeff_eq_succ j hj
  rw [aCoeff_eq_zero_of_lt (Nat.lt_succ_self j), bCoeff_eq_zero_of_lt (Nat.lt_succ_self j),
    add_zero] at h
  linarith

end CoeffIdentities

section MainSums

/-- Telescoping evaluation of the mixed `aCoeff`/`bCoeff` cross-sum:
`∑ k ∈ Icc 1 (min i j), (aCoeff k i * bCoeff k j + bCoeff k i * aCoeff k j)`
`= (1 / 2) * aCoeff 0 i * aCoeff 0 j`. -/
theorem sum_ab_telescoping {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc 1 (min i j),
        (aCoeff k i * bCoeff k j + bCoeff k i * aCoeff k j) =
      (1 / 2 : ℚ) * aCoeff 0 i * aCoeff 0 j := by
  set m := min i j with hm_def
  let S : ℕ → ℚ := fun k ↦ aCoeff k i * aCoeff k j + bCoeff k i * bCoeff k j
  let T : ℕ → ℚ := fun k ↦ aCoeff k i * bCoeff k j + bCoeff k i * aCoeff k j
  have hstep : ∀ k : ℕ, T k + T (k + 1) = S k - S (k + 1) := by
    intro k
    have hi' := bCoeff_sub_aCoeff_eq_succ k hi
    have hj' := bCoeff_sub_aCoeff_eq_succ k hj
    have hmul :
        (bCoeff k i - aCoeff k i) * (bCoeff k j - aCoeff k j) =
          (aCoeff (k + 1) i + bCoeff (k + 1) i) * (aCoeff (k + 1) j + bCoeff (k + 1) j) := by
      rw [hi', hj']
    dsimp only [S, T]
    linarith
  have htele : ∑ k ∈ Finset.range m, (T k + T (k + 1)) = S 0 - S m := by
    calc
      ∑ k ∈ Finset.range m, (T k + T (k + 1))
          = ∑ k ∈ Finset.range m, (S k - S (k + 1)) :=
            Finset.sum_congr rfl fun k _ ↦ hstep k
      _ = S 0 - S m := Finset.sum_range_sub' S m
  have hT0 : T 0 = 0 := by
    dsimp only [T]
    simp [bCoeff_def]
  have hSm : S m = T m := by
    have hprod : (bCoeff m i - aCoeff m i) * (bCoeff m j - aCoeff m j) = 0 := by
      rcases min_cases i j with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm_def, hm, bCoeff_diag_eq_aCoeff_diag hi, sub_self, zero_mul]
      · rw [hm_def, hm, bCoeff_diag_eq_aCoeff_diag hj, sub_self, mul_zero]
    dsimp only [S, T]
    linarith
  have hS0 : S 0 = aCoeff 0 i * aCoeff 0 j := by
    dsimp only [S]
    simp [bCoeff_def]
  have hsum_split :
      ∑ k ∈ Finset.range m, (T k + T (k + 1)) + T m =
        2 * ∑ k ∈ Finset.Icc 1 m, T k := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range m, T (k + 1) = ∑ k ∈ Finset.Icc 1 m, T k := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro a _ b _ h; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have h2 : ∑ k ∈ Finset.range m, T k + T m = ∑ k ∈ Finset.Icc 1 m, T k := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ', hT0, add_zero, h1]
    linarith
  have hmain : 2 * ∑ k ∈ Finset.Icc 1 m, T k = aCoeff 0 i * aCoeff 0 j := by
    linarith
  dsimp only [T] at hmain
  linarith

/-- Vandermonde evaluation of the `bCoeff` quadratic sum:
`4 * ∑ k ∈ Icc 1 (min i j), bCoeff k i * bCoeff k j = catalan (i + j - 1)`. -/
theorem sum_bCoeff_mul_bCoeff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    4 * ∑ k ∈ Finset.Icc 1 (min i j), bCoeff k i * bCoeff k j = (catalan (i + j - 1) : ℚ) := by
  let f : ℤ → ℤ := fun k ↦
    (zchoose (2 * i - 1) ((i : ℤ) - k) - zchoose (2 * i - 1) ((i : ℤ) - k - 1)) *
      (zchoose (2 * j - 1) ((j : ℤ) - k) - zchoose (2 * j - 1) ((j : ℤ) - k - 1))
  have hf_even : ∀ k : ℤ, f (-k) = f k := by
    intro k
    dsimp only [f]
    have hi1 :
        zchoose (2 * i - 1) ((i : ℤ) - -k) = zchoose (2 * i - 1) ((i : ℤ) - k - 1) := by
      rw [← zchoose_symm (2 * i - 1)]
      congr 1; omega
    have hi2 :
        zchoose (2 * i - 1) ((i : ℤ) - -k - 1) = zchoose (2 * i - 1) ((i : ℤ) - k) := by
      rw [← zchoose_symm (2 * i - 1)]
      congr 1; omega
    have hj1 :
        zchoose (2 * j - 1) ((j : ℤ) - -k) = zchoose (2 * j - 1) ((j : ℤ) - k - 1) := by
      rw [← zchoose_symm (2 * j - 1)]
      congr 1; omega
    have hj2 :
        zchoose (2 * j - 1) ((j : ℤ) - -k - 1) = zchoose (2 * j - 1) ((j : ℤ) - k) := by
      rw [← zchoose_symm (2 * j - 1)]
      congr 1; omega
    rw [hi1, hi2, hj1, hj2]
    ring
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have h0 :
        zchoose (2 * i - 1) ((i : ℤ) - 0) = zchoose (2 * i - 1) ((i : ℤ) - 0 - 1) := by
      rw [← zchoose_symm (2 * i - 1)]
      congr 1; omega
    rw [h0, sub_self, zero_mul]
  have hfull :
      ∑ k ∈ Finset.Icc (-(i : ℤ)) (i : ℤ), f k = 2 * (catalan (i + j - 1) : ℤ) := by
    rw [← sum_diff_zchoose_mul_diff_zchoose (A := 2 * i - 1) (B := 2 * j - 1)
      (N := i + j - 1) (by omega)]
    refine Finset.sum_bij (fun k _ ↦ (i : ℤ) - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a _ b _ h; omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      refine ⟨(i : ℤ) - r, ?_, by ring⟩
      simp only [Finset.mem_Icc]
      omega
    · intro k _
      dsimp only [f]
      have hs1 : zchoose (2 * j - 1) ((j : ℤ) - k) =
          zchoose (2 * j - 1) (((i + j - 1 : ℕ) : ℤ) - ((i : ℤ) - k)) := by
        rw [← zchoose_symm (2 * j - 1)]
        congr 1; omega
      have hs2 : zchoose (2 * j - 1) ((j : ℤ) - k - 1) =
          zchoose (2 * j - 1) (((i + j - 1 : ℕ) : ℤ) + 1 - ((i : ℤ) - k)) := by
        rw [← zchoose_symm (2 * j - 1)]
        congr 1; omega
      rw [hs1, hs2]
  have hsplit :
      ∑ k ∈ Finset.Icc (-(i : ℤ)) (i : ℤ), f k =
        2 * ∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), f k := by
    have hdisj :
        Finset.Icc (-(i : ℤ)) (i : ℤ) =
          Finset.Icc (-(i : ℤ)) (-1 : ℤ) ∪ ({0} ∪ Finset.Icc (1 : ℤ) (i : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hdisj, Finset.sum_union, Finset.sum_union, Finset.sum_singleton, hf0, zero_add]
    · have hneg :
          ∑ k ∈ Finset.Icc (-(i : ℤ)) (-1 : ℤ), f k =
            ∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), f k := by
        refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a _ b _ h; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨-k, by simp only [Finset.mem_Icc]; omega, neg_neg k⟩
        · intro k _; exact (hf_even k).symm
      rw [hneg, two_mul]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_singleton, Finset.mem_Icc] at hx1 hx2
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hx1 hx2
      omega
  have hhalf : ∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), f k = (catalan (i + j - 1) : ℤ) := by
    linarith
  have hcast :
      4 * ∑ k ∈ Finset.Icc 1 (min i j), bCoeff k i * bCoeff k j =
        ((∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), f k : ℤ) : ℚ) := by
    have htrunc :
        ∑ k ∈ Finset.Icc 1 (min i j), (2 * bCoeff k i) * (2 * bCoeff k j) =
          ∑ k ∈ Finset.Icc 1 i, (2 * bCoeff k i) * (2 * bCoeff k j) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left i j)) ?_
      intro k hk hnot
      simp only [Finset.mem_Icc] at hk hnot
      have hjk : j < k := by omega
      rw [bCoeff_eq_zero_of_lt hjk, mul_zero, mul_zero]
    calc
      4 * ∑ k ∈ Finset.Icc 1 (min i j), bCoeff k i * bCoeff k j
          = ∑ k ∈ Finset.Icc 1 (min i j), (2 * bCoeff k i) * (2 * bCoeff k j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.Icc 1 i, (2 * bCoeff k i) * (2 * bCoeff k j) := htrunc
      _ = ((∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), f k : ℤ) : ℚ) := by
            rw [Int.cast_sum]
            refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
            · intro a _ b _ h; exact Nat.cast_injective h
            · intro k hk
              simp only [Finset.mem_Icc] at hk
              refine ⟨k.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
              simp only [Finset.mem_Icc]
              omega
            · intro k hk
              simp only [Finset.mem_Icc] at hk
              rw [two_mul_bCoeff_eq_zchoose_sub hk.1 hi, two_mul_bCoeff_eq_zchoose_sub hk.1 hj]
              dsimp only [f]
              push_cast
              rfl
  rw [hcast, hhalf]
  exact_mod_cast rfl

/-- Vandermonde evaluation of the `aCoeff`/`bCoeff` diagonal sum:
`∑ k ∈ Icc 1 (min i j), (aCoeff k i * aCoeff k j + bCoeff k i * bCoeff k j)`
`+ (1 / 2) * aCoeff 0 i * aCoeff 0 j = catalan (i + j - 2)`. -/
theorem sum_aa_add_bb_eq_catalan {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc 1 (min i j), (aCoeff k i * aCoeff k j + bCoeff k i * bCoeff k j) +
        (1 / 2 : ℚ) * aCoeff 0 i * aCoeff 0 j =
      (catalan (i + j - 2) : ℚ) := by
  set m := min i j with hm_def
  let u : ℕ → ℚ := fun k ↦ (aCoeff k i + bCoeff k i) * (aCoeff k j + bCoeff k j)
  have hu1 : u 1 = aCoeff 0 i * aCoeff 0 j := by
    dsimp only [u]
    have hi0 := bCoeff_sub_aCoeff_eq_succ 0 hi
    have hj0 := bCoeff_sub_aCoeff_eq_succ 0 hj
    have hbi0 : bCoeff 0 i = 0 := by simp [bCoeff_def]
    have hbj0 : bCoeff 0 j = 0 := by simp [bCoeff_def]
    rw [hbi0, zero_sub] at hi0
    rw [hbj0, zero_sub] at hj0
    rw [← hi0, ← hj0]
    ring
  have hum1 : u (m + 1) = 0 := by
    dsimp only [u]
    rcases min_cases i j with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm_def, hm, aCoeff_eq_zero_of_lt (Nat.lt_succ_self i),
        bCoeff_eq_zero_of_lt (Nat.lt_succ_self i), add_zero, zero_mul]
    · rw [hm_def, hm, aCoeff_eq_zero_of_lt (Nat.lt_succ_self j),
        bCoeff_eq_zero_of_lt (Nat.lt_succ_self j), add_zero, mul_zero]
  have hterm :
      ∀ k : ℕ,
        aCoeff k i * aCoeff k j + bCoeff k i * bCoeff k j = (1 / 2 : ℚ) * (u k + u (k + 1)) := by
    intro k
    dsimp only [u]
    rw [← bCoeff_sub_aCoeff_eq_succ k hi, ← bCoeff_sub_aCoeff_eq_succ k hj]
    ring
  have hreduce :
      ∑ k ∈ Finset.Icc 1 m, (aCoeff k i * aCoeff k j + bCoeff k i * bCoeff k j) +
          (1 / 2 : ℚ) * aCoeff 0 i * aCoeff 0 j =
        ∑ k ∈ Finset.Icc 1 m, u k := by
    have hsum_shift : ∑ k ∈ Finset.Icc 1 m, u (k + 1) + u 1 = ∑ k ∈ Finset.Icc 1 m, u k := by
      have hm1 : 1 ≤ m := le_min hi hj
      have hrange1 : ∑ k ∈ Finset.Icc 1 m, u k = ∑ k ∈ Finset.range m, u (k + 1) := by
        symm
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      have hrange2 : ∑ k ∈ Finset.Icc 1 m, u (k + 1) = ∑ k ∈ Finset.range m, u (k + 2) := by
        symm
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hrange1, hrange2]
      have hstep := Finset.sum_range_succ (fun k ↦ u (k + 1)) m
      have hstep' := Finset.sum_range_succ' (fun k ↦ u (k + 1)) m
      rw [hum1, add_zero] at hstep
      linarith
    calc
      ∑ k ∈ Finset.Icc 1 m, (aCoeff k i * aCoeff k j + bCoeff k i * bCoeff k j) +
          (1 / 2 : ℚ) * aCoeff 0 i * aCoeff 0 j
          = ∑ k ∈ Finset.Icc 1 m, ((1 / 2 : ℚ) * (u k + u (k + 1))) + (1 / 2 : ℚ) * u 1 := by
            rw [hu1]
            congr 1
            · exact Finset.sum_congr rfl fun k _ ↦ hterm k
            · ring
      _ = (1 / 2 : ℚ) *
            (∑ k ∈ Finset.Icc 1 m, u k + (∑ k ∈ Finset.Icc 1 m, u (k + 1) + u 1)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            ring
      _ = ∑ k ∈ Finset.Icc 1 m, u k := by
            rw [hsum_shift]
            ring
  rw [hreduce]
  let g : ℤ → ℤ := fun k ↦
    (zchoose (2 * i - 2) ((i : ℤ) - k) - zchoose (2 * i - 2) ((i : ℤ) - k - 1)) *
      (zchoose (2 * j - 2) ((j : ℤ) - k) - zchoose (2 * j - 2) ((j : ℤ) - k - 1))
  have hg_symm : ∀ k : ℤ, g (1 - k) = g k := by
    intro k
    dsimp only [g]
    have hi1 :
        zchoose (2 * i - 2) ((i : ℤ) - (1 - k)) = zchoose (2 * i - 2) ((i : ℤ) - k - 1) := by
      rw [← zchoose_symm (2 * i - 2)]
      congr 1; omega
    have hi2 :
        zchoose (2 * i - 2) ((i : ℤ) - (1 - k) - 1) = zchoose (2 * i - 2) ((i : ℤ) - k) := by
      rw [← zchoose_symm (2 * i - 2)]
      congr 1; omega
    have hj1 :
        zchoose (2 * j - 2) ((j : ℤ) - (1 - k)) = zchoose (2 * j - 2) ((j : ℤ) - k - 1) := by
      rw [← zchoose_symm (2 * j - 2)]
      congr 1; omega
    have hj2 :
        zchoose (2 * j - 2) ((j : ℤ) - (1 - k) - 1) = zchoose (2 * j - 2) ((j : ℤ) - k) := by
      rw [← zchoose_symm (2 * j - 2)]
      congr 1; omega
    rw [hi1, hi2, hj1, hj2]
    ring
  have hfull :
      ∑ k ∈ Finset.Icc (1 - (i : ℤ)) (i : ℤ), g k = 2 * (catalan (i + j - 2) : ℤ) := by
    rw [← sum_diff_zchoose_mul_diff_zchoose (A := 2 * i - 2) (B := 2 * j - 2)
      (N := i + j - 2) (by omega)]
    refine Finset.sum_bij (fun k _ ↦ (i : ℤ) - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      exact ⟨(i : ℤ) - r, by simp only [Finset.mem_Icc]; omega, by ring⟩
    · intro k _
      dsimp only [g]
      have hs1 : zchoose (2 * j - 2) ((j : ℤ) - k) =
          zchoose (2 * j - 2) (((i + j - 2 : ℕ) : ℤ) - ((i : ℤ) - k)) := by
        rw [← zchoose_symm (2 * j - 2)]
        congr 1; omega
      have hs2 : zchoose (2 * j - 2) ((j : ℤ) - k - 1) =
          zchoose (2 * j - 2) (((i + j - 2 : ℕ) : ℤ) + 1 - ((i : ℤ) - k)) := by
        rw [← zchoose_symm (2 * j - 2)]
        congr 1; omega
      rw [hs1, hs2]
  have hsplit :
      ∑ k ∈ Finset.Icc (1 - (i : ℤ)) (i : ℤ), g k =
        2 * ∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), g k := by
    have hdisj :
        Finset.Icc (1 - (i : ℤ)) (i : ℤ) =
          Finset.Icc (1 - (i : ℤ)) (0 : ℤ) ∪ Finset.Icc (1 : ℤ) (i : ℤ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hdisj, Finset.sum_union]
    · have hneg :
          ∑ k ∈ Finset.Icc (1 - (i : ℤ)) (0 : ℤ), g k =
            ∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), g k := by
        refine Finset.sum_bij (fun k _ ↦ 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a _ b _ h; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨1 - k, by simp only [Finset.mem_Icc]; omega, by ring⟩
        · intro k _; exact (hg_symm k).symm
      rw [hneg, two_mul]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
  have hhalf : ∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), g k = (catalan (i + j - 2) : ℤ) := by
    linarith
  have hcast :
      ∑ k ∈ Finset.Icc 1 m, u k = ((∑ k ∈ Finset.Icc (1 : ℤ) (i : ℤ), g k : ℤ) : ℚ) := by
    have htrunc : ∑ k ∈ Finset.Icc 1 m, u k = ∑ k ∈ Finset.Icc 1 i, u k := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left i j)) ?_
      intro k hk hnot
      simp only [Finset.mem_Icc] at hk hnot
      have hjk : j < k := by omega
      dsimp only [u]
      rw [aCoeff_eq_zero_of_lt hjk, bCoeff_eq_zero_of_lt hjk, add_zero, mul_zero]
    rw [htrunc, Int.cast_sum]
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; exact Nat.cast_injective h
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨k.toNat, by simp only [Finset.mem_Icc]; omega, Int.toNat_of_nonneg (by omega)⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      dsimp only [u, g]
      rw [aCoeff_add_bCoeff_eq_zchoose_sub hk.1 hi, aCoeff_add_bCoeff_eq_zchoose_sub hk.1 hj]
      push_cast
      rfl
  rw [hcast, hhalf]
  exact_mod_cast rfl

end MainSums

end Papers.arxiv_2104_03921

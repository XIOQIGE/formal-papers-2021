module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Diekema, "The orthogonal Shmaliy
   polynomials are Hahn polynomials", arXiv:2106.15455 (v1), https://arxiv.org/abs/2106.15455.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_15455.HahnOrthogonality

/-!
# Three-Term Recurrence and Low-Degree Explicit Formulas for Shmaliy Polynomials

This module formalizes the three-term recurrence relation and the explicit low-degree formulas
for $h_0(n, N)$, $h_1(n, N)$, $h_2(n, N)$, and $h_3(n, N)$ from Section 2 of Enno Diekema,
*"The orthogonal Shmaliy polynomials are Hahn polynomials"* (`arXiv:2106.15455v1`), both for the
${}_3F_2(1)$ hypergeometric representation `shmaliyHyper22` and for the Hankel-determinant
polynomial `shmaliyPoly`.

## Main declarations

* `Papers.«arxiv-2106.15455».shmaliy_three_term_recurrence`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_three_term_recurrence`.
* `Papers.«arxiv-2106.15455».shmaliyHyper22_zero`,
  `Papers.«arxiv-2106.15455».shmaliyHyper22_one`,
  `Papers.«arxiv-2106.15455».shmaliyHyper22_two`,
  `Papers.«arxiv-2106.15455».shmaliyHyper22_three`.
* `Papers.«arxiv-2106.15455».shmaliyPoly_zero`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_one`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_two`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_three`.

## Source correspondence

Source file: `Ufir.tex` (`arXiv:2106.15455v1`, Section 2):
* Unlabelled display on lines 135–136: `shmaliy_three_term_recurrence`,
  `shmaliyPoly_three_term_recurrence`.
* Unlabelled displays on lines 140–144: `shmaliyHyper22_zero`–`shmaliyHyper22_three`,
  `shmaliyPoly_zero`–`shmaliyPoly_three`.

## Formalization notes

* Line 136: the second term of the three-term recurrence prints $h_{m-1}(n, N)$ instead of
  $h_{m-2}(n, N)$ (`shmaliy_three_term_recurrence`, `shmaliyPoly_three_term_recurrence`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2106_15455

open Finset Polynomial Hypergeometric
open scoped Nat

section Helpers

private lemma ascPochhammer_eval_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    (m a : ℕ) (ha : 0 < a) :
    (ascPochhammer K m).eval (a : K) ≠ 0 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_eval_succ_left]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)) ?_
    simpa [Nat.cast_add] using ih (a + 1) (Nat.succ_pos a)

end Helpers

section RecurrenceAndLowDegree

/-- Corrected three-term recurrence relation for the Shmaliy polynomials (`Ufir.tex`, lines 135–136,
with $h_{m - 2}(n, N)$ in the second term): for $m \ge 2$,
$h_m(n, N) = 2\frac{m^2(2N - 1) - (4m^2 - 1)n}{m(2m - 1)(N + m)} h_{m-1}(n, N)
- \frac{(2m + 1)(N - m)}{(2m - 1)(N + m)} h_{m-2}(n, N)$. -/
theorem shmaliy_three_term_recurrence {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (hm : 2 ≤ m) (n N : K)
    (hN : N ≠ 0) (hN1 : (ascPochhammer K m).eval (N + 1) ≠ 0)
    (hNm : N + (m : K) ≠ 0) :
    shmaliyHyper22 m n N =
      2 * (((m : K) ^ 2 * (2 * N - 1) - (4 * (m : K) ^ 2 - 1) * n) /
        ((m : K) * (2 * (m : K) - 1) * (N + (m : K)))) *
        shmaliyHyper22 (m - 1) n N -
      (((2 * (m : K) + 1) * (N - (m : K))) /
        ((2 * (m : K) - 1) * (N + (m : K)))) *
        shmaliyHyper22 (m - 2) n N := by
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m1 : 2 * (m : K) - 1 ≠ 0 := by
    have : 2 * (m : K) - 1 = ((2 * m - 1 : ℕ) : K) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  let T : ℕ → K := fun k ↦
    ((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval (n + 1) *
      (ascPochhammer K k).eval ((m : K) + 2)) /
    ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
      (ascPochhammer K k).eval (N + 1))
  have hLHS : shmaliyHyper22 m n N = ∑ k ∈ range (m + 1), (((m + 1 : K) ^ 2) / N) * T k := by
    rw [shmaliyHyper22_def, terminating3F2One_eq_sum, mul_sum]
  have hm1_cast : ((m - 1 : ℕ) : K) = (m : K) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm2_cast : ((m - 2 : ℕ) : K) = (m : K) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h_hm1 : shmaliyHyper22 (m - 1) n N =
      ∑ k ∈ range (m + 1),
        (((m : K) * ((m : K) + 1) * ((m : K) - (k : K))) /
          (N * ((m : K) + (k : K) + 1))) * T k := by
    rw [shmaliyHyper22_def, terminating3F2One_eq_sum]
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_rhs => rw [hm_eq, sum_range_succ]
    simp only [← hm_eq, sub_self, mul_zero, zero_div, zero_mul, add_zero, mul_sum]
    refine Finset.sum_congr (M := K) rfl fun k hk ↦ ?_
    have hkm : k < m := by have := mem_range.mp hk; omega
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h2k : (ascPochhammer K k).eval (2 : K) ≠ 0 := by
      simpa using ascPochhammer_eval_natCast_ne_zero (K := K) k 2 (by decide)
    have hN1k : (ascPochhammer K k).eval (N + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt hkm) hN1
    have hmk_ne : (m : K) + (k : K) + 1 ≠ 0 := by
      have : (m : K) + (k : K) + 1 = ((m + k + 1 : ℕ) : K) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    have h_m_rel : (ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) * (-(m : K)) =
        (ascPochhammer K k).eval (-(m : K)) * (-(m : K) + (k : K)) := by
      have hL := ascPochhammer_eval_succ_left k (-(m : K))
      rw [show -(m : K) + 1 = -((m - 1 : ℕ) : K) by rw [hm1_cast]; ring] at hL
      have hR := ascPochhammer_eval_add k 1 (-(m : K))
      rw [ascPochhammer_one, eval_X] at hR
      rw [mul_comm, ← hL, hR]
    have h_m2_rel :
        (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + 2) * (((m - 1 : ℕ) : K) + 2 + (k : K)) =
        (ascPochhammer K k).eval ((m : K) + 2) * ((m : K) + 1) := by
      have hL := ascPochhammer_eval_succ_left k ((m : K) + 1)
      rw [show ((m : K) + 1) + 1 = (m : K) + 2 by ring] at hL
      have hR := ascPochhammer_eval_add k 1 ((m : K) + 1)
      rw [ascPochhammer_one, eval_X] at hR
      rw [show ((m - 1 : ℕ) : K) + 2 = (m : K) + 1 by rw [hm1_cast]; ring, ← hR, hL]; ring
    dsimp only [T]
    rw [hm1_cast] at *
    have hmk_sub : (m : K) - (k : K) ≠ 0 := by
      have : (m : K) - (k : K) = ((m - k : ℕ) : K) := by rw [Nat.cast_sub (by omega)]
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN, hfk, h2k, hN1k, hmk_ne, hm0, hmk_sub]
    generalize (ascPochhammer K k).eval (-((m : K) - 1)) = pm1 at h_m_rel ⊢
    generalize (ascPochhammer K k).eval (-(m : K)) = pm0 at h_m_rel ⊢
    generalize (ascPochhammer K k).eval ((m : K) - 1 + 2) = pp1 at h_m2_rel ⊢
    generalize (ascPochhammer K k).eval ((m : K) + 2) = pp0 at h_m2_rel ⊢
    generalize (ascPochhammer K k).eval (n + 1) = pn
    linear_combination
      -(m : K) * pn * pp1 * ((m : K) + (k : K) + 1) * h_m_rel +
      (m : K) * ((m : K) - (k : K)) * pm0 * pn * h_m2_rel
  have h_hm2 : shmaliyHyper22 (m - 2) n N =
      ∑ k ∈ range (m + 1),
        ((((m : K) - 1) * ((m : K) + 1) * ((m : K) - (k : K)) * ((m : K) - (k : K) - 1)) /
          (N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1))) * T k := by
    rw [shmaliyHyper22_def, terminating3F2One_eq_sum]
    have hm_eq : m = (m - 2) + 2 := (Nat.sub_add_cancel hm).symm
    conv_rhs => rw [hm_eq, sum_range_succ, sum_range_succ]
    have h_last1 : (m - 2 + 1 : ℕ) = m - 1 := by omega
    have h_last2 : (m - 2 + 2 : ℕ) = m := by omega
    rw [h_last1, h_last2]
    have ht_m : ((((m : K) - 1) * ((m : K) + 1) * ((m : K) - (m : K)) *
        ((m : K) - (m : K) - 1)) /
        (N * ((m : K) + (m : K)) * ((m : K) + (m : K) + 1))) * T m = 0 := by simp
    have ht_m1 : ((((m : K) - 1) * ((m : K) + 1) * ((m : K) - ((m - 1 : ℕ) : K)) *
        ((m : K) - ((m - 1 : ℕ) : K) - 1)) /
        (N * ((m : K) + ((m - 1 : ℕ) : K)) * ((m : K) + ((m - 1 : ℕ) : K) + 1))) *
        T (m - 1) = 0 := by
      rw [hm1_cast]; simp
    rw [ht_m, ht_m1, add_zero, add_zero, mul_sum]
    refine Finset.sum_congr (M := K) rfl fun k hk ↦ ?_
    have hkm2 : k ≤ m - 2 := by have := mem_range.mp hk; omega
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h2k : (ascPochhammer K k).eval (2 : K) ≠ 0 := by
      simpa using ascPochhammer_eval_natCast_ne_zero (K := K) k 2 (by decide)
    have hN1k : (ascPochhammer K k).eval (N + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le (by omega) hN1
    have hmk_ne : (m : K) + (k : K) ≠ 0 := by
      have : (m : K) + (k : K) = ((m + k : ℕ) : K) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    have hmk1_ne : (m : K) + (k : K) + 1 ≠ 0 := by
      have : (m : K) + (k : K) + 1 = ((m + k + 1 : ℕ) : K) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (m : K) - 1 ≠ 0 := by rw [← hm1_cast]; exact Nat.cast_ne_zero.mpr (by omega)
    have h_m_rel :
        (ascPochhammer K k).eval (-((m - 2 : ℕ) : K)) * (-(m : K)) * (-((m - 1 : ℕ) : K)) =
        (ascPochhammer K k).eval (-(m : K)) * (-(m : K) + (k : K)) *
          (-((m - 1 : ℕ) : K) + (k : K)) := by
      have hL1 := ascPochhammer_eval_succ_left k (-(m : K))
      rw [show -(m : K) + 1 = -((m - 1 : ℕ) : K) by rw [hm1_cast]; ring] at hL1
      have hL2 := ascPochhammer_eval_succ_left k (-((m - 1 : ℕ) : K))
      rw [show -((m - 1 : ℕ) : K) + 1 = -((m - 2 : ℕ) : K) by rw [hm1_cast, hm2_cast]; ring] at hL2
      have hR := ascPochhammer_eval_add k 2 (-(m : K))
      have h2_eval : (ascPochhammer K 2).eval (-(m : K) + (k : K)) =
          (-(m : K) + (k : K)) * (-((m - 1 : ℕ) : K) + (k : K)) := by
        rw [ascPochhammer_succ_right, ascPochhammer_one, eval_mul, eval_add, eval_X,
          eval_natCast, Nat.cast_one, hm1_cast]
        ring
      rw [h2_eval] at hR
      calc (ascPochhammer K k).eval (-((m - 2 : ℕ) : K)) * (-(m : K)) * (-((m - 1 : ℕ) : K))
          = (-(m : K)) *
              ((-((m - 1 : ℕ) : K)) * (ascPochhammer K k).eval (-((m - 2 : ℕ) : K))) := by
              ring
        _ = (-(m : K)) * (ascPochhammer K (k + 1)).eval (-((m - 1 : ℕ) : K)) := by rw [← hL2]
        _ = (ascPochhammer K (k + 2)).eval (-(m : K)) := by
              have hL1' := ascPochhammer_eval_succ_left (k + 1) (-(m : K))
              rw [show -(m : K) + 1 = -((m - 1 : ℕ) : K) by rw [hm1_cast]; ring] at hL1'
              exact hL1'.symm
        _ = (ascPochhammer K k).eval (-(m : K)) * (-(m : K) + (k : K)) *
              (-((m - 1 : ℕ) : K) + (k : K)) := by rw [hR]; ring
    have h_m2_rel : (ascPochhammer K k).eval ((m : K) + 2) * (m : K) * ((m : K) + 1) =
        (ascPochhammer K k).eval (((m - 2 : ℕ) : K) + 2) * (((m - 2 : ℕ) : K) + 2 + (k : K)) *
          (((m - 2 : ℕ) : K) + 3 + (k : K)) := by
      have hL1 := ascPochhammer_eval_succ_left k (((m - 2 : ℕ) : K) + 2 + 1)
      have hL2 := ascPochhammer_eval_succ_left (k + 1) (((m - 2 : ℕ) : K) + 2)
      have hR := ascPochhammer_eval_add k 2 (((m - 2 : ℕ) : K) + 2)
      have h2_eval : (ascPochhammer K 2).eval (((m - 2 : ℕ) : K) + 2 + (k : K)) =
          (((m - 2 : ℕ) : K) + 2 + (k : K)) * (((m - 2 : ℕ) : K) + 3 + (k : K)) := by
        rw [ascPochhammer_succ_right, ascPochhammer_one, eval_mul, eval_add, eval_X,
          eval_natCast, Nat.cast_one]
        ring
      rw [h2_eval] at hR
      calc (ascPochhammer K k).eval ((m : K) + 2) * (m : K) * ((m : K) + 1)
          = (((m - 2 : ℕ) : K) + 2) *
              ((((m - 2 : ℕ) : K) + 2 + 1) *
                (ascPochhammer K k).eval (((m - 2 : ℕ) : K) + 2 + 1 + 1)) := by
              rw [hm2_cast, show (m : K) - 2 + 2 + 1 + 1 = (m : K) + 2 by ring]; ring
        _ = (((m - 2 : ℕ) : K) + 2) *
              (ascPochhammer K (k + 1)).eval (((m - 2 : ℕ) : K) + 2 + 1) := by rw [← hL1]
        _ = (ascPochhammer K (k + 2)).eval (((m - 2 : ℕ) : K) + 2) := hL2.symm
        _ = (ascPochhammer K k).eval (((m - 2 : ℕ) : K) + 2) * (((m - 2 : ℕ) : K) + 2 + (k : K)) *
              (((m - 2 : ℕ) : K) + 3 + (k : K)) := by rw [hR]; ring
    dsimp only [T]
    rw [hm1_cast, hm2_cast] at *
    field_simp [hN, hfk, h2k, hN1k, hmk_ne, hmk1_ne, hm0, hm1_ne]
    generalize (ascPochhammer K k).eval (-((m : K) - 2)) = pm2 at h_m_rel ⊢
    generalize (ascPochhammer K k).eval (-(m : K)) = pm0 at h_m_rel ⊢
    generalize (ascPochhammer K k).eval ((m : K) - 2 + 2) = pp2 at h_m2_rel ⊢
    generalize (ascPochhammer K k).eval ((m : K) + 2) = pp0 at h_m2_rel ⊢
    generalize (ascPochhammer K k).eval (n + 1) = pn
    apply mul_left_cancel₀ hm0
    linear_combination
      ((m : K) - 1) * pn * (pp2 * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1)) * h_m_rel -
      ((m : K) - 1) * pm0 * pn * ((m : K) - (k : K)) * ((m : K) - (k : K) - 1) * h_m2_rel
  have h_nhm1 : n * shmaliyHyper22 (m - 1) n N =
      ∑ k ∈ range (m + 1),
        (-(((m : K) * ((m : K) + 1) *
          ((k : K) * ((k : K) + 1) * (N + (k : K)) +
            ((k : K) + 1) * ((m : K) - (k : K)) * ((m : K) + (k : K)))) /
          (N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1)))) * T k := by
    rw [shmaliyHyper22_def, terminating3F2One_eq_sum, mul_sum, mul_sum]
    have hsplit : ∀ k ∈ range (m - 1 + 1),
        n * (((((m - 1 : ℕ) : K) + 1) ^ 2 / N) *
          (((ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) *
            (ascPochhammer K k).eval (n + 1) *
            (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + 2)) /
          ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
            (ascPochhammer K k).eval (N + 1)))) =
        ((((m - 1 : ℕ) : K) + 1) ^ 2 / N) *
          (((ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) *
            (ascPochhammer K (k + 1)).eval (n + 1) *
            (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + 2)) /
          ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
            (ascPochhammer K k).eval (N + 1))) -
        ((k : K) + 1) * (((((m - 1 : ℕ) : K) + 1) ^ 2 / N) *
          (((ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) *
            (ascPochhammer K k).eval (n + 1) *
            (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + 2)) /
          ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
            (ascPochhammer K k).eval (N + 1)))) := by
      intro k _
      have hn_poch : (ascPochhammer K (k + 1)).eval (n + 1) =
          (ascPochhammer K k).eval (n + 1) * (n + 1 + (k : K)) := by
        simpa using ascPochhammer_eval_add k 1 (n + 1)
      rw [hn_poch]
      ring
    rw [Finset.sum_congr (M := K) rfl fun k hk ↦ hsplit k hk, sum_sub_distrib]
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hshift : (∑ k ∈ range (m - 1 + 1),
        ((((m - 1 : ℕ) : K) + 1) ^ 2 / N) *
          (((ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) *
            (ascPochhammer K (k + 1)).eval (n + 1) *
            (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + 2)) /
          ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
            (ascPochhammer K k).eval (N + 1)))) =
        ∑ k ∈ range (m + 1),
          (-(((m : K) * ((m : K) + 1) * (k : K) * ((k : K) + 1) * (N + (k : K))) /
            (N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1)))) * T k := by
      rw [← hm_eq, sum_range_succ']
      simp only [CharP.cast_eq_zero, mul_zero, zero_mul, neg_zero, zero_div, add_zero]
      refine Finset.sum_congr (M := K) rfl fun k hk ↦ ?_
      have hkm : k < m := by have := mem_range.mp hk; omega
      have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have h2k : (ascPochhammer K k).eval (2 : K) ≠ 0 := by
        simpa using ascPochhammer_eval_natCast_ne_zero (K := K) k 2 (by decide)
      have hN1k : (ascPochhammer K (k + 1)).eval (N + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_of_lt hkm) hN1
      have hmk_ne : (m : K) + ((k + 1 : ℕ) : K) ≠ 0 := by
        have : (m : K) + ((k + 1 : ℕ) : K) = ((m + k + 1 : ℕ) : K) := by push_cast; ring
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      have hmk1_ne : (m : K) + ((k + 1 : ℕ) : K) + 1 ≠ 0 := by
        have : (m : K) + ((k + 1 : ℕ) : K) + 1 = ((m + k + 2 : ℕ) : K) := by push_cast; ring
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      have h_m_step : (ascPochhammer K (k + 1)).eval (-(m : K)) =
          -(m : K) * (ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) := by
        have h := ascPochhammer_eval_succ_left k (-(m : K))
        rw [show -(m : K) + 1 = -((m - 1 : ℕ) : K) by rw [hm1_cast]; ring] at h
        exact h
      have h_m2_step : (ascPochhammer K (k + 1)).eval ((m : K) + 2) * ((m : K) + 1) =
          (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + 2) *
            ((m : K) + ((k + 1 : ℕ) : K)) * ((m : K) + ((k + 1 : ℕ) : K) + 1) := by
        have hL := ascPochhammer_eval_succ_left (k + 1) ((m : K) + 1)
        rw [show ((m : K) + 1) + 1 = (m : K) + 2 by ring] at hL
        have hR := ascPochhammer_eval_add k 2 ((m : K) + 1)
        have h2_eval : (ascPochhammer K 2).eval ((m : K) + 1 + (k : K)) =
            ((m : K) + 1 + (k : K)) * ((m : K) + 2 + (k : K)) := by
          rw [ascPochhammer_succ_right, ascPochhammer_one, eval_mul, eval_add, eval_X,
            eval_natCast, Nat.cast_one]
          ring
        rw [h2_eval] at hR
        rw [mul_comm, ← hL, hR, hm1_cast, show (m : K) - 1 + 2 = (m : K) + 1 by ring]
        push_cast
        ring
      have h_2_step : (ascPochhammer K (k + 1)).eval (2 : K) =
          (ascPochhammer K k).eval (2 : K) * ((k : K) + 2) := by
        have h := ascPochhammer_eval_add k 1 (2 : K)
        simp only [ascPochhammer_one, eval_X] at h
        rw [h]; ring
      have h_N_step : (ascPochhammer K (k + 1)).eval (N + 1) =
          (ascPochhammer K k).eval (N + 1) * (N + 1 + (k : K)) := by
        simpa using ascPochhammer_eval_add k 1 (N + 1)
      have hN1k0 : (ascPochhammer K k).eval (N + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt hkm) hN1
      have hk1 : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      have hk2 : (k : K) + 2 ≠ 0 := by
        have : (k : K) + 2 = ((k + 2 : ℕ) : K) := by push_cast; ring
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      have hNk1 : N + 1 + (k : K) ≠ 0 := by
        intro h0
        apply hN1k
        rw [h_N_step, h0, mul_zero]
      dsimp only [T]
      rw [h_m_step, h_2_step, h_N_step, Nat.factorial_succ, Nat.cast_mul]
      rw [hm1_cast] at *
      push_cast at *
      field_simp [hN, hfk, h2k, hN1k0, hmk_ne, hmk1_ne, hm0, hk1, hk2, hNk1]
      have h_m2' : (ascPochhammer K (k + 1)).eval ((m : K) + 2) * ((m : K) + 1) =
          (ascPochhammer K k).eval ((m : K) - 1 + 2) *
            ((m : K) + ((k : K) + 1)) * ((m : K) + ((k : K) + 1) + 1) := by
        simpa [hm1_cast] using h_m2_step
      generalize (ascPochhammer K (k + 1)).eval ((m : K) + 2) = pp2 at h_m2' ⊢
      generalize (ascPochhammer K k).eval ((m : K) - 1 + 2) = pp1 at h_m2' ⊢
      generalize (ascPochhammer K k).eval (-((m : K) - 1)) = pm1
      generalize (ascPochhammer K (k + 1)).eval (n + 1) = pn1
      linear_combination
        -(m : K) ^ 2 * pm1 * pn1 * ((k : K) + 2) * (N + 1 + (k : K)) * h_m2'
    have hrest : (∑ k ∈ range (m - 1 + 1),
        ((k : K) + 1) * (((((m - 1 : ℕ) : K) + 1) ^ 2 / N) *
          (((ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) *
            (ascPochhammer K k).eval (n + 1) *
            (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + 2)) /
          ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
            (ascPochhammer K k).eval (N + 1))))) =
        ∑ k ∈ range (m + 1),
          (((m : K) * ((m : K) + 1) * ((k : K) + 1) * ((m : K) - (k : K)) * ((m : K) + (k : K))) /
            (N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1))) * T k := by
      have hm_eq' : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      rw [← hm_eq', sum_range_succ]
      simp only [sub_self, mul_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_congr (M := K) rfl fun k hk ↦ ?_
      have hkm : k < m := by have := mem_range.mp hk; omega
      have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have h2k : (ascPochhammer K k).eval (2 : K) ≠ 0 := by
        simpa using ascPochhammer_eval_natCast_ne_zero (K := K) k 2 (by decide)
      have hN1k : (ascPochhammer K k).eval (N + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_le (Nat.le_of_lt hkm) hN1
      have hmk_ne : (m : K) + (k : K) ≠ 0 := by
        have : (m : K) + (k : K) = ((m + k : ℕ) : K) := by push_cast; ring
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      have hmk1_ne : (m : K) + (k : K) + 1 ≠ 0 := by
        have : (m : K) + (k : K) + 1 = ((m + k + 1 : ℕ) : K) := by push_cast; ring
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      have hmk_sub : (m : K) - (k : K) ≠ 0 := by
        have : (m : K) - (k : K) = ((m - k : ℕ) : K) := by rw [Nat.cast_sub (by omega)]
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      have h_m_rel : (ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) * (-(m : K)) =
          (ascPochhammer K k).eval (-(m : K)) * (-(m : K) + (k : K)) := by
        have hL := ascPochhammer_eval_succ_left k (-(m : K))
        rw [show -(m : K) + 1 = -((m - 1 : ℕ) : K) by rw [hm1_cast]; ring] at hL
        have hR := ascPochhammer_eval_add k 1 (-(m : K))
        rw [ascPochhammer_one, eval_X] at hR
        rw [mul_comm, ← hL, hR]
      have h_m2_rel :
          (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + 2) * (((m - 1 : ℕ) : K) + 2 + (k : K)) =
          (ascPochhammer K k).eval ((m : K) + 2) * ((m : K) + 1) := by
        have hL := ascPochhammer_eval_succ_left k ((m : K) + 1)
        rw [show ((m : K) + 1) + 1 = (m : K) + 2 by ring] at hL
        have hR := ascPochhammer_eval_add k 1 ((m : K) + 1)
        rw [ascPochhammer_one, eval_X] at hR
        rw [show ((m - 1 : ℕ) : K) + 2 = (m : K) + 1 by rw [hm1_cast]; ring, ← hR, hL]; ring
      dsimp only [T]
      rw [hm1_cast] at *
      field_simp [hN, hfk, h2k, hN1k, hmk_ne, hmk1_ne, hm0, hmk_sub]
      generalize (ascPochhammer K k).eval (-((m : K) - 1)) = pm1 at h_m_rel ⊢
      generalize (ascPochhammer K k).eval (-(m : K)) = pm0 at h_m_rel ⊢
      generalize (ascPochhammer K k).eval ((m : K) - 1 + 2) = pp1 at h_m2_rel ⊢
      generalize (ascPochhammer K k).eval ((m : K) + 2) = pp0 at h_m2_rel ⊢
      generalize (ascPochhammer K k).eval (n + 1) = pn
      linear_combination
        -(m : K) * pn * pp1 * ((m : K) + (k : K) + 1) * h_m_rel +
        (m : K) * ((m : K) - (k : K)) * pm0 * pn * h_m2_rel
    rw [hshift, hrest, ← sum_sub_distrib]
    refine Finset.sum_congr (M := K) rfl fun k _ ↦ ?_
    ring
  have hRHS_split :
      2 * (((m : K) ^ 2 * (2 * N - 1) - (4 * (m : K) ^ 2 - 1) * n) /
        ((m : K) * (2 * (m : K) - 1) * (N + (m : K)))) *
        shmaliyHyper22 (m - 1) n N -
      (((2 * (m : K) + 1) * (N - (m : K))) /
        ((2 * (m : K) - 1) * (N + (m : K)))) *
        shmaliyHyper22 (m - 2) n N =
      (2 * ((m : K) ^ 2 * (2 * N - 1)) / ((m : K) * (2 * (m : K) - 1) * (N + (m : K)))) *
        shmaliyHyper22 (m - 1) n N -
      (2 * (4 * (m : K) ^ 2 - 1) / ((m : K) * (2 * (m : K) - 1) * (N + (m : K)))) *
        (n * shmaliyHyper22 (m - 1) n N) -
      (((2 * (m : K) + 1) * (N - (m : K))) / ((2 * (m : K) - 1) * (N + (m : K)))) *
        shmaliyHyper22 (m - 2) n N := by ring
  rw [hLHS, hRHS_split, h_nhm1, h_hm1, h_hm2, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine Finset.sum_congr (M := K) rfl fun k _ ↦ ?_
  have hmk_ne : (m : K) + (k : K) ≠ 0 := by
    have : (m : K) + (k : K) = ((m + k : ℕ) : K) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hmk1_ne : (m : K) + (k : K) + 1 ≠ 0 := by
    have : (m : K) + (k : K) + 1 = ((m + k + 1 : ℕ) : K) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  suffices hcoeff : (m + 1 : K) ^ 2 / N =
      2 * ((m : K) ^ 2 * (2 * N - 1)) / ((m : K) * (2 * (m : K) - 1) * (N + (m : K))) *
        ((m : K) * ((m : K) + 1) * ((m : K) - (k : K)) /
          (N * ((m : K) + (k : K) + 1))) -
      2 * (4 * (m : K) ^ 2 - 1) / ((m : K) * (2 * (m : K) - 1) * (N + (m : K))) *
        (-(((m : K) * ((m : K) + 1) *
          ((k : K) * ((k : K) + 1) * (N + (k : K)) +
            ((k : K) + 1) * ((m : K) - (k : K)) * ((m : K) + (k : K)))) /
          (N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1)))) -
      ((2 * (m : K) + 1) * (N - (m : K))) / ((2 * (m : K) - 1) * (N + (m : K))) *
        (((m : K) - 1) * ((m : K) + 1) * ((m : K) - (k : K)) * ((m : K) - (k : K) - 1) /
          (N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1))) by
    linear_combination T k * hcoeff
  have hden_rhs : ((m : K) * (2 * (m : K) - 1) * (N + (m : K))) *
      (N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hm0 h2m1) hNm)
      (mul_ne_zero (mul_ne_zero hN hmk_ne) hmk1_ne)
  have h1_align : ((m : K) * ((m : K) + 1) * ((m : K) - (k : K)) /
      (N * ((m : K) + (k : K) + 1))) =
      (((m : K) + (k : K)) * ((m : K) * ((m : K) + 1) * ((m : K) - (k : K)))) /
        (N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1)) := by
    rw [show N * ((m : K) + (k : K)) * ((m : K) + (k : K) + 1) =
      ((m : K) + (k : K)) * (N * ((m : K) + (k : K) + 1)) by ring]
    exact (mul_div_mul_left _ _ hmk_ne).symm
  have h3_align : ((2 * (m : K) + 1) * (N - (m : K))) / ((2 * (m : K) - 1) * (N + (m : K))) =
      ((m : K) * ((2 * (m : K) + 1) * (N - (m : K)))) /
        ((m : K) * (2 * (m : K) - 1) * (N + (m : K))) := by
    rw [show (m : K) * (2 * (m : K) - 1) * (N + (m : K)) =
      (m : K) * ((2 * (m : K) - 1) * (N + (m : K))) by ring]
    exact (mul_div_mul_left _ _ hm0).symm
  rw [h1_align, h3_align, mul_neg, sub_neg_eq_add, div_mul_div_comm, div_mul_div_comm,
    div_mul_div_comm, ← add_div, ← sub_div, div_eq_div_iff hN hden_rhs]
  ring

/-- Three-term recurrence relation for the Hankel-determinant Shmaliy polynomials `shmaliyPoly`
(`Ufir.tex`, lines 135–136, corrected). -/
theorem shmaliyPoly_three_term_recurrence {K : Type*} [Field K] [CharZero K]
    (m N : ℕ) (hm : 2 ≤ m) (hmN : m + 1 ≤ N) (n : K)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0)
    (hdet1 : (shmaliyHankel (K := K) (m - 1) N).det ≠ 0)
    (hdet2 : (shmaliyHankel (K := K) (m - 2) N).det ≠ 0) :
    shmaliyPoly (K := K) m n N =
      2 * (((m : K) ^ 2 * (2 * (N : K) - 1) - (4 * (m : K) ^ 2 - 1) * n) /
        ((m : K) * (2 * (m : K) - 1) * ((N : K) + (m : K)))) *
        shmaliyPoly (K := K) (m - 1) n N -
      (((2 * (m : K) + 1) * ((N : K) - (m : K))) /
        ((2 * (m : K) - 1) * ((N : K) + (m : K)))) *
        shmaliyPoly (K := K) (m - 2) n N := by
  rw [shmaliyPoly_eq_shmaliyHyper22 m N hmN hdet n,
    shmaliyPoly_eq_shmaliyHyper22 (m - 1) N (by omega) hdet1 n,
    shmaliyPoly_eq_shmaliyHyper22 (m - 2) N (by omega) hdet2 n]
  exact shmaliy_three_term_recurrence m hm n (N : K)
    (Nat.cast_ne_zero.mpr (by omega))
    (by simpa [Nat.cast_add] using ascPochhammer_eval_natCast_ne_zero (K := K) m (N + 1) (by omega))
    (by exact_mod_cast (show N + m ≠ 0 by omega))

/-- Explicit formula for $h_0(n, N) = \frac{1}{N}$ (`Ufir.tex`, line 140). -/
@[simp]
theorem shmaliyHyper22_zero {K : Type*} [Field K] (n N : K) :
    shmaliyHyper22 0 n N = 1 / N := by
  simp [shmaliyHyper22_def]

/-- Explicit formula for `shmaliyPoly 0 n N = 1 / N` (`Ufir.tex`, line 140). -/
theorem shmaliyPoly_zero {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 1 ≤ N) (hdet : (shmaliyHankel (K := K) 0 N).det ≠ 0) (n : K) :
    shmaliyPoly (K := K) 0 n N = 1 / (N : K) := by
  rw [shmaliyPoly_eq_shmaliyHyper22 0 N hN hdet n, shmaliyHyper22_zero]

/-- Explicit formula for $h_1(n, N) = \frac{2(2N - 1) - 6n}{N(N + 1)}$ (`Ufir.tex`, line 141). -/
theorem shmaliyHyper22_one {K : Type*} [Field K] [CharZero K] (n N : K)
    (hN : N ≠ 0) (hN1 : N + 1 ≠ 0) :
    shmaliyHyper22 1 n N = (2 * (2 * N - 1) - 6 * n) / (N * (N + 1)) := by
  rw [shmaliyHyper22_def, terminating3F2One_eq_sum, sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  field_simp [hN, hN1]
  ring

/-- Explicit formula for `shmaliyPoly 1 n N` (`Ufir.tex`, line 141). -/
theorem shmaliyPoly_one {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 2 ≤ N) (hdet : (shmaliyHankel (K := K) 1 N).det ≠ 0) (n : K) :
    shmaliyPoly (K := K) 1 n N =
      (2 * (2 * (N : K) - 1) - 6 * n) / ((N : K) * ((N : K) + 1)) := by
  rw [shmaliyPoly_eq_shmaliyHyper22 1 N hN hdet n]
  exact shmaliyHyper22_one n (N : K)
    (Nat.cast_ne_zero.mpr (by omega))
    (by exact_mod_cast (show N + 1 ≠ 0 by omega))

/-- Explicit formula for
$h_2(n, N) = \frac{3(3N^2 - 3N + 2) - 18(2N - 1)n + 30n^2}{N(N + 1)(N + 2)}$
(`Ufir.tex`, line 142). -/
theorem shmaliyHyper22_two {K : Type*} [Field K] [CharZero K] (n N : K)
    (hN : N ≠ 0) (hN1 : N + 1 ≠ 0) (hN2 : N + 2 ≠ 0) :
    shmaliyHyper22 2 n N =
      (3 * (3 * N ^ 2 - 3 * N + 2) - 18 * (2 * N - 1) * n + 30 * n ^ 2) /
        (N * (N + 1) * (N + 2)) := by
  rw [shmaliyHyper22_def, terminating3F2One_eq_sum, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_succ_left, eval_one, eval_mul,
    eval_X, eval_add, eval_comp, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat]
  norm_num
  rw [show (N + 1 + 1 : K) = N + 2 by ring]
  field_simp [hN, hN1, hN2]
  ring

/-- Explicit formula for `shmaliyPoly 2 n N` (`Ufir.tex`, line 142). -/
theorem shmaliyPoly_two {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 3 ≤ N) (hdet : (shmaliyHankel (K := K) 2 N).det ≠ 0) (n : K) :
    shmaliyPoly (K := K) 2 n N =
      (3 * (3 * (N : K) ^ 2 - 3 * (N : K) + 2) - 18 * (2 * (N : K) - 1) * n +
        30 * n ^ 2) /
        ((N : K) * ((N : K) + 1) * ((N : K) + 2)) := by
  rw [shmaliyPoly_eq_shmaliyHyper22 2 N hN hdet n]
  exact shmaliyHyper22_two n (N : K)
    (Nat.cast_ne_zero.mpr (by omega))
    (by exact_mod_cast (show N + 1 ≠ 0 by omega))
    (by exact_mod_cast (show N + 2 ≠ 0 by omega))

/-- Explicit formula for $h_3(n, N)$ (`Ufir.tex`, lines 143–144, sign-corrected):
$h_3(n, N) = \frac{120(2N - 1)n^2 - 140n^3}{N(N + 1)(N + 2)(N + 3)} +
\frac{8(2N^3 - 3N^2 + 7N - 3) - 20(6N^2 - 6N + 5)n}{N(N + 1)(N + 2)(N + 3)}$. -/
theorem shmaliyHyper22_three {K : Type*} [Field K] [CharZero K] (n N : K)
    (hN : N ≠ 0) (hN1 : N + 1 ≠ 0) (hN2 : N + 2 ≠ 0) (hN3 : N + 3 ≠ 0) :
    shmaliyHyper22 3 n N =
      (120 * (2 * N - 1) * n ^ 2 - 140 * n ^ 3) /
        (N * (N + 1) * (N + 2) * (N + 3)) +
      (8 * (2 * N ^ 3 - 3 * N ^ 2 + 7 * N - 3) - 20 * (6 * N ^ 2 - 6 * N + 5) * n) /
        (N * (N + 1) * (N + 2) * (N + 3)) := by
  rw [shmaliyHyper22_def, terminating3F2One_eq_sum, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_succ_left, eval_one, eval_mul,
    eval_X, eval_add, eval_comp, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat]
  have h3fac : ((3 : ℕ).factorial : K) = 6 := by norm_num
  rw [h3fac]
  norm_num
  rw [show (N + 1 + 1 + 1 : K) = N + 3 by ring, show (N + 1 + 1 : K) = N + 2 by ring]
  field_simp [hN, hN1, hN2, hN3]
  ring

/-- Explicit formula for `shmaliyPoly 3 n N` (`Ufir.tex`, lines 143–144, sign-corrected). -/
theorem shmaliyPoly_three {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 4 ≤ N) (hdet : (shmaliyHankel (K := K) 3 N).det ≠ 0) (n : K) :
    shmaliyPoly (K := K) 3 n N =
      (120 * (2 * (N : K) - 1) * n ^ 2 - 140 * n ^ 3) /
        ((N : K) * ((N : K) + 1) * ((N : K) + 2) * ((N : K) + 3)) +
      (8 * (2 * (N : K) ^ 3 - 3 * (N : K) ^ 2 + 7 * (N : K) - 3) -
        20 * (6 * (N : K) ^ 2 - 6 * (N : K) + 5) * n) /
        ((N : K) * ((N : K) + 1) * ((N : K) + 2) * ((N : K) + 3)) := by
  rw [shmaliyPoly_eq_shmaliyHyper22 3 N hN hdet n]
  exact shmaliyHyper22_three n (N : K)
    (Nat.cast_ne_zero.mpr (by omega))
    (by exact_mod_cast (show N + 1 ≠ 0 by omega))
    (by exact_mod_cast (show N + 2 ≠ 0 by omega))
    (by exact_mod_cast (show N + 3 ≠ 0 by omega))

end RecurrenceAndLowDegree

end Papers.arxiv_2106_15455

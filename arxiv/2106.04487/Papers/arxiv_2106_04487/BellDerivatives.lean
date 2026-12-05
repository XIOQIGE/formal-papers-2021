module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.BellCoeffs

/-!
# Closed-Form Bell Polynomials and Iterated Derivatives of `K(r √(1 + ε))`

Proves the closed-form identity `B_{n,m}(g'(0), \dots, g^{(n-m+1)}(0)) = \mathcal{B}_{nm} r^m`
by strong induction via the Jenson binomial identity, together with the `n`-th derivative expansion
`\frac{\partial^n}{\partial \varepsilon^n}(K(r\sqrt{1+\varepsilon}))|_{\varepsilon=0}
= \sum_{m=1}^n \mathcal{B}_{nm} K^{(m)}(r) r^m` and Riordan's Bell-polynomial composition formula.

## Main declarations

* `Papers.arxiv_2106_04487.sqrtBellPoly_eq_bellSqrtCoeff_mul_pow`: closed form
  `B_{n,m} = \mathcal{B}_{nm} r^m` for `1 ≤ m ≤ n`.
* `Papers.arxiv_2106_04487.iteratedDeriv_comp_mul_sqrt_one_add_zero`: iterated derivative
  identity `\partial_\varepsilon^n (K(r\sqrt{1+\varepsilon}))|_{\varepsilon=0}
  = \sum_{m=1}^n \mathcal{B}_{nm} K^{(m)}(r) r^m`.
* `Papers.arxiv_2106_04487.iteratedDeriv_comp_mul_sqrt_one_add_zero_eq_sum_sqrtBellPoly`:
  Riordan's Faà di Bruno expansion in terms of `sqrtBellPoly`.

## Source correspondence

* Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*, `arXiv:2106.04487v1`
  (`neurips_2021.tex`):
  - `\label{lm:bell}` & Eq. (14) (`\label{eq:faa}`, lines 720–869):
    `sqrtBellPoly_eq_bellSqrtCoeff_mul_pow`,
    `iteratedDeriv_comp_mul_sqrt_one_add_zero`,
    `iteratedDeriv_comp_mul_sqrt_one_add_zero_eq_sum_sqrtBellPoly`.
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2106_04487

section BellClosedForm

private lemma paper_bell_combinatorial_sum {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    ∑ j ∈ Finset.range (n - m),
      ((n - 1).choose (j + 1) : ℝ) * (2 : ℝ) ^ (j + 2) *
        ((oddDoubleFactorial (j + 1) : ℝ) * ((2 * (n - (j + 2)) - m).factorial : ℝ) /
          ((n + 1 - (j + 2) - m).factorial : ℝ)) =
    2 * ((2 * n - m - 2).factorial : ℝ) / ((n - m).factorial : ℝ) *
      ((((2 * n - m - 1 : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hmn with rfl | hmn_lt
  · rw [Nat.sub_self, Finset.range_zero, Finset.sum_empty,
      show 2 * m - m - 1 = m - 1 by omega, sub_self, zero_div, mul_zero]
  · obtain ⟨r, hr_eq⟩ : ∃ r, n - m = r + 1 := ⟨n - m - 1, by omega⟩
    have hn_eq : n = m + r + 1 := by omega
    rw [hr_eq]
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by omega)
    have hterm_eq : ∀ j ∈ Finset.range (r + 1),
        ((n - 1).choose (j + 1) : ℝ) * (2 : ℝ) ^ (j + 2) *
          ((oddDoubleFactorial (j + 1) : ℝ) * ((2 * (n - (j + 2)) - m).factorial : ℝ) /
            ((n + 1 - (j + 2) - m).factorial : ℝ)) =
        (4 * ((n - 1).factorial : ℝ) / ((m - 1 : ℕ) : ℝ)) *
          ((((2 * j + 1).choose j : ℕ) : ℝ) *
            (2 * ((((2 * n - m - 3) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ) -
              ((((2 * n - m - 2) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ))) := by
      intro j hj
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let A : ℕ := (2 * n - m - 2) - (2 * j + 1)
      let B : ℕ := r - j
      have hA : A = (2 * n - m - 2) - (2 * j + 1) := rfl
      have hB : B = r - j := rfl
      have hA_val : A = m + 2 * r - (2 * j + 1) := by omega
      have hA_sub1 : (2 * n - m - 3) - (2 * j + 1) = A - 1 := by omega
      have hAB : B + B + (m - 1) = A := by
        rw [hA_val, hB]
        have h1 : 2 * j + 1 ≤ m + 2 * r := by
          have : 2 * j ≤ 2 * r := Nat.mul_le_mul_left 2 hj_le
          omega
        have h2 : j ≤ r := hj_le
        have hm1 : 1 ≤ m := by omega
        zify [h1, h2, hm1]
        ring
      have hA_pos : 1 ≤ A := by omega
      have hB_lt_A : B < A := by omega
      have hch_n : ((n - 1).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) *
          ((A - B).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
        exact_mod_cast (by
          rw [show A - B = n - 1 - (j + 1) by omega]
          exact Nat.choose_mul_factorial_mul_factorial (by omega))
      have hch_1 : (((2 * j + 1).choose j : ℕ) : ℝ) * (j.factorial : ℝ) *
          ((j + 1).factorial : ℝ) = ((2 * j + 1).factorial : ℝ) := by
        exact_mod_cast (by
          rw [show j + 1 = (2 * j + 1) - j by omega]
          exact Nat.choose_mul_factorial_mul_factorial (by omega))
      have hch_A1 : (((A - 1).choose B : ℕ) : ℝ) * (B.factorial : ℝ) *
          ((A - 1 - B).factorial : ℝ) = ((A - 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
      have hch_A : ((A.choose B : ℕ) : ℝ) * (B.factorial : ℝ) *
          ((A - B).factorial : ℝ) = (A.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
      have hdf_j : (oddDoubleFactorial (j + 1) : ℝ) *
          ((2 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ)) = ((2 * j + 2).factorial : ℝ) := by
        exact_mod_cast oddDoubleFactorial_mul_two_pow_mul_factorial (j + 1)
      have hfac_2j2 : ((2 * j + 2).factorial : ℝ) =
          (2 * ((j + 1 : ℕ) : ℝ)) * ((2 * j + 1).factorial : ℝ) := by
        have h1 : ((2 * j + 2).factorial : ℝ) =
            ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ) := by
          rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        rw [h1]; push_cast; ring
      have hfac_j1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac_A : (A.factorial : ℝ) = (A : ℝ) * ((A - 1).factorial : ℝ) := by
        have h1 : ((A - 1 + 1).factorial : ℝ) =
            ((A - 1 + 1 : ℕ) : ℝ) * ((A - 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hcast : ((A - 1 + 1 : ℕ) : ℝ) = (A : ℝ) := by
          exact_mod_cast (show A - 1 + 1 = A by omega)
        calc
          (A.factorial : ℝ) = ((A - 1 + 1).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = ((A - 1 + 1 : ℕ) : ℝ) * ((A - 1).factorial : ℝ) := h1
          _ = (A : ℝ) * ((A - 1).factorial : ℝ) := by rw [hcast]
      have hfac_AB : ((A - B).factorial : ℝ) =
          ((A - B : ℕ) : ℝ) * ((A - 1 - B).factorial : ℝ) := by
        have h1 : ((A - 1 - B + 1).factorial : ℝ) =
            ((A - 1 - B + 1 : ℕ) : ℝ) * ((A - 1 - B).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hcast : ((A - 1 - B + 1 : ℕ) : ℝ) = ((A - B : ℕ) : ℝ) := by
          exact_mod_cast (show A - 1 - B + 1 = A - B by omega)
        calc
          ((A - B).factorial : ℝ) = ((A - 1 - B + 1).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = ((A - 1 - B + 1 : ℕ) : ℝ) * ((A - 1 - B).factorial : ℝ) := h1
          _ = ((A - B : ℕ) : ℝ) * ((A - 1 - B).factorial : ℝ) := by rw [hcast]
      have hsub_rem : 2 * (n - (j + 2)) - m = A - 1 := by
        rw [Nat.mul_sub]
        omega
      have hsub_idx : n + 1 - (j + 2) - m = B := by omega
      have hpow2 : (2 : ℝ) ^ (j + 2) = 2 * (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
      rw [← hA, ← hB, hA_sub1, hsub_rem, hsub_idx, hpow2]
      have hB_f : (B.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hA1B_f : ((A - 1 - B).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hAB_ne : ((A - B : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show A - B ≠ 0 by omega)
      have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (show A ≠ 0 by omega)
      have hj_f : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have hAB_f : ((A - B).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrel : (A : ℝ) * (2 * (((A - 1).choose B : ℕ) : ℝ) - ((A.choose B : ℕ) : ℝ)) =
          ((m - 1 : ℕ) : ℝ) * ((A.choose B : ℕ) : ℝ) := by
        have hlin : 2 * ((A - B : ℕ) : ℝ) - (A : ℝ) = ((m - 1 : ℕ) : ℝ) := by
          have : 2 * (A - B) = A + (m - 1) := by omega
          have hcast : ((2 * (A - B) : ℕ) : ℝ) = ((A + (m - 1) : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at hcast
          linarith
        have h1 : (((A - 1).choose B : ℕ) : ℝ) *
            ((B.factorial : ℝ) * ((A - 1 - B).factorial : ℝ)) = ((A - 1).factorial : ℝ) := by
          linear_combination hch_A1
        have h2 : ((A.choose B : ℕ) : ℝ) *
            ((B.factorial : ℝ) * (((A - B : ℕ) : ℝ) * ((A - 1 - B).factorial : ℝ))) =
            (A : ℝ) * ((A - 1).factorial : ℝ) := by
          rw [← hfac_AB, ← hfac_A]; linear_combination hch_A
        apply mul_right_cancel₀ (mul_ne_zero hB_f (mul_ne_zero hAB_ne hA1B_f))
        calc
          (A : ℝ) * (2 * (((A - 1).choose B : ℕ) : ℝ) - ((A.choose B : ℕ) : ℝ)) *
              ((B.factorial : ℝ) * (((A - B : ℕ) : ℝ) * ((A - 1 - B).factorial : ℝ)))
            = 2 * (A : ℝ) * ((A - B : ℕ) : ℝ) *
                ((((A - 1).choose B : ℕ) : ℝ) * ((B.factorial : ℝ) * ((A - 1 - B).factorial : ℝ))) -
              (A : ℝ) * (((A.choose B : ℕ) : ℝ) *
                ((B.factorial : ℝ) * (((A - B : ℕ) : ℝ) * ((A - 1 - B).factorial : ℝ)))) := by ring
          _ = 2 * (A : ℝ) * ((A - B : ℕ) : ℝ) * ((A - 1).factorial : ℝ) -
                (A : ℝ) * ((A : ℝ) * ((A - 1).factorial : ℝ)) := by rw [h1, h2]
          _ = (A : ℝ) * ((A - 1).factorial : ℝ) * (2 * ((A - B : ℕ) : ℝ) - (A : ℝ)) := by ring
          _ = (A : ℝ) * ((A - 1).factorial : ℝ) * ((m - 1 : ℕ) : ℝ) := by rw [hlin]
          _ = ((m - 1 : ℕ) : ℝ) * ((A : ℝ) * ((A - 1).factorial : ℝ)) := by ring
          _ = ((m - 1 : ℕ) : ℝ) * ((A.choose B : ℕ) : ℝ) *
                ((B.factorial : ℝ) * (((A - B : ℕ) : ℝ) * ((A - 1 - B).factorial : ℝ))) := by
              rw [← h2]; ring
      have hch_n' : ((n - 1).choose (j + 1) : ℝ) =
          ((n - 1).factorial : ℝ) /
            (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * ((A - B).factorial : ℝ)) := by
        rw [← hch_n, hfac_j1]; field_simp [hj1_ne, hj_f, hAB_f]
      have hdf_j' : (oddDoubleFactorial (j + 1) : ℝ) * (2 : ℝ) ^ (j + 1) =
          2 * ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * (((2 * j + 1).choose j : ℕ) : ℝ) := by
        have h := hdf_j
        rw [hfac_2j2, ← hch_1, hfac_j1] at h
        apply mul_right_cancel₀ (mul_ne_zero hj1_ne hj_f)
        linear_combination h
      have hA1_eq : ((A - 1).factorial : ℝ) / (B.factorial : ℝ) =
          ((A.choose B : ℕ) : ℝ) * ((A - B).factorial : ℝ) / (A : ℝ) := by
        have hA_eq : (A.factorial : ℝ) = ((A.choose B : ℕ) : ℝ) * (B.factorial : ℝ) *
            ((A - B).factorial : ℝ) := hch_A.symm
        rw [hfac_A] at hA_eq
        field_simp [hB_f, hA_ne]
        linear_combination hA_eq
      rw [hch_n', mul_div_assoc (oddDoubleFactorial (j + 1) : ℝ), hA1_eq]
      have hstep1 :
          ((n - 1).factorial : ℝ) /
              (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * ((A - B).factorial : ℝ)) *
            (2 * (2 : ℝ) ^ (j + 1)) *
            ((oddDoubleFactorial (j + 1) : ℝ) *
              (((A.choose B : ℕ) : ℝ) * ((A - B).factorial : ℝ) / (A : ℝ))) =
          4 * ((n - 1).factorial : ℝ) * (((2 * j + 1).choose j : ℕ) : ℝ) *
            ((A.choose B : ℕ) : ℝ) / (A : ℝ) := by
        calc
          ((n - 1).factorial : ℝ) /
              (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * ((A - B).factorial : ℝ)) *
            (2 * (2 : ℝ) ^ (j + 1)) *
            ((oddDoubleFactorial (j + 1) : ℝ) *
              (((A.choose B : ℕ) : ℝ) * ((A - B).factorial : ℝ) / (A : ℝ)))
            = 2 * ((n - 1).factorial : ℝ) *
                ((oddDoubleFactorial (j + 1) : ℝ) * (2 : ℝ) ^ (j + 1)) *
                ((A.choose B : ℕ) : ℝ) * ((A - B).factorial : ℝ) /
                (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * ((A - B).factorial : ℝ) * (A : ℝ)) := by
              field_simp [hj1_ne, hj_f, hAB_f, hA_ne]
          _ = 2 * ((n - 1).factorial : ℝ) *
                (2 * ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * (((2 * j + 1).choose j : ℕ) : ℝ)) *
                ((A.choose B : ℕ) : ℝ) * ((A - B).factorial : ℝ) /
                (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * ((A - B).factorial : ℝ) * (A : ℝ)) := by
              rw [hdf_j']
          _ = 4 * ((n - 1).factorial : ℝ) * (((2 * j + 1).choose j : ℕ) : ℝ) *
                ((A.choose B : ℕ) : ℝ) / (A : ℝ) := by
              field_simp [hj1_ne, hj_f, hAB_f, hA_ne]
              ring
      rw [hstep1]
      calc
        4 * ((n - 1).factorial : ℝ) * (((2 * j + 1).choose j : ℕ) : ℝ) *
            ((A.choose B : ℕ) : ℝ) / (A : ℝ)
          = 4 * ((n - 1).factorial : ℝ) * (((2 * j + 1).choose j : ℕ) : ℝ) *
              (((m - 1 : ℕ) : ℝ) * ((A.choose B : ℕ) : ℝ)) /
              ((A : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
            field_simp [hA_ne, hm1_ne]
        _ = 4 * ((n - 1).factorial : ℝ) * (((2 * j + 1).choose j : ℕ) : ℝ) *
              ((A : ℝ) * (2 * (((A - 1).choose B : ℕ) : ℝ) - ((A.choose B : ℕ) : ℝ))) /
              ((A : ℝ) * ((m - 1 : ℕ) : ℝ)) := by rw [← hrel]
        _ = 4 * ((n - 1).factorial : ℝ) / ((m - 1 : ℕ) : ℝ) *
              ((((2 * j + 1).choose j : ℕ) : ℝ) *
                (2 * (((A - 1).choose B : ℕ) : ℝ) - ((A.choose B : ℕ) : ℝ))) := by
            field_simp [hA_ne, hm1_ne]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    have hS1 :
        (∑ j ∈ Finset.range (r + 1),
          (((2 * j + 1).choose j : ℕ) : ℝ) *
            ((((2 * n - m - 3) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range (r + 1), (((2 * n - m - 2).choose j : ℕ) : ℝ) := by
      have hnat := sum_choose_succ_eq_sum_choose_double (2 * n - m - 3) r (by omega)
      rw [show 2 * n - m - 3 + 1 = 2 * n - m - 2 by omega] at hnat
      have hcast :
          ((∑ j ∈ Finset.range (r + 1), (2 * n - m - 2).choose j : ℕ) : ℝ) =
          ((∑ j ∈ Finset.range (r + 1),
            (2 * j + 1).choose j * ((2 * n - m - 3) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast.symm
    have hS2 :
        (∑ j ∈ Finset.range (r + 1),
          (((2 * j + 1).choose j : ℕ) : ℝ) *
            ((((2 * n - m - 2) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range (r + 1), (((2 * n - m - 1).choose j : ℕ) : ℝ) := by
      have hnat := sum_choose_succ_eq_sum_choose_double (2 * n - m - 2) r (by omega)
      rw [show 2 * n - m - 2 + 1 = 2 * n - m - 1 by omega] at hnat
      have hcast :
          ((∑ j ∈ Finset.range (r + 1), (2 * n - m - 1).choose j : ℕ) : ℝ) =
          ((∑ j ∈ Finset.range (r + 1),
            (2 * j + 1).choose j * ((2 * n - m - 2) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast.symm
    have hsplit_sum :
        (∑ j ∈ Finset.range (r + 1),
          (((2 * j + 1).choose j : ℕ) : ℝ) *
            (2 * ((((2 * n - m - 3) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ) -
              ((((2 * n - m - 2) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ))) =
        2 * (∑ j ∈ Finset.range (r + 1), (((2 * n - m - 2).choose j : ℕ) : ℝ)) -
          ∑ j ∈ Finset.range (r + 1), (((2 * n - m - 1).choose j : ℕ) : ℝ) := by
      have h1 :
          (∑ j ∈ Finset.range (r + 1),
            (((2 * j + 1).choose j : ℕ) : ℝ) *
              (2 * ((((2 * n - m - 3) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ) -
                ((((2 * n - m - 2) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ))) =
          (∑ j ∈ Finset.range (r + 1),
            2 * ((((2 * j + 1).choose j : ℕ) : ℝ) *
              ((((2 * n - m - 3) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ))) -
          ∑ j ∈ Finset.range (r + 1),
            (((2 * j + 1).choose j : ℕ) : ℝ) *
              ((((2 * n - m - 2) - (2 * j + 1)).choose (r - j) : ℕ) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h1, ← Finset.mul_sum, hS1, hS2]
    have hpas_nat :
        (∑ j ∈ Finset.range (r + 1), (2 * n - m - 1).choose j) + (2 * n - m - 2).choose r =
          2 * ∑ j ∈ Finset.range (r + 1), (2 * n - m - 2).choose j := by
      rw [Finset.sum_range_succ' (fun j ↦ (2 * n - m - 1).choose j) r]
      have hpas_term : ∀ j ∈ Finset.range r,
          (2 * n - m - 1).choose (j + 1) =
            (2 * n - m - 2).choose j + (2 * n - m - 2).choose (j + 1) := by
        intro j _
        rw [show 2 * n - m - 1 = (2 * n - m - 2) + 1 by omega, Nat.choose_succ_succ]
      rw [Finset.sum_congr rfl hpas_term, Finset.sum_add_distrib]
      have hleft :
          (∑ j ∈ Finset.range r, (2 * n - m - 2).choose j) +
            (∑ j ∈ Finset.range r, (2 * n - m - 2).choose (j + 1)) +
            (2 * n - m - 1).choose 0 =
          (∑ j ∈ Finset.range r, (2 * n - m - 2).choose j) +
            ((∑ j ∈ Finset.range r, (2 * n - m - 2).choose (j + 1)) +
              (2 * n - m - 2).choose 0) := by
        simp only [Nat.choose_zero_right]
        ring
      rw [hleft, ← Finset.sum_range_succ' (fun j ↦ (2 * n - m - 2).choose j) r,
        Finset.sum_range_succ (fun j ↦ (2 * n - m - 2).choose j) r]
      ring
    have hpas_real :
        2 * (∑ j ∈ Finset.range (r + 1), (((2 * n - m - 2).choose j : ℕ) : ℝ)) -
          (∑ j ∈ Finset.range (r + 1), (((2 * n - m - 1).choose j : ℕ) : ℝ)) =
        (((2 * n - m - 2).choose r : ℕ) : ℝ) := by
      have hcast :
          ((∑ j ∈ Finset.range (r + 1), (2 * n - m - 1).choose j : ℕ) : ℝ) +
            (((2 * n - m - 2).choose r : ℕ) : ℝ) =
          2 * ((∑ j ∈ Finset.range (r + 1), (2 * n - m - 2).choose j : ℕ) : ℝ) := by
        exact_mod_cast hpas_nat
      push_cast at hcast
      linarith
    rw [hsplit_sum, hpas_real]
    have hch_final : (((2 * n - m - 2).choose r : ℕ) : ℝ) * (r.factorial : ℝ) *
        ((n - 1).factorial : ℝ) = ((2 * n - m - 2).factorial : ℝ) := by
      exact_mod_cast (by
        rw [show n - 1 = (2 * n - m - 2) - r by omega]
        exact Nat.choose_mul_factorial_mul_factorial (by omega))
    have hfac_nm : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hlin_num : ((2 * n - m - 1 : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ) =
        2 * ((r + 1 : ℕ) : ℝ) := by
      have hnat : (2 * n - m - 1) = (m - 1) + 2 * (r + 1) := by omega
      have hcast : ((2 * n - m - 1 : ℕ) : ℝ) =
          ((m - 1 : ℕ) : ℝ) + 2 * ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn1f : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hch_final' : (((2 * n - m - 2).choose r : ℕ) : ℝ) =
        ((2 * n - m - 2).factorial : ℝ) / ((r.factorial : ℝ) * ((n - 1).factorial : ℝ)) := by
      rw [← hch_final]; field_simp [hrf, hn1f]
    rw [hch_final', hfac_nm, hlin_num]
    field_simp [hm1_ne, hrf, hn1f, hr1_ne]
    ring

/-- Closed form of the partial exponential Bell polynomials `B_{n,m}` for
`g(\varepsilon) = r \sqrt{1 + \varepsilon}`: for all `1 ≤ m ≤ n`,
`B_{n,m}(g'(0), \dots, g^{(n-m+1)}(0)) = \mathcal{B}_{nm} r^m`. -/
theorem sqrtBellPoly_eq_bellSqrtCoeff_mul_pow (r : ℝ) {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    sqrtBellPoly r n m = bellSqrtCoeff n m * r ^ m := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · rw [sqrtBellPoly_recurrence r n 1 le_rfl hmn]
      have hterm : ∀ i ∈ Finset.Icc 1 (n - 1 + 1),
          ((n - 1).choose (i - 1) : ℝ) * sqrtDerivAtZero r i * sqrtBellPoly r (n - i) 0 =
            if i = n then sqrtDerivAtZero r n else 0 := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        split_ifs with hin
        · subst hin
          simp
        · rw [sqrtBellPoly_zero_right r (n - i) (by omega), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 (n - 1 + 1)) n]
      have hmem : n ∈ Finset.Icc 1 (n - 1 + 1) := Finset.mem_Icc.mpr ⟨hmn, by omega⟩
      simp only [hmem, ↓reduceIte]
      rw [sqrtDerivAtZero_def, bellSqrtCoeff_def]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, le_rfl, hmn, and_self, ↓reduceIte, pow_one,
        show 2 * n - 1 - 1 = 2 * n - 2 by omega,
        show 1 - 1 = 0 by omega, Nat.choose_zero_right, Nat.cast_one, mul_one]
    · rw [sqrtBellPoly_recurrence r n m hm1 hmn]
      have hih_sum :
          ∑ i ∈ Finset.Icc 1 (n - m + 1),
            ((n - 1).choose (i - 1) : ℝ) * sqrtDerivAtZero r i * sqrtBellPoly r (n - i) (m - 1) =
          ∑ i ∈ Finset.Icc 1 (n - m + 1),
            ((n - 1).choose (i - 1) : ℝ) * sqrtDerivAtZero r i *
              (bellSqrtCoeff (n - i) (m - 1) * r ^ (m - 1)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [ih (n - i) (by omega) (by omega) (by omega)]
      rw [hih_sum, bellSqrtCoeff_eq_factorial hm1 hmn]
      have hcoeff_rewrite :
          ∑ i ∈ Finset.Icc 1 (n - m + 1),
            ((n - 1).choose (i - 1) : ℝ) * sqrtDerivAtZero r i *
              (bellSqrtCoeff (n - i) (m - 1) * r ^ (m - 1)) =
          (r ^ m * (-1 : ℝ) ^ (n + m) /
            ((2 : ℝ) ^ (2 * n - m + 1) * ((m - 2).factorial : ℝ))) *
          ∑ i ∈ Finset.Icc 1 (n - m + 1),
            ((n - 1).choose (i - 1) : ℝ) * (2 : ℝ) ^ i *
              ((oddDoubleFactorial (i - 1) : ℝ) * ((2 * (n - i) - m).factorial : ℝ) /
                ((n + 1 - i - m).factorial : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [sqrtDerivAtZero_def]
        have hi0 : i ≠ 0 := by omega
        simp only [hi0, ↓reduceIte]
        rw [bellSqrtCoeff_eq_factorial (by omega) (by omega)]
        have hsub1 : 2 * (n - i) - (m - 1) - 1 = 2 * (n - i) - m := by
          rw [Nat.mul_sub]; omega
        have hsub2 : m - 1 - 1 = m - 2 := by omega
        have hsub3 : n - i - (m - 1) = n + 1 - i - m := by omega
        rw [hsub1, hsub2, hsub3]
        have hr : r * r ^ (m - 1) = r ^ m := by
          calc
            r * r ^ (m - 1) = r ^ ((m - 1) + 1) := (pow_succ' r (m - 1)).symm
            _ = r ^ m := by congr 1; omega
        have hsign : (-1 : ℝ) ^ (i + 1) * (-1 : ℝ) ^ (n - i + (m - 1)) = (-1 : ℝ) ^ (n + m) := by
          rw [← pow_add]
          have heq : i + 1 + (n - i + (m - 1)) = n + m := by omega
          rw [heq]
        have hpow2 : (2 : ℝ) ^ (2 * n - m + 1) =
            (2 : ℝ) ^ i * ((2 : ℝ) ^ (2 * (n - i) - (m - 1)) * (2 : ℝ) ^ i) := by
          rw [← pow_add, ← pow_add]
          congr 1
          rw [Nat.mul_sub]
          omega
        have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
        have h2a : (2 : ℝ) ^ (2 * (n - i) - (m - 1)) ≠ 0 := by positivity
        have h2b : (2 : ℝ) ^ (2 * n - m + 1) ≠ 0 := by positivity
        have hm2f : ((m - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnmf : ((n + 1 - i - m).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h2i, h2a, h2b, hm2f, hnmf]
        calc
          ((n - 1).choose (i - 1) : ℝ) * (-1 : ℝ) ^ (i + 1) * (oddDoubleFactorial (i - 1) : ℝ) *
              r * (-1 : ℝ) ^ (n - i + (m - 1)) * r ^ (m - 1) * (2 : ℝ) ^ (2 * n - m + 1)
            = ((n - 1).choose (i - 1) : ℝ) * (oddDoubleFactorial (i - 1) : ℝ) *
                ((-1 : ℝ) ^ (i + 1) * (-1 : ℝ) ^ (n - i + (m - 1))) *
                (r * r ^ (m - 1)) * (2 : ℝ) ^ (2 * n - m + 1) := by ring
          _ = ((n - 1).choose (i - 1) : ℝ) * (oddDoubleFactorial (i - 1) : ℝ) *
                (-1 : ℝ) ^ (n + m) * r ^ m *
                ((2 : ℝ) ^ i * ((2 : ℝ) ^ (2 * (n - i) - (m - 1)) * (2 : ℝ) ^ i)) := by
              rw [hsign, hr, hpow2]
          _ = ((n - 1).choose (i - 1) : ℝ) * (oddDoubleFactorial (i - 1) : ℝ) *
                ((2 : ℝ) ^ i) ^ 2 * (2 : ℝ) ^ (2 * (n - i) - (m - 1)) * r ^ m *
                (-1 : ℝ) ^ (n + m) := by ring
      rw [hcoeff_rewrite]
      have hsplit1 :
          ∑ i ∈ Finset.Icc 1 (n - m + 1),
            ((n - 1).choose (i - 1) : ℝ) * (2 : ℝ) ^ i *
              ((oddDoubleFactorial (i - 1) : ℝ) * ((2 * (n - i) - m).factorial : ℝ) /
                ((n + 1 - i - m).factorial : ℝ)) =
          2 * ((2 * n - m - 2).factorial : ℝ) / ((n - m).factorial : ℝ) +
          ∑ j ∈ Finset.range (n - m),
            ((n - 1).choose (j + 1) : ℝ) * (2 : ℝ) ^ (j + 2) *
              ((oddDoubleFactorial (j + 1) : ℝ) * ((2 * (n - (j + 2)) - m).factorial : ℝ) /
                ((n + 1 - (j + 2) - m).factorial : ℝ)) := by
        rw [sum_Icc_one_succ,
          show 2 * (n - 1) - m = 2 * n - m - 2 by omega,
          show n + 1 - 1 - m = n - m by omega]
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_one, one_mul,
          oddDoubleFactorial_zero]
        congr 1
        ring
      rw [hsplit1, paper_bell_combinatorial_sum hm2 hmn]
      have hfac_m : ((m - 1).factorial : ℝ) = ((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := by
        have h1 : ((m - 2 + 1).factorial : ℝ) =
            ((m - 2 + 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hcast : ((m - 2 + 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show m - 2 + 1 = m - 1 by omega)
        calc
          ((m - 1).factorial : ℝ) = ((m - 2 + 1).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = ((m - 2 + 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := h1
          _ = ((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := by rw [hcast]
      have hfac_top : ((2 * n - m - 1).factorial : ℝ) =
          ((2 * n - m - 1 : ℕ) : ℝ) * ((2 * n - m - 2).factorial : ℝ) := by
        have h1 : ((2 * n - m - 2 + 1).factorial : ℝ) =
            ((2 * n - m - 2 + 1 : ℕ) : ℝ) * ((2 * n - m - 2).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hcast : ((2 * n - m - 2 + 1 : ℕ) : ℝ) = ((2 * n - m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * n - m - 2 + 1 = 2 * n - m - 1 by omega)
        calc
          ((2 * n - m - 1).factorial : ℝ) = ((2 * n - m - 2 + 1).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = ((2 * n - m - 2 + 1 : ℕ) : ℝ) * ((2 * n - m - 2).factorial : ℝ) := h1
          _ = ((2 * n - m - 1 : ℕ) : ℝ) * ((2 * n - m - 2).factorial : ℝ) := by rw [hcast]
      have hpow : (2 : ℝ) ^ (2 * n - m + 1) = (2 : ℝ) ^ (2 * n - m) * 2 := by
        rw [pow_succ]
      have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by omega)
      have hm2f : ((m - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnmf : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (2 : ℝ) ^ (2 * n - m) ≠ 0 := by positivity
      rw [hfac_m, hfac_top, hpow]
      field_simp [hm1_ne, hm2f, hnmf, h2]
      ring

end BellClosedForm

section IteratedDerivativeComposition

private lemma iteratedDeriv_comp_mul_sqrt_one_add_on_Ioi {K : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n K {y | y ≠ 0}) :
    Set.EqOn (iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))))
      (fun x : ℝ ↦
        ∑ m ∈ Finset.Icc 1 n,
          bellSqrtCoeff n m * iteratedDeriv m K (r * Real.sqrt (1 + x)) *
            r ^ m * (1 + x) ^ ((m : ℝ) / 2 - (n : ℝ)))
      (Set.Ioi (-1 : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx
    simp only [Set.mem_Ioi] at hx
    rw [iteratedDeriv_one]
    have hx_pos : 0 < 1 + x := by linarith
    have hsqrt_pos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr hx_pos
    have harg_ne : r * Real.sqrt (1 + x) ≠ 0 := mul_ne_zero hr hsqrt_pos.ne'
    have hKd : HasDerivAt K (iteratedDeriv 1 K (r * Real.sqrt (1 + x)))
        (r * Real.sqrt (1 + x)) := by
      rw [iteratedDeriv_one]
      exact ((hK.differentiableOn one_ne_zero).differentiableAt
        (IsOpen.mem_nhds isOpen_ne harg_ne)).hasDerivAt
    have hgd : HasDerivAt (fun ε : ℝ ↦ r * Real.sqrt (1 + ε))
        ((1 / 2 : ℝ) * r * (1 + x) ^ (-(1 / 2 : ℝ))) x := by
      have hfun : (fun ε : ℝ ↦ r * Real.sqrt (1 + ε)) =
          (fun ε : ℝ ↦ r * (1 + ε) ^ (1 / 2 : ℝ)) := by
        ext ε; rw [Real.sqrt_eq_rpow]
      rw [hfun]
      have hd := hasDerivAt_mul_rpow_one_add r (1 / 2 : ℝ) hx
      rw [show r * (1 / 2 : ℝ) * (1 + x) ^ ((1 / 2 : ℝ) - 1) =
          (1 / 2 : ℝ) * r * (1 + x) ^ (-(1 / 2 : ℝ)) by ring_nf] at hd
      exact hd
    have hc : HasDerivAt (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε)))
        (iteratedDeriv 1 K (r * Real.sqrt (1 + x)) *
          ((1 / 2 : ℝ) * r * (1 + x) ^ (-(1 / 2 : ℝ)))) x :=
      hKd.comp x hgd
    rw [hc.deriv]
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one]
    rw [bellSqrtCoeff_one_one]
    ring_nf
  | succ k hk ih =>
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx_pos : 0 < 1 + x := by linarith
    have hsqrt_pos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr hx_pos
    have harg_ne : r * Real.sqrt (1 + x) ≠ 0 := mul_ne_zero hr hsqrt_pos.ne'
    rw [iteratedDeriv_succ]
    have hK_le : ContDiffOn ℝ k K {y | y ≠ 0} := hK.of_le (by exact_mod_cast Nat.le_succ k)
    have heq :
        deriv (iteratedDeriv k (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε)))) x =
        deriv (fun t : ℝ ↦
          ∑ m ∈ Finset.Icc 1 k,
            bellSqrtCoeff k m * iteratedDeriv m K (r * Real.sqrt (1 + t)) *
              r ^ m * (1 + t) ^ ((m : ℝ) / 2 - (k : ℝ))) x :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (ih hK_le))
    rw [heq]
    have hterm_deriv : ∀ m ∈ Finset.Icc 1 k,
        HasDerivAt
          (fun t : ℝ ↦
            bellSqrtCoeff k m * iteratedDeriv m K (r * Real.sqrt (1 + t)) *
              r ^ m * (1 + t) ^ ((m : ℝ) / 2 - (k : ℝ)))
          ((1 / 2 : ℝ) * bellSqrtCoeff k m * iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
            r ^ (m + 1) * (1 + x) ^ (((m + 1 : ℕ) : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) +
           (((m : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k m) *
            iteratedDeriv m K (r * Real.sqrt (1 + x)) *
            r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))) x := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hKm_diff_within :
          DifferentiableWithinAt ℝ (iteratedDerivWithin m K {y | y ≠ 0}) {y | y ≠ 0}
            (r * Real.sqrt (1 + x)) :=
        (hK.differentiableOn_iteratedDerivWithin (m := m)
          (by exact_mod_cast (show m < k + 1 by omega))
          isOpen_ne.uniqueDiffOn) _ harg_ne
      have hKm_diff : DifferentiableAt ℝ (iteratedDeriv m K) (r * Real.sqrt (1 + x)) := by
        have heq_m : Set.EqOn (iteratedDerivWithin m K {y | y ≠ 0}) (iteratedDeriv m K)
            {y | y ≠ 0} :=
          iteratedDerivWithin_of_isOpen isOpen_ne
        have hdw : DifferentiableWithinAt ℝ (iteratedDeriv m K) {y | y ≠ 0}
            (r * Real.sqrt (1 + x)) :=
          hKm_diff_within.congr (fun y hy ↦ (heq_m hy).symm) (heq_m harg_ne).symm
        exact hdw.differentiableAt (isOpen_ne.mem_nhds harg_ne)
      have hKm_d : HasDerivAt (iteratedDeriv m K)
          (iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x))) (r * Real.sqrt (1 + x)) := by
        rw [iteratedDeriv_succ]
        exact hKm_diff.hasDerivAt
      have hgd : HasDerivAt (fun t : ℝ ↦ r * Real.sqrt (1 + t))
          ((1 / 2 : ℝ) * r * (1 + x) ^ (-(1 / 2 : ℝ))) x := by
        have hfun : (fun ε : ℝ ↦ r * Real.sqrt (1 + ε)) =
            (fun ε : ℝ ↦ r * (1 + ε) ^ (1 / 2 : ℝ)) := by
          ext ε; rw [Real.sqrt_eq_rpow]
        rw [hfun]
        have hd := hasDerivAt_mul_rpow_one_add r (1 / 2 : ℝ) hx
        rw [show r * (1 / 2 : ℝ) * (1 + x) ^ ((1 / 2 : ℝ) - 1) =
            (1 / 2 : ℝ) * r * (1 + x) ^ (-(1 / 2 : ℝ)) by ring_nf] at hd
        exact hd
      have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv m K (r * Real.sqrt (1 + t)))
          (iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
            ((1 / 2 : ℝ) * r * (1 + x) ^ (-(1 / 2 : ℝ)))) x := by
        simpa [Function.comp_def] using hKm_d.comp x hgd
      have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ ((m : ℝ) / 2 - (k : ℝ)))
          (((m : ℝ) / 2 - (k : ℝ)) * (1 + x) ^ (((m : ℝ) / 2 - (k : ℝ)) - 1)) x := by
        simpa using hasDerivAt_mul_rpow_one_add 1 ((m : ℝ) / 2 - (k : ℝ)) hx
      have hprod := (hcomp.const_mul (bellSqrtCoeff k m * r ^ m)).mul hpow
      have hfun_eq :
          (fun t : ℝ ↦
            bellSqrtCoeff k m * iteratedDeriv m K (r * Real.sqrt (1 + t)) *
              r ^ m * (1 + t) ^ ((m : ℝ) / 2 - (k : ℝ))) =
          ((fun y : ℝ ↦ bellSqrtCoeff k m * r ^ m * iteratedDeriv m K (r * Real.sqrt (1 + y))) *
            fun t : ℝ ↦ (1 + t) ^ ((m : ℝ) / 2 - (k : ℝ))) := by
        ext t; dsimp; ring
      rw [hfun_eq]
      have hp1 : (1 + x) ^ (-(1 / 2 : ℝ)) * (1 + x) ^ ((m : ℝ) / 2 - (k : ℝ)) =
          (1 + x) ^ (((m + 1 : ℕ) : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        push_cast
        ring
      have hp2 : (1 + x) ^ (((m : ℝ) / 2 - (k : ℝ)) - 1) =
          (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) := by
        congr 1
        push_cast
        ring
      have hval_eq :
          bellSqrtCoeff k m * r ^ m *
              (iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
                ((1 / 2 : ℝ) * r * (1 + x) ^ (-(1 / 2 : ℝ)))) *
              (1 + x) ^ ((m : ℝ) / 2 - (k : ℝ)) +
            bellSqrtCoeff k m * r ^ m * iteratedDeriv m K (r * Real.sqrt (1 + x)) *
              (((m : ℝ) / 2 - (k : ℝ)) * (1 + x) ^ (((m : ℝ) / 2 - (k : ℝ)) - 1)) =
          (1 / 2 : ℝ) * bellSqrtCoeff k m * iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
              r ^ (m + 1) * (1 + x) ^ (((m + 1 : ℕ) : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) +
            (((m : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k m) *
              iteratedDeriv m K (r * Real.sqrt (1 + x)) *
              r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) := by
        rw [hp2, pow_succ]
        calc
          bellSqrtCoeff k m * r ^ m *
              (iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
                ((1 / 2 : ℝ) * r * (1 + x) ^ (-(1 / 2 : ℝ)))) *
              (1 + x) ^ ((m : ℝ) / 2 - (k : ℝ)) +
            bellSqrtCoeff k m * r ^ m * iteratedDeriv m K (r * Real.sqrt (1 + x)) *
              (((m : ℝ) / 2 - (k : ℝ)) * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)))
            = (1 / 2 : ℝ) * bellSqrtCoeff k m * iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
                (r ^ m * r) *
                ((1 + x) ^ (-(1 / 2 : ℝ)) * (1 + x) ^ ((m : ℝ) / 2 - (k : ℝ))) +
              (((m : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k m) *
                iteratedDeriv m K (r * Real.sqrt (1 + x)) *
                r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) := by ring
          _ = (1 / 2 : ℝ) * bellSqrtCoeff k m * iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
                (r ^ m * r) * (1 + x) ^ (((m + 1 : ℕ) : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) +
              (((m : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k m) *
                iteratedDeriv m K (r * Real.sqrt (1 + x)) *
                r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) := by rw [hp1]
      rw [← hval_eq]
      exact hprod
    have hsum_deriv :
        deriv (fun t : ℝ ↦
          ∑ m ∈ Finset.Icc 1 k,
            bellSqrtCoeff k m * iteratedDeriv m K (r * Real.sqrt (1 + t)) *
              r ^ m * (1 + t) ^ ((m : ℝ) / 2 - (k : ℝ))) x =
        ∑ m ∈ Finset.Icc 1 k,
          ((1 / 2 : ℝ) * bellSqrtCoeff k m * iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
            r ^ (m + 1) * (1 + x) ^ (((m + 1 : ℕ) : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) +
           (((m : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k m) *
            iteratedDeriv m K (r * Real.sqrt (1 + x)) *
            r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))) := by
      have h := (HasDerivAt.sum hterm_deriv).deriv
      convert h using 2
      ext t
      simp
    rw [hsum_deriv, Finset.sum_add_distrib]
    set f : ℕ → ℝ := fun m ↦
      iteratedDeriv m K (r * Real.sqrt (1 + x)) *
        r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))
    have hsum1 :
        (∑ m ∈ Finset.Icc 1 k,
          (1 / 2 : ℝ) * bellSqrtCoeff k m * iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
            r ^ (m + 1) * (1 + x) ^ (((m + 1 : ℕ) : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))) =
        (∑ j ∈ Finset.range (k - 1), (1 / 2 : ℝ) * bellSqrtCoeff k (j + 1) * f (j + 2)) +
          (1 / 2 : ℝ) * bellSqrtCoeff k k * f (k + 1) := by
      have hrewrite :
          (∑ m ∈ Finset.Icc 1 k,
            (1 / 2 : ℝ) * bellSqrtCoeff k m * iteratedDeriv (m + 1) K (r * Real.sqrt (1 + x)) *
              r ^ (m + 1) * (1 + x) ^ (((m + 1 : ℕ) : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Icc 1 k, (1 / 2 : ℝ) * bellSqrtCoeff k m * f (m + 1) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [f]
        ring
      rw [hrewrite, show Finset.Icc 1 k = Finset.Icc 1 ((k - 1) + 1) by
        rw [Nat.sub_add_cancel hk], sum_Icc_one_succ]
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp
      · have hsplit :
            (∑ j ∈ Finset.range (k - 1), (1 / 2 : ℝ) * bellSqrtCoeff k (j + 2) * f (j + 3)) =
            (∑ j ∈ Finset.range (k - 2), (1 / 2 : ℝ) * bellSqrtCoeff k (j + 2) * f (j + 3)) +
              (1 / 2 : ℝ) * bellSqrtCoeff k k * f (k + 1) := by
          rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ,
            show k - 2 + 2 = k by omega, show k - 2 + 3 = k + 1 by omega]
        have hhead :
            (1 / 2 : ℝ) * bellSqrtCoeff k 1 * f 2 +
              ∑ j ∈ Finset.range (k - 2), (1 / 2 : ℝ) * bellSqrtCoeff k (j + 2) * f (j + 3) =
            ∑ j ∈ Finset.range (k - 1), (1 / 2 : ℝ) * bellSqrtCoeff k (j + 1) * f (j + 2) := by
          conv_rhs => rw [show k - 1 = (k - 2) + 1 by omega]
          rw [Finset.sum_range_succ', add_comm]
        rw [hsplit, ← add_assoc, hhead]
    have hsum2 :
        (∑ m ∈ Finset.Icc 1 k,
          (((m : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k m) *
            iteratedDeriv m K (r * Real.sqrt (1 + x)) *
            r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))) =
        (((1 : ℕ) : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k 1 * f 1 +
          ∑ j ∈ Finset.range (k - 1),
            ((((j + 2 : ℕ) : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k (j + 2)) * f (j + 2) := by
      rw [show Finset.Icc 1 k = Finset.Icc 1 ((k - 1) + 1) by rw [Nat.sub_add_cancel hk],
        sum_Icc_one_succ]
      congr 1
      · dsimp only [f]; ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]; ring
    have hsum_rhs :
        (∑ m ∈ Finset.Icc 1 (k + 1),
          bellSqrtCoeff (k + 1) m * iteratedDeriv m K (r * Real.sqrt (1 + x)) *
            r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))) =
        bellSqrtCoeff (k + 1) 1 * f 1 +
          (∑ j ∈ Finset.range (k - 1), bellSqrtCoeff (k + 1) (j + 2) * f (j + 2)) +
          bellSqrtCoeff (k + 1) (k + 1) * f (k + 1) := by
      have hrew :
          (∑ m ∈ Finset.Icc 1 (k + 1),
            bellSqrtCoeff (k + 1) m * iteratedDeriv m K (r * Real.sqrt (1 + x)) *
              r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Icc 1 (k + 1), bellSqrtCoeff (k + 1) m * f m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [f]
        ring
      rw [hrew, sum_Icc_one_succ]
      have htail :
          (∑ j ∈ Finset.range k, bellSqrtCoeff (k + 1) (j + 2) * f (j + 2)) =
          (∑ j ∈ Finset.range (k - 1), bellSqrtCoeff (k + 1) (j + 2) * f (j + 2)) +
            bellSqrtCoeff (k + 1) (k + 1) * f (k + 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Finset.sum_range_succ, show (k - 1) + 2 = k + 1 by omega]
      rw [htail, add_assoc]
    have hb1 : bellSqrtCoeff (k + 1) 1 = (((1 : ℕ) : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k 1 := by
      rw [bellSqrtCoeff_step hk le_rfl (by omega), bellSqrtCoeff_of_not (by omega)]
      simp
    have hbk : bellSqrtCoeff (k + 1) (k + 1) = (1 / 2 : ℝ) * bellSqrtCoeff k k := by
      rw [bellSqrtCoeff_step hk (by omega) le_rfl, Nat.add_sub_cancel,
        bellSqrtCoeff_of_not (not_and.mpr fun _ ↦ Nat.not_succ_le_self k)]
      ring_nf
    have hbmid :
        ∑ j ∈ Finset.range (k - 1), bellSqrtCoeff (k + 1) (j + 2) * f (j + 2) =
        (∑ j ∈ Finset.range (k - 1), (1 / 2 : ℝ) * bellSqrtCoeff k (j + 1) * f (j + 2)) +
        ∑ j ∈ Finset.range (k - 1),
          ((((j + 2 : ℕ) : ℝ) / 2 - (k : ℝ)) * bellSqrtCoeff k (j + 2)) * f (j + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      rw [bellSqrtCoeff_step hk (by omega) (by omega), show j + 2 - 1 = j + 1 by omega]
      ring
    change _ = ∑ m ∈ Finset.Icc 1 (k + 1),
      bellSqrtCoeff (k + 1) m * iteratedDeriv m K (r * Real.sqrt (1 + x)) *
        r ^ m * (1 + x) ^ ((m : ℝ) / 2 - ((k + 1 : ℕ) : ℝ))
    rw [hsum1, hsum2, hsum_rhs, hb1, hbk, hbmid]
    ring

/-- Iterated derivative expansion at `\varepsilon = 0`: for `n ≥ 1`, `r ≠ 0`, and `K` `n`-times
continuously differentiable away from the origin,
`\frac{\partial^n}{\partial \varepsilon^n}(K(r\sqrt{1+\varepsilon}))|_{\varepsilon=0}
= \sum_{m=1}^n \mathcal{B}_{nm} K^{(m)}(r) r^m`. -/
theorem iteratedDeriv_comp_mul_sqrt_one_add_zero {K : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n K {y | y ≠ 0}) :
    iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 =
      ∑ m ∈ Finset.Icc 1 n, bellSqrtCoeff n m * iteratedDeriv m K r * r ^ m := by
  have h := iteratedDeriv_comp_mul_sqrt_one_add_on_Ioi hr hn hK
    (show (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) by norm_num)
  simpa using h

/-- Riordan's Faà di Bruno expansion of `\partial_\varepsilon^n(K(r\sqrt{1+\varepsilon}))|_0`
in terms of the partial exponential Bell polynomials `sqrtBellPoly r n m`. -/
theorem iteratedDeriv_comp_mul_sqrt_one_add_zero_eq_sum_sqrtBellPoly {K : ℝ → ℝ} {r : ℝ}
    (hr : r ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n K {y | y ≠ 0}) :
    iteratedDeriv n (fun ε : ℝ ↦ K (r * Real.sqrt (1 + ε))) 0 =
      ∑ m ∈ Finset.Icc 1 n, iteratedDeriv m K r * sqrtBellPoly r n m := by
  rw [iteratedDeriv_comp_mul_sqrt_one_add_zero hr hn hK]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [sqrtBellPoly_eq_bellSqrtCoeff_mul_pow r hm.1 hm.2]
  ring

end IteratedDerivativeComposition

end Papers.arxiv_2106_04487

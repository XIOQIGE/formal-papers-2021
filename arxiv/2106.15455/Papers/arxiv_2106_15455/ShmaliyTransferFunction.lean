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

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2106_15455.ShmaliyPolynomials

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Papers.arxiv_2106_15455.HahnOrthogonality

/-!
# Transfer Function of the Unbiased FIR Shmaliy Polynomial Filter

This module formalizes Section 3 of Enno Diekema, *"The orthogonal Shmaliy polynomials are Hahn
polynomials"* (`arXiv:2106.15455v1`, `Ufir.tex`, lines 214–345),
deriving the closed-form $z$-transform transfer function $H_m(z, N)$ of the discrete Shmaliy
polynomials $h_m(n, N)$ in terms of terminating ${}_2F_1$ hypergeometric polynomials, classical
Jacobi polynomials $P_m^{(\alpha, \beta)}(1 - 2z)$, and the complex frequency specialization
$z = e^{j \omega T}$.

## Main declarations

* `Papers.«arxiv-2106.15455».shmaliyTransferFn`,
  `Papers.«arxiv-2106.15455».shmaliyHyperTransferFn`,
  `Papers.«arxiv-2106.15455».shmaliyHankel_det_ne_zero_complex`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_shmaliyHyperTransferFn`.
* `Papers.«arxiv-2106.15455».sum_ascPochhammer_div_factorial_zpow_neg`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_sum_inner`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_sum_terminating2F1`.
* `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_two_terminating2F1`,
  `Papers.«arxiv-2106.15455».shmaliyHyperTransferFn_eq_two_terminating2F1`.
* `Papers.«arxiv-2106.15455».shmaliyTransferFn_pfaff`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_pfaff_reversal`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_pfaff_reversal_complex`.
* `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_jacobiPoly`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_jacobiPoly_complex`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_exp_freq`.

## Source correspondence

Source file: `Ufir.tex` (`arXiv:2106.15455v1`, Section 3):
* Equation `\label{2.2}` (line 217): `Papers.«arxiv-2106.15455».shmaliyHyper22_eq_sum`.
* Line 225: `Papers.«arxiv-2106.15455».shmaliyTransferFn`,
  `Papers.«arxiv-2106.15455».shmaliyHyperTransferFn`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_shmaliyHyperTransferFn`.
* Lines 230–236: `Papers.«arxiv-2106.15455».sum_ascPochhammer_div_factorial_zpow_neg`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_sum_terminating2F1`.
* Line 302: `Papers.«arxiv-2106.15455».sum_shmaliy_first_summation`.
* Line 306: `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_two_terminating2F1`.
* Lines 311–325: `Papers.«arxiv-2106.15455».shmaliyTransferFn_pfaff`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_pfaff_reversal`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_pfaff_reversal_complex`.
* Lines 329–336: `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_jacobiPoly`,
  `Papers.«arxiv-2106.15455».shmaliyTransferFn_eq_jacobiPoly_complex`.
* Line 341: `Papers.«arxiv-2106.15455».shmaliyTransferFn_exp_freq`.

## Formalization notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2106_15455

open Finset Polynomial Hypergeometric
open scoped Nat

section Definition

variable {K : Type*} [Field K]

/-- The $z$-transform transfer function $H_m(z, N) = \sum_{n=0}^{N-1} h_m(n, N)\, z^{-n}$ of the
unbiased FIR Shmaliy filter (Section 3, line 225), defined using the Hankel-determinant Shmaliy
polynomial `shmaliyPoly`. -/
@[expose] noncomputable def shmaliyTransferFn (m N : ℕ) (z : K) : K :=
  ∑ n ∈ range N, shmaliyPoly m (n : K) N * z ^ (-(n : ℤ))

/-- Definitional expansion of `shmaliyTransferFn`. -/
theorem shmaliyTransferFn_def (m N : ℕ) (z : K) :
    shmaliyTransferFn m N z = ∑ n ∈ range N, shmaliyPoly m (n : K) N * z ^ (-(n : ℤ)) := rfl

/-- The $z$-transform transfer function $H_m(z, N)$ evaluated via the hypergeometric
representation `(2.2)` `shmaliyHyper22` (Section 3, lines 217–225). -/
@[expose] noncomputable def shmaliyHyperTransferFn (m N : ℕ) (z : K) : K :=
  ∑ n ∈ range N, shmaliyHyper22 m (n : K) (N : K) * z ^ (-(n : ℤ))

/-- Definitional expansion of `shmaliyHyperTransferFn`. -/
theorem shmaliyHyperTransferFn_def (m N : ℕ) (z : K) :
    shmaliyHyperTransferFn m N z =
      ∑ n ∈ range N, shmaliyHyper22 m (n : K) (N : K) * z ^ (-(n : ℤ)) := rfl

/-- Explicit finite-sum expansion of `shmaliyHyper22` (Section 3, line 221). -/
theorem shmaliyHyper22_eq_sum (m : ℕ) (n N : K) :
    shmaliyHyper22 m n N =
      ((m + 1 : K) ^ 2 / N) *
        ∑ k ∈ range (m + 1),
          ((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval (n + 1) *
            (ascPochhammer K k).eval ((m : K) + 2)) /
          ((k.factorial : K) * (ascPochhammer K k).eval 2 *
            (ascPochhammer K k).eval (N + 1)) := by
  rw [shmaliyHyper22_def, terminating3F2One_eq_sum]

/-- Over `ℂ`, the Hankel matrix $H_m(N)$ is nonsingular whenever $m + 1 \le N$. -/
theorem shmaliyHankel_det_ne_zero_complex (m N : ℕ) (hmN : m + 1 ≤ N) :
    (shmaliyHankel (K := ℂ) m N).det ≠ 0 := by
  have hmap : shmaliyHankel (K := ℂ) m N =
      (shmaliyHankel (K := ℝ) m N).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [shmaliyHankel_def, shmaliyPowerSum_def]
  have hdet_map : ((shmaliyHankel (K := ℝ) m N).map (algebraMap ℝ ℂ)).det =
      algebraMap ℝ ℂ (shmaliyHankel (K := ℝ) m N).det := by
    simp [Matrix.det_apply]
  rw [hmap, hdet_map]
  exact fun h ↦ shmaliyHankel_det_ne_zero m N hmN
    ((algebraMap ℝ ℂ).injective (h.trans (map_zero _).symm))

/-- Equivalence of the Hankel-defined transfer function `shmaliyTransferFn` and the
hypergeometric transfer function `shmaliyHyperTransferFn` for all $m + 1 \le N$ when
$|H_m(N)| \ne 0$. -/
theorem shmaliyTransferFn_eq_shmaliyHyperTransferFn [CharZero K]
    (m N : ℕ) (hmN : m + 1 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (z : K) :
    shmaliyTransferFn m N z = shmaliyHyperTransferFn m N z := by
  simp only [shmaliyTransferFn_def, shmaliyHyperTransferFn_def]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [shmaliyPoly_eq_shmaliyHyper22 m N hmN hdet]

/-- Over `ℝ`, `shmaliyTransferFn` and `shmaliyHyperTransferFn` coincide for all $m + 1 \le N$. -/
theorem shmaliyTransferFn_real_eq_shmaliyHyperTransferFn (m N : ℕ) (hmN : m + 1 ≤ N)
    (z : ℝ) :
    shmaliyTransferFn m N z = shmaliyHyperTransferFn m N z :=
  shmaliyTransferFn_eq_shmaliyHyperTransferFn m N hmN
    (shmaliyHankel_det_ne_zero m N hmN) z

/-- Over `ℂ`, `shmaliyTransferFn` and `shmaliyHyperTransferFn` coincide for all $m + 1 \le N$. -/
theorem shmaliyTransferFn_complex_eq_shmaliyHyperTransferFn (m N : ℕ) (hmN : m + 1 ≤ N)
    (z : ℂ) :
    shmaliyTransferFn m N z = shmaliyHyperTransferFn m N z :=
  shmaliyTransferFn_eq_shmaliyHyperTransferFn m N hmN
    (shmaliyHankel_det_ne_zero_complex m N hmN) z

end Definition

section Helpers

private lemma ascPochhammer_eval_one_eq_factorial {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval 1 = (k.factorial : R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma ascPochhammer_eval_two_eq_factorial {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval 2 = ((k + 1).factorial : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1), Nat.cast_mul]; push_cast; ring

private lemma ascPochhammer_eval_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    (m k : ℕ) (hm : 1 ≤ m) : (ascPochhammer K k).eval (m : K) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨i, _, hi⟩
  exact Nat.cast_ne_zero.mpr (by omega)
    (by push_cast; linear_combination hi : ((m + i : ℕ) : K) = 0)

private lemma ascPochhammer_eval_natCast_succ_ne_zero {K : Type*} [Field K] [CharZero K]
    (m k : ℕ) : (ascPochhammer K k).eval ((m : K) + 1) ≠ 0 := by
  have h := ascPochhammer_eval_natCast_ne_zero (K := K) (m + 1) k (by omega)
  push_cast at h; exact h

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) =
      (-1 : R) ^ k * (n.choose k : R) * (k.factorial : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; ring

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma sum_range_triangle_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1), F j k =
      ∑ j ∈ range (n + 1), ∑ r ∈ range (n - j + 1), F j (j + r) := by
  have h1 : ∀ k ∈ range (n + 1),
      ∑ j ∈ range (k + 1), F j k = ∑ j ∈ range (n + 1), if j ≤ k then F j k else 0 := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_filter]; congr 1; ext j; simp only [mem_filter, mem_range]; omega
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← sum_filter]
  refine sum_bij (fun k _ ↦ k - j) (fun k hk ↦ by simp only [mem_filter, mem_range] at hk ⊢; omega)
    (fun _ hk₁ _ hk₂ h ↦ by simp only [mem_filter, mem_range] at hk₁ hk₂; omega)
    (fun r hr ↦ ⟨j + r, by simp only [mem_filter, mem_range] at hr ⊢; omega, by omega⟩)
    (fun k hk ↦ by simp only [mem_filter, mem_range] at hk; congr 1; omega)

private lemma sum_range_sub_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    ∑ j ∈ range (n + 1), ∑ s ∈ range (n - j + 1), F j s =
      ∑ s ∈ range (n + 1), ∑ j ∈ range (n - s + 1), F j s := by
  have hL : ∀ j ∈ range (n + 1),
      ∑ s ∈ range (n - j + 1), F j s = ∑ s ∈ range (n + 1), if j + s ≤ n then F j s else 0 :=
    fun j hj ↦ by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [← sum_filter]; congr 1; ext s; simp only [mem_filter, mem_range]; omega
  have hR : ∀ s ∈ range (n + 1),
      ∑ j ∈ range (n - s + 1), F j s = ∑ j ∈ range (n + 1), if j + s ≤ n then F j s else 0 :=
    fun s hs ↦ by
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hs)
      rw [← sum_filter]; congr 1; ext j; simp only [mem_filter, mem_range]; omega
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm]

private lemma pochhammer_symm_ratio {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    (ascPochhammer K k).eval ((n : K) + 1) / (ascPochhammer K k).eval 1 =
      (ascPochhammer K n).eval ((k : K) + 1) / (ascPochhammer K n).eval 1 := by
  have h1 : (ascPochhammer K (n + k)).eval (1 : K) =
      (ascPochhammer K n).eval 1 * (ascPochhammer K k).eval ((n : K) + 1) := by
    simpa [add_comm] using ascPochhammer_eval_add n k (1 : K)
  have h2 : (ascPochhammer K (n + k)).eval (1 : K) =
      (ascPochhammer K k).eval 1 * (ascPochhammer K n).eval ((k : K) + 1) := by
    rw [Nat.add_comm]; simpa [add_comm] using ascPochhammer_eval_add k n (1 : K)
  have hfn : (ascPochhammer K n).eval (1 : K) ≠ 0 := by
    rw [ascPochhammer_eval_one_eq_factorial]; exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfk : (ascPochhammer K k).eval (1 : K) ≠ 0 := by
    rw [ascPochhammer_eval_one_eq_factorial]; exact Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [div_eq_div_iff hfk hfn]; linear_combination h1.symm.trans h2

private lemma pochhammer_nat_ratio {K : Type*} [Field K] [CharZero K] (N j : ℕ) (hN : 1 ≤ N) :
    (ascPochhammer K j).eval (N : K) / (ascPochhammer K j).eval ((N : K) + 1) =
      (N : K) / ((N : K) + (j : K)) := by
  have hj := ascPochhammer_eval_natCast_succ_ne_zero (K := K) N j
  have hNj : (N : K) + (j : K) ≠ 0 := by
    have : ((N + j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this; exact this
  rw [div_eq_div_iff hj hNj]
  exact ((ascPochhammer_eval_succ_left j (N : K)).symm.trans
    (ascPochhammer_succ_eval j (N : K))).symm

private lemma inner_sum_step_poly {K : Type*} [Field K] [CharZero K] (k N : ℕ) (hN : 1 ≤ N)
    (w : K) :
    ((ascPochhammer K (k + 1)).eval ((N : K) + 1) / ((k + 1).factorial : K)) *
        terminating2F1 (k + 1) (N : K) ((N : K) + 1) w =
      ((ascPochhammer K k).eval ((N : K) + 1) / (k.factorial : K)) *
          terminating2F1 k (N : K) ((N : K) + 1) w +
        (1 - w) ^ (k + 1) * ((ascPochhammer K (k + 1)).eval (N : K) / ((k + 1).factorial : K)) := by
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfk1 : ((k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hPochN : (N : K) * (ascPochhammer K (k + 1)).eval ((N : K) + 1) =
      (ascPochhammer K (k + 2)).eval (N : K) :=
    (ascPochhammer_eval_succ_left (k + 1) (N : K)).symm
  have hPoch_k2 : (ascPochhammer K (k + 2)).eval (N : K) =
      (ascPochhammer K (k + 1)).eval (N : K) * ((N : K) + (k : K) + 1) := by
    have h := ascPochhammer_succ_eval (k + 1) (N : K)
    push_cast at h; rw [show (N : K) + ((k : K) + 1) = (N : K) + (k : K) + 1 by ring] at h; exact h
  rw [terminating2F1_eq_sum, terminating2F1_eq_sum, sum_range_succ, mul_add]
  have hbinom : (1 - w) ^ (k + 1) =
      ∑ j ∈ range (k + 2), ((k + 1).choose j : K) * (-1 : K) ^ j * w ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_; rw [one_pow, mul_one, neg_pow]; ring
  rw [hbinom, sum_mul, sum_range_succ (fun j ↦ ((k + 1).choose j : K) * (-1 : K) ^ j * w ^ j *
    ((ascPochhammer K (k + 1)).eval (N : K) / ((k + 1).factorial : K))) (k + 1),
    ← add_assoc, mul_sum, mul_sum]
  congr 1
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hfj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hNj : (N : K) + (j : K) ≠ 0 := by
      have : ((N + j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at this; exact this
    have hchoose : ((k + 1).choose j : K) * ((k + 1 - j : ℕ) : K) =
        (k.choose j : K) * ((k : K) + 1) := by
      have hnat : (k + 1).choose j * (k + 1 - j) = k.choose j * (k + 1) := by
        have h1 := Nat.choose_mul (n := k + 1) (k := k) (s := j) hjk
        have h2 : (k + 1 - j).choose (k - j) = k + 1 - j := by
          rw [← Nat.choose_symm (by omega), show k + 1 - j - (k - j) = 1 by omega,
            Nat.choose_one_right]
        rw [Nat.choose_succ_self_right, h2] at h1; linarith
      exact_mod_cast hnat
    have hfac1 : ((k + 1).factorial : K) = ((k : K) + 1) * (k.factorial : K) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hPoch_k1 : (N : K) * (ascPochhammer K k).eval ((N : K) + 1) =
        (ascPochhammer K (k + 1)).eval (N : K) :=
      (ascPochhammer_eval_succ_left k (N : K)).symm
    have hsub_cast : ((k + 1 - j : ℕ) : K) = (k + 1 : K) - (j : K) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [ascPochhammer_eval_neg_natCast_eq (R := K) (k + 1) j,
      ascPochhammer_eval_neg_natCast_eq (R := K) k j]
    have hf1 : ((-1 : K) ^ j * ((k + 1).choose j : K) * (j.factorial : K) *
        (ascPochhammer K j).eval (N : K)) /
        ((j.factorial : K) * (ascPochhammer K j).eval ((N : K) + 1)) =
      (-1 : K) ^ j * ((k + 1).choose j : K) * ((N : K) / ((N : K) + (j : K))) := by
      rw [← pochhammer_nat_ratio (K := K) N j hN]; field_simp [hfj]
    have hf2 : ((-1 : K) ^ j * (k.choose j : K) * (j.factorial : K) *
        (ascPochhammer K j).eval (N : K)) /
        ((j.factorial : K) * (ascPochhammer K j).eval ((N : K) + 1)) =
      (-1 : K) ^ j * (k.choose j : K) * ((N : K) / ((N : K) + (j : K))) := by
      rw [← pochhammer_nat_ratio (K := K) N j hN]; field_simp [hfj]
    rw [hf1, hf2]
    have hL : ((ascPochhammer K (k + 1)).eval ((N : K) + 1) / ((k + 1).factorial : K)) *
          ((-1 : K) ^ j * ((k + 1).choose j : K) * ((N : K) / ((N : K) + (j : K))) * w ^ j) =
        (-1 : K) ^ j * ((k + 1).choose j : K) *
          ((ascPochhammer K (k + 2)).eval (N : K) / (((k + 1).factorial : K) * ((N : K) + j))) *
          w ^ j := by
      rw [← hPochN]; field_simp [hfk1, hNj]
    rw [hL]
    calc _ = (-1 : K) ^ j * ((k + 1).choose j : K) *
              ((ascPochhammer K (k + 1)).eval (N : K) *
                (((k + 1 - j : ℕ) : K) + ((N : K) + j)) /
                (((k + 1).factorial : K) * ((N : K) + j))) * w ^ j := by
          rw [hPoch_k2, hsub_cast, hfac1]
          field_simp [hfk, hfk1, hNj]; ring
      _ = _ := by
          rw [← hPoch_k1, hfac1]
          field_simp [hfk, hfk1, hNj]
          linear_combination (N : K) * (ascPochhammer K k).eval ((N : K) + 1) * w ^ j * hchoose
  · rw [ascPochhammer_eval_neg_natCast_eq (R := K) (k + 1) (k + 1), Nat.choose_self, Nat.cast_one]
    have hNk1 : (N : K) + ((k + 1 : ℕ) : K) ≠ 0 := by
      have : ((N + (k + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at this ⊢; exact this
    have hf : ((-1 : K) ^ (k + 1) * 1 * ((k + 1).factorial : K) *
        (ascPochhammer K (k + 1)).eval (N : K)) /
        (((k + 1).factorial : K) * (ascPochhammer K (k + 1)).eval ((N : K) + 1)) =
      (-1 : K) ^ (k + 1) * ((N : K) / ((N : K) + ((k + 1 : ℕ) : K))) := by
      rw [← pochhammer_nat_ratio (K := K) N (k + 1) hN]; field_simp [hfk1]
    rw [hf]
    calc _ = (-1 : K) ^ (k + 1) * w ^ (k + 1) *
            (((N : K) * (ascPochhammer K (k + 1)).eval ((N : K) + 1)) /
              (((k + 1).factorial : K) * ((N : K) + (k + 1 : ℕ)))) := by field_simp [hfk1, hNk1]
      _ = _ := by rw [hPochN, hPoch_k2]; field_simp [hfk1, hNk1]; push_cast; ring

private lemma complex_ascPochhammer_eq_Gamma_div (n : ℕ) (a : ℂ) (ha : 0 < a.re) :
    (ascPochhammer ℂ n).eval a = Complex.Gamma (a + n) / Complex.Gamma a :=
  (Complex.Gamma_add_nat_div_Gamma_eq a fun k hk ↦ by
    have hre := congrArg Complex.re hk; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]).symm

private lemma complex_Gamma_ne_zero_of_re_pos (z : ℂ) (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ by
    have hre := congrArg Complex.re hk; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]

end Helpers

section InnerSum

variable {K : Type*} [Field K] [CharZero K]

/-- **Finite geometric/binomial inner sum identity** (Section 3, lines 230–236):
$$\sum_{n=0}^{N-1} \frac{(1+k)_n}{(1)_n} z^{-n} = \left(\frac{z}{z-1}\right)^{k+1}
\left[1 - z^{-N}\frac{(N+1)_k}{k!} \, {}_2F_1\!\left(-k, N; N+1; \frac{1}{z}\right)\right]$$
for $N \ge 1$ and $z \ne 0, 1$. -/
theorem sum_ascPochhammer_div_factorial_zpow_neg (k N : ℕ) (hN : 1 ≤ N) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∑ n ∈ range N,
        ((ascPochhammer K n).eval ((k : K) + 1) / (ascPochhammer K n).eval 1) *
          z ^ (-(n : ℤ)) =
      (z / (z - 1)) ^ (k + 1) *
        (1 - z ^ (-(N : ℤ)) * ((ascPochhammer K k).eval ((N : K) + 1) / (k.factorial : K)) *
          terminating2F1 k (N : K) ((N : K) + 1) z⁻¹) := by
  have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, ascPochhammer_zero, eval_one, pow_one,
      Nat.factorial_zero, Nat.cast_one, terminating2F1_zero, mul_one]
    have hconv : ∑ n ∈ range N,
        ((ascPochhammer K n).eval 1 / (ascPochhammer K n).eval 1) * z ^ (-(n : ℤ)) =
        ∑ n ∈ range N, (z⁻¹) ^ n := by
      refine sum_congr rfl fun n _ ↦ ?_
      have hfn : (ascPochhammer K n).eval (1 : K) ≠ 0 := by
        rw [ascPochhammer_eval_one_eq_factorial]; exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [div_self hfn, one_mul, zpow_neg, zpow_natCast, inv_pow]
    rw [hconv, geom_sum_eq (inv_ne_one.mpr hz1) N, inv_pow, ← zpow_natCast, ← zpow_neg]
    field_simp [hz0, hz_sub]; ring
  | succ k ih =>
    let S : ℕ → K := fun j ↦ ∑ n ∈ range N,
      ((ascPochhammer K n).eval ((j : K) + 1) / (ascPochhammer K n).eval 1) * z ^ (-(n : ℤ))
    have hrel : (1 - z⁻¹) * S (k + 1) =
        S k - ((ascPochhammer K (k + 1)).eval (N : K) / ((k + 1).factorial : K)) *
          z ^ (-(N : ℤ)) := by
      dsimp only [S]; rw [sub_mul, one_mul, mul_sum]
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
      rw [sum_range_succ' _ M, sum_range_succ _ M, sum_range_succ' _ M]
      simp only [Nat.cast_zero, ascPochhammer_zero, eval_one, div_one, Int.neg_zero, zpow_zero,
        mul_one]
      rw [show (((k + 1 : ℕ) : K) + 1) = (k : K) + 2 by push_cast; ring]
      have hzpow_succ : ∀ m : ℕ, z⁻¹ * z ^ (-(m : ℤ)) = z ^ (-((m + 1 : ℕ) : ℤ)) := fun m ↦ by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ', mul_inv]
      have hshift : ∑ i ∈ range M,
          z⁻¹ * (((ascPochhammer K i).eval ((k : K) + 2) / (ascPochhammer K i).eval 1) *
            z ^ (-(i : ℤ))) =
          ∑ i ∈ range M,
            ((ascPochhammer K i).eval ((k : K) + 2) / (ascPochhammer K i).eval 1) *
              z ^ (-((i + 1 : ℕ) : ℤ)) :=
        sum_congr rfl fun i _ ↦ by
          linear_combination
            ((ascPochhammer K i).eval ((k : K) + 2) / (ascPochhammer K i).eval 1) * hzpow_succ i
      have hdiff : ∑ i ∈ range M,
          ((ascPochhammer K (i + 1)).eval ((k : K) + 2) /
              (ascPochhammer K (i + 1)).eval 1) * z ^ (-((i + 1 : ℕ) : ℤ)) -
          ∑ i ∈ range M,
            ((ascPochhammer K i).eval ((k : K) + 2) / (ascPochhammer K i).eval 1) *
              z ^ (-((i + 1 : ℕ) : ℤ)) =
          ∑ i ∈ range M,
            ((ascPochhammer K (i + 1)).eval ((k : K) + 1) /
              (ascPochhammer K (i + 1)).eval 1) * z ^ (-((i + 1 : ℕ) : ℤ)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        have hfi : (ascPochhammer K i).eval (1 : K) ≠ 0 := by
          rw [ascPochhammer_eval_one_eq_factorial]; exact Nat.cast_ne_zero.mpr i.factorial_ne_zero
        have h1 : (ascPochhammer K (i + 1)).eval (1 : K) =
            (ascPochhammer K i).eval 1 * ((i : K) + 1) := by
          simpa [add_comm] using ascPochhammer_succ_eval i (1 : K)
        have h3 : (ascPochhammer K (i + 1)).eval ((k : K) + 1) =
            ((k : K) + 1) * (ascPochhammer K i).eval ((k : K) + 2) := by
          have h := ascPochhammer_eval_succ_left i ((k : K) + 1)
          rw [show (k : K) + 1 + 1 = (k : K) + 2 by ring] at h; exact h
        rw [← sub_mul]; congr 1
        rw [h1, ascPochhammer_succ_eval i ((k : K) + 2), h3]; field_simp [hfi]; ring
      have hlast :
          ((ascPochhammer K M).eval ((k : K) + 2) / (ascPochhammer K M).eval 1) =
          (ascPochhammer K (k + 1)).eval ((M + 1 : ℕ) : K) / ((k + 1).factorial : K) := by
        have hsym := pochhammer_symm_ratio (K := K) (k + 1) M
        push_cast at hsym
        rw [show (k : K) + 1 + 1 = (k : K) + 2 by ring,
          show (M : K) + 1 = ((M + 1 : ℕ) : K) by push_cast; ring] at hsym
        rw [hsym, ascPochhammer_eval_one_eq_factorial]
      rw [hshift]
      calc (∑ i ∈ range M, ((ascPochhammer K (i + 1)).eval ((k : K) + 2) /
              (ascPochhammer K (i + 1)).eval 1) * z ^ (-((i + 1 : ℕ) : ℤ)) + 1) -
            (∑ i ∈ range M, ((ascPochhammer K i).eval ((k : K) + 2) /
                (ascPochhammer K i).eval 1) * z ^ (-((i + 1 : ℕ) : ℤ)) +
              z⁻¹ * (((ascPochhammer K M).eval ((k : K) + 2) / (ascPochhammer K M).eval 1) *
                z ^ (-(M : ℤ))))
          = 1 + (∑ i ∈ range M, ((ascPochhammer K (i + 1)).eval ((k : K) + 2) /
                (ascPochhammer K (i + 1)).eval 1) * z ^ (-((i + 1 : ℕ) : ℤ)) -
              ∑ i ∈ range M, ((ascPochhammer K i).eval ((k : K) + 2) /
                (ascPochhammer K i).eval 1) * z ^ (-((i + 1 : ℕ) : ℤ))) -
            ((ascPochhammer K M).eval ((k : K) + 2) / (ascPochhammer K M).eval 1) *
              (z⁻¹ * z ^ (-(M : ℤ))) := by ring
        _ = _ := by rw [hdiff, hlast, hzpow_succ]; ring
    have hinv : (z / (z - 1)) * (1 - z⁻¹) = 1 := by field_simp [hz0, hz_sub]
    have hS : S (k + 1) = (z / (z - 1)) *
        (S k - ((ascPochhammer K (k + 1)).eval (N : K) / ((k + 1).factorial : K)) *
          z ^ (-(N : ℤ))) := by
      rw [← hrel, ← mul_assoc, hinv, one_mul]
    have hstep := inner_sum_step_poly k N hN z⁻¹
    rw [show (1 : K) - z⁻¹ = (z - 1) / z by field_simp [hz0]] at hstep
    have hpow_cancel : (z / (z - 1)) ^ (k + 1) * ((z - 1) / z) ^ (k + 1) = 1 := by
      rw [← mul_pow]; field_simp [hz0, hz_sub]; rw [one_pow]
    calc S (k + 1) = (z / (z - 1)) *
            ((z / (z - 1)) ^ (k + 1) *
                (1 - z ^ (-(N : ℤ)) * ((ascPochhammer K k).eval ((N : K) + 1) / (k.factorial : K)) *
                  terminating2F1 k (N : K) ((N : K) + 1) z⁻¹) -
              ((ascPochhammer K (k + 1)).eval (N : K) / ((k + 1).factorial : K)) *
                z ^ (-(N : ℤ))) := by rw [hS]; congr 2
      _ = (z / (z - 1)) ^ (k + 2) *
            (1 - z ^ (-(N : ℤ)) *
              (((ascPochhammer K k).eval ((N : K) + 1) / (k.factorial : K)) *
                  terminating2F1 k (N : K) ((N : K) + 1) z⁻¹ +
                ((z - 1) / z) ^ (k + 1) *
                  ((ascPochhammer K (k + 1)).eval (N : K) / ((k + 1).factorial : K)))) := by
          rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]
          linear_combination
            (z / (z - 1)) * z ^ (-(N : ℤ)) *
              ((ascPochhammer K (k + 1)).eval (N : K) / ((k + 1).factorial : K)) * hpow_cancel
      _ = _ := by rw [← hstep, show (k + 1) + 1 = k + 2 by ring]; ring

/-- Interchange of summation in the hypergeometric transfer function `shmaliyHyperTransferFn`
(Section 3, line 230). -/
theorem shmaliyHyperTransferFn_eq_sum_inner (m N : ℕ) (z : K) :
    shmaliyHyperTransferFn m N z =
      ((m + 1 : K) ^ 2 / (N : K)) *
        ∑ k ∈ range (m + 1),
          (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
              (ascPochhammer K k).eval 1) /
            ((k.factorial : K) * (ascPochhammer K k).eval 2 *
              (ascPochhammer K k).eval ((N : K) + 1))) *
          ∑ n ∈ range N,
            ((ascPochhammer K n).eval ((k : K) + 1) / (ascPochhammer K n).eval 1) *
              z ^ (-(n : ℤ)) := by
  rw [shmaliyHyperTransferFn_def]
  simp_rw [shmaliyHyper22_eq_sum]
  simp_rw [mul_assoc ((m + 1 : K) ^ 2 / (N : K))]
  rw [← mul_sum]
  congr 1
  have hinner : ∑ n ∈ range N,
      (∑ k ∈ range (m + 1),
        ((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((n : K) + 1) *
          (ascPochhammer K k).eval ((m : K) + 2)) /
        ((k.factorial : K) * (ascPochhammer K k).eval 2 *
          (ascPochhammer K k).eval ((N : K) + 1))) * z ^ (-(n : ℤ)) =
      ∑ n ∈ range N, ∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
            (ascPochhammer K k).eval 1) /
          ((k.factorial : K) * (ascPochhammer K k).eval 2 *
            (ascPochhammer K k).eval ((N : K) + 1))) *
        (((ascPochhammer K n).eval ((k : K) + 1) / (ascPochhammer K n).eval 1) *
          z ^ (-(n : ℤ))) := by
    refine sum_congr rfl fun n _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    have hfk : (ascPochhammer K k).eval (1 : K) ≠ 0 := by
      rw [ascPochhammer_eval_one_eq_factorial]; exact Nat.cast_ne_zero.mpr k.factorial_ne_zero
    calc ((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((n : K) + 1) *
            (ascPochhammer K k).eval ((m : K) + 2)) /
          ((k.factorial : K) * (ascPochhammer K k).eval 2 *
            (ascPochhammer K k).eval ((N : K) + 1)) * z ^ (-(n : ℤ))
        = (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
              (ascPochhammer K k).eval 1) /
            ((k.factorial : K) * (ascPochhammer K k).eval 2 *
              (ascPochhammer K k).eval ((N : K) + 1))) *
          ((ascPochhammer K k).eval ((n : K) + 1) / (ascPochhammer K k).eval 1) *
          z ^ (-(n : ℤ)) := by field_simp [hfk]
      _ = _ := by rw [pochhammer_symm_ratio (K := K) n k, mul_assoc]
  rw [hinner, sum_comm]
  exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm

/-- Interchange of summation in the definition of $H_m(z, N)$ (Section 3, line 230). -/
theorem shmaliyTransferFn_eq_sum_inner (m N : ℕ) (hmN : m + 1 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (z : K) :
    shmaliyTransferFn m N z =
      ((m + 1 : K) ^ 2 / (N : K)) *
        ∑ k ∈ range (m + 1),
          (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
              (ascPochhammer K k).eval 1) /
            ((k.factorial : K) * (ascPochhammer K k).eval 2 *
              (ascPochhammer K k).eval ((N : K) + 1))) *
          ∑ n ∈ range N,
            ((ascPochhammer K n).eval ((k : K) + 1) / (ascPochhammer K n).eval 1) *
              z ^ (-(n : ℤ)) := by
  rw [shmaliyTransferFn_eq_shmaliyHyperTransferFn m N hmN hdet,
    shmaliyHyperTransferFn_eq_sum_inner]

/-- Expansion of `shmaliyHyperTransferFn` after evaluating the inner sum via
${}_2F_1(-k, N; N+1; z^{-1})$ (Section 3, lines 234–235). -/
theorem shmaliyHyperTransferFn_eq_sum_terminating2F1 (m N : ℕ) (hN : 1 ≤ N) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyHyperTransferFn m N z =
      ((m + 1 : K) ^ 2 / (N : K)) * (z / (z - 1)) *
        ∑ k ∈ range (m + 1),
          (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
              (ascPochhammer K k).eval 1) /
            ((k.factorial : K) * (ascPochhammer K k).eval 2 *
              (ascPochhammer K k).eval ((N : K) + 1))) *
          (z / (z - 1)) ^ k *
          (1 - z ^ (-(N : ℤ)) * ((ascPochhammer K k).eval ((N : K) + 1) / (k.factorial : K)) *
            terminating2F1 k (N : K) ((N : K) + 1) z⁻¹) := by
  rw [shmaliyHyperTransferFn_eq_sum_inner, mul_assoc ((m + 1 : K) ^ 2 / (N : K))]
  refine congrArg (((m + 1 : K) ^ 2 / (N : K)) * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_ascPochhammer_div_factorial_zpow_neg k N hN z hz0 hz1, pow_succ']; ring

/-- Expansion of $H_m(z, N)$ after evaluating the inner sum via ${}_2F_1(-k, N; N+1; z^{-1})$
(Section 3, lines 234–235). -/
theorem shmaliyTransferFn_eq_sum_terminating2F1 (m N : ℕ) (hmN : m + 1 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyTransferFn m N z =
      ((m + 1 : K) ^ 2 / (N : K)) * (z / (z - 1)) *
        ∑ k ∈ range (m + 1),
          (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
              (ascPochhammer K k).eval 1) /
            ((k.factorial : K) * (ascPochhammer K k).eval 2 *
              (ascPochhammer K k).eval ((N : K) + 1))) *
          (z / (z - 1)) ^ k *
          (1 - z ^ (-(N : ℤ)) * ((ascPochhammer K k).eval ((N : K) + 1) / (k.factorial : K)) *
            terminating2F1 k (N : K) ((N : K) + 1) z⁻¹) := by
  rw [shmaliyTransferFn_eq_shmaliyHyperTransferFn m N hmN hdet,
    shmaliyHyperTransferFn_eq_sum_terminating2F1 m N (by omega) z hz0 hz1]

end InnerSum

section HypergeometricReduction

variable {K : Type*} [Field K] [CharZero K]

/-- **First closed-form summation** in Section 3 (line 302):
$$\sum_{k=0}^m \frac{(-m)_k (m+2)_k (1)_k}{(2)_k (N+1)_k k!} \left(\frac{z}{z-1}\right)^k =
\frac{N}{(m+1)^2} \left(\frac{z-1}{z}\right)
\left[1 - {}_2F_1\!\left(-m-1, m+1; N; \frac{z}{z-1}\right)\right].$$ -/
theorem sum_shmaliy_first_summation (m N : ℕ) (hN : 1 ≤ N) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
            (ascPochhammer K k).eval 1) /
          ((k.factorial : K) * (ascPochhammer K k).eval 2 *
            (ascPochhammer K k).eval ((N : K) + 1))) *
        (z / (z - 1)) ^ k =
      ((N : K) / (m + 1 : K) ^ 2) * ((z - 1) / z) *
        (1 - terminating2F1 (m + 1) ((m : K) + 1) (N : K) (z / (z - 1))) := by
  have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hz_sub' : (-1 : K) + z ≠ 0 := fun h ↦ hz_sub (by linear_combination h)
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m + 1 : K) ≠ 0 := by
    have : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this; exact this
  rw [terminating2F1_eq_sum, sum_range_succ' _ (m + 1)]
  simp only [ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero]
  have hcancel : (1 : K) -
      ((∑ k ∈ range (m + 1),
          (((ascPochhammer K (k + 1)).eval (-((m + 1 : ℕ) : K)) *
              (ascPochhammer K (k + 1)).eval ((m : K) + 1)) /
            (((k + 1).factorial : K) * (ascPochhammer K (k + 1)).eval (N : K))) *
          (z / (z - 1)) ^ (k + 1)) + 1) =
      -(∑ k ∈ range (m + 1),
          (((ascPochhammer K (k + 1)).eval (-((m + 1 : ℕ) : K)) *
              (ascPochhammer K (k + 1)).eval ((m : K) + 1)) /
            (((k + 1).factorial : K) * (ascPochhammer K (k + 1)).eval (N : K))) *
          (z / (z - 1)) ^ (k + 1)) := by ring
  rw [hcancel, mul_neg, eq_neg_iff_add_eq_zero, mul_sum, ← sum_add_distrib]
  refine sum_eq_zero fun k _ ↦ ?_
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfk1 : ((k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hNk := ascPochhammer_eval_natCast_succ_ne_zero (K := K) N k
  have hm_shift : (ascPochhammer K (k + 1)).eval (-((m + 1 : ℕ) : K)) =
      -((m + 1 : K) * (ascPochhammer K k).eval (-(m : K))) := by
    have h := ascPochhammer_eval_succ_left k (-((m + 1 : ℕ) : K))
    rw [show -((m + 1 : ℕ) : K) + 1 = -(m : K) by push_cast; ring] at h
    rw [h]; push_cast; ring
  have hm2_shift : (ascPochhammer K (k + 1)).eval ((m : K) + 1) =
      ((m : K) + 1) * (ascPochhammer K k).eval ((m : K) + 2) := by
    have h := ascPochhammer_eval_succ_left k ((m : K) + 1)
    rw [show (m : K) + 1 + 1 = (m : K) + 2 by ring] at h; exact h
  rw [ascPochhammer_eval_one_eq_factorial, ascPochhammer_eval_two_eq_factorial,
    hm_shift, hm2_shift, ascPochhammer_eval_succ_left k (N : K), div_pow, div_pow,
    pow_succ' z k, pow_succ' (z - 1) k]
  field_simp [hz0, hz_sub, pow_ne_zero k hz_sub, hN0, hm1, hfk, hfk1, hNk]; ring

private lemma shmaliy_second_sum_step1 (m N : ℕ) (hN : 1 ≤ N) (u : K) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    ∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
            (ascPochhammer K k).eval 1) /
          ((k.factorial : K) ^ 2 * (ascPochhammer K k).eval 2)) *
        u ^ k * terminating2F1 k (N : K) ((N : K) + 1) ((u - 1) / u) =
      (1 - u) ^ m *
        ∑ s ∈ range (m + 1), ∑ j ∈ range (m - s + 1),
          (-1 : K) ^ j * ((N : K) / ((N : K) + (j : K))) *
          (m.choose j : K) * ((m - j).choose s : K) * (m.choose s : K) * (s.factorial : K) *
          ((ascPochhammer K j).eval ((m : K) + 2) /
            (((j + 1).factorial : K) * (ascPochhammer K s).eval ((j : K) + 2))) *
          (u / (u - 1)) ^ s := by
  have hu_sub1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hNj_ne : ∀ j : ℕ, (N : K) + (j : K) ≠ 0 := fun j ↦ by
    have : ((N + j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this; exact this
  have hjs2_ne : ∀ j s : ℕ, (ascPochhammer K s).eval ((j : K) + 2) ≠ 0 := fun j s ↦ by
    simpa [Nat.cast_add] using ascPochhammer_eval_natCast_ne_zero (K := K) (j + 2) s (by omega)
  have hexpand :
      ∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
            (ascPochhammer K k).eval 1) /
          ((k.factorial : K) ^ 2 * (ascPochhammer K k).eval 2)) *
        u ^ k * terminating2F1 k (N : K) ((N : K) + 1) ((u - 1) / u) =
      ∑ k ∈ range (m + 1), ∑ j ∈ range (k + 1),
        (-1 : K) ^ (k + j) * (m.choose k : K) * (k.choose j : K) *
        ((ascPochhammer K k).eval ((m : K) + 2) / ((k + 1).factorial : K)) *
        ((N : K) / ((N : K) + (j : K))) * u ^ (k - j) * (u - 1) ^ j := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [terminating2F1_eq_sum, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hfk1 : ((k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hfj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hupow : u ^ k / u ^ j = u ^ (k - j) := by
      have hsplit : u ^ k = u ^ (k - j) * u ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hsplit, mul_div_cancel_right₀ _ (pow_ne_zero j hu0)]
    rw [ascPochhammer_eval_one_eq_factorial, ascPochhammer_eval_two_eq_factorial,
      ascPochhammer_eval_neg_natCast_eq (R := K) m k,
      ascPochhammer_eval_neg_natCast_eq (R := K) k j, div_pow]
    calc _ = ((-1 : K) ^ k * (-1 : K) ^ j) * (m.choose k : K) * (k.choose j : K) *
          ((ascPochhammer K k).eval ((m : K) + 2) / ((k + 1).factorial : K)) *
          ((ascPochhammer K j).eval (N : K) / (ascPochhammer K j).eval ((N : K) + 1)) *
          (u ^ k / u ^ j) * (u - 1) ^ j := by field_simp [hfk, hfk1, hfj]
      _ = _ := by rw [← pow_add, pochhammer_nat_ratio (K := K) N j hN, hupow]
  rw [hexpand, sum_range_triangle_swap]
  have hinner :
      ∑ j ∈ range (m + 1), ∑ r ∈ range (m - j + 1),
        (-1 : K) ^ (j + r + j) * (m.choose (j + r) : K) * ((j + r).choose j : K) *
        ((ascPochhammer K (j + r)).eval ((m : K) + 2) / ((j + r + 1).factorial : K)) *
        ((N : K) / ((N : K) + (j : K))) * u ^ (j + r - j) * (u - 1) ^ j =
      ∑ j ∈ range (m + 1), ∑ s ∈ range (m - j + 1),
        (1 - u) ^ m *
          ((-1 : K) ^ j * ((N : K) / ((N : K) + (j : K))) *
            (m.choose j : K) * ((m - j).choose s : K) * (m.choose s : K) * (s.factorial : K) *
            ((ascPochhammer K j).eval ((m : K) + 2) /
              (((j + 1).factorial : K) * (ascPochhammer K s).eval ((j : K) + 2))) *
            (u / (u - 1)) ^ s) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hfj1 : ((j + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
    have hNj := hNj_ne j
    have hpfaff := terminating2F1_pfaff (m - j) ((m : K) + 2 + j) ((j : K) + 2) u hu1
      (hjs2_ne j (m - j))
    rw [show ((j : K) + 2) - ((m : K) + 2 + j) = -(m : K) by ring] at hpfaff
    have hrew :
        ∑ r ∈ range (m - j + 1),
          (-1 : K) ^ (j + r + j) * (m.choose (j + r) : K) * ((j + r).choose j : K) *
          ((ascPochhammer K (j + r)).eval ((m : K) + 2) / ((j + r + 1).factorial : K)) *
          ((N : K) / ((N : K) + (j : K))) * u ^ (j + r - j) * (u - 1) ^ j =
        ((N : K) / ((N : K) + (j : K))) * (m.choose j : K) *
          ((ascPochhammer K j).eval ((m : K) + 2) / ((j + 1).factorial : K)) *
          (u - 1) ^ j * terminating2F1 (m - j) ((m : K) + 2 + j) ((j : K) + 2) u := by
      rw [terminating2F1_eq_sum, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      have hfr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hjr2 := hjs2_ne j r
      have hcomb : (m.choose (j + r) : K) * ((j + r).choose j : K) =
          (m.choose j : K) * ((m - j).choose r : K) := by
        simpa only [Nat.cast_mul, Nat.add_sub_cancel_left] using
          congrArg (Nat.cast : ℕ → K) (Nat.choose_mul (n := m) (k := j + r) (s := j) (by omega))
      have hpoch_m2 : (ascPochhammer K (j + r)).eval ((m : K) + 2) =
          (ascPochhammer K j).eval ((m : K) + 2) *
            (ascPochhammer K r).eval ((m : K) + 2 + j) := by
        simpa [add_assoc] using ascPochhammer_eval_add j r ((m : K) + 2)
      have hfac_jr : ((j + r + 1).factorial : K) =
          ((j + 1).factorial : K) * (ascPochhammer K r).eval ((j : K) + 2) := by
        have h1 := ascPochhammer_eval_add (j + 1) r (1 : K)
        rw [ascPochhammer_eval_one_eq_factorial, ascPochhammer_eval_one_eq_factorial,
          show j + 1 + r = j + r + 1 by omega,
          show (1 : K) + ((j + 1 : ℕ) : K) = (j : K) + 2 by push_cast; ring] at h1
        exact h1
      have hpow_neg : (-1 : K) ^ (j + r + j) = (-1 : K) ^ r := by
        calc _ = ((-1 : K) ^ j) ^ 2 * (-1 : K) ^ r := by rw [pow_add, pow_add]; ring
          _ = _ := by rw [neg_one_pow_sq, one_mul]
      rw [hpow_neg, Nat.add_sub_cancel_left, ascPochhammer_eval_neg_natCast_eq (R := K) (m - j) r]
      calc _ = (-1 : K) ^ r * ((m.choose (j + r) : K) * ((j + r).choose j : K)) *
            ((ascPochhammer K (j + r)).eval ((m : K) + 2) / ((j + r + 1).factorial : K)) *
            ((N : K) / ((N : K) + (j : K))) * u ^ r * (u - 1) ^ j := by ring
        _ = _ := by rw [hcomb, hpoch_m2, hfac_jr]; field_simp [hfr, hfj1, hjr2, hNj]
    rw [hrew, hpfaff, terminating2F1_eq_sum, ← mul_assoc, mul_sum]
    have h1u_pow : (u - 1) ^ j * (1 - u) ^ (m - j) = (-1 : K) ^ j * (1 - u) ^ m := by
      rw [show u - 1 = -(1 - u) by ring, neg_pow (1 - u) j, mul_assoc, ← pow_add,
        Nat.add_sub_of_le hjm]
    refine sum_congr rfl fun s _ ↦ ?_
    have hfs : (s.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have hjs2 := hjs2_ne j s
    rw [ascPochhammer_eval_neg_natCast_eq (R := K) (m - j) s,
      ascPochhammer_eval_neg_natCast_eq (R := K) m s]
    calc _ = ((u - 1) ^ j * (1 - u) ^ (m - j)) * (((-1 : K) ^ s) ^ 2) *
          ((N : K) / ((N : K) + (j : K))) * (m.choose j : K) * ((m - j).choose s : K) *
          (m.choose s : K) * (s.factorial : K) *
          ((ascPochhammer K j).eval ((m : K) + 2) /
            (((j + 1).factorial : K) * (ascPochhammer K s).eval ((j : K) + 2))) *
          (u / (u - 1)) ^ s := by field_simp [hfs, hfj1, hjs2, hNj, hu_sub1]
      _ = _ := by rw [h1u_pow, neg_one_pow_sq]; ring
  rw [hinner, sum_range_sub_swap (M := K) m, mul_sum]
  exact sum_congr rfl fun s _ ↦ (mul_sum _ _ _).symm

private lemma shmaliy_second_sum_step2 (m N : ℕ) (hN : 1 ≤ N) (u : K) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    ((m : K) + 1) * ((1 - u) ^ m *
        ∑ s ∈ range (m + 1), ∑ j ∈ range (m - s + 1),
          (-1 : K) ^ j * ((N : K) / ((N : K) + (j : K))) *
          (m.choose j : K) * ((m - j).choose s : K) * (m.choose s : K) * (s.factorial : K) *
          ((ascPochhammer K j).eval ((m : K) + 2) /
            (((j + 1).factorial : K) * (ascPochhammer K s).eval ((j : K) + 2))) *
          (u / (u - 1)) ^ s) =
      (-1 : K) ^ m * terminating2F1 m ((m : K) + 2) ((N : K) + 1) (1 - u) := by
  have hu_sub1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hjs2_ne : ∀ j s : ℕ, (ascPochhammer K s).eval ((j : K) + 2) ≠ 0 := fun j s ↦ by
    simpa [Nat.cast_add] using ascPochhammer_eval_natCast_ne_zero (K := K) (j + 2) s (by omega)
  let w : K := u / (u - 1)
  have hw0 : w ≠ 0 := div_ne_zero hu0 hu_sub1
  rw [mul_left_comm ((m : K) + 1) ((1 - u) ^ m)]
  have houter :
      ((m : K) + 1) *
        ∑ s ∈ range (m + 1),
          ∑ j ∈ range (m - s + 1),
            (-1 : K) ^ j * ((N : K) / ((N : K) + (j : K))) *
            (m.choose j : K) * ((m - j).choose s : K) * (m.choose s : K) * (s.factorial : K) *
            ((ascPochhammer K j).eval ((m : K) + 2) /
              (((j + 1).factorial : K) * (ascPochhammer K s).eval ((j : K) + 2))) * w ^ s =
      (-1 : K) ^ m *
        ∑ s ∈ range (m + 1),
          (-1 : K) ^ s * (m.choose s : K) *
            ((ascPochhammer K (m - s)).eval ((N : K) - m - 1) /
              (ascPochhammer K (m - s)).eval ((N : K) + 1)) * w ^ s := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hfs1 : ((s + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (s + 1).factorial_ne_zero
    have hE := ascPochhammer_eval_natCast_succ_ne_zero (K := K) N (m - s)
    have hEAB : (ascPochhammer K (m - s)).eval (((N : K) + 1) - (N : K) - ((m : K) + 2)) ≠ 0 := by
      rw [show ((N : K) + 1) - (N : K) - ((m : K) + 2) = -((m + 1 : ℕ) : K) by push_cast; ring,
        ascPochhammer_eval_neg_natCast_eq (R := K) (m + 1) (m - s)]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))
        (Nat.cast_ne_zero.mpr (m - s).factorial_ne_zero)
    have hps := terminatingGeneralized_pfaffSaalschutz (m - s) (N : K) ((m : K) + 2) ((N : K) + 1)
      hE hEAB
    rw [show (1 : K) + (N : K) + ((m : K) + 2) - ((N : K) + 1) - ((m - s : ℕ) : K) =
      (s : K) + 2 by rw [Nat.cast_sub hsm]; ring] at hps
    have h3f2_eq :
        ∑ j ∈ range (m - s + 1),
          (-1 : K) ^ j * ((N : K) / ((N : K) + (j : K))) *
          (m.choose j : K) * ((m - j).choose s : K) * (m.choose s : K) * (s.factorial : K) *
          ((ascPochhammer K j).eval ((m : K) + 2) /
            (((j + 1).factorial : K) * (ascPochhammer K s).eval ((j : K) + 2))) * w ^ s =
        ((m.choose s : K) ^ 2 * (s.factorial : K) * w ^ s / ((s + 1).factorial : K)) *
          terminatingGeneralized (m - s) ![-((m - s : ℕ) : K), (N : K), ((m : K) + 2)]
            ![((N : K) + 1), ((s : K) + 2)] 1 := by
      rw [terminatingGeneralized_def, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjms : j ≤ m - s := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hfj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hsj2 := hjs2_ne s j
      have hcomb : (m.choose j : K) * ((m - j).choose s : K) =
          (m.choose s : K) * ((m - s).choose j : K) := by
        have hnat : m.choose j * (m - j).choose s = m.choose s * (m - s).choose j := by
          rw [← Nat.choose_symm (by omega : s ≤ m - j), show m - j - s = m - s - j by omega,
            ← Nat.choose_symm hsm]
          exact (Nat.choose_mul hjms).symm
        exact_mod_cast hnat
      have hfac_symm : ((j + 1).factorial : K) * (ascPochhammer K s).eval ((j : K) + 2) =
          ((s + 1).factorial : K) * (ascPochhammer K j).eval ((s : K) + 2) := by
        have h1 := ascPochhammer_eval_add (j + 1) s (1 : K)
        have h2 := ascPochhammer_eval_add (s + 1) j (1 : K)
        rw [ascPochhammer_eval_one_eq_factorial, ascPochhammer_eval_one_eq_factorial,
          show (1 : K) + ((j + 1 : ℕ) : K) = (j : K) + 2 by push_cast; ring] at h1
        rw [ascPochhammer_eval_one_eq_factorial, ascPochhammer_eval_one_eq_factorial,
          show (1 : K) + ((s + 1 : ℕ) : K) = (s : K) + 2 by push_cast; ring,
          show s + 1 + j = j + 1 + s by omega] at h2
        exact h1.symm.trans h2
      rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      rw [← pochhammer_nat_ratio (K := K) N j hN,
        ascPochhammer_eval_neg_natCast_eq (R := K) (m - s) j]
      calc _ = (-1 : K) ^ j *
            ((ascPochhammer K j).eval (N : K) / (ascPochhammer K j).eval ((N : K) + 1)) *
            ((m.choose j : K) * ((m - j).choose s : K)) * (m.choose s : K) * (s.factorial : K) *
            ((ascPochhammer K j).eval ((m : K) + 2) /
              (((j + 1).factorial : K) * (ascPochhammer K s).eval ((j : K) + 2))) * w ^ s := by ring
        _ = _ := by rw [hcomb, hfac_symm]; field_simp [hfj, hfs1, hsj2]
    rw [h3f2_eq, hps,
      show ((N : K) + 1) - (N : K) - ((m : K) + 2) = -((m + 1 : ℕ) : K) by push_cast; ring,
      show ((N : K) + 1) - (N : K) = 1 by ring,
      show ((N : K) + 1) - ((m : K) + 2) = (N : K) - m - 1 by ring,
      ascPochhammer_eval_one_eq_factorial,
      ascPochhammer_eval_neg_natCast_eq (R := K) (m + 1) (m - s)]
    have hchoose_fac : ((m + 1).choose (m - s) : K) * ((s + 1).factorial : K) =
        ((m : K) + 1) * (m.choose s : K) * (s.factorial : K) := by
      have hnat : (m + 1).choose (m - s) * (s + 1).factorial =
          (m + 1) * m.choose s * s.factorial := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m - s))
        calc (m + 1).choose (m - s) * (s + 1).factorial * (m - s).factorial
            = (m + 1).choose (m - s) * (m - s).factorial * (m + 1 - (m - s)).factorial := by
              rw [show m + 1 - (m - s) = s + 1 by omega]; ring
          _ = (m + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
          _ = (m + 1) * (m.choose s * s.factorial * (m - s).factorial) := by
              rw [Nat.factorial_succ, Nat.choose_mul_factorial_mul_factorial hsm]
          _ = _ := by ring
      exact_mod_cast hnat
    have hpow_ms : (-1 : K) ^ (m - s) = (-1 : K) ^ m * (-1 : K) ^ s := by
      have h1 : (-1 : K) ^ m = (-1 : K) ^ (m - s) * (-1 : K) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hsm]
      calc _ = (-1 : K) ^ (m - s) * ((-1 : K) ^ s) ^ 2 := by rw [neg_one_pow_sq, mul_one]
        _ = _ := by linear_combination -((-1 : K) ^ s) * h1
    have hfs : (s.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have hfms : ((m - s).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (m - s).factorial_ne_zero
    have hch_ne : ((m + 1).choose (m - s) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    calc _ = (((m : K) + 1) * (m.choose s : K) * (s.factorial : K)) /
            (((m + 1).choose (m - s) : K) * ((s + 1).factorial : K)) *
          (m.choose s : K) *
          (ascPochhammer K (m - s)).eval ((N : K) - m - 1) /
          ((ascPochhammer K (m - s)).eval ((N : K) + 1) * (-1 : K) ^ (m - s)) * w ^ s := by
          field_simp [hfms, hfs1, hE, hch_ne]
      _ = _ := by
          rw [hchoose_fac, hpow_ms]; field_simp [hE, hfs]; rw [neg_one_pow_sq, neg_one_pow_sq]; ring
  rw [houter, mul_left_comm ((1 - u) ^ m) ((-1 : K) ^ m), ← sum_range_reflect]
  congr 1
  have hpfaff2 := terminating2F1_pfaff m ((m : K) + 2) ((N : K) + 1) (1 - u)
    (fun h ↦ hu0 (by linear_combination -h : u = 0))
    (ascPochhammer_eval_natCast_succ_ne_zero N m)
  rw [show 1 - (1 - u) = u by ring,
    show ((N : K) + 1) - ((m : K) + 2) = (N : K) - m - 1 by ring,
    show (1 - u) / ((1 - u) - 1) = w⁻¹ by dsimp only [w]; field_simp [hu0, hu_sub1, h1u]; ring]
    at hpfaff2
  rw [hpfaff2, terminating2F1_eq_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hNk := ascPochhammer_eval_natCast_succ_ne_zero (K := K) N k
  have hchoose_symm : (m.choose (m - k) : K) = (m.choose k : K) := by
    exact_mod_cast Nat.choose_symm hkm
  have hpow_mk : (-1 : K) ^ (m - k) = (-1 : K) ^ m * (-1 : K) ^ k := by
    have h1 : (-1 : K) ^ m = (-1 : K) ^ (m - k) * (-1 : K) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    calc _ = (-1 : K) ^ (m - k) * ((-1 : K) ^ k) ^ 2 := by rw [neg_one_pow_sq, mul_one]
      _ = _ := by linear_combination -((-1 : K) ^ k) * h1
  rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hkm, hchoose_symm, hpow_mk,
    ascPochhammer_eval_neg_natCast_eq (R := K) m k]
  have hpow_uw : (1 - u) ^ m * ((-1 : K) ^ m * w ^ (m - k)) = u ^ m * (w⁻¹) ^ k := by
    have huw : u = -(1 - u) * w := by dsimp only [w]; field_simp [hu_sub1]; ring
    have hwm : w ^ m = w ^ (m - k) * w ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
    calc _ = (-(1 - u)) ^ m * w ^ (m - k) * (w * w⁻¹) ^ k := by
          rw [neg_pow (1 - u) m, mul_inv_cancel₀ hw0, one_pow, mul_one]; ring
      _ = (-(1 - u) * w) ^ m * (w⁻¹) ^ k := by rw [mul_pow (-(1 - u)) w m, hwm]; ring
      _ = _ := by rw [← huw]
  calc _ = (m.choose k : K) * (-1 : K) ^ k *
        ((ascPochhammer K k).eval ((N : K) - m - 1) / (ascPochhammer K k).eval ((N : K) + 1)) *
        ((1 - u) ^ m * ((-1 : K) ^ m * w ^ (m - k))) := by ring
    _ = _ := by rw [hpow_uw]; field_simp [hfk, hNk]

/-- **Second closed-form summation** in Section 3 (reducing lines 235 to 298 via Pfaff and
Pfaff–Saalschütz):
$$(m+1) \sum_{k=0}^m \frac{(-m)_k (m+2)_k (1)_k}{(k!)^2 (2)_k} \left(\frac{z}{z-1}\right)^k
{}_2F_1\!\left(-k, N; N+1; \frac{1}{z}\right) =
(-1)^m \, {}_2F_1\!\left(-m, m+2; N+1; \frac{1}{1-z}\right).$$ -/
theorem sum_shmaliy_second_summation (m N : ℕ) (hN : 1 ≤ N) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ((m : K) + 1) *
      ∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
            (ascPochhammer K k).eval 1) /
          ((k.factorial : K) ^ 2 * (ascPochhammer K k).eval 2)) *
        (z / (z - 1)) ^ k *
        terminating2F1 k (N : K) ((N : K) + 1) z⁻¹ =
      (-1 : K) ^ m * terminating2F1 m ((m : K) + 2) ((N : K) + 1) (1 / (1 - z)) := by
  have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hu0 : z / (z - 1) ≠ 0 := div_ne_zero hz0 hz_sub
  have hu1 : z / (z - 1) ≠ 1 := fun h ↦ one_ne_zero (by
    have h2 := (div_eq_one_iff_eq hz_sub).mp h; linear_combination h2 : (1 : K) = 0)
  rw [show z⁻¹ = (z / (z - 1) - 1) / (z / (z - 1)) by field_simp [hz0, hz_sub]; ring,
    shmaliy_second_sum_step1 m N hN (z / (z - 1)) hu0 hu1,
    shmaliy_second_sum_step2 m N hN (z / (z - 1)) hu0 hu1,
    show 1 - z / (z - 1) = 1 / (1 - z) by field_simp [hz_sub, h1z]; ring]

/-- **Two-term ${}_2F_1$ representation of `shmaliyHyperTransferFn`** (Section 3, line 306):
$$H_m(z, N) = 1 - {}_2F_1\!\left(-m-1, m+1; N; \frac{z}{z-1}\right)
- (-1)^m \frac{m+1}{N} \frac{z^{1-N}}{z-1} \,
{}_2F_1\!\left(-m, m+2; N+1; \frac{1}{1-z}\right)$$
for $N \ge 1$ and $z \ne 0, 1$. -/
theorem shmaliyHyperTransferFn_eq_two_terminating2F1 (m N : ℕ) (hN : 1 ≤ N) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyHyperTransferFn m N z =
      1 - terminating2F1 (m + 1) ((m : K) + 1) (N : K) (z / (z - 1)) -
        (-1 : K) ^ m * (((m : K) + 1) / (N : K)) * (z ^ (1 - (N : ℤ)) / (z - 1)) *
          terminating2F1 m ((m : K) + 2) ((N : K) + 1) (1 / (1 - z)) := by
  have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m + 1 : K) ≠ 0 := by
    have : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this; exact this
  rw [shmaliyHyperTransferFn_eq_sum_terminating2F1 m N hN z hz0 hz1]
  have hsplit :
      ∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
            (ascPochhammer K k).eval 1) /
          ((k.factorial : K) * (ascPochhammer K k).eval 2 *
            (ascPochhammer K k).eval ((N : K) + 1))) *
        (z / (z - 1)) ^ k *
        (1 - z ^ (-(N : ℤ)) * ((ascPochhammer K k).eval ((N : K) + 1) / (k.factorial : K)) *
          terminating2F1 k (N : K) ((N : K) + 1) z⁻¹) =
      (∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
            (ascPochhammer K k).eval 1) /
          ((k.factorial : K) * (ascPochhammer K k).eval 2 *
            (ascPochhammer K k).eval ((N : K) + 1))) *
        (z / (z - 1)) ^ k) -
      z ^ (-(N : ℤ)) *
        ∑ k ∈ range (m + 1),
          (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
              (ascPochhammer K k).eval 1) /
            ((k.factorial : K) ^ 2 * (ascPochhammer K k).eval 2)) *
          (z / (z - 1)) ^ k *
          terminating2F1 k (N : K) ((N : K) + 1) z⁻¹ := by
    simp_rw [mul_sub, mul_one]; rw [sum_sub_distrib, mul_sum]; congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hNk := ascPochhammer_eval_natCast_succ_ne_zero (K := K) N k
    field_simp [hfk, hNk]
  rw [hsplit, mul_sub, sum_shmaliy_first_summation m N hN z hz0 hz1]
  have hz_pow : z ^ (-(N : ℤ)) * z = z ^ (1 - (N : ℤ)) := by
    rw [zpow_sub₀ hz0 1 (N : ℤ), zpow_one, zpow_neg]; ring
  have h1 : ((m + 1 : K) ^ 2 / (N : K)) * (z / (z - 1)) *
        (((N : K) / (m + 1 : K) ^ 2) * ((z - 1) / z) *
          (1 - terminating2F1 (m + 1) ((m : K) + 1) (N : K) (z / (z - 1)))) =
      1 - terminating2F1 (m + 1) ((m : K) + 1) (N : K) (z / (z - 1)) := by
    field_simp [hz0, hz_sub, hN0, hm1]
  rw [h1]; congr 1
  calc _ = (((m : K) + 1) / (N : K)) * ((z ^ (-(N : ℤ)) * z) / (z - 1)) *
          (((m : K) + 1) *
            ∑ k ∈ range (m + 1),
              (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
                  (ascPochhammer K k).eval 1) /
                ((k.factorial : K) ^ 2 * (ascPochhammer K k).eval 2)) *
              (z / (z - 1)) ^ k *
              terminating2F1 k (N : K) ((N : K) + 1) z⁻¹) := by field_simp [hz_sub, hN0]
    _ = _ := by rw [hz_pow, sum_shmaliy_second_summation m N hN z hz0 hz1]; ring

/-- **Two-term ${}_2F_1$ representation of $H_m(z, N)$** (Section 3, line 306) for
$N \ge m + 1$ with $|H_m(N)| \ne 0$ and $z \ne 0, 1$. -/
theorem shmaliyTransferFn_eq_two_terminating2F1 (m N : ℕ) (hmN : m + 1 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyTransferFn m N z =
      1 - terminating2F1 (m + 1) ((m : K) + 1) (N : K) (z / (z - 1)) -
        (-1 : K) ^ m * (((m : K) + 1) / (N : K)) * (z ^ (1 - (N : ℤ)) / (z - 1)) *
          terminating2F1 m ((m : K) + 2) ((N : K) + 1) (1 / (1 - z)) := by
  rw [shmaliyTransferFn_eq_shmaliyHyperTransferFn m N hmN hdet,
    shmaliyHyperTransferFn_eq_two_terminating2F1 m N (by omega) z hz0 hz1]

end HypergeometricReduction

section PfaffAndReversal

variable {K : Type*} [Field K] [CharZero K]

/-- **Pfaff-transformed representation of `shmaliyHyperTransferFn`** (Section 3, lines 311–312). -/
theorem shmaliyHyperTransferFn_pfaff (m N : ℕ) (hN : 1 ≤ N) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyHyperTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          terminating2F1 (m + 1) ((N : K) - m - 1) (N : K) z +
        (((m : K) + 1) / (N : K)) * z ^ (-(N : ℤ)) * (z / (1 - z)) ^ (m + 1) *
          terminating2F1 m ((N : K) - m - 1) ((N : K) + 1) z⁻¹ := by
  have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [shmaliyHyperTransferFn_eq_two_terminating2F1 m N hN z hz0 hz1]
  have hpf1 := terminating2F1_pfaff (m + 1) ((m : K) + 1) (N : K) (z / (z - 1))
    (fun h ↦ one_ne_zero (by
      have h2 := (div_eq_one_iff_eq hz_sub).mp h; linear_combination h2 : (1 : K) = 0))
    (ascPochhammer_eval_natCast_ne_zero N (m + 1) hN)
  rw [show 1 - z / (z - 1) = 1 / (1 - z) by field_simp [hz_sub, h1z]; ring,
    show (N : K) - ((m : K) + 1) = (N : K) - m - 1 by ring,
    show (z / (z - 1)) / (z / (z - 1) - 1) = z by field_simp [hz0, hz_sub]; ring] at hpf1
  have hpf2 := terminating2F1_pfaff m ((m : K) + 2) ((N : K) + 1) (1 / (1 - z))
    (fun h ↦ hz0 (by
      have h2 := (div_eq_one_iff_eq h1z).mp h; linear_combination h2 : z = 0))
    (ascPochhammer_eval_natCast_succ_ne_zero N m)
  rw [show 1 - 1 / (1 - z) = -(z / (1 - z)) by field_simp [h1z]; ring,
    show ((N : K) + 1) - ((m : K) + 2) = (N : K) - m - 1 by ring,
    show (1 / (1 - z)) / (1 / (1 - z) - 1) = z⁻¹ by field_simp [hz0, h1z]; ring,
    neg_pow] at hpf2
  have hz_pow : z ^ (1 - (N : ℤ)) = z ^ (-(N : ℤ)) * z := by
    rw [zpow_sub₀ hz0 1 (N : ℤ), zpow_one, zpow_neg]; ring
  rw [hpf1, hpf2, hz_pow, sub_eq_add_neg (1 - _)]
  congr 1
  have hneg_sq : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by rw [← pow_two, neg_one_pow_sq]
  have hstep : -(z / (z - 1)) = z / (1 - z) := by field_simp [hz_sub, h1z]; ring
  calc _ = ((-1 : K) ^ m * (-1 : K) ^ m) * (((m : K) + 1) / (N : K)) * z ^ (-(N : ℤ)) *
          (-(z / (z - 1)) * (z / (1 - z)) ^ m) *
          terminating2F1 m ((N : K) - m - 1) ((N : K) + 1) z⁻¹ := by ring
    _ = _ := by rw [hneg_sq, one_mul, hstep, ← pow_succ']

/-- **Pfaff-transformed representation of $H_m(z, N)$** (Section 3, lines 311–312):
$$H_m(z, N) = 1 - \left(\frac{1}{1-z}\right)^{m+1} {}_2F_1(-m-1, N-m-1; N; z)
+ \frac{m+1}{N} z^{-N} \left(\frac{z}{1-z}\right)^{m+1}
{}_2F_1\!\left(-m, N-m-1; N+1; \frac{1}{z}\right).$$ -/
theorem shmaliyTransferFn_pfaff (m N : ℕ) (hmN : m + 1 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          terminating2F1 (m + 1) ((N : K) - m - 1) (N : K) z +
        (((m : K) + 1) / (N : K)) * z ^ (-(N : ℤ)) * (z / (1 - z)) ^ (m + 1) *
          terminating2F1 m ((N : K) - m - 1) ((N : K) + 1) z⁻¹ := by
  rw [shmaliyTransferFn_eq_shmaliyHyperTransferFn m N hmN hdet,
    shmaliyHyperTransferFn_pfaff m N (by omega) z hz0 hz1]

/-- **Sum-reversal identity for the second ${}_2F_1$ term** (Section 3, line 316) for
$N \ge m + 2$ and $z \ne 0$. -/
theorem shmaliyTransferFn_reversal_second_term (m N : ℕ) (hN : m + 2 ≤ N) (z : K)
    (hz0 : z ≠ 0) :
    terminating2F1 m ((N : K) - m - 1) ((N : K) + 1) z⁻¹ =
      ((ascPochhammer K m).eval ((N : K) - m - 1) /
          (ascPochhammer K m).eval ((N : K) + 1)) *
        (-z⁻¹) ^ m * terminating2F1 m (-(N : K) - m) (2 - (N : K)) z := by
  have ha_ne : (ascPochhammer K m).eval ((N : K) - m - 1) ≠ 0 := by
    rw [show (N : K) - m - 1 = ((N - m - 1 : ℕ) : K) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
    exact ascPochhammer_eval_natCast_ne_zero (N - m - 1) m (by omega)
  have hrev := terminating2F1_reversal m ((N : K) - m - 1) ((N : K) + 1) z⁻¹
    (inv_ne_zero hz0) ha_ne (ascPochhammer_eval_natCast_succ_ne_zero N m)
  rw [inv_inv, show 1 - ((N : K) + 1) - (m : K) = -(N : K) - m by ring,
    show 1 - ((N : K) - m - 1) - (m : K) = 2 - (N : K) by ring] at hrev
  exact hrev

/-- **Combined Pfaff and reversal form of `shmaliyHyperTransferFn`** (Section 3, lines 322–325)
over any characteristic-zero field `K` for $N \ge m + 2$ and $z \ne 0, 1$. -/
theorem shmaliyHyperTransferFn_pfaff_reversal (m N : ℕ) (hN : m + 2 ≤ N) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyHyperTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          terminating2F1 (m + 1) ((N : K) - m - 1) (N : K) z +
        z ^ (1 - (N : ℤ)) * (1 / (1 - z)) ^ (m + 1) *
          (((m : K) + 1) * (ascPochhammer K m).eval ((N : K) - m - 1) /
            (ascPochhammer K (m + 1)).eval (N : K)) *
          (-1 : K) ^ m * terminating2F1 m (-(N : K) - m) (2 - (N : K)) z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [shmaliyHyperTransferFn_pfaff m N (by omega) z hz0 hz1,
    shmaliyTransferFn_reversal_second_term m N hN z hz0]
  congr 1
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm_ne := ascPochhammer_eval_natCast_succ_ne_zero (K := K) N m
  have hpow : z ^ (-(N : ℤ)) * (z / (1 - z)) ^ (m + 1) * (-z⁻¹) ^ m =
      z ^ (1 - (N : ℤ)) * (1 / (1 - z)) ^ (m + 1) * (-1 : K) ^ m := by
    have hz1N : z ^ (1 - (N : ℤ)) = z ^ (-(N : ℤ)) * z := by
      rw [zpow_sub₀ hz0 1 (N : ℤ), zpow_one, zpow_neg]; ring
    rw [hz1N, div_pow, one_div, inv_pow, neg_pow, inv_pow, pow_succ' z m]; field_simp [hz0, h1z]
  calc _ = (z ^ (-(N : ℤ)) * (z / (1 - z)) ^ (m + 1) * (-z⁻¹) ^ m) *
        (((m : K) + 1) * (ascPochhammer K m).eval ((N : K) - m - 1) /
          ((N : K) * (ascPochhammer K m).eval ((N : K) + 1))) *
        terminating2F1 m (-(N : K) - m) (2 - (N : K)) z := by field_simp [hN0, hNm_ne]
    _ = _ := by rw [hpow, ← ascPochhammer_eval_succ_left m (N : K)]; ring

/-- **Combined Pfaff and reversal form of $H_m(z, N)$** (Section 3, lines 322–325) over any
characteristic-zero field `K` for $N \ge m + 2$, $|H_m(N)| \ne 0$, and $z \ne 0, 1$. -/
theorem shmaliyTransferFn_pfaff_reversal (m N : ℕ) (hN : m + 2 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          terminating2F1 (m + 1) ((N : K) - m - 1) (N : K) z +
        z ^ (1 - (N : ℤ)) * (1 / (1 - z)) ^ (m + 1) *
          (((m : K) + 1) * (ascPochhammer K m).eval ((N : K) - m - 1) /
            (ascPochhammer K (m + 1)).eval (N : K)) *
          (-1 : K) ^ m * terminating2F1 m (-(N : K) - m) (2 - (N : K)) z := by
  rw [shmaliyTransferFn_eq_shmaliyHyperTransferFn m N (by omega) hdet,
    shmaliyHyperTransferFn_pfaff_reversal m N hN z hz0 hz1]

/-- **Gamma-function form of `shmaliyHyperTransferFn_pfaff_reversal`** over `ℂ` (Section 3,
lines 322–325). -/
theorem shmaliyHyperTransferFn_pfaff_reversal_complex (m N : ℕ) (hN : m + 2 ≤ N) (z : ℂ)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyHyperTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          terminating2F1 (m + 1) ((N : ℂ) - m - 1) (N : ℂ) z +
        z ^ (1 - (N : ℤ)) * (1 / (1 - z)) ^ (m + 1) *
          (((m : ℂ) + 1) * Complex.Gamma (N : ℂ) * Complex.Gamma ((N : ℂ) - 1) /
            (Complex.Gamma ((N : ℂ) - m - 1) * Complex.Gamma ((N : ℂ) + m + 1))) *
          (-1 : ℂ) ^ m * terminating2F1 m (-(N : ℂ) - m) (2 - (N : ℂ)) z := by
  have hN_re : (0 : ℝ) < (N : ℂ).re := by simp; omega
  have hNm1_re : (0 : ℝ) < ((N : ℂ) - m - 1).re := by
    simp; linarith [show (m + 2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hNm1_add_re : (0 : ℝ) < ((N : ℂ) + m + 1).re := by simp; linarith
  rw [shmaliyHyperTransferFn_pfaff_reversal m N hN z hz0 hz1,
    complex_ascPochhammer_eq_Gamma_div (m + 1) (N : ℂ) hN_re,
    complex_ascPochhammer_eq_Gamma_div m ((N : ℂ) - m - 1) hNm1_re]
  have hG1 := complex_Gamma_ne_zero_of_re_pos (N : ℂ) hN_re
  have hG2 := complex_Gamma_ne_zero_of_re_pos ((N : ℂ) - m - 1) hNm1_re
  have hG3 := complex_Gamma_ne_zero_of_re_pos ((N : ℂ) + m + 1) hNm1_add_re
  rw [show (N : ℂ) + ((m + 1 : ℕ) : ℂ) = (N : ℂ) + m + 1 by push_cast; ring,
    show (N : ℂ) - m - 1 + (m : ℂ) = (N : ℂ) - 1 by ring]
  congr 1; field_simp [hG1, hG2, hG3]

/-- **Gamma-function form of `shmaliyTransferFn_pfaff_reversal`** over `ℂ` (Section 3,
lines 322–325), unconditional for all $N \ge m + 2$. -/
theorem shmaliyTransferFn_pfaff_reversal_complex (m N : ℕ) (hN : m + 2 ≤ N) (z : ℂ)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          terminating2F1 (m + 1) ((N : ℂ) - m - 1) (N : ℂ) z +
        z ^ (1 - (N : ℤ)) * (1 / (1 - z)) ^ (m + 1) *
          (((m : ℂ) + 1) * Complex.Gamma (N : ℂ) * Complex.Gamma ((N : ℂ) - 1) /
            (Complex.Gamma ((N : ℂ) - m - 1) * Complex.Gamma ((N : ℂ) + m + 1))) *
          (-1 : ℂ) ^ m * terminating2F1 m (-(N : ℂ) - m) (2 - (N : ℂ)) z := by
  rw [shmaliyTransferFn_complex_eq_shmaliyHyperTransferFn m N (by omega),
    shmaliyHyperTransferFn_pfaff_reversal_complex m N hN z hz0 hz1]

end PfaffAndReversal

section JacobiRepresentation

variable {K : Type*} [Field K] [CharZero K]

private lemma jacobiPoly_eval_eq_terminating2F1 (α β : K) (n : ℕ)
    (hα : ∀ k < n, α + 1 + k ≠ 0) (x : K) :
    (jacobiPoly K α β n).eval x = Ring.choose (α + n) n *
      terminating2F1 n ((n : K) + α + β + 1) (α + 1) ((1 - x) / 2) := by
  rw [jacobiPoly_eq_sum_sub_one, eval_finsetSum, terminating2F1_eq_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpoch_c : (ascPochhammer K j).eval (α + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, hkc⟩; exact hα k (lt_of_lt_of_le hk hjn) (by linear_combination hkc)
  have hj_ne : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hnj_ne : ((n - j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  have hdesc : (n.descFactorial j : K) * ((n - j).factorial : K) = (n.factorial : K) := by
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j.factorial),
        Nat.choose_mul_factorial_mul_factorial hjn] :
      n.descFactorial j * (n - j).factorial = n.factorial)
  have hfac_choose : ∀ (r : K) (m : ℕ),
      (m.factorial : K) * Ring.choose (r + m - 1) m = (ascPochhammer K m).eval r := fun r m ↦ by
    have h1 : (m.factorial : K) * Ring.multichoose r m = (ascPochhammer ℕ m).smeval r := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
  have hb_eq : (ascPochhammer K j).eval ((n : K) + α + β + 1) =
      (j.factorial : K) * Ring.choose (n + α + β + j) j := by
    rw [← hfac_choose ((n : K) + α + β + 1) j,
      show (n : K) + α + β + 1 + j - 1 = n + α + β + j by ring]
  have hc_split : (ascPochhammer K j).eval (α + 1) *
      (((n - j).factorial : K) * Ring.choose (α + n) (n - j)) =
      (n.factorial : K) * Ring.choose (α + n) n := by
    rw [show α + n = (α + 1) + n - 1 by ring, hfac_choose (α + 1) n,
      show (α + 1) + n - 1 = (α + 1 + j) + ((n - j : ℕ) : K) - 1 by
        rw [Nat.cast_sub hjn]; ring,
      hfac_choose (α + 1 + j) (n - j)]
    have hmul := congrArg (eval (α + 1)) (ascPochhammer_mul K j (n - j))
    rwa [eval_mul, show (X + (j : K[X])) = (X + (j : ℕ[X])).map (algebraMap ℕ K) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast, Nat.add_sub_of_le hjn] at hmul
  have hnum : Ring.choose (α + n) (n - j) * (ascPochhammer K j).eval (α + 1) =
      Ring.choose (α + n) n * (n.descFactorial j : K) := by
    refine mul_right_cancel₀ hnj_ne ?_
    rw [mul_comm (Ring.choose (α + n) (n - j)), mul_assoc _ _ ((n - j).factorial : K),
      mul_comm _ ((n - j).factorial : K), hc_split, ← hdesc]; ring
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [show (2 : K)⁻¹ * (x - 1) = -((1 - x) / 2) by ring, neg_pow]
  have hscalar : Ring.choose (α + n) (n - j) * Ring.choose (n + α + β + j) j * (-1 : K) ^ j =
      Ring.choose (α + n) n * (((ascPochhammer K j).eval (-(n : K)) *
        (ascPochhammer K j).eval ((n : K) + α + β + 1)) /
        ((j.factorial : K) * (ascPochhammer K j).eval (α + 1))) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial, hb_eq]
    field_simp [hpoch_c, hj_ne]; linear_combination Ring.choose (n + α + β + j) j * hnum
  linear_combination (((1 - x) / 2) ^ j) * hscalar

/-- **First Jacobi polynomial identity** (Section 3, line 329):
$${}_2F_1(-m-1, N-m-1; N; z) =
\frac{(m+1)!}{(N)_{m+1}} P_{m+1}^{(N-1, -2-2m)}(1 - 2z).$$ -/
theorem terminating2F1_eq_jacobiPoly_first (m N : ℕ) (hN : 1 ≤ N) (z : K) :
    terminating2F1 (m + 1) ((N : K) - m - 1) (N : K) z =
      (((m + 1).factorial : K) / (ascPochhammer K (m + 1)).eval (N : K)) *
        (jacobiPoly K ((N : K) - 1) (-2 - 2 * (m : K)) (m + 1)).eval (1 - 2 * z) := by
  have hjac := jacobiPoly_eval_eq_terminating2F1 ((N : K) - 1) (-2 - 2 * (m : K)) (m + 1)
    (fun k _ ↦ by
      rw [show (N : K) - 1 + 1 + (k : K) = ((N + k : ℕ) : K) by push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega))
    (1 - 2 * z)
  rw [show ((m + 1 : ℕ) : K) + ((N : K) - 1) + (-2 - 2 * (m : K)) + 1 = (N : K) - m - 1 by
      push_cast; ring,
    show ((N : K) - 1) + 1 = (N : K) by ring, show (1 - (1 - 2 * z)) / 2 = z by ring] at hjac
  have hfac : ((m + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
  have hchoose : Ring.choose (((N : K) - 1) + ((m + 1 : ℕ) : K)) (m + 1) =
      (ascPochhammer K (m + 1)).eval (N : K) / ((m + 1).factorial : K) := by
    have h1 : ((m + 1).factorial : K) * Ring.multichoose (N : K) (m + 1) =
        (ascPochhammer ℕ (m + 1)).smeval (N : K) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (N : K) (m + 1)
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show (N : K) + ((m + 1 : ℕ) : K) - 1 = ((N : K) - 1) + ((m + 1 : ℕ) : K) by ring] at h1
    rw [eq_div_iff hfac, mul_comm]; exact h1
  rw [hjac, hchoose]
  field_simp [ascPochhammer_eval_natCast_ne_zero (K := K) N (m + 1) hN, hfac]

/-- **Second Jacobi polynomial identity** (Section 3, line 331):
$${}_2F_1(-m, -N-m; 2-N; z) =
(-1)^m \frac{m!}{(N-m-1)_m} P_m^{(1-N, -2-2m)}(1 - 2z).$$ -/
theorem terminating2F1_eq_jacobiPoly_second (m N : ℕ) (hN : m + 2 ≤ N) (z : K) :
    terminating2F1 m (-(N : K) - m) (2 - (N : K)) z =
      (-1 : K) ^ m * ((m.factorial : K) / (ascPochhammer K m).eval ((N : K) - m - 1)) *
        (jacobiPoly K (1 - (N : K)) (-2 - 2 * (m : K)) m).eval (1 - 2 * z) := by
  have hjac := jacobiPoly_eval_eq_terminating2F1 (1 - (N : K)) (-2 - 2 * (m : K)) m
    (fun k hk ↦ by
      rw [show 1 - (N : K) + 1 + (k : K) = -(((N - 2 - k : ℕ) : K)) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
      exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
    (1 - 2 * z)
  rw [show (m : K) + (1 - (N : K)) + (-2 - 2 * (m : K)) + 1 = -(N : K) - m by ring,
    show (1 - (N : K)) + 1 = 2 - (N : K) by ring, show (1 - (1 - 2 * z)) / 2 = z by ring] at hjac
  have hfac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hchoose : Ring.choose ((1 - (N : K)) + (m : K)) m =
      (-1 : K) ^ m * ((ascPochhammer K m).eval ((N : K) - m - 1) / (m.factorial : K)) := by
    have h1 : (m.factorial : K) * Ring.multichoose (2 - (N : K)) m =
        (ascPochhammer ℕ m).smeval (2 - (N : K)) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2 - (N : K)) m
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show (2 - (N : K)) + (m : K) - 1 = (1 - (N : K)) + (m : K) by ring] at h1
    have hrefl : (ascPochhammer K m).eval (2 - (N : K)) =
        (-1 : K) ^ m * (ascPochhammer K m).eval ((N : K) - m - 1) := by
      simpa only [show 1 - ((N : K) - m - 1) - (m : K) = 2 - (N : K) by ring] using
        ascPochhammer_eval_one_sub_sub_nat m ((N : K) - m - 1)
    rw [hrefl] at h1; field_simp [hfac]; linear_combination h1
  have hPoch : (ascPochhammer K m).eval ((N : K) - m - 1) ≠ 0 := by
    rw [show (N : K) - m - 1 = ((N - m - 1 : ℕ) : K) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
    exact ascPochhammer_eval_natCast_ne_zero (N - m - 1) m (by omega)
  rw [hjac, hchoose]; field_simp [hPoch, hfac]; rw [neg_one_pow_sq]; ring

/-- **Gamma-function `ordinaryHypergeometric` form of the first Jacobi identity** over `ℂ`
(Section 3, line 329). -/
theorem ordinaryHypergeometric_eq_jacobiPoly_first_complex (m N : ℕ) (hN : 1 ≤ N) (z : ℂ) :
    ordinaryHypergeometric (-((m + 1 : ℕ) : ℂ)) ((N : ℂ) - m - 1) (N : ℂ) z =
      (Complex.Gamma (N : ℂ) * Complex.Gamma ((m : ℂ) + 2) /
          Complex.Gamma ((N : ℂ) + m + 1)) *
        (jacobiPoly ℂ ((N : ℂ) - 1) (-2 - 2 * (m : ℂ)) (m + 1)).eval (1 - 2 * z) := by
  have hN_re : (0 : ℝ) < (N : ℂ).re := by simp; omega
  have hNm1_re : (0 : ℝ) < ((N : ℂ) + m + 1).re := by simp; linarith
  rw [← terminating2F1_eq_ordinaryHypergeometric, terminating2F1_eq_jacobiPoly_first m N hN z,
    complex_ascPochhammer_eq_Gamma_div (m + 1) (N : ℂ) hN_re]
  have hfac : (((m + 1).factorial : ℕ) : ℂ) = Complex.Gamma ((m : ℂ) + 2) := by
    have h := Complex.Gamma_nat_eq_factorial (m + 1)
    push_cast at h; rw [show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring] at h; exact h.symm
  have hG1 := complex_Gamma_ne_zero_of_re_pos (N : ℂ) hN_re
  have hG2 := complex_Gamma_ne_zero_of_re_pos ((N : ℂ) + m + 1) hNm1_re
  rw [hfac, show (N : ℂ) + ((m + 1 : ℕ) : ℂ) = (N : ℂ) + m + 1 by push_cast; ring]
  field_simp [hG1, hG2]

/-- **Gamma-function `ordinaryHypergeometric` form of the second Jacobi identity** over `ℂ`
(Section 3, line 331). -/
theorem ordinaryHypergeometric_eq_jacobiPoly_second_complex (m N : ℕ) (hN : m + 2 ≤ N) (z : ℂ) :
    ordinaryHypergeometric (-(m : ℂ)) (-(N : ℂ) - m) (2 - (N : ℂ)) z =
      (-1 : ℂ) ^ m *
        (Complex.Gamma ((N : ℂ) - m - 1) * Complex.Gamma ((m : ℂ) + 1) /
          Complex.Gamma ((N : ℂ) - 1)) *
        (jacobiPoly ℂ (1 - (N : ℂ)) (-2 - 2 * (m : ℂ)) m).eval (1 - 2 * z) := by
  have hNm1_re : (0 : ℝ) < ((N : ℂ) - m - 1).re := by
    simp; linarith [show (m + 2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hN1_re : (0 : ℝ) < ((N : ℂ) - 1).re := by
    simp; linarith [show (m + 2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  rw [← terminating2F1_eq_ordinaryHypergeometric, terminating2F1_eq_jacobiPoly_second m N hN z,
    complex_ascPochhammer_eq_Gamma_div m ((N : ℂ) - m - 1) hNm1_re]
  have hG1 := complex_Gamma_ne_zero_of_re_pos ((N : ℂ) - m - 1) hNm1_re
  have hG2 := complex_Gamma_ne_zero_of_re_pos ((N : ℂ) - 1) hN1_re
  rw [← Complex.Gamma_nat_eq_factorial m, show (N : ℂ) - m - 1 + (m : ℂ) = (N : ℂ) - 1 by ring]
  field_simp [hG1, hG2]

/-- **Main Theorem of Section 3 (Jacobi polynomial form of `shmaliyHyperTransferFn`, line 336)**
over any characteristic-zero field `K`:
$$H_m(z, N) = 1 - \left(\frac{1}{1-z}\right)^{m+1} \frac{(m+1)!}{(N)_{m+1}}
\left[P_{m+1}^{(N-1, -2-2m)}(1 - 2z) - z^{1-N} P_m^{(1-N, -2-2m)}(1 - 2z)\right]$$
for $N \ge m + 2$ and $z \ne 0, 1$. -/
theorem shmaliyHyperTransferFn_eq_jacobiPoly (m N : ℕ) (hN : m + 2 ≤ N) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyHyperTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          (((m + 1).factorial : K) / (ascPochhammer K (m + 1)).eval (N : K)) *
          ((jacobiPoly K ((N : K) - 1) (-2 - 2 * (m : K)) (m + 1)).eval (1 - 2 * z) -
            z ^ (1 - (N : ℤ)) *
              (jacobiPoly K (1 - (N : K)) (-2 - 2 * (m : K)) m).eval (1 - 2 * z)) := by
  rw [shmaliyHyperTransferFn_pfaff_reversal m N hN z hz0 hz1,
    terminating2F1_eq_jacobiPoly_first m N (by omega) z,
    terminating2F1_eq_jacobiPoly_second m N hN z]
  have hPoch_m : (ascPochhammer K m).eval ((N : K) - m - 1) ≠ 0 := by
    rw [show (N : K) - m - 1 = ((N - m - 1 : ℕ) : K) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
    exact ascPochhammer_eval_natCast_ne_zero (N - m - 1) m (by omega)
  have hPoch_N := ascPochhammer_eval_natCast_ne_zero (K := K) N (m + 1) (by omega)
  have hfac_m1 : ((m + 1).factorial : K) = ((m : K) + 1) * (m.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hsecond :
      z ^ (1 - (N : ℤ)) * (1 / (1 - z)) ^ (m + 1) *
        (((m : K) + 1) * (ascPochhammer K m).eval ((N : K) - m - 1) /
          (ascPochhammer K (m + 1)).eval (N : K)) *
        (-1 : K) ^ m *
        ((-1 : K) ^ m * ((m.factorial : K) / (ascPochhammer K m).eval ((N : K) - m - 1)) *
          (jacobiPoly K (1 - (N : K)) (-2 - 2 * (m : K)) m).eval (1 - 2 * z)) =
      (1 / (1 - z)) ^ (m + 1) *
        (((m + 1).factorial : K) / (ascPochhammer K (m + 1)).eval (N : K)) *
        (z ^ (1 - (N : ℤ)) *
          (jacobiPoly K (1 - (N : K)) (-2 - 2 * (m : K)) m).eval (1 - 2 * z)) := by
    calc _ = ((-1 : K) ^ m * (-1 : K) ^ m) *
          ((ascPochhammer K m).eval ((N : K) - m - 1) /
            (ascPochhammer K m).eval ((N : K) - m - 1)) *
          (1 / (1 - z)) ^ (m + 1) *
          ((((m : K) + 1) * (m.factorial : K)) / (ascPochhammer K (m + 1)).eval (N : K)) *
          (z ^ (1 - (N : ℤ)) *
            (jacobiPoly K (1 - (N : K)) (-2 - 2 * (m : K)) m).eval (1 - 2 * z)) := by
          field_simp [hPoch_m, hPoch_N]
      _ = _ := by rw [← pow_two, neg_one_pow_sq, div_self hPoch_m, hfac_m1]; ring
  rw [hsecond]; ring

/-- **Main Theorem of Section 3 (Jacobi polynomial transfer function, line 336)** over any
characteristic-zero field `K` for $N \ge m + 2$, $|H_m(N)| \ne 0$, and $z \ne 0, 1$. -/
theorem shmaliyTransferFn_eq_jacobiPoly (m N : ℕ) (hN : m + 2 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (z : K)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          (((m + 1).factorial : K) / (ascPochhammer K (m + 1)).eval (N : K)) *
          ((jacobiPoly K ((N : K) - 1) (-2 - 2 * (m : K)) (m + 1)).eval (1 - 2 * z) -
            z ^ (1 - (N : ℤ)) *
              (jacobiPoly K (1 - (N : K)) (-2 - 2 * (m : K)) m).eval (1 - 2 * z)) := by
  rw [shmaliyTransferFn_eq_shmaliyHyperTransferFn m N (by omega) hdet,
    shmaliyHyperTransferFn_eq_jacobiPoly m N hN z hz0 hz1]

/-- **Main Theorem of Section 3 over `ℂ` with `Complex.Gamma` prefactor** for
`shmaliyHyperTransferFn` (line 336). -/
theorem shmaliyHyperTransferFn_eq_jacobiPoly_complex (m N : ℕ) (hN : m + 2 ≤ N) (z : ℂ)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyHyperTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          (Complex.Gamma (N : ℂ) * Complex.Gamma ((m : ℂ) + 2) /
            Complex.Gamma ((N : ℂ) + m + 1)) *
          ((jacobiPoly ℂ ((N : ℂ) - 1) (-2 - 2 * (m : ℂ)) (m + 1)).eval (1 - 2 * z) -
            z ^ (1 - (N : ℤ)) *
              (jacobiPoly ℂ (1 - (N : ℂ)) (-2 - 2 * (m : ℂ)) m).eval (1 - 2 * z)) := by
  have hN_re : (0 : ℝ) < (N : ℂ).re := by simp; omega
  have hNm1_re : (0 : ℝ) < ((N : ℂ) + m + 1).re := by simp; linarith
  rw [shmaliyHyperTransferFn_eq_jacobiPoly m N hN z hz0 hz1,
    complex_ascPochhammer_eq_Gamma_div (m + 1) (N : ℂ) hN_re]
  have hfac : (((m + 1).factorial : ℕ) : ℂ) = Complex.Gamma ((m : ℂ) + 2) := by
    have h := Complex.Gamma_nat_eq_factorial (m + 1)
    push_cast at h; rw [show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring] at h; exact h.symm
  have hG1 := complex_Gamma_ne_zero_of_re_pos (N : ℂ) hN_re
  have hG2 := complex_Gamma_ne_zero_of_re_pos ((N : ℂ) + m + 1) hNm1_re
  rw [hfac, show (N : ℂ) + ((m + 1 : ℕ) : ℂ) = (N : ℂ) + m + 1 by push_cast; ring]
  field_simp [hG1, hG2]

/-- **Main Theorem of Section 3 over `ℂ` with `Complex.Gamma` prefactor** (line 336),
unconditional for all $N \ge m + 2$:
$$H_m(z, N) = 1 - \left(\frac{1}{1-z}\right)^{m+1}
\frac{\Gamma(N)\Gamma(m+2)}{\Gamma(N+m+1)}
\left[P_{m+1}^{(N-1, -2-2m)}(1 - 2z) - z^{1-N} P_m^{(1-N, -2-2m)}(1 - 2z)\right].$$ -/
theorem shmaliyTransferFn_eq_jacobiPoly_complex (m N : ℕ) (hN : m + 2 ≤ N) (z : ℂ)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    shmaliyTransferFn m N z =
      1 - (1 / (1 - z)) ^ (m + 1) *
          (Complex.Gamma (N : ℂ) * Complex.Gamma ((m : ℂ) + 2) /
            Complex.Gamma ((N : ℂ) + m + 1)) *
          ((jacobiPoly ℂ ((N : ℂ) - 1) (-2 - 2 * (m : ℂ)) (m + 1)).eval (1 - 2 * z) -
            z ^ (1 - (N : ℤ)) *
              (jacobiPoly ℂ (1 - (N : ℂ)) (-2 - 2 * (m : ℂ)) m).eval (1 - 2 * z)) := by
  rw [shmaliyTransferFn_complex_eq_shmaliyHyperTransferFn m N (by omega),
    shmaliyHyperTransferFn_eq_jacobiPoly_complex m N hN z hz0 hz1]

end JacobiRepresentation

section FrequencyResponse

/-- **Frequency response of `shmaliyHyperTransferFn`** (Section 3, line 341). -/
theorem shmaliyHyperTransferFn_exp_freq (m N : ℕ) (hN : m + 2 ≤ N) (ω T : ℝ)
    (hexp : Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) ≠ 1) :
    shmaliyHyperTransferFn m N (Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))) =
      1 - (1 / (1 - Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)))) ^ (m + 1) *
          (Complex.Gamma (N : ℂ) * Complex.Gamma ((m : ℂ) + 2) /
            Complex.Gamma ((N : ℂ) + m + 1)) *
          ((jacobiPoly ℂ ((N : ℂ) - 1) (-2 - 2 * (m : ℂ)) (m + 1)).eval
              (1 - 2 * Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))) -
            Complex.exp (Complex.I * (1 - (N : ℂ)) * (ω : ℂ) * (T : ℂ)) *
              (jacobiPoly ℂ (1 - (N : ℂ)) (-2 - 2 * (m : ℂ)) m).eval
                (1 - 2 * Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)))) := by
  let z : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))
  have hzpow : z ^ (1 - (N : ℤ)) =
      Complex.exp (Complex.I * (1 - (N : ℂ)) * (ω : ℂ) * (T : ℂ)) := by
    dsimp only [z]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  change shmaliyHyperTransferFn m N z =
    1 - (1 / (1 - z)) ^ (m + 1) *
        (Complex.Gamma (N : ℂ) * Complex.Gamma ((m : ℂ) + 2) /
          Complex.Gamma ((N : ℂ) + m + 1)) *
        ((jacobiPoly ℂ ((N : ℂ) - 1) (-2 - 2 * (m : ℂ)) (m + 1)).eval (1 - 2 * z) -
          Complex.exp (Complex.I * (1 - (N : ℂ)) * (ω : ℂ) * (T : ℂ)) *
            (jacobiPoly ℂ (1 - (N : ℂ)) (-2 - 2 * (m : ℂ)) m).eval (1 - 2 * z))
  rw [shmaliyHyperTransferFn_eq_jacobiPoly_complex m N hN z (Complex.exp_ne_zero _) hexp, hzpow]

/-- **Frequency response of the UFIR Shmaliy transfer function** (Section 3, line 341),
unconditional for all $N \ge m + 2$: specializing $z = e^{j\omega T}$ (with $e^{j\omega T} \ne 1$)
yields
$$H_m(\omega T, N) = 1 - \left(\frac{1}{1 - e^{j\omega T}}\right)^{m+1}
\frac{\Gamma(N)\Gamma(m+2)}{\Gamma(N+m+1)}
\left[P_{m+1}^{(N-1,-2-2m)}(1 - 2e^{j\omega T}) -
e^{j(1-N)\omega T} P_m^{(1-N,-2-2m)}(1 - 2e^{j\omega T})\right].$$ -/
theorem shmaliyTransferFn_exp_freq (m N : ℕ) (hN : m + 2 ≤ N) (ω T : ℝ)
    (hexp : Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) ≠ 1) :
    shmaliyTransferFn m N (Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))) =
      1 - (1 / (1 - Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)))) ^ (m + 1) *
          (Complex.Gamma (N : ℂ) * Complex.Gamma ((m : ℂ) + 2) /
            Complex.Gamma ((N : ℂ) + m + 1)) *
          ((jacobiPoly ℂ ((N : ℂ) - 1) (-2 - 2 * (m : ℂ)) (m + 1)).eval
              (1 - 2 * Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))) -
            Complex.exp (Complex.I * (1 - (N : ℂ)) * (ω : ℂ) * (T : ℂ)) *
              (jacobiPoly ℂ (1 - (N : ℂ)) (-2 - 2 * (m : ℂ)) m).eval
                (1 - 2 * Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)))) := by
  rw [shmaliyTransferFn_complex_eq_shmaliyHyperTransferFn m N (by omega),
    shmaliyHyperTransferFn_exp_freq m N hN ω T hexp]

end FrequencyResponse

end Papers.arxiv_2106_15455

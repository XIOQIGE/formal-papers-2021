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

public import Papers.arxiv_2106_15455.ShmaliyPolynomials
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Discrete Orthogonality of Hahn and Shmaliy Polynomials

This module establishes the discrete orthogonality and squared-norm formulas for the Hahn
polynomials $Q_m(x; \alpha, \beta, M)$ and deduces the moment-vanishing property of the
hypergeometric representation `(2.2)`, the equivalence between the Hankel-determinant Shmaliy
polynomial `shmaliyPoly` and `(2.2)` `shmaliyHyper22`, and the discrete orthogonality and
squared-norm formulas $(d_m)^2$ for the Shmaliy polynomials $h_m(n, N)$ from Section 2 of Enno
Diekema, *"The orthogonal Shmaliy polynomials are Hahn polynomials"* (`arXiv:2106.15455v1`).

## Main declarations

* `Papers.«arxiv-2106.15455».hahn_inner_poly_lt_eq_zero`,
  `Papers.«arxiv-2106.15455».hahn_norm_sq`.
* `Papers.«arxiv-2106.15455».shmaliyHyper22_moment_eq_zero`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_eq_shmaliyHyper22`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_real_eq_shmaliyHyper22`.
* `Papers.«arxiv-2106.15455».shmaliyWeight`, `Papers.«arxiv-2106.15455».shmaliyNormSq`,
  `Papers.«arxiv-2106.15455».shmaliyNormSq_eq_gamma`.
* `Papers.«arxiv-2106.15455».shmaliyHyper22_orthogonality_ne`,
  `Papers.«arxiv-2106.15455».shmaliyHyper22_orthogonality_self`,
  `Papers.«arxiv-2106.15455».shmaliy_orthogonality_ne`,
  `Papers.«arxiv-2106.15455».shmaliy_orthogonality_self`.

## Source correspondence

Source file: `Ufir.tex` (`arXiv:2106.15455v1`, Section 2):
* Unlabelled display on line 118: `shmaliyHyper22_moment_eq_zero`.
* Unlabelled displays on lines 123–131: `shmaliyWeight`, `shmaliyNormSq`,
  `shmaliyNormSq_eq_gamma`, `shmaliyHyper22_orthogonality_ne`,
  `shmaliyHyper22_orthogonality_self`, `shmaliy_orthogonality_ne`, `shmaliy_orthogonality_self`.

## Formalization notes

* Line 131: the first expression for $(d_m)^2$ prints $(N - m - 1)$ instead of $(N - m - 1)_m$,
  whereas the Gamma expression immediately following it matches $(N - m - 1)_m$
  (`shmaliyNormSq`, `shmaliyNormSq_eq_gamma`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2106_15455

open Finset Polynomial Hypergeometric
open scoped Nat

section Helpers

private lemma ascPochhammer_eval_natCast_eq_ascFactorial {R : Type*} [CommSemiring R] (n k : ℕ) :
    (ascPochhammer R k).eval (n : R) = (n.ascFactorial k : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_eval_add k 1 (n : R), ih, ascPochhammer_one, eval_X,
      Nat.ascFactorial_succ, Nat.cast_mul]; push_cast; ring

private lemma ascFactorial_mul_factorial (n k : ℕ) :
    (n + 1).ascFactorial k * n.factorial = (n + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ]
    calc (n + 1 + k) * (n + 1).ascFactorial k * n.factorial
        = ((n + 1).ascFactorial k * n.factorial) * (n + 1 + k) := by ring
      _ = (n + k + 1) * (n + k).factorial := by rw [ih]; ring
      _ = (n + (k + 1)).factorial := by rw [← Nat.factorial_succ]; ring_nf

private lemma descFactorial_mul_factorial {n k : ℕ} (hkn : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : n - k ≠ 0 := by omega
    have hsub2 : n - k - 1 = n - (k + 1) := by omega
    calc n.descFactorial (k + 1) * (n - (k + 1)).factorial
        = n.descFactorial k * ((n - k) * (n - k - 1).factorial) := by
            rw [Nat.descFactorial_succ, hsub2]; ring
      _ = n.descFactorial k * (n - k).factorial := by rw [Nat.mul_factorial_pred hsub]
      _ = n.factorial := ih (by omega)

private lemma ascPochhammer_eval_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    (m a : ℕ) (ha : 0 < a) : (ascPochhammer K m).eval (a : K) ≠ 0 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_eval_succ_left]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)) ?_
    simpa [Nat.cast_add] using ih (a + 1) (Nat.succ_pos a)

private lemma ascPochhammer_eval_neg_natCast_ne_zero_of_lt {K : Type*} [Field K] [CharZero K]
    (m a : ℕ) (hma : m ≤ a) : (ascPochhammer K m).eval (-(a : K)) ≠ 0 := by
  rw [show -(a : K) = 1 - ((a + 1 - m : ℕ) : K) - (m : K) by
    rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring, ascPochhammer_eval_one_sub_sub_nat]
  exact mul_ne_zero (pow_ne_zero m (by norm_num))
    (ascPochhammer_eval_natCast_ne_zero m (a + 1 - m) (by omega))

private lemma ascPochhammer_eval_two_eq_factorial {K : Type*} [Field K] (k : ℕ) :
    (ascPochhammer K k).eval (2 : K) = ((k + 1).factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_eval_add k 1 (2 : K), ih, ascPochhammer_one, eval_X,
      Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul]; push_cast; ring

private lemma ascPochhammer_eval_one_eq_factorial {K : Type*} [Field K] (k : ℕ) :
    (ascPochhammer K k).eval (1 : K) = (k.factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_eval_add k 1 (1 : K), ih, ascPochhammer_one, eval_X,
      Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma ascPochhammer_eval_zero_of_pos {R : Type*} [CommRing R] {k : ℕ} (hk : 0 < k) :
    (ascPochhammer R k).eval (0 : R) = 0 := by
  cases k with | zero => omega | succ k => simp [ascPochhammer_eval_succ_left]

private lemma ascPochhammer_eval_neg_of_lt {R : Type*} [CommRing R] {n k : ℕ} (hnk : n < k) :
    (ascPochhammer R k).eval (-(n : R)) = 0 := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_zero_iff_lt.mpr hnk, Nat.cast_zero, mul_zero]

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma abel_sum_by_parts {K : Type*} [CommRing K] (M : ℕ) (f G : ℕ → K)
    (hGM : G M = 0) :
    (∑ x ∈ range (M + 1), f x * (G x - (if x = 0 then 0 else G (x - 1)))) =
      -∑ x ∈ range M, (f (x + 1) - f x) * G x := by
  induction M generalizing f G with
  | zero => simp [hGM]
  | succ M ih =>
    rw [sum_range_succ, ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero M)),
      Nat.succ_sub_one, hGM, zero_sub, mul_neg]
    have hsumM : (∑ x ∈ range M, f x * (G x - (if x = 0 then 0 else G (x - 1)))) =
        ∑ x ∈ range M, f x * ((if x = M then 0 else G x) -
          (if x = 0 then 0 else G (x - 1))) := by
      refine Finset.sum_congr (M := K) rfl fun x hx ↦ ?_
      rw [ite_eq_right (fun h ↦ absurd h (Nat.ne_of_lt (mem_range.mp hx)))]
    have hsplit : (∑ x ∈ range (M + 1), f x * (G x - (if x = 0 then 0 else G (x - 1)))) =
        (∑ x ∈ range (M + 1), f x * ((if x = M then 0 else G x) -
          (if x = 0 then 0 else G (x - 1)))) + f M * G M := by
      rw [sum_range_succ, sum_range_succ, hsumM]
      simp only [↓reduceIte]
      ring
    have hcongr1 : (∑ x ∈ range (M + 1), f x * ((if x = M then 0 else G x) -
        (if x = 0 then 0 else G (x - 1)))) =
        ∑ x ∈ range (M + 1), f x * ((if x = M then 0 else G x) -
          (if x = 0 then 0 else if x - 1 = M then 0 else G (x - 1))) := by
      refine Finset.sum_congr (M := K) rfl fun x hx ↦ ?_
      have hxle : x ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hx)
      by_cases hx0 : x = 0
      · subst x; simp
      · simp only [hx0, ↓reduceIte, show x - 1 ≠ M by omega]
    rw [hsplit, hcongr1, ih f (fun x ↦ if x = M then 0 else G x) (by simp)]
    conv_rhs => rw [sum_range_succ]
    have hcongr : (∑ x ∈ range M, (f (x + 1) - f x) * (if x = M then 0 else G x)) =
        ∑ x ∈ range M, (f (x + 1) - f x) * G x :=
      Finset.sum_congr (M := K) rfl fun x hx ↦ by
        rw [ite_eq_right (fun h ↦ absurd h (Nat.ne_of_lt (mem_range.mp hx)))]
    rw [hcongr]
    ring

end Helpers

section OrthogonalityAndEquivalence

private noncomputable def hahnInner {K : Type*} [Field K] (α β : K) (M : ℕ)
    (f g : ℕ → K) : K :=
  ∑ x ∈ range (M + 1), hahnWeight x α β M * f x * g x

private lemma hahnWeight_sum_eq {K : Type*} [Field K] [CharZero K] (α β : K) (M : ℕ) :
    (∑ x ∈ range (M + 1), hahnWeight x α β M) =
      (ascPochhammer K M).eval (α + β + 2) / (M.factorial : K) := by
  have hMf : (M.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero
  rw [eq_div_iff hMf, sum_mul]
  have hterm : ∀ x ∈ range (M + 1),
      hahnWeight x α β M * (M.factorial : K) =
        (M.choose x : K) * (ascPochhammer K x).eval (α + 1) *
          (ascPochhammer K (M - x)).eval (β + 1) := by
    intro x hx
    have hxM : x ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hx)
    have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
    have hMxf : ((M - x).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (M - x).factorial_ne_zero
    have hchoose : (M.factorial : K) = (M.choose x : K) * (x.factorial : K) *
        ((M - x).factorial : K) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hxM).symm
    rw [hahnWeight_def, hchoose]
    field_simp [hxf, hMxf]
  rw [Finset.sum_congr (M := K) rfl hterm]
  have hcv := ascPochhammer_eval_add_eq_sum (R := K) (α + 1) (β + 1) M
  rw [show (α + 1) + (β + 1) = α + β + 2 by ring] at hcv
  exact hcv.symm

private lemma hahnPoly_diff_step {K : Type*} [Field K] [CharZero K]
    (m M : ℕ) (α β : K) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (hα1 : α + 1 ≠ 0) (hMN : (M : K) ≠ 0) (x : ℕ) :
    hahnPoly m ((x + 1 : ℕ) : K) α β (M : K) - hahnPoly m (x : K) α β (M : K) =
      -(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (M : K))) *
        hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K) := by
  rw [hahnPoly_eq_sum, hahnPoly_eq_sum, hahnPoly_eq_sum, ← sum_sub_distrib]
  have h0 : ((((ascPochhammer K 0).eval (-(m : K)) *
        (ascPochhammer K 0).eval ((m : K) + α + β + 1) *
        (ascPochhammer K 0).eval (-((x + 1 : ℕ) : K))) /
      (((0 : ℕ).factorial : K) * (ascPochhammer K 0).eval (α + 1) *
        (ascPochhammer K 0).eval (-(M : K)))) -
      (((ascPochhammer K 0).eval (-(m : K)) *
        (ascPochhammer K 0).eval ((m : K) + α + β + 1) *
        (ascPochhammer K 0).eval (-(x : K))) /
      (((0 : ℕ).factorial : K) * (ascPochhammer K 0).eval (α + 1) *
        (ascPochhammer K 0).eval (-(M : K))))) = 0 := by simp
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  conv_lhs => rw [hm_eq, sum_range_succ', ← hm_eq]
  rw [h0, add_zero, mul_sum, show range m = range ((m - 1) + 1) by rw [← hm_eq]]
  refine Finset.sum_congr (M := K) rfl fun k _ ↦ ?_
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1 : (k + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hdiff_x : (ascPochhammer K (k + 1)).eval (-((x + 1 : ℕ) : K)) -
      (ascPochhammer K (k + 1)).eval (-(x : K)) =
      -(k + 1 : K) * (ascPochhammer K k).eval (-(x : K)) := by
    have hL := ascPochhammer_eval_succ_left k (-((x + 1 : ℕ) : K))
    have hR := ascPochhammer_eval_add k 1 (-(x : K))
    rw [show -((x + 1 : ℕ) : K) + 1 = -(x : K) by push_cast; ring] at hL
    rw [ascPochhammer_one, eval_X] at hR
    rw [hL, hR]; push_cast; ring
  have hm_step : (ascPochhammer K (k + 1)).eval (-(m : K)) =
      -(m : K) * (ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) := by
    simpa [show -(m : K) + 1 = -((m - 1 : ℕ) : K) by rw [Nat.cast_sub hm]; push_cast; ring] using
      ascPochhammer_eval_succ_left k (-(m : K))
  have hab_step : (ascPochhammer K (k + 1)).eval ((m : K) + α + β + 1) =
      ((m : K) + α + β + 1) *
        (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + (α + 1) + (β + 1) + 1) := by
    simpa [show ((m : K) + α + β + 1) + 1 = ((m - 1 : ℕ) : K) + (α + 1) + (β + 1) + 1 by
      rw [Nat.cast_sub hm]; push_cast; ring] using
      ascPochhammer_eval_succ_left k ((m : K) + α + β + 1)
  have hα_step : (ascPochhammer K (k + 1)).eval (α + 1) =
      (α + 1) * (ascPochhammer K k).eval ((α + 1) + 1) := ascPochhammer_eval_succ_left k (α + 1)
  have hM_step : (ascPochhammer K (k + 1)).eval (-(M : K)) =
      -(M : K) * (ascPochhammer K k).eval (-((M - 1 : ℕ) : K)) := by
    simpa [show -(M : K) + 1 = -((M - 1 : ℕ) : K) by rw [Nat.cast_sub hM]; push_cast; ring] using
      ascPochhammer_eval_succ_left k (-(M : K))
  rw [← sub_div, ← mul_sub, hdiff_x, hm_step, hab_step, hα_step, hM_step,
    Nat.factorial_succ, Nat.cast_mul]
  field_simp [hfk, hk1, hα1, hMN]
  push_cast
  ring

private lemma hahnWeight_shift_eq {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (α β : K) (hα1 : α + 1 ≠ 0) (hβ1 : β + 1 ≠ 0)
    (x : ℕ) (hx : x < M) :
    hahnWeight x (α + 1) (β + 1) (M - 1) =
      (((α + 1 + (x : K)) * ((M : K) - (x : K))) / ((α + 1) * (β + 1))) *
        hahnWeight x α β M := by
  have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
  have hMxf : ((M - x).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (M - x).factorial_ne_zero
  have hM1xf : ((M - 1 - x).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (M - 1 - x).factorial_ne_zero
  have hMx_ne : (M : K) - (x : K) ≠ 0 := by
    rw [← Nat.cast_sub (Nat.le_of_lt hx)]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hsub : M - 1 - x = M - x - 1 := by omega
  have hMx1 : M - x = (M - x - 1) + 1 := by omega
  have hα_add : (α + 1) * (ascPochhammer K x).eval (α + 1 + 1) =
      (ascPochhammer K x).eval (α + 1) * (α + 1 + (x : K)) := by
    rw [← ascPochhammer_eval_succ_left x (α + 1)]
    simpa [add_assoc] using ascPochhammer_eval_add x 1 (α + 1)
  have hβ_step : (ascPochhammer K (M - x)).eval (β + 1) =
      (β + 1) * (ascPochhammer K (M - 1 - x)).eval (β + 1 + 1) := by
    rw [hsub, hMx1]
    simpa [add_assoc] using ascPochhammer_eval_succ_left (M - x - 1) (β + 1)
  have hMx_fac : ((M - x).factorial : K) =
      ((M : K) - (x : K)) * ((M - 1 - x).factorial : K) := by
    have hnat : (M - x).factorial = (M - x) * (M - 1 - x).factorial := by
      rw [hsub]; exact (Nat.mul_factorial_pred (by omega)).symm
    rw [hnat, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hx)]
  rw [hahnWeight_def, hahnWeight_def, hβ_step, hMx_fac]
  field_simp [hxf, hMxf, hM1xf, hα1, hβ1, hMx_ne]
  linear_combination (ascPochhammer K (M - 1 - x)).eval (β + 1 + 1) * hα_add

private lemma hahnWeight_prev_eq {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (α β : K) (hα1 : α + 1 ≠ 0) (hβ1 : β + 1 ≠ 0)
    (x : ℕ) (hx0 : 0 < x) (hx : x ≤ M) :
    hahnWeight (x - 1) (α + 1) (β + 1) (M - 1) =
      (((x : K) * (β + 1 + ((M : K) - (x : K)))) / ((α + 1) * (β + 1))) *
        hahnWeight x α β M := by
  have hx_ne : (x : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx0)
  have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
  have hxf1 : ((x - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (x - 1).factorial_ne_zero
  have hMxf : ((M - x).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (M - x).factorial_ne_zero
  have hsub : M - 1 - (x - 1) = M - x := by omega
  have hx1 : x = (x - 1) + 1 := by omega
  have hα_step : (ascPochhammer K x).eval (α + 1) =
      (α + 1) * (ascPochhammer K (x - 1)).eval (α + 1 + 1) := by
    rw [hx1]
    simpa [add_assoc] using ascPochhammer_eval_succ_left (x - 1) (α + 1)
  have hβ_add : (β + 1) * (ascPochhammer K (M - x)).eval (β + 1 + 1) =
      (ascPochhammer K (M - x)).eval (β + 1) * (β + 1 + ((M - x : ℕ) : K)) := by
    rw [← ascPochhammer_eval_succ_left (M - x) (β + 1)]
    simpa [add_assoc] using ascPochhammer_eval_add (M - x) 1 (β + 1)
  rw [Nat.cast_sub hx] at hβ_add
  have hx_fac : (x.factorial : K) = (x : K) * ((x - 1).factorial : K) := by
    have hnat : x.factorial = x * (x - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.ne_of_gt hx0)).symm
    rw [hnat, Nat.cast_mul]
  rw [hahnWeight_def, hahnWeight_def, hsub, hα_step, hx_fac]
  field_simp [hx_ne, hxf, hxf1, hMxf, hα1, hβ1]
  linear_combination (ascPochhammer K (x - 1)).eval (α + 1 + 1) * hβ_add

private lemma hahnPoly_end_eq {K : Type*} [Field K] [CharZero K]
    (m M : ℕ) (α β : K) (hmM : m ≤ M)
    (hα : (ascPochhammer K m).eval (α + 1) ≠ 0)
    (hβ : (ascPochhammer K m).eval (β + 1) ≠ 0) :
    hahnPoly m (M : K) α β (M : K) =
      (-1 : K) ^ m * ((ascPochhammer K m).eval (β + 1) / (ascPochhammer K m).eval (α + 1)) := by
  have hM : (ascPochhammer K m).eval (-(M : K)) ≠ 0 :=
    ascPochhammer_eval_neg_natCast_ne_zero_of_lt m M hmM
  have hzero_x : hahnPoly m (0 : K) (-(M : K) - 1) (α + β + 1 + (M : K)) (-β - 1) = 1 := by
    rw [hahnPoly_def, terminating3F2One_eq_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [neg_zero, ascPochhammer_eval_zero_of_pos (Nat.pos_of_ne_zero hk0)]
      simp
    · intro hmem; exact absurd (mem_range.mpr (Nat.succ_pos m)) hmem
  rw [hahn_transform_25 m (M : K) α β (M : K) hα hM hβ, sub_self, hzero_x, mul_one]
  have hrefl : (ascPochhammer K m).eval (-(m : K) - β) =
      (-1 : K) ^ m * (ascPochhammer K m).eval (β + 1) := by
    have h := ascPochhammer_eval_one_sub_sub_nat (R := K) m (β + 1)
    rwa [show 1 - (β + 1) - (m : K) = -(m : K) - β by ring] at h
  rw [hrefl]; ring

private lemma hahnPoly_three_term_x {K : Type*} [Field K] [CharZero K]
    (m M : ℕ) (α β : K) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (hα : (ascPochhammer K m).eval (α + 1) ≠ 0)
    (hα1 : α + 1 ≠ 0) (hMN : (M : K) ≠ 0) (x : ℕ) (hxM : x < M) :
    (α + 1 + (x : K)) * ((M : K) - (x : K)) *
        hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K) -
      (x : K) * (β + 1 + ((M : K) - (x : K))) *
        hahnPoly (m - 1) ((x - 1 : ℕ) : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K) =
      (α + 1) * (M : K) * hahnPoly m (x : K) α β (M : K) := by
  rw [hahnPoly_eq_sum, hahnPoly_eq_sum, hahnPoly_eq_sum]
  let d : ℕ → K := fun k ↦
    ((ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) *
      (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + (α + 1) + (β + 1) + 1)) /
    ((k.factorial : K) * (ascPochhammer K k).eval ((α + 1) + 1) *
      (ascPochhammer K k).eval (-((M - 1 : ℕ) : K)))
  let c : ℕ → K := fun k ↦
    ((ascPochhammer K k).eval (-(m : K)) *
      (ascPochhammer K k).eval ((m : K) + α + β + 1)) /
    ((k.factorial : K) * (ascPochhammer K k).eval (α + 1) *
      (ascPochhammer K k).eval (-(M : K)))
  have hd_eq : ∀ k : ℕ, d k * ((α + 1 + (x : K)) * ((M : K) - (x : K)) *
        (ascPochhammer K k).eval (-(x : K)) -
      (x : K) * (β + 1 + ((M : K) - (x : K))) *
        (ascPochhammer K k).eval (-((x - 1 : ℕ) : K))) =
      d k * ((α + 1 + (k : K)) * ((M : K) - (k : K))) * (ascPochhammer K k).eval (-(x : K)) +
      d k * (α + β + 2 + (k : K)) * (ascPochhammer K (k + 1)).eval (-(x : K)) := by
    intro k
    have h1 : (ascPochhammer K (k + 1)).eval (-(x : K)) =
        (ascPochhammer K k).eval (-(x : K)) * (-(x : K) + (k : K)) := by
      simpa using ascPochhammer_eval_add k 1 (-(x : K))
    have h2 : (x : K) * (ascPochhammer K k).eval (-((x - 1 : ℕ) : K)) =
        -(ascPochhammer K (k + 1)).eval (-(x : K)) := by
      by_cases hx0 : x = 0
      · simp [hx0, ascPochhammer_eval_zero_of_pos (Nat.succ_pos k)]
      · have h := ascPochhammer_eval_succ_left k (-(x : K))
        rw [show -(x : K) + 1 = -((x - 1 : ℕ) : K) by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hx0)]; push_cast; ring] at h
        rw [h]; ring
    have h2' : (x : K) * (β + 1 + ((M : K) - (x : K))) *
        (ascPochhammer K k).eval (-((x - 1 : ℕ) : K)) =
        -(ascPochhammer K (k + 1)).eval (-(x : K)) * (β + 1 + ((M : K) - (x : K))) := by
      calc (x : K) * (β + 1 + ((M : K) - (x : K))) *
              (ascPochhammer K k).eval (-((x - 1 : ℕ) : K))
          = ((x : K) * (ascPochhammer K k).eval (-((x - 1 : ℕ) : K))) *
              (β + 1 + ((M : K) - (x : K))) := by ring
        _ = -(ascPochhammer K (k + 1)).eval (-(x : K)) * (β + 1 + ((M : K) - (x : K))) := by
              rw [h2]
    rw [h2', h1]; ring
  have hLHS : (α + 1 + (x : K)) * ((M : K) - (x : K)) *
        (∑ k ∈ range (m - 1 + 1), d k * (ascPochhammer K k).eval (-(x : K))) -
      (x : K) * (β + 1 + ((M : K) - (x : K))) *
        (∑ k ∈ range (m - 1 + 1), d k * (ascPochhammer K k).eval (-((x - 1 : ℕ) : K))) =
      ∑ k ∈ range (m - 1 + 1),
        (d k * ((α + 1 + (k : K)) * ((M : K) - (k : K))) * (ascPochhammer K k).eval (-(x : K)) +
         d k * (α + β + 2 + (k : K)) * (ascPochhammer K (k + 1)).eval (-(x : K))) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine Finset.sum_congr (M := K) rfl fun k _ ↦ ?_
    rw [← hd_eq k]; ring
  have hL_shape : (α + 1 + (x : K)) * ((M : K) - (x : K)) *
        (∑ k ∈ range (m - 1 + 1),
          ((ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) *
            (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + (α + 1) + (β + 1) + 1) *
            (ascPochhammer K k).eval (-(x : K))) /
          ((k.factorial : K) * (ascPochhammer K k).eval ((α + 1) + 1) *
            (ascPochhammer K k).eval (-((M - 1 : ℕ) : K)))) -
      (x : K) * (β + 1 + ((M : K) - (x : K))) *
        (∑ k ∈ range (m - 1 + 1),
          ((ascPochhammer K k).eval (-((m - 1 : ℕ) : K)) *
            (ascPochhammer K k).eval (((m - 1 : ℕ) : K) + (α + 1) + (β + 1) + 1) *
            (ascPochhammer K k).eval (-((x - 1 : ℕ) : K))) /
          ((k.factorial : K) * (ascPochhammer K k).eval ((α + 1) + 1) *
            (ascPochhammer K k).eval (-((M - 1 : ℕ) : K)))) =
      (α + 1 + (x : K)) * ((M : K) - (x : K)) *
        (∑ k ∈ range (m - 1 + 1), d k * (ascPochhammer K k).eval (-(x : K))) -
      (x : K) * (β + 1 + ((M : K) - (x : K))) *
        (∑ k ∈ range (m - 1 + 1), d k * (ascPochhammer K k).eval (-((x - 1 : ℕ) : K))) := by
    simp only [d, div_mul_eq_mul_div]
  rw [hL_shape, hLHS, sum_add_distrib]
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hshift1 : (∑ k ∈ range (m - 1 + 1),
      d k * ((α + 1 + (k : K)) * ((M : K) - (k : K))) * (ascPochhammer K k).eval (-(x : K))) =
      ∑ k ∈ range (m + 1),
        (if k = m then 0 else d k * ((α + 1 + (k : K)) * ((M : K) - (k : K)))) *
          (ascPochhammer K k).eval (-(x : K)) := by
    conv_rhs => rw [hm_eq, sum_range_succ]
    simp only [← hm_eq, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr (M := K) rfl fun k hk ↦ ?_
    have hkm : k ≠ m := by have := mem_range.mp hk; omega
    simp [hkm]
  have hshift2 : (∑ k ∈ range (m - 1 + 1),
      d k * (α + β + 2 + (k : K)) * (ascPochhammer K (k + 1)).eval (-(x : K))) =
      ∑ k ∈ range (m + 1),
        (if k = 0 then 0 else d (k - 1) * (α + β + 2 + ((k - 1 : ℕ) : K))) *
          (ascPochhammer K k).eval (-(x : K)) := by
    conv_rhs => rw [hm_eq, sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr (M := K) rfl fun k _ ↦ ?_
    simp
  rw [hshift1, hshift2, ← sum_add_distrib, mul_sum]
  refine Finset.sum_congr (M := K) rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hR_shape : (α + 1) * (M : K) *
      (((ascPochhammer K k).eval (-(m : K)) *
        (ascPochhammer K k).eval ((m : K) + α + β + 1) *
        (ascPochhammer K k).eval (-(x : K))) /
      ((k.factorial : K) * (ascPochhammer K k).eval (α + 1) *
        (ascPochhammer K k).eval (-(M : K)))) =
      (α + 1) * (M : K) * c k * (ascPochhammer K k).eval (-(x : K)) := by
    simp only [c]; ring
  rw [hR_shape, ← add_mul]
  by_cases hxk : x < k
  · simp [ascPochhammer_eval_neg_of_lt hxk]
  · refine congrArg (· * (ascPochhammer K k).eval (-(x : K))) ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp [d, c, (Nat.ne_of_gt hm).symm]
    · rw [ite_eq_right (fun h ↦ absurd h hk0)]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hfk1 : ((k - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (k - 1).factorial_ne_zero
      have hkf : (k.factorial : K) = (k : K) * ((k - 1).factorial : K) := by
        exact_mod_cast (Nat.mul_factorial_pred hk0).symm
      have hm_rel : (ascPochhammer K k).eval (-(m : K)) =
          -(m : K) * (ascPochhammer K (k - 1)).eval (-((m - 1 : ℕ) : K)) := by
        simpa [Nat.sub_add_cancel hk1,
          show -(m : K) + 1 = -((m - 1 : ℕ) : K) by rw [Nat.cast_sub hm]; push_cast; ring] using
          ascPochhammer_eval_succ_left (k - 1) (-(m : K))
      have hab_rel : (ascPochhammer K k).eval ((m : K) + α + β + 1) =
          ((m : K) + α + β + 1) *
            (ascPochhammer K (k - 1)).eval (((m - 1 : ℕ) : K) + (α + 1) + (β + 1) + 1) := by
        simpa [Nat.sub_add_cancel hk1, show ((m : K) + α + β + 1) + 1 =
          ((m - 1 : ℕ) : K) + (α + 1) + (β + 1) + 1 by rw [Nat.cast_sub hm]; push_cast; ring] using
          ascPochhammer_eval_succ_left (k - 1) ((m : K) + α + β + 1)
      have hα_rel : (ascPochhammer K k).eval (α + 1) =
          (α + 1) * (ascPochhammer K (k - 1)).eval ((α + 1) + 1) := by
        simpa [Nat.sub_add_cancel hk1] using ascPochhammer_eval_succ_left (k - 1) (α + 1)
      have hM_rel : (ascPochhammer K k).eval (-(M : K)) =
          -(M : K) * (ascPochhammer K (k - 1)).eval (-((M - 1 : ℕ) : K)) := by
        simpa [Nat.sub_add_cancel hk1,
          show -(M : K) + 1 = -((M - 1 : ℕ) : K) by rw [Nat.cast_sub hM]; push_cast; ring] using
          ascPochhammer_eval_succ_left (k - 1) (-(M : K))
      by_cases hkm_eq : k = m
      · subst k
        simp only [↓reduceIte, zero_add]
        dsimp only [d, c]
        rw [hm_rel, hab_rel, hα_rel, hM_rel, hkf]
        have h2 : (α + β + 2 + ((m - 1 : ℕ) : K)) = (m : K) + α + β + 1 := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        rw [h2]
        by_cases hα_d : (ascPochhammer K (m - 1)).eval ((α + 1) + 1) = 0
        · simp [hα_d]
        · by_cases hM_d : (ascPochhammer K (m - 1)).eval (-((M - 1 : ℕ) : K)) = 0
          · simp [hM_d]
          · have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hk0
            field_simp [hfk1, hα_d, hM_d, hm0, hα1, hMN]
      · rw [ite_eq_right (fun h ↦ absurd h hkm_eq)]
        have hk1_cast : ((k - 1 : ℕ) : K) = (k : K) - 1 := by
          rw [Nat.cast_sub hk1]; push_cast; ring
        have hm1_cast : ((m - 1 : ℕ) : K) = (m : K) - 1 := by
          rw [Nat.cast_sub hm]; push_cast; ring
        have hM1_cast : ((M - 1 : ℕ) : K) = (M : K) - 1 := by
          rw [Nat.cast_sub hM]; push_cast; ring
        have hstep_k : ∀ z : K, (ascPochhammer K k).eval z =
            (ascPochhammer K (k - 1)).eval z * (z + (k : K) - 1) := by
          intro z
          have h := ascPochhammer_eval_add (k - 1) 1 z
          rw [Nat.sub_add_cancel hk1, ascPochhammer_one, eval_X, hk1_cast] at h
          rw [h]; ring
        have hα_succ : (ascPochhammer K (k + 1)).eval (α + 1) ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_le (by omega) hα
        have hα_k1 : (ascPochhammer K k).eval ((α + 1) + 1) ≠ 0 := by
          rw [ascPochhammer_eval_succ_left] at hα_succ
          exact right_ne_zero_of_mul hα_succ
        have hα_d : (ascPochhammer K (k - 1)).eval ((α + 1) + 1) ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_le (Nat.sub_le k 1) hα_k1
        have hM_k1 : (ascPochhammer K k).eval (-((M - 1 : ℕ) : K)) ≠ 0 :=
          ascPochhammer_eval_neg_natCast_ne_zero_of_lt k (M - 1) (by omega)
        have hM_d : (ascPochhammer K (k - 1)).eval (-((M - 1 : ℕ) : K)) ≠ 0 :=
          ascPochhammer_eval_neg_natCast_ne_zero_of_lt (k - 1) (M - 1) (by omega)
        dsimp only [d, c]
        rw [hm_rel, hab_rel, hα_rel, hM_rel, hkf, hstep_k (-((m - 1 : ℕ) : K)),
          hstep_k (((m - 1 : ℕ) : K) + (α + 1) + (β + 1) + 1),
          hstep_k ((α + 1) + 1), hstep_k (-((M - 1 : ℕ) : K)),
          hm1_cast, hk1_cast, hM1_cast]
        rw [hM1_cast] at hM_d
        have hα_k1' : α + 1 + (k : K) ≠ 0 := by
          have h := hstep_k ((α + 1) + 1)
          have hne : (ascPochhammer K k).eval ((α + 1) + 1) ≠ 0 := hα_k1
          rw [h] at hne
          have hr := right_ne_zero_of_mul hne
          convert hr using 1; ring
        have hM_k1' : (M : K) - (k : K) ≠ 0 := by
          have h := hstep_k (-((M - 1 : ℕ) : K))
          have hne : (ascPochhammer K k).eval (-((M - 1 : ℕ) : K)) ≠ 0 := hM_k1
          rw [h, hM1_cast] at hne
          have hr := right_ne_zero_of_mul hne
          intro heq; apply hr; linear_combination -heq
        have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        have hk0' : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        rw [show α + 1 + 1 + (k : K) - 1 = α + 1 + (k : K) by ring,
          show -((M : K) - 1) + (k : K) - 1 = -((M : K) - (k : K)) by ring]
        field_simp [hfk1, hα_d, hM_d, hα_k1', hM_k1', hm0, hk0', hα1, hMN]
        ring

private lemma hahn_second_order_diff {K : Type*} [Field K] [CharZero K]
    (m M : ℕ) (α β : K) (hm : 1 ≤ m) (hM : 1 ≤ M) (hmM : m ≤ M)
    (hα : (ascPochhammer K m).eval (α + 1) ≠ 0)
    (hβ : (ascPochhammer K m).eval (β + 1) ≠ 0)
    (hα1 : α + 1 ≠ 0) (hβ1 : β + 1 ≠ 0) (hMN : (M : K) ≠ 0)
    (x : ℕ) (hx : x ≤ M) :
    ((if x = M then 0 else hahnWeight x (α + 1) (β + 1) (M - 1)) *
        (hahnPoly m ((x + 1 : ℕ) : K) α β (M : K) - hahnPoly m (x : K) α β (M : K))) -
      ((if x = 0 then 0 else hahnWeight (x - 1) (α + 1) (β + 1) (M - 1)) *
        (hahnPoly m (x : K) α β (M : K) - hahnPoly m ((x - 1 : ℕ) : K) α β (M : K))) =
      -(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (β + 1))) *
        (hahnWeight x α β M * hahnPoly m (x : K) α β (M : K)) := by
  by_cases hxM : x = M
  · subst x
    simp only [↓reduceIte, zero_mul, zero_sub]
    rw [ite_eq_right (fun h ↦ absurd h (Nat.ne_of_gt hM))]
    have hd_prev := hahnPoly_diff_step m M α β hm hM hα1 hMN (M - 1)
    rw [Nat.sub_add_cancel hM] at hd_prev
    rw [hd_prev, hahnWeight_prev_eq M α β hα1 hβ1 M hM (le_refl M), sub_self, add_zero]
    have hα' : (ascPochhammer K (m - 1)).eval ((α + 1) + 1) ≠ 0 := by
      have h := hα
      rw [← Nat.sub_add_cancel hm, ascPochhammer_eval_succ_left] at h
      exact right_ne_zero_of_mul h
    have hβ' : (ascPochhammer K (m - 1)).eval ((β + 1) + 1) ≠ 0 := by
      have h := hβ
      rw [← Nat.sub_add_cancel hm, ascPochhammer_eval_succ_left] at h
      exact right_ne_zero_of_mul h
    have hα_s : (ascPochhammer K m).eval (α + 1) =
        (α + 1) * (ascPochhammer K (m - 1)).eval ((α + 1) + 1) := by
      have h := ascPochhammer_eval_succ_left (m - 1) (α + 1)
      rwa [Nat.sub_add_cancel hm] at h
    have hβ_s : (ascPochhammer K m).eval (β + 1) =
        (β + 1) * (ascPochhammer K (m - 1)).eval ((β + 1) + 1) := by
      have h := ascPochhammer_eval_succ_left (m - 1) (β + 1)
      rwa [Nat.sub_add_cancel hm] at h
    have hpow_m : (-1 : K) ^ m = -((-1 : K) ^ (m - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      ring
    rw [hahnPoly_end_eq m M α β hmM hα hβ,
      hahnPoly_end_eq (m - 1) (M - 1) (α + 1) (β + 1) (by omega) hα' hβ',
      hα_s, hβ_s, hpow_m]
    field_simp [hα1, hβ1, hMN, hα']
  · have hx_lt : x < M := Nat.lt_of_le_of_ne hx hxM
    rw [ite_eq_right (fun h ↦ absurd h hxM)]
    have hd1 := hahnPoly_diff_step m M α β hm hM hα1 hMN x
    have hd0 : (if x = 0 then (0 : K) else hahnWeight (x - 1) (α + 1) (β + 1) (M - 1)) *
        (hahnPoly m (x : K) α β (M : K) - hahnPoly m ((x - 1 : ℕ) : K) α β (M : K)) =
        (if x = 0 then (0 : K) else hahnWeight (x - 1) (α + 1) (β + 1) (M - 1)) *
          (-(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (M : K))) *
            hahnPoly (m - 1) ((x - 1 : ℕ) : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [ite_eq_right (fun h ↦ absurd h hx0)]
        have hd_prev := hahnPoly_diff_step m M α β hm hM hα1 hMN (x - 1)
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx0)] at hd_prev
        rw [hd_prev]
    rw [hd1, hd0]
    have h1 : hahnWeight x (α + 1) (β + 1) (M - 1) *
        (-(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (M : K))) *
          hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) =
        -(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (β + 1))) *
          (((((α + 1 + (x : K)) * ((M : K) - (x : K))) *
            hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) / ((α + 1) * (M : K))) *
            hahnWeight x α β M) := by
      rw [hahnWeight_shift_eq M α β hα1 hβ1 x hx_lt]
      field_simp [hα1, hβ1, hMN]
    have h2 : (if x = 0 then (0 : K) else hahnWeight (x - 1) (α + 1) (β + 1) (M - 1)) *
        (-(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (M : K))) *
          hahnPoly (m - 1) ((x - 1 : ℕ) : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) =
        -(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (β + 1))) *
          ((((x : K) * (β + 1 + ((M : K) - (x : K))) *
            hahnPoly (m - 1) ((x - 1 : ℕ) : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) /
            ((α + 1) * (M : K))) * hahnWeight x α β M) := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [ite_eq_right (fun h ↦ absurd h hx0),
          hahnWeight_prev_eq M α β hα1 hβ1 x (Nat.pos_of_ne_zero hx0) hx]
        field_simp [hα1, hβ1, hMN]
    rw [h1, h2, ← mul_sub]
    congr 1
    have h3 := hahnPoly_three_term_x m M α β hm hM hα hα1 hMN x hx_lt
    calc (((α + 1 + (x : K)) * ((M : K) - (x : K)) *
            hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) / ((α + 1) * (M : K)) *
          hahnWeight x α β M) -
        (((x : K) * (β + 1 + ((M : K) - (x : K))) *
            hahnPoly (m - 1) ((x - 1 : ℕ) : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) /
          ((α + 1) * (M : K)) * hahnWeight x α β M)
        = (((α + 1 + (x : K)) * ((M : K) - (x : K)) *
              hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K) -
            (x : K) * (β + 1 + ((M : K) - (x : K))) *
              hahnPoly (m - 1) ((x - 1 : ℕ) : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) /
            ((α + 1) * (M : K))) * hahnWeight x α β M := by ring
      _ = (((α + 1) * (M : K) * hahnPoly m (x : K) α β (M : K)) / ((α + 1) * (M : K))) *
            hahnWeight x α β M := by rw [h3]
      _ = hahnWeight x α β M * hahnPoly m (x : K) α β (M : K) := by
            field_simp [hα1, hMN]

private lemma hahnInner_step {K : Type*} [Field K] [CharZero K]
    (m M : ℕ) (α β : K) (hm : 1 ≤ m) (hM : 1 ≤ M) (hmM : m ≤ M)
    (hα : (ascPochhammer K m).eval (α + 1) ≠ 0)
    (hβ : (ascPochhammer K m).eval (β + 1) ≠ 0)
    (hα1 : α + 1 ≠ 0) (hβ1 : β + 1 ≠ 0) (hmab : (m : K) + α + β + 1 ≠ 0)
    (f : ℕ → K) :
    hahnInner α β M f (fun x ↦ hahnPoly m (x : K) α β (M : K)) =
      -((β + 1) / (M : K)) *
        hahnInner (α + 1) (β + 1) (M - 1) (fun x ↦ f (x + 1) - f x)
          (fun x ↦ hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) := by
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hMN : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  let G : ℕ → K := fun x ↦
    (if x = M then 0 else hahnWeight x (α + 1) (β + 1) (M - 1)) *
      (hahnPoly m ((x + 1 : ℕ) : K) α β (M : K) - hahnPoly m (x : K) α β (M : K))
  have hGM : G M = 0 := by simp [G]
  have hab := abel_sum_by_parts M f G hGM
  have hL_eq : (∑ x ∈ range (M + 1), f x * (G x - (if x = 0 then 0 else G (x - 1)))) =
      -(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (β + 1))) *
        hahnInner α β M f (fun x ↦ hahnPoly m (x : K) α β (M : K)) := by
    rw [hahnInner, mul_sum]
    refine Finset.sum_congr (M := K) rfl fun x hx ↦ ?_
    have hxM : x ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hx)
    have hdiff := hahn_second_order_diff m M α β hm hM hmM hα hβ hα1 hβ1 hMN x hxM
    have hGprev : (if x = 0 then (0 : K) else G (x - 1)) =
        (if x = 0 then 0 else hahnWeight (x - 1) (α + 1) (β + 1) (M - 1)) *
          (hahnPoly m (x : K) α β (M : K) - hahnPoly m ((x - 1 : ℕ) : K) α β (M : K)) := by
      by_cases hx0 : x = 0
      · subst x; simp
      · simp only [hx0, ↓reduceIte]
        dsimp only [G]
        rw [ite_eq_right (fun h ↦ by omega),
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx0)]
    dsimp only [G] at hdiff ⊢
    rw [hGprev, hdiff]; ring
  have hR_eq : -∑ x ∈ range M, (f (x + 1) - f x) * G x =
      (((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (M : K))) *
        hahnInner (α + 1) (β + 1) (M - 1) (fun x ↦ f (x + 1) - f x)
          (fun x ↦ hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) := by
    have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
    rw [hahnInner, hsub, mul_sum, ← sum_neg_distrib]
    refine Finset.sum_congr (M := K) rfl fun x hx ↦ ?_
    have hxM : x ≠ M := Nat.ne_of_lt (mem_range.mp hx)
    dsimp only [G]
    rw [ite_eq_right (fun h ↦ absurd h hxM),
      hahnPoly_diff_step m M α β hm hM hα1 hMN x]
    ring
  rw [hL_eq, hR_eq] at hab
  have hres := congrArg
    (fun z ↦ (-(((α + 1) * (β + 1)) / ((m : K) * ((m : K) + α + β + 1)))) * z) hab
  calc hahnInner α β M f (fun x ↦ hahnPoly m (x : K) α β (M : K))
      = (-(((α + 1) * (β + 1)) / ((m : K) * ((m : K) + α + β + 1)))) *
          (-(((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (β + 1))) *
            hahnInner α β M f (fun x ↦ hahnPoly m (x : K) α β (M : K))) := by
          field_simp [hm0, hmab, hα1, hβ1]
    _ = (-(((α + 1) * (β + 1)) / ((m : K) * ((m : K) + α + β + 1)))) *
          ((((m : K) * ((m : K) + α + β + 1)) / ((α + 1) * (M : K))) *
            hahnInner (α + 1) (β + 1) (M - 1) (fun x ↦ f (x + 1) - f x)
              (fun x ↦ hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K))) := hres
    _ = -((β + 1) / (M : K)) *
          hahnInner (α + 1) (β + 1) (M - 1) (fun x ↦ f (x + 1) - f x)
            (fun x ↦ hahnPoly (m - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) := by
          field_simp [hm0, hmab, hα1, hβ1, hMN]

/-- Discrete orthogonality of Hahn polynomials: for any polynomial $P \in K[X]$ of degree
`< m` and $m \le M$, $\sum_{x=0}^M w(x; \alpha, \beta, M)\,P(x)\,Q_m(x; \alpha, \beta, M) = 0$. -/
theorem hahn_inner_poly_lt_eq_zero {K : Type*} [Field K] [CharZero K]
    (m M : ℕ) (α β : K) (hmM : m ≤ M)
    (hα : (ascPochhammer K m).eval (α + 1) ≠ 0)
    (hβ : (ascPochhammer K m).eval (β + 1) ≠ 0)
    (hab : (ascPochhammer K m).eval ((m : K) + α + β + 1) ≠ 0)
    (P : K[X]) (hdeg : P.degree < m) :
    (∑ x ∈ range (M + 1), hahnWeight x α β M * P.eval (x : K) *
      hahnPoly m (x : K) α β (M : K)) = 0 := by
  induction m generalizing M α β P with
  | zero =>
    by_cases hP0 : P = 0
    · simp [hP0]
    · exfalso
      rw [Polynomial.degree_eq_natDegree hP0] at hdeg
      exact absurd hdeg (by simp)
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hM1 : 1 ≤ M := by omega
    have hα1 : α + 1 ≠ 0 := by
      have h := ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)) hα
      simpa using h
    have hβ1 : β + 1 ≠ 0 := by
      have h := ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)) hβ
      simpa using h
    have hmab : ((m + 1 : ℕ) : K) + α + β + 1 ≠ 0 := by
      have h := ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)) hab
      simpa using h
    have hstep := hahnInner_step (m + 1) M α β hm1 hM1 hmM hα hβ hα1 hβ1 hmab
      (fun x ↦ P.eval (x : K))
    let ΔP : K[X] := P.comp (Polynomial.X + 1) - P
    have hΔP_eval : ∀ x : ℕ, P.eval ((x + 1 : ℕ) : K) - P.eval (x : K) = ΔP.eval (x : K) := by
      intro x
      simp [ΔP, Polynomial.eval_comp, Nat.cast_add]
    have hΔP_deg : ΔP.degree < m := by
      by_cases hP0 : P = 0
      · simp [ΔP, hP0]
      · by_cases hnat0 : P.natDegree = 0
        · have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnat0
          have hΔ0 : ΔP = 0 := by
            ext k
            dsimp only [ΔP]
            rw [hC, Polynomial.C_comp, sub_self, Polynomial.coeff_zero]
          simp [hΔ0]
        · by_cases hΔ0 : ΔP = 0
          · simp [hΔ0]
          · have hX1 : (Polynomial.X + 1 : K[X]) = Polynomial.X + Polynomial.C 1 := by simp
            have hcomp_nat : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
              rw [Polynomial.natDegree_comp, hX1, Polynomial.natDegree_X_add_C, mul_one]
            have hcomp_lead : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
              rw [Polynomial.leadingCoeff_comp
                    (by rw [hX1, Polynomial.natDegree_X_add_C]; exact one_ne_zero),
                hX1, Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
            have hcoeff0 : ∀ k : ℕ, P.natDegree - 1 < k → ΔP.coeff k = 0 := by
              intro k hk
              by_cases hkeq : k = P.natDegree
              · subst k
                simp only [ΔP, Polynomial.coeff_sub]
                conv_lhs =>
                  arg 1
                  rw [← hcomp_nat]
                rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree, hcomp_lead, sub_self]
              · have hgt : P.natDegree < k := by omega
                simp only [ΔP, Polynomial.coeff_sub,
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
                    (P.comp (Polynomial.X + 1)).natDegree < k),
                  Polynomial.coeff_eq_zero_of_natDegree_lt hgt, sub_self]
            have hnat_lt : ΔP.natDegree < P.natDegree := by
              have hle := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff0
              omega
            rw [Polynomial.degree_eq_natDegree hP0] at hdeg
            have hdeg_nat : P.natDegree < m + 1 := by exact_mod_cast hdeg
            rw [Polynomial.degree_eq_natDegree hΔ0]
            exact_mod_cast (by omega : ΔP.natDegree < m)
    have hα' : (ascPochhammer K m).eval ((α + 1) + 1) ≠ 0 := by
      rw [ascPochhammer_eval_succ_left] at hα
      exact right_ne_zero_of_mul hα
    have hβ' : (ascPochhammer K m).eval ((β + 1) + 1) ≠ 0 := by
      rw [ascPochhammer_eval_succ_left] at hβ
      exact right_ne_zero_of_mul hβ
    have hab' : (ascPochhammer K m).eval ((m : K) + (α + 1) + (β + 1) + 1) ≠ 0 := by
      rw [ascPochhammer_eval_succ_left] at hab
      have h1 : ((m + 1 : ℕ) : K) + α + β + 1 + 1 = (m : K) + (α + 1) + (β + 1) + 1 := by
        push_cast; ring
      rw [h1] at hab
      exact right_ne_zero_of_mul hab
    have hih := ih (M - 1) (α + 1) (β + 1) (by omega) hα' hβ' hab' ΔP hΔP_deg
    have hinner_eq : hahnInner (α + 1) (β + 1) (M - 1)
        (fun x ↦ P.eval ((x + 1 : ℕ) : K) - P.eval (x : K))
        (fun x ↦ hahnPoly (m + 1 - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) = 0 := by
      simp only [hahnInner, hΔP_eval, Nat.add_sub_cancel]
      exact hih
    change hahnInner α β M (fun x ↦ P.eval (x : K))
      (fun x ↦ hahnPoly (m + 1) (x : K) α β (M : K)) = 0
    rw [hstep, hinner_eq, mul_zero]

/-- Squared norm of the discrete Hahn polynomial $Q_m(x; \alpha, \beta, M)$ for $m \le M$:
$\sum_{x=0}^M w(x; \alpha, \beta, M)\,Q_m(x; \alpha, \beta, M)^2 =
\frac{m!\,(\beta + 1)_m\,(m + \alpha + \beta + 1)_m\,(\alpha + \beta + 2m + 2)_{M - m}}
{(\alpha + 1)_m\,(M_{(m)})^2\,(M - m)!}$. -/
theorem hahn_norm_sq {K : Type*} [Field K] [CharZero K]
    (m M : ℕ) (α β : K) (hmM : m ≤ M)
    (hα : (ascPochhammer K m).eval (α + 1) ≠ 0)
    (hβ : (ascPochhammer K m).eval (β + 1) ≠ 0)
    (hab : (ascPochhammer K m).eval ((m : K) + α + β + 1) ≠ 0) :
    (∑ x ∈ range (M + 1), hahnWeight x α β M *
      hahnPoly m (x : K) α β (M : K) * hahnPoly m (x : K) α β (M : K)) =
      ((m.factorial : K) * (ascPochhammer K m).eval (β + 1) *
        (ascPochhammer K m).eval ((m : K) + α + β + 1) *
        (ascPochhammer K (M - m)).eval (α + β + 2 * (m : K) + 2)) /
      ((ascPochhammer K m).eval (α + 1) * ((M.descFactorial m : K) ^ 2) *
        ((M - m).factorial : K)) := by
  induction m generalizing M α β with
  | zero =>
    simp only [hahnPoly_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      ascPochhammer_zero, eval_one, one_mul, Nat.sub_zero, CharP.cast_eq_zero, mul_zero,
      add_zero, Nat.descFactorial_zero, one_pow]
    exact hahnWeight_sum_eq α β M
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hM1 : 1 ≤ M := by omega
    have hMN : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM1)
    have hα1 : α + 1 ≠ 0 := by
      have h := ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)) hα
      simpa using h
    have hβ1 : β + 1 ≠ 0 := by
      have h := ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)) hβ
      simpa using h
    have hmab : ((m + 1 : ℕ) : K) + α + β + 1 ≠ 0 := by
      have h := ascPochhammer_eval_ne_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)) hab
      simpa using h
    have hstep := hahnInner_step (m + 1) M α β hm1 hM1 hmM hα hβ hα1 hβ1 hmab
      (fun x ↦ hahnPoly (m + 1) (x : K) α β (M : K))
    have hdiff_congr : hahnInner (α + 1) (β + 1) (M - 1)
        (fun x ↦ hahnPoly (m + 1) ((x + 1 : ℕ) : K) α β (M : K) -
          hahnPoly (m + 1) (x : K) α β (M : K))
        (fun x ↦ hahnPoly (m + 1 - 1) (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) =
        -((((m + 1 : ℕ) : K) * (((m + 1 : ℕ) : K) + α + β + 1)) / ((α + 1) * (M : K))) *
          hahnInner (α + 1) (β + 1) (M - 1)
            (fun x ↦ hahnPoly m (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K))
            (fun x ↦ hahnPoly m (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K)) := by
      simp only [hahnInner, Nat.add_sub_cancel, mul_sum]
      refine Finset.sum_congr (M := K) rfl fun x _ ↦ ?_
      rw [hahnPoly_diff_step (m + 1) M α β hm1 hM1 hα1 hMN x]
      simp only [Nat.add_sub_cancel]
      ring
    have hα' : (ascPochhammer K m).eval ((α + 1) + 1) ≠ 0 := by
      rw [ascPochhammer_eval_succ_left] at hα
      exact right_ne_zero_of_mul hα
    have hβ' : (ascPochhammer K m).eval ((β + 1) + 1) ≠ 0 := by
      rw [ascPochhammer_eval_succ_left] at hβ
      exact right_ne_zero_of_mul hβ
    have hab' : (ascPochhammer K m).eval ((m : K) + (α + 1) + (β + 1) + 1) ≠ 0 := by
      rw [ascPochhammer_eval_succ_left] at hab
      have h1 : ((m + 1 : ℕ) : K) + α + β + 1 + 1 = (m : K) + (α + 1) + (β + 1) + 1 := by
        push_cast; ring
      rw [h1] at hab
      exact right_ne_zero_of_mul hab
    have hih := ih (M - 1) (α + 1) (β + 1) (by omega) hα' hβ' hab'
    change hahnInner α β M (fun x ↦ hahnPoly (m + 1) (x : K) α β (M : K))
      (fun x ↦ hahnPoly (m + 1) (x : K) α β (M : K)) = _
    rw [hstep, hdiff_congr]
    change -((β + 1) / (M : K)) *
      (-((((m + 1 : ℕ) : K) * (((m + 1 : ℕ) : K) + α + β + 1)) / ((α + 1) * (M : K))) *
        (∑ x ∈ range (M - 1 + 1), hahnWeight x (α + 1) (β + 1) (M - 1) *
          hahnPoly m (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K) *
          hahnPoly m (x : K) (α + 1) (β + 1) ((M - 1 : ℕ) : K))) = _
    rw [hih]
    have hsub_eq : M - 1 - m = M - (m + 1) := by omega
    have hdesc : (M.descFactorial (m + 1) : K) = (M : K) * ((M - 1).descFactorial m : K) := by
      have hnat : M.descFactorial (m + 1) = M * (M - 1).descFactorial m := by
        have h := Nat.succ_descFactorial_succ (M - 1) m
        rwa [Nat.sub_add_cancel hM1] at h
      rw [hnat, Nat.cast_mul]
    have hα_s : (ascPochhammer K (m + 1)).eval (α + 1) =
        (α + 1) * (ascPochhammer K m).eval ((α + 1) + 1) :=
      ascPochhammer_eval_succ_left m (α + 1)
    have hβ_s : (ascPochhammer K (m + 1)).eval (β + 1) =
        (β + 1) * (ascPochhammer K m).eval ((β + 1) + 1) :=
      ascPochhammer_eval_succ_left m (β + 1)
    have hab_s : (ascPochhammer K (m + 1)).eval (((m + 1 : ℕ) : K) + α + β + 1) =
        (((m + 1 : ℕ) : K) + α + β + 1) *
          (ascPochhammer K m).eval ((m : K) + (α + 1) + (β + 1) + 1) := by
      have h := ascPochhammer_eval_succ_left m (((m + 1 : ℕ) : K) + α + β + 1)
      rw [show ((m + 1 : ℕ) : K) + α + β + 1 + 1 = (m : K) + (α + 1) + (β + 1) + 1 by
        push_cast; ring] at h
      exact h
    have h2m : (α + 1) + (β + 1) + 2 * (m : K) + 2 = α + β + 2 * ((m + 1 : ℕ) : K) + 2 := by
      push_cast; ring
    have hdesc_ne : ((M - 1).descFactorial m : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
    have hMmf : ((M - (m + 1)).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (M - (m + 1)).factorial_ne_zero
    rw [hsub_eq, h2m, hdesc, hα_s, hβ_s, hab_s, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hMN, hα1, hβ1, hmab, hα', hβ', hab', hdesc_ne, hMmf]

/-- Moment-vanishing property for `shmaliyHyper22` (`Ufir.tex`, line 118):
$\sum_{n=0}^{N-1} n^q h_m(n, N) = 0$ for all $1 \le q \le m$ whenever $m + 1 \le N$. -/
theorem shmaliyHyper22_moment_eq_zero {K : Type*} [Field K] [CharZero K]
    (m N q : ℕ) (hmN : m + 1 ≤ N) (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    (∑ n ∈ range N, (n : K) ^ q * shmaliyHyper22 (K := K) m (n : K) (N : K)) = 0 := by
  by_cases hN_eq : N = m + 1
  · subst hN_eq
    have hdelta : ∀ n ∈ range (m + 1),
        shmaliyHyper22 (K := K) m (n : K) ((m + 1 : ℕ) : K) = if n = 0 then 1 else 0 := by
      intro n hn
      have hnm : n ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [shmaliyHyper22_def, terminating3F2One_eq_sum]
      have hm1 : (m + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero m
      have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hterm : ∀ k ∈ range (m + 1),
          (((m + 1 : K) ^ 2 / ((m + 1 : ℕ) : K)) *
            (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((n : K) + 1) *
              (ascPochhammer K k).eval ((m : K) + 2)) /
            ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
              (ascPochhammer K k).eval (((m + 1 : ℕ) : K) + 1)))) =
          ((-1 : K) ^ m / (m.factorial : K)) *
            ((m.choose k : K) * (ascPochhammer K k).eval ((n : K) + 1) *
              (ascPochhammer K (m - k)).eval (-((m + 1 : ℕ) : K))) := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hm2_ne : (ascPochhammer K k).eval ((m : K) + 2) ≠ 0 := by
          exact_mod_cast ascPochhammer_eval_natCast_ne_zero (K := K) k (m + 2) (by omega)
        have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hk1 : (k + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero k
        have hMkf : ((m - k).factorial : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
        have h2k : (ascPochhammer K k).eval (2 : K) = (k + 1 : K) * (k.factorial : K) := by
          rw [ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
          push_cast; ring
        have hm_poch : (ascPochhammer K k).eval (-(m : K)) =
            (-1 : K) ^ k * (m.choose k : K) * (k.factorial : K) := by
          have h := ascPochhammer_eval_neg_natCast_div_factorial (K := K) m k
          rw [div_eq_iff hfk] at h
          exact h
        have hmk_poch : (ascPochhammer K (m - k)).eval (-((m + 1 : ℕ) : K)) =
            (-1 : K) ^ (m - k) * ((m + 1).choose (m - k) : K) * ((m - k).factorial : K) := by
          have h := ascPochhammer_eval_neg_natCast_div_factorial (K := K) (m + 1) (m - k)
          rw [div_eq_iff hMkf] at h
          exact h
        have hchoose_rel : ((m + 1 : K)) * (m.choose k : K) =
            (k + 1 : K) * ((m + 1).choose (m - k) : K) := by
          have h1 : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
            have ha := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ m + 1)
            have hb := Nat.choose_mul_factorial_mul_factorial hkm
            have hsub_eq : m + 1 - (k + 1) = m - k := by omega
            rw [hsub_eq] at ha
            have h1' : (k + 1) * (m + 1).choose (k + 1) * (k.factorial * (m - k).factorial) =
                (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by
              calc (k + 1) * (m + 1).choose (k + 1) * (k.factorial * (m - k).factorial)
                  = (m + 1).choose (k + 1) * ((k + 1) * k.factorial) * (m - k).factorial := by
                      ring
                _ = (m + 1).choose (k + 1) * (k + 1).factorial * (m - k).factorial := by
                      rw [← Nat.factorial_succ k]
                _ = (m + 1).factorial := ha
                _ = (m + 1) * m.factorial := Nat.factorial_succ m
                _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [← hb]
                _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring
            exact Nat.eq_of_mul_eq_mul_right
              (Nat.mul_pos k.factorial_pos (m - k).factorial_pos) h1'
          have h2 : (m + 1).choose (k + 1) = (m + 1).choose (m - k) := by
            have hs := (Nat.choose_symm (by omega : k + 1 ≤ m + 1)).symm
            rwa [show m + 1 - (k + 1) = m - k by omega] at hs
          rw [h2] at h1
          exact_mod_cast h1.symm
        have hfac_rel : (m.factorial : K) =
            (m.choose k : K) * (k.factorial : K) * ((m - k).factorial : K) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkm).symm
        have hpow_rel : (-1 : K) ^ k * (-1 : K) ^ (m - k) = (-1 : K) ^ m := by
          rw [← pow_add, Nat.add_sub_of_le hkm]
        have hm2_eq : (((m + 1 : ℕ) : K) + 1) = (m : K) + 2 := by push_cast; ring
        have hm1_eq : (((m + 1 : ℕ) : K)) = (m : K) + 1 := by push_cast; ring
        have hnum_id : (m + 1 : K) * (-1 : K) ^ k * (m.choose k : K) *
              (ascPochhammer K k).eval ((n : K) + 1) * (m.factorial : K) =
            (-1 : K) ^ m * (m.choose k : K) * (ascPochhammer K k).eval ((n : K) + 1) *
              ((-1 : K) ^ (m - k) * ((m + 1).choose (m - k) : K) * ((m - k).factorial : K)) *
              ((k + 1 : K) * (k.factorial : K)) := by
          calc (m + 1 : K) * (-1 : K) ^ k * (m.choose k : K) *
                (ascPochhammer K k).eval ((n : K) + 1) * (m.factorial : K)
              = (-1 : K) ^ k * (ascPochhammer K k).eval ((n : K) + 1) *
                  ((m + 1 : K) * (m.choose k : K)) * (m.factorial : K) := by ring
            _ = (-1 : K) ^ k * (ascPochhammer K k).eval ((n : K) + 1) *
                  ((k + 1 : K) * ((m + 1).choose (m - k) : K)) *
                  ((m.choose k : K) * (k.factorial : K) * ((m - k).factorial : K)) := by
                  rw [hchoose_rel, hfac_rel]
            _ = ((-1 : K) ^ k * (-1 : K) ^ (m - k)) * (m.choose k : K) *
                  (ascPochhammer K k).eval ((n : K) + 1) *
                  ((-1 : K) ^ (m - k) * ((m + 1).choose (m - k) : K) * ((m - k).factorial : K)) *
                  ((k + 1 : K) * (k.factorial : K)) := by
                  linear_combination (m.choose k : K) * (ascPochhammer K k).eval ((n : K) + 1) *
                    ((m + 1).choose (m - k) : K) * ((m - k).factorial : K) *
                    ((k + 1 : K) * (k.factorial : K)) * (-1 : K) ^ k *
                    (neg_one_pow_sq (R := K) (m - k)).symm
            _ = (-1 : K) ^ m * (m.choose k : K) * (ascPochhammer K k).eval ((n : K) + 1) *
                  ((-1 : K) ^ (m - k) * ((m + 1).choose (m - k) : K) * ((m - k).factorial : K)) *
                  ((k + 1 : K) * (k.factorial : K)) := by rw [hpow_rel]
        rw [hm2_eq, hm1_eq, h2k, hm_poch]
        rw [hm1_eq] at hmk_poch
        rw [hmk_poch]
        field_simp [hm1, hm2_ne, hfk, hk1, hmf]
        linear_combination hnum_id
      rw [mul_sum, Finset.sum_congr (M := K) rfl hterm, ← mul_sum,
        ← ascPochhammer_eval_add_eq_sum,
        show (n : K) + 1 + -((m + 1 : ℕ) : K) = (n : K) - (m : K) by push_cast; ring]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [CharP.cast_eq_zero, zero_sub, ↓reduceIte]
        rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_self]
        field_simp [hmf]
        exact neg_one_pow_sq m
      · rw [ite_eq_right (fun h ↦ absurd h hn0),
          show (n : K) - (m : K) = -((m - n : ℕ) : K) by rw [Nat.cast_sub hnm]; ring,
          ascPochhammer_eval_neg_of_lt (by omega), mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp [Nat.ne_of_gt hq1]
    · intro n hn hn0
      rw [hdelta n hn, ite_eq_right (fun h ↦ absurd h hn0), mul_zero]
    · intro hmem; exact absurd (mem_range.mpr (Nat.succ_pos m)) hmem
  · have hmN2 : m + 2 ≤ N := by omega
    let M := N - 2
    have hM_cast : (M : K) = (N : K) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    let c : K := (-1 : K) ^ m *
      (((m + 1 : K) * (ascPochhammer K m).eval ((N : K) - 1 - m)) /
        ((N : K) * (ascPochhammer K m).eval ((N : K) + 1)))
    have h_to_hahn : ∀ q' : ℕ, 1 ≤ q' → q' ≤ m →
        (∑ n ∈ range N, (n : K) ^ q' * shmaliyHyper22 (K := K) m (n : K) (N : K)) =
        c * ∑ x ∈ range (M + 1), hahnWeight x 0 1 M *
          ((N - 1 - x : ℕ) : K) ^ (q' - 1) * hahnPoly m (x : K) 0 1 (M : K) := by
      intro q' hq1' _
      have hN_eq' : N = (M + 1) + 1 := by omega
      conv_lhs => rw [hN_eq', sum_range_succ']
      simp only [CharP.cast_eq_zero, zero_pow (Nat.ne_of_gt hq1'), zero_mul, add_zero]
      rw [← sum_range_reflect, mul_sum]
      refine Finset.sum_congr (M := K) rfl fun x hx ↦ ?_
      have hxM : x ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hidx : ((M + 1 - 1 - x + 1 : ℕ) : K) = ((N - 1 - x : ℕ) : K) := by
        congr 1; omega
      rw [hidx, ← hN_eq', shmaliyHyper22_eq_hahnPoly_of_le m N hmN2, ← hM_cast]
      have hw : hahnWeight x 0 1 M = ((N - 1 - x : ℕ) : K) := by
        rw [hahnWeight_def, zero_add, one_add_one_eq_two, ascPochhammer_eval_one_eq_factorial,
          ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
        have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
        have hMxf : ((M - x).factorial : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (M - x).factorial_ne_zero
        have hMx1 : ((M - x + 1 : ℕ) : K) = ((N - 1 - x : ℕ) : K) := by
          congr 1; omega
        rw [hMx1]
        field_simp [hxf, hMxf]
      have harg : (N : K) - ((N - 1 - x : ℕ) : K) - 1 = (x : K) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hpow_q : (((N - 1 - x : ℕ) : K)) ^ q' =
          ((N - 1 - x : ℕ) : K) * (((N - 1 - x : ℕ) : K)) ^ (q' - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq1', pow_add, pow_one, mul_comm]
      rw [harg, hpow_q, hw]
      dsimp only [c]
      ring
    rw [h_to_hahn q hq1 hqm]
    let P : K[X] := (Polynomial.C ((N : K) - 1) - Polynomial.X) ^ (q - 1)
    have hP_eval : ∀ x : ℕ, x ≤ M → P.eval (x : K) = ((N - 1 - x : ℕ) : K) ^ (q - 1) := by
      intro x hxM
      simp only [P, eval_pow, eval_sub, eval_C, eval_X]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have hP_deg : P.degree < m := by
      by_cases hP0 : P = 0
      · simp [hP0]
      · have hc : (Polynomial.C ((N : K) - 1)).natDegree = 0 := Polynomial.natDegree_C _
        have hx : (-Polynomial.X : K[X]).natDegree = 1 := by simp
        have hdeg1 : (Polynomial.C ((N : K) - 1) - Polynomial.X).natDegree ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (natDegree_add_le _ _).trans (by omega)
        have hnat : P.natDegree ≤ q - 1 := by
          simpa [P] using (natDegree_pow_le (p := Polynomial.C ((N : K) - 1) - Polynomial.X)
            (n := q - 1)).trans (Nat.mul_le_mul_left (q - 1) hdeg1)
        have hlt : P.natDegree < m := lt_of_le_of_lt hnat (by omega)
        rw [Polynomial.degree_eq_natDegree hP0]
        exact WithBot.coe_lt_coe.mpr (by exact_mod_cast hlt)
    have h0_sum : (∑ x ∈ range (M + 1), hahnWeight x 0 1 M *
        ((N - 1 - x : ℕ) : K) ^ (q - 1) * hahnPoly m (x : K) 0 1 (M : K)) =
        ∑ x ∈ range (M + 1), hahnWeight x 0 1 M * P.eval (x : K) *
          hahnPoly m (x : K) 0 1 (M : K) := by
      refine Finset.sum_congr (M := K) rfl fun x hx ↦ ?_
      rw [hP_eval x (Nat.lt_succ_iff.mp (mem_range.mp hx))]
    rw [h0_sum, hahn_inner_poly_lt_eq_zero m M 0 1 (by omega)
      (by exact_mod_cast ascPochhammer_eval_natCast_ne_zero (K := K) m 1 (by decide))
      (by exact_mod_cast ascPochhammer_eval_natCast_ne_zero (K := K) m 2 (by decide))
      (by
        have h1 : (m : K) + 0 + 1 + 1 = ((m + 2 : ℕ) : K) := by push_cast; ring
        rw [h1]
        exact ascPochhammer_eval_natCast_ne_zero (K := K) m (m + 2) (by omega))
      P hP_deg, mul_zero]

/-- Equivalence of the Hankel-determinant Shmaliy polynomial `shmaliyPoly` and the
hypergeometric form `(2.2)` `shmaliyHyper22` (`Ufir.tex`, lines 113 & 154) for all $m + 1 \le N$
when $|H_m(N)| \ne 0$. -/
theorem shmaliyPoly_eq_shmaliyHyper22 {K : Type*} [Field K] [CharZero K]
    (m N : ℕ) (hmN : m + 1 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (x : K) :
    shmaliyPoly (K := K) m x N = shmaliyHyper22 (K := K) m x N := by
  let P : K[X] := ∑ k ∈ range (m + 1),
    Polynomial.C (((m + 1 : K) ^ 2 / (N : K)) *
      (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2)) /
        ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
          (ascPochhammer K k).eval ((N : K) + 1)))) *
    (ascPochhammer K k).comp (Polynomial.X + Polynomial.C 1)
  have hP_eval : ∀ y : K, P.eval y = shmaliyHyper22 (K := K) m y N := by
    intro y
    rw [shmaliyHyper22_def, terminating3F2One_eq_sum, mul_sum]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    refine Finset.sum_congr (M := K) rfl fun k _ ↦ ?_
    ring
  have hP_deg : P.natDegree ≤ m := by
    refine (natDegree_sum_le (range (m + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, ascPochhammer_natDegree]
    exact hkm
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (ascPochhammer K m).eval ((N : K) + 1) ≠ 0 := by
    simpa [Nat.cast_add] using ascPochhammer_eval_natCast_ne_zero (K := K) m (N + 1) (by omega)
  have hsum1 : (∑ n ∈ range N, P.eval (n : K)) = 1 := by
    simp_rw [hP_eval]
    exact shmaliyHyper22_sum_eq_one m N hN_ne hN1_ne
  have hmom : ∀ q : ℕ, 1 ≤ q → q ≤ m → (∑ n ∈ range N, (n : K) ^ q * P.eval (n : K)) = 0 := by
    intro q hq1 hqm
    simp_rw [hP_eval]
    exact shmaliyHyper22_moment_eq_zero m N q hmN hq1 hqm
  rw [← hP_eval x]
  exact (shmaliyPoly_eq_of_moments m N hdet P hP_deg hsum1 hmom x).symm

/-- Over `ℝ`, `shmaliyPoly` and `shmaliyHyper22` coincide for all $m + 1 \le N$. -/
theorem shmaliyPoly_real_eq_shmaliyHyper22 (m N : ℕ) (hmN : m + 1 ≤ N) (x : ℝ) :
    shmaliyPoly (K := ℝ) m x N = shmaliyHyper22 (K := ℝ) m x N :=
  shmaliyPoly_eq_shmaliyHyper22 m N hmN (shmaliyHankel_det_ne_zero m N hmN) x

/-- The discrete orthogonality weight $\rho(n, N) = \frac{2n}{N(N - 1)}$ (`Ufir.tex`, line 127). -/
noncomputable def shmaliyWeight {K : Type*} [Field K] (n N : K) : K :=
  (2 * n) / (N * (N - 1))

/-- Definitional expansion of `shmaliyWeight`. -/
theorem shmaliyWeight_def {K : Type*} [Field K] (n N : K) :
    shmaliyWeight n N = (2 * n) / (N * (N - 1)) := rfl

/-- The squared norm $(d_m)^2 = \frac{(m + 1)(N - m - 1)_m}{N (N)_{m + 1}}$
(`Ufir.tex`, line 131, corrected with the rising factorial $(N - m - 1)_m$). -/
noncomputable def shmaliyNormSq {K : Type*} [Field K] (m : ℕ) (N : K) : K :=
  ((m + 1 : K) * (ascPochhammer K m).eval (N - 1 - m)) /
    (N * (ascPochhammer K (m + 1)).eval N)

/-- Definitional expansion of `shmaliyNormSq`. -/
theorem shmaliyNormSq_def {K : Type*} [Field K] (m : ℕ) (N : K) :
    shmaliyNormSq m N =
      ((m + 1 : K) * (ascPochhammer K m).eval (N - 1 - m)) /
        (N * (ascPochhammer K (m + 1)).eval N) := rfl

/-- Gamma-function representation of $(d_m)^2$ over `ℝ` (`Ufir.tex`, line 131):
$(d_m)^2 = \frac{(m + 1)\,\Gamma(N - 1)\,\Gamma(N)}{\Gamma(N - m - 1)\,N\,\Gamma(N + m + 1)}$
for $m + 2 \le N$. -/
theorem shmaliyNormSq_eq_gamma (m N : ℕ) (hmN : m + 2 ≤ N) :
    shmaliyNormSq (K := ℝ) m (N : ℝ) =
      ((m + 1 : ℝ) * Real.Gamma ((N : ℝ) - 1) * Real.Gamma (N : ℝ)) /
        (Real.Gamma ((N : ℝ) - m - 1) * (N : ℝ) * Real.Gamma ((N : ℝ) + m + 1)) := by
  have hGamma_N1 : Real.Gamma ((N : ℝ) - 1) = ((N - 2).factorial : ℝ) := by
    have h1 : (N : ℝ) - 1 = ((N - 2 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, Real.Gamma_nat_eq_factorial]
  have hGamma_Nm1 : Real.Gamma ((N : ℝ) - m - 1) = ((N - m - 2).factorial : ℝ) := by
    have h1 : (N : ℝ) - m - 1 = ((N - m - 2 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, Real.Gamma_nat_eq_factorial]
  have hGamma_N : Real.Gamma (N : ℝ) = ((N - 1).factorial : ℝ) := by
    have h1 : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, Real.Gamma_nat_eq_factorial]
  have hGamma_Nm : Real.Gamma ((N : ℝ) + m + 1) = ((N + m).factorial : ℝ) := by
    have h1 : (N : ℝ) + m + 1 = ((N + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_nat_eq_factorial]
  have hPoch1 : (ascPochhammer ℝ m).eval ((N : ℝ) - 1 - m) * ((N - m - 2).factorial : ℝ) =
      ((N - 2).factorial : ℝ) := by
    have h1 : (N : ℝ) - 1 - m = ((N - m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, ascPochhammer_eval_natCast_eq_ascFactorial]
    have hnat : (N - m - 1).ascFactorial m * (N - m - 2).factorial = (N - 2).factorial := by
      have h2 := ascFactorial_mul_factorial (N - m - 2) m
      have h3 : N - m - 2 + 1 = N - m - 1 := by omega
      have h4 : N - m - 2 + m = N - 2 := by omega
      rwa [h3, h4] at h2
    exact_mod_cast hnat
  have hPoch2 : (ascPochhammer ℝ (m + 1)).eval (N : ℝ) * ((N - 1).factorial : ℝ) =
      ((N + m).factorial : ℝ) := by
    rw [ascPochhammer_eval_natCast_eq_ascFactorial]
    have hnat : N.ascFactorial (m + 1) * (N - 1).factorial = (N + m).factorial := by
      have h2 := ascFactorial_mul_factorial (N - 1) (m + 1)
      have h3 : N - 1 + 1 = N := by omega
      have h4 : N - 1 + (m + 1) = N + m := by omega
      rwa [h3, h4] at h2
    exact_mod_cast hnat
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP2_ne : (ascPochhammer ℝ (m + 1)).eval (N : ℝ) ≠ 0 := by
    simpa using ascPochhammer_eval_natCast_ne_zero (K := ℝ) (m + 1) N (by omega)
  have hf1 : ((N - m - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - m - 2).factorial_ne_zero
  have hf2 : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - 1).factorial_ne_zero
  have hf3 : ((N + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N + m).factorial_ne_zero
  rw [shmaliyNormSq_def, hGamma_N1, hGamma_Nm1, hGamma_N, hGamma_Nm]
  field_simp [hN_ne, hP2_ne, hf1, hf2, hf3]
  calc (ascPochhammer ℝ m).eval ((N : ℝ) - 1 - m) *
        ((N - m - 2).factorial : ℝ) * ((N + m).factorial : ℝ)
      = ((ascPochhammer ℝ m).eval ((N : ℝ) - 1 - m) * ((N - m - 2).factorial : ℝ)) *
          ((N + m).factorial : ℝ) := by ring
    _ = ((N - 2).factorial : ℝ) *
          ((ascPochhammer ℝ (m + 1)).eval (N : ℝ) * ((N - 1).factorial : ℝ)) := by
          rw [hPoch1, hPoch2]
    _ = (ascPochhammer ℝ (m + 1)).eval (N : ℝ) *
          ((N - 2).factorial : ℝ) * ((N - 1).factorial : ℝ) := by ring

/-- Discrete orthogonality of `shmaliyHyper22` for distinct degrees $m \ne q$
(`Ufir.tex`, line 123):
$\sum_{n=0}^{N-1} \rho(n, N)\,h_m(n, N)\,h_q(n, N) = 0$. -/
theorem shmaliyHyper22_orthogonality_ne {K : Type*} [Field K] [CharZero K]
    (m q N : ℕ) (hmN : m + 1 ≤ N) (hqN : q + 1 ≤ N) (hmq : m ≠ q) :
    (∑ n ∈ range N, shmaliyWeight (n : K) (N : K) *
      shmaliyHyper22 (K := K) m (n : K) (N : K) *
      shmaliyHyper22 (K := K) q (n : K) (N : K)) = 0 := by
  by_cases hN2 : N < 2
  · have hm0 : m = 0 := by omega
    have hq0 : q = 0 := by omega
    exact absurd (hm0.trans hq0.symm) hmq
  · push Not at hN2
    wlog hqm : q < m generalizing m q
    · have hmq' : m < q := by omega
      have hsym := this q m hqN hmN hmq.symm hmq'
      simpa only [mul_left_comm, mul_comm] using hsym
    let P : K[X] := ∑ j ∈ range (q + 1),
      Polynomial.C (((q + 1 : K) ^ 2 / (N : K)) *
        (((ascPochhammer K j).eval (-(q : K)) * (ascPochhammer K j).eval ((q : K) + 2)) /
          ((j.factorial : K) * (ascPochhammer K j).eval (2 : K) *
            (ascPochhammer K j).eval ((N : K) + 1)))) *
      (ascPochhammer K j).comp (Polynomial.X + Polynomial.C 1)
    have hP_eval : ∀ x : K, shmaliyHyper22 (K := K) q x (N : K) = P.eval x := by
      intro x
      rw [shmaliyHyper22_def, terminating3F2One_eq_sum, mul_sum]
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X]
      refine Finset.sum_congr (M := K) rfl fun j _ ↦ ?_
      ring
    have hP_deg : P.natDegree ≤ q := by
      refine (natDegree_sum_le (range (q + 1)) _).trans (Finset.sup_le fun j hj ↦ ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, ascPochhammer_natDegree]
      exact Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hdecomp : (∑ n ∈ range N, shmaliyWeight (n : K) (N : K) *
        shmaliyHyper22 (K := K) m (n : K) (N : K) *
        shmaliyHyper22 (K := K) q (n : K) (N : K)) =
        (2 / ((N : K) * ((N : K) - 1))) *
          ∑ j ∈ range (q + 1), P.coeff j *
            ∑ n ∈ range N, (n : K) ^ (j + 1) *
              shmaliyHyper22 (K := K) m (n : K) (N : K) := by
      simp_rw [hP_eval, shmaliyWeight_def, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
      calc (∑ n ∈ range N, ((2 * (n : K)) / ((N : K) * ((N : K) - 1))) *
              shmaliyHyper22 (K := K) m (n : K) (N : K) *
              ∑ j ∈ range (q + 1), P.coeff j * (n : K) ^ j)
          = ∑ n ∈ range N, ∑ j ∈ range (q + 1),
              (2 / ((N : K) * ((N : K) - 1))) *
                (P.coeff j * ((n : K) ^ (j + 1) * shmaliyHyper22 (K := K) m (n : K) (N : K))) := by
              refine Finset.sum_congr (M := K) rfl fun n _ ↦ ?_
              rw [mul_sum]
              refine Finset.sum_congr (M := K) rfl fun j _ ↦ ?_
              rw [pow_succ']
              ring
        _ = (2 / ((N : K) * ((N : K) - 1))) *
              ∑ j ∈ range (q + 1), P.coeff j *
                ∑ n ∈ range N, (n : K) ^ (j + 1) *
                  shmaliyHyper22 (K := K) m (n : K) (N : K) := by
              rw [Finset.sum_comm, mul_sum]
              refine Finset.sum_congr (M := K) rfl fun j _ ↦ ?_
              rw [mul_sum, mul_sum]
    rw [hdecomp]
    have hzero : ∀ j ∈ range (q + 1),
        (∑ n ∈ range N, (n : K) ^ (j + 1) * shmaliyHyper22 (K := K) m (n : K) (N : K)) = 0 := by
      intro j hj
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact shmaliyHyper22_moment_eq_zero m N (j + 1) hmN (by omega) (by omega)
    rw [Finset.sum_eq_zero (fun j hj ↦ by rw [hzero j hj, mul_zero]), mul_zero]

/-- Squared-norm evaluation for `shmaliyHyper22` (`Ufir.tex`, line 123):
$\sum_{n=0}^{N-1} \rho(n, N)\,h_m(n, N)^2 = (d_m)^2$ for $m + 2 \le N$. -/
theorem shmaliyHyper22_orthogonality_self {K : Type*} [Field K] [CharZero K]
    (m N : ℕ) (hmN : m + 2 ≤ N) :
    (∑ n ∈ range N, shmaliyWeight (n : K) (N : K) *
      shmaliyHyper22 (K := K) m (n : K) (N : K) *
      shmaliyHyper22 (K := K) m (n : K) (N : K)) =
      shmaliyNormSq (K := K) m (N : K) := by
  let M := N - 2
  have hM_cast : (M : K) = (N : K) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  let c : K := (-1 : K) ^ m *
    (((m + 1 : K) * (ascPochhammer K m).eval ((N : K) - 1 - m)) /
      ((N : K) * (ascPochhammer K m).eval ((N : K) + 1)))
  have hN_eq' : N = (M + 1) + 1 := by omega
  have hsum_hahn : (∑ n ∈ range N, shmaliyWeight (n : K) (N : K) *
      shmaliyHyper22 (K := K) m (n : K) (N : K) *
      shmaliyHyper22 (K := K) m (n : K) (N : K)) =
      (2 / ((N : K) * ((N : K) - 1))) * (c ^ 2) *
        ∑ x ∈ range (M + 1), hahnWeight x 0 1 M *
          hahnPoly m (x : K) 0 1 (M : K) * hahnPoly m (x : K) 0 1 (M : K) := by
    conv_lhs => rw [hN_eq', sum_range_succ']
    simp only [shmaliyWeight_def, CharP.cast_eq_zero, mul_zero, zero_div, zero_mul, add_zero]
    rw [← sum_range_reflect, mul_sum]
    refine Finset.sum_congr (M := K) rfl fun x hx ↦ ?_
    have hxM : x ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hx)
    have hidx : ((M + 1 - 1 - x + 1 : ℕ) : K) = ((N - 1 - x : ℕ) : K) := by
      congr 1; omega
    rw [hidx, ← hN_eq', shmaliyHyper22_eq_hahnPoly_of_le m N hmN, ← hM_cast]
    have hw : hahnWeight x 0 1 M = ((N - 1 - x : ℕ) : K) := by
      rw [hahnWeight_def, zero_add, one_add_one_eq_two, ascPochhammer_eval_one_eq_factorial,
        ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
      have hxf : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
      have hMxf : ((M - x).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (M - x).factorial_ne_zero
      have hMx1 : ((M - x + 1 : ℕ) : K) = ((N - 1 - x : ℕ) : K) := by congr 1; omega
      rw [hMx1]
      field_simp [hxf, hMxf]
    have harg : (N : K) - ((N - 1 - x : ℕ) : K) - 1 = (x : K) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [harg, hw]
    dsimp only [c]
    ring
  rw [hsum_hahn, hahn_norm_sq m M 0 1 (by omega)
    (by exact_mod_cast ascPochhammer_eval_natCast_ne_zero (K := K) m 1 (by decide))
    (by exact_mod_cast ascPochhammer_eval_natCast_ne_zero (K := K) m 2 (by decide))
    (by
      have h1 : (m : K) + 0 + 1 + 1 = ((m + 2 : ℕ) : K) := by push_cast; ring
      rw [h1]
      exact ascPochhammer_eval_natCast_ne_zero (K := K) m (m + 2) (by omega)),
    shmaliyNormSq_def]
  have h1m : (ascPochhammer K m).eval ((0 : K) + 1) = (m.factorial : K) := by
    rw [zero_add]; exact ascPochhammer_eval_one_eq_factorial m
  have h2m : (ascPochhammer K m).eval ((1 : K) + 1) = (m + 1 : K) * (m.factorial : K) := by
    rw [one_add_one_eq_two, ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring
  have hdesc_eq : (M.descFactorial m : K) = (ascPochhammer K m).eval ((N : K) - 1 - m) := by
    rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_ascPochhammer, hM_cast]
    congr 1; ring
  have hfac_M : ((M - m).factorial : K) * (M.descFactorial m : K) = ((N - 2).factorial : K) := by
    have hnat : (M - m).factorial * M.descFactorial m = M.factorial := by
      rw [mul_comm]; exact descFactorial_mul_factorial (by omega)
    exact_mod_cast hnat
  have hfac_N : ((N - 2).factorial : K) * ((N : K) - 1) * (N : K) = (N.factorial : K) := by
    have h1 : (N - 2).factorial * (N - 1) = (N - 1).factorial := by
      rw [mul_comm]; exact Nat.mul_factorial_pred (by omega)
    have h2 : (N - 1).factorial * N = N.factorial := by
      rw [mul_comm]; exact Nat.mul_factorial_pred (by omega)
    have hN1_cast : ((N - 1 : ℕ) : K) = (N : K) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hN1_cast]
    exact_mod_cast (by rw [← h2, ← h1] : (N - 2).factorial * (N - 1) * N = N.factorial)
  have hfac_Nm : (N.factorial : K) * (ascPochhammer K m).eval ((N : K) + 1) =
      ((N + m).factorial : K) := by
    have h1 : (N : K) + 1 = ((N + 1 : ℕ) : K) := by push_cast; ring
    rw [h1, ascPochhammer_eval_natCast_eq_ascFactorial]
    have hnat : N.factorial * (N + 1).ascFactorial m = (N + m).factorial := by
      rw [mul_comm]; exact ascFactorial_mul_factorial N m
    exact_mod_cast hnat
  have hab_prod : (ascPochhammer K m).eval ((m : K) + 0 + 1 + 1) *
      (ascPochhammer K (M - m)).eval (0 + 1 + 2 * (m : K) + 2) *
      ((m + 1 : K) * (m.factorial : K) * (2 * (m : K) + 2)) = ((N + m).factorial : K) := by
    have h1 : (m : K) + 0 + 1 + 1 = ((m + 2 : ℕ) : K) := by push_cast; ring
    have h2 : 0 + 1 + 2 * (m : K) + 2 = ((2 * m + 3 : ℕ) : K) := by push_cast; ring
    rw [h1, h2, ascPochhammer_eval_natCast_eq_ascFactorial,
      ascPochhammer_eval_natCast_eq_ascFactorial]
    have hnat : (m + 2).ascFactorial m * (2 * m + 3).ascFactorial (M - m) *
        ((m + 1) * m.factorial * (2 * m + 2)) = (N + m).factorial := by
      have ha1 := ascFactorial_mul_factorial (m + 1) m
      rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + m = 2 * m + 1 by omega] at ha1
      have hb1 := ascFactorial_mul_factorial (2 * m + 2) (M - m)
      have h2m3 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
      have hNm : 2 * m + 2 + (M - m) = N + m := by dsimp only [M]; omega
      rw [h2m3, hNm] at hb1
      calc (m + 2).ascFactorial m * (2 * m + 3).ascFactorial (M - m) *
              ((m + 1) * m.factorial * (2 * m + 2))
          = ((m + 2).ascFactorial m * (m + 1).factorial) * (2 * m + 2) *
              (2 * m + 3).ascFactorial (M - m) := by
              rw [← Nat.factorial_succ m]; ring
        _ = ((2 * m + 2) * (2 * m + 1).factorial) * (2 * m + 3).ascFactorial (M - m) := by
              rw [ha1]; ring
        _ = (2 * m + 3).ascFactorial (M - m) * (2 * m + 2).factorial := by
              rw [← Nat.factorial_succ (2 * m + 1)]; ring
        _ = (N + m).factorial := hb1
    exact_mod_cast hnat
  have hN_succ : (ascPochhammer K (m + 1)).eval (N : K) =
      (N : K) * (ascPochhammer K m).eval ((N : K) + 1) :=
    ascPochhammer_eval_succ_left m (N : K)
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : K) - 1 ≠ 0 := by
    have : (N : K) - 1 = ((N - 1 : ℕ) : K) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hP1_ne : (ascPochhammer K m).eval ((N : K) + 1) ≠ 0 := by
    simpa [Nat.cast_add] using ascPochhammer_eval_natCast_ne_zero (K := K) m (N + 1) (by omega)
  have hP_num_ne : (ascPochhammer K m).eval ((N : K) - 1 - m) ≠ 0 := by
    have h1 : (N : K) - 1 - m = ((N - 1 - m : ℕ) : K) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1]; exact ascPochhammer_eval_natCast_ne_zero (K := K) m (N - 1 - m) (by omega)
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero m
  have h2m2 : 2 * (m : K) + 2 ≠ 0 := by
    have : 2 * (m : K) + 2 = ((2 * m + 2 : ℕ) : K) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hMmf : ((M - m).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (M - m).factorial_ne_zero
  rw [h1m, h2m, hdesc_eq, hN_succ]
  dsimp only [c]
  have hpow : ((-1 : K) ^ m) ^ 2 = 1 := neg_one_pow_sq m
  field_simp [hN_ne, hN1_ne, hP1_ne, hP_num_ne, hmf, hm1, h2m2, hMmf]
  calc 2 * ((-1 : K) ^ m) ^ 2 * (m + 1 : K) ^ 2 * (m.factorial : K) *
        (ascPochhammer K m).eval ((m : K) + 0 + 1 + 1) *
        (ascPochhammer K (M - m)).eval (0 + 1 + 2 * (m : K) + 2)
      = ((-1 : K) ^ m) ^ 2 *
          ((ascPochhammer K m).eval ((m : K) + 0 + 1 + 1) *
            (ascPochhammer K (M - m)).eval (0 + 1 + 2 * (m : K) + 2) *
            ((m + 1 : K) * (m.factorial : K) * (2 * (m : K) + 2))) := by ring
    _ = 1 * ((N + m).factorial : K) := by rw [hpow, hab_prod]
    _ = ((M - m).factorial : K) * (ascPochhammer K m).eval ((N : K) - 1 - m) *
          ((N : K) - 1) * (N : K) * (ascPochhammer K m).eval ((N : K) + 1) := by
          rw [one_mul, ← hfac_Nm, ← hfac_N, ← hfac_M, hdesc_eq]
    _ = (N : K) * ((N : K) - 1) * (ascPochhammer K m).eval ((N : K) - 1 - m) *
          (ascPochhammer K m).eval ((N : K) + 1) * ((M - m).factorial : K) := by ring

/-- Discrete orthogonality of `shmaliyPoly` for distinct degrees $m \ne q$
(`Ufir.tex`, line 123). -/
theorem shmaliy_orthogonality_ne {K : Type*} [Field K] [CharZero K]
    (m q N : ℕ) (hmN : m + 1 ≤ N) (hqN : q + 1 ≤ N) (hmq : m ≠ q)
    (hdet_m : (shmaliyHankel (K := K) m N).det ≠ 0)
    (hdet_q : (shmaliyHankel (K := K) q N).det ≠ 0) :
    (∑ n ∈ range N, shmaliyWeight (n : K) (N : K) *
      shmaliyPoly (K := K) m (n : K) N * shmaliyPoly (K := K) q (n : K) N) = 0 := by
  simp_rw [shmaliyPoly_eq_shmaliyHyper22 m N hmN hdet_m,
    shmaliyPoly_eq_shmaliyHyper22 q N hqN hdet_q]
  exact shmaliyHyper22_orthogonality_ne m q N hmN hqN hmq

/-- Squared-norm evaluation for `shmaliyPoly` (`Ufir.tex`, line 123). -/
theorem shmaliy_orthogonality_self {K : Type*} [Field K] [CharZero K]
    (m N : ℕ) (hmN : m + 2 ≤ N)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) :
    (∑ n ∈ range N, shmaliyWeight (n : K) (N : K) *
      shmaliyPoly (K := K) m (n : K) N * shmaliyPoly (K := K) m (n : K) N) =
      shmaliyNormSq (K := K) m (N : K) := by
  simp_rw [shmaliyPoly_eq_shmaliyHyper22 m N (by omega) hdet]
  exact shmaliyHyper22_orthogonality_self m N hmN

end OrthogonalityAndEquivalence

end Papers.arxiv_2106_15455

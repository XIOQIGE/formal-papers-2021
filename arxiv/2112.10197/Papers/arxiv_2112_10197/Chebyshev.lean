module

/- Source paper attribution (adapted work):
   Adapted from: Gábor Marcell Molnár and Zsolt Páles,
   "On convex and concave sequences and their applications",
   arXiv:2112.10197 (v1), https://arxiv.org/abs/2112.10197.
   Copyright (c) 2021 Gábor Marcell Molnár and Zsolt Páles, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Auxiliary Results for Chebyshev Polynomials

This module develops the algebraic and analytic properties of Chebyshev polynomials of the first
kind `T` and second kind `U` indexed by `ℤ`,
together
with an odd-period alternating trigonometric sum identity, supporting the theory of `q`-convex,
`q`-concave, and `q`-affine sequences in Molnár and Páles (`arXiv:2112.10197v1`, Section 2).

## Main declarations

* Quotient trigonometric and hyperbolic evaluations and root/sign characterizations:
  * `eval_U_cos_eq_div`, `eval_U_cosh_eq_div`:
    quotient forms of `U_k(cos u)` and `U_k(cosh u)` for `k : ℤ`.
  * `setOf_eval_T_eq_zero`,
    `isGreatest_setOf_eval_T_eq_zero`:
    real zero set and largest real root `cos(π / (2k))` of `T_k` for `k ≠ 0`.
  * `setOf_eval_U_sub_one_eq_zero`,
    `isGreatest_setOf_eval_U_sub_one_eq_zero`:
    real zero set and largest real root `cos(π / k)` of `U_{k - 1}` for `k ∉ {-1, 0, 1}`.
  * `eval_U_natCast_pos_of_cos_pi_div_lt`,
    `eval_U_pos_of_cos_pi_div_lt`,
    `eval_U_natCast_nonneg_of_cos_pi_div_le`,
    `eval_U_nonneg_of_cos_pi_div_le`,
    `eval_U_neg_of_mem_Ioo_cos`:
    sign of `U_{j - 1}(q)` above, at, and between its two largest real roots.
* Monotonicity of Chebyshev polynomials of the first kind in the degree:
  * `chebyshevTau`, `chebyshevTau_def`,
    `chebyshevTau_zero`, `two_le_chebyshevTau`,
    `le_chebyshevTau_of_cos_pi_div_le`:
    threshold index `τ(x) = ⌊π / arccos x⌋₊`.
  * `strictAntiOn_eval_T_Icc_zero_chebyshevTau`,
    `strictAntiOn_eval_T_Icc_chebyshevTau`,
    `strictMono_eval_T_of_one_lt`:
    strict decrease of `k ↦ T_k(x)` on `{0, …, τ(x)}` (and `{1, …, τ(x)}`) for `0 ≤ x < 1`, and
    strict increase on `ℕ` for `1 < x`.
* Odd-period alternating trigonometric sum identities:
  * `sum_sin_alternating_mul_sin_eq_zero`,
  * `sum_sin_alternating_mul_cos_eq_zero`,
    `sum_fin_sin_alternating_mul_sin_eq_zero`,
    `sum_fin_sin_alternating_mul_cos_eq_zero`.
* Three-index and product-to-sum/difference Chebyshev polynomial identities over commutative rings:
  * `U_sub_one_mul_U_add`,
  * `eval_U_sub_one_mul_U_add`,
    `U_sub_one_mul_T_add`,
    `eval_U_sub_one_mul_T_add`,
    `U_sub_add_U_add`, `eval_U_sub_add_U_add`,
    `T_sub_add_T_add`, `eval_T_sub_add_T_add`.
  * `U_add_sub_U_sub`, `eval_U_add_sub_U_sub`,
    `T_sub_sub_T_add`, `eval_T_sub_sub_T_add`.

## Source correspondence

* Section 2, root sets, largest roots, and sign consequences (lines 187–207):
  `eval_U_cos_eq_div`, `eval_U_cosh_eq_div`,
  `setOf_eval_T_eq_zero`,
  `isGreatest_setOf_eval_T_eq_zero`,
  `setOf_eval_U_sub_one_eq_zero`,
  `isGreatest_setOf_eval_U_sub_one_eq_zero`,
  `eval_U_natCast_pos_of_cos_pi_div_lt`,
  `eval_U_pos_of_cos_pi_div_lt`,
  `eval_U_natCast_nonneg_of_cos_pi_div_le`,
  `eval_U_nonneg_of_cos_pi_div_le`,
  `eval_U_neg_of_mem_Ioo_cos`.
  (The recurrences `\label{ET}` and cosine/hyperbolic-cosine formulas `\label{ETU}` are provided
  directly by `Mathlib.RingTheory.Polynomial.Chebyshev` and
  `Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic`.)
* Lemma 2.1 (`\label{LMT}`, lines 209–222): `chebyshevTau`,
  `strictAntiOn_eval_T_Icc_zero_chebyshevTau`,
  `strictAntiOn_eval_T_Icc_chebyshevTau`,
  `strictMono_eval_T_of_one_lt`.
* Lemma 2.2 (`\label{LId}`, lines 225–258):
  `sum_sin_alternating_mul_sin_eq_zero`,
  `sum_sin_alternating_mul_cos_eq_zero`,
  `sum_fin_sin_alternating_mul_sin_eq_zero`,
  `sum_fin_sin_alternating_mul_cos_eq_zero`.
* Lemma 2.3 (`\label{LIdU}`, lines 260–320):
  `U_sub_one_mul_U_add`,
  `eval_U_sub_one_mul_U_add`,
  `U_sub_one_mul_T_add`,
  `eval_U_sub_one_mul_T_add`,
  `U_sub_add_U_add`, `eval_U_sub_add_U_add`,
  `T_sub_add_T_add`, `eval_T_sub_add_T_add`.
* Remark 2.4 (`\label{RUT+}`, lines 324–344):
  `U_add_sub_U_sub`, `eval_U_add_sub_U_sub`,
  `T_sub_sub_T_add`, `eval_T_sub_sub_T_add`.
-/

public section

namespace Papers.arxiv_2112_10197

open scoped Polynomial
open Polynomial Polynomial.Chebyshev

/-! ### Trigonometric/Hyperbolic Quotient Evaluations, Real Roots, and Sign Properties -/

/-- Quotient trigonometric representation of the `k`-th Chebyshev polynomial of the second kind:
`U_k(cos u) = sin((k + 1)u) / sin u` for any `k : ℤ` and `u : ℝ` with `sin u ≠ 0`. -/
theorem eval_U_cos_eq_div (k : ℤ) {u : ℝ} (hu : Real.sin u ≠ 0) :
    (U ℝ k).eval (Real.cos u) = Real.sin ((k + 1) * u) / Real.sin u :=
  eq_div_of_mul_eq hu (U_real_cos u k)

/-- Quotient hyperbolic representation of the `k`-th Chebyshev polynomial of the second kind:
`U_k(cosh u) = sinh((k + 1)u) / sinh u` for any `k : ℤ` and nonzero `u : ℝ`. -/
theorem eval_U_cosh_eq_div (k : ℤ) {u : ℝ} (hu : u ≠ 0) :
    (U ℝ k).eval (Real.cosh u) = Real.sinh ((k + 1) * u) / Real.sinh u :=
  eq_div_of_mul_eq (mt Real.sinh_eq_zero.mp hu) (U_real_cosh u k)

private lemma cos_div_intCast_eq_cos_div_natAbs (a : ℝ) (k : ℤ) :
    Real.cos (a / (k : ℝ)) = Real.cos (a / (k.natAbs : ℝ)) := by
  rcases Int.natAbs_eq k with hk | hk
  · nth_rw 1 [hk]; rw [Int.cast_natCast]
  · nth_rw 1 [hk]; rw [Int.cast_neg, Int.cast_natCast, div_neg, Real.cos_neg]

private lemma cos_div_two_mul_intCast_eq_natAbs (a : ℝ) (k : ℤ) :
    Real.cos (a / (2 * (k : ℝ)) * Real.pi) =
      Real.cos (a / (2 * (k.natAbs : ℝ)) * Real.pi) := by
  rcases Int.natAbs_eq k with hk | hk
  · nth_rw 1 [hk]; rw [Int.cast_natCast]
  · nth_rw 1 [hk]; rw [Int.cast_neg, Int.cast_natCast, mul_neg, div_neg, neg_mul, Real.cos_neg]

/-- The set of real roots of `T_k` for any nonzero `k : ℤ` equals
`{cos((2i - 1) / (2k) * π) | i ∈ {1, …, |k|}}`. -/
theorem setOf_eval_T_eq_zero {k : ℤ} (hk : k ≠ 0) :
    {x : ℝ | (T ℝ k).eval x = 0} =
      (fun i : ℕ ↦ Real.cos ((2 * (i : ℝ) - 1) / (2 * (k : ℝ)) * Real.pi)) ''
        Set.Icc 1 k.natAbs := by
  have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  ext x
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hx
    rw [← T_natAbs ℝ k, ← Polynomial.IsRoot.def,
      ← Polynomial.mem_roots (T_ne_zero ℝ k.natAbs), roots_T_real, Finset.mem_val,
      Finset.mem_image] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    refine ⟨j + 1, ⟨Nat.succ_le_succ (Nat.zero_le j), hj⟩, ?_⟩
    dsimp only
    rw [cos_div_two_mul_intCast_eq_natAbs]
    congr 1
    push_cast
    ring
  · rintro ⟨i, ⟨hi1, -⟩, rfl⟩
    dsimp only
    have hi_cast : (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hi1).symm
    have harg : (k : ℝ) * ((2 * (i : ℝ) - 1) / (2 * (k : ℝ)) * Real.pi) =
        Real.pi / 2 + ((i - 1 : ℕ) : ℝ) * Real.pi := by
      rw [hi_cast]
      field_simp [hk_r]
      ring
    rw [T_real_cos, harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
    ring

/-- For any nonzero `k : ℤ`, `cos(π / (2k))` is the greatest real root of `T_k`. -/
theorem isGreatest_setOf_eval_T_eq_zero {k : ℤ} (hk : k ≠ 0) :
    IsGreatest {x : ℝ | (T ℝ k).eval x = 0} (Real.cos (Real.pi / (2 * (k : ℝ)))) := by
  have hn_pos : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
  have hn_real : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast hn_pos
  rw [setOf_eval_T_eq_zero hk]
  refine ⟨⟨1, ⟨le_rfl, hn_pos⟩, ?_⟩, ?_⟩
  · dsimp only
    congr 1
    ring
  · rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩
    dsimp only
    have hcos_rhs : Real.cos (Real.pi / (2 * (k : ℝ))) =
        Real.cos (Real.pi / (2 * (k.natAbs : ℝ))) := by
      have h := cos_div_two_mul_intCast_eq_natAbs 1 k
      simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm] using h
    rw [cos_div_two_mul_intCast_eq_natAbs, hcos_rhs]
    apply Real.strictAntiOn_cos.antitoneOn
    · refine ⟨by positivity, ?_⟩
      have hle : (1 : ℝ) ≤ 2 * (k.natAbs : ℝ) := by
        have hn_one : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hn_pos
        linarith
      exact div_le_self Real.pi_pos.le hle
    · have hi1_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      have hi2_r : (i : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hi2
      refine ⟨?_, ?_⟩
      · have hnum : 0 ≤ 2 * (i : ℝ) - 1 := by linarith
        positivity
      · have hfrac : (2 * (i : ℝ) - 1) / (2 * (k.natAbs : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        nlinarith [Real.pi_pos]
    · have hi1_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      have hnum : (1 : ℝ) ≤ 2 * (i : ℝ) - 1 := by linarith
      rw [div_eq_mul_inv Real.pi]
      calc
        Real.pi * (2 * (k.natAbs : ℝ))⁻¹
          = 1 / (2 * (k.natAbs : ℝ)) * Real.pi := by ring
        _ ≤ (2 * (i : ℝ) - 1) / (2 * (k.natAbs : ℝ)) * Real.pi := by
            gcongr

private lemma eval_U_sub_one_eq_zero_iff_natAbs {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) (x : ℝ) :
    (U ℝ (k - 1)).eval x = 0 ↔ (U ℝ ((k.natAbs - 1 : ℕ) : ℤ)).eval x = 0 := by
  have hk_abs : 2 ≤ k.natAbs := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  rcases Int.natAbs_eq k with h | h
  · have hidx : k - 1 = ((k.natAbs - 1 : ℕ) : ℤ) := by omega
    rw [hidx]
  · have hidx : k - 1 = -(((k.natAbs : ℤ))) - 1 := by omega
    have hidx2 : (k.natAbs : ℤ) - 1 = ((k.natAbs - 1 : ℕ) : ℤ) := by omega
    rw [hidx, U_neg_sub_one, hidx2, Polynomial.eval_neg, neg_eq_zero]

/-- The set of real roots of `U_{k - 1}` for any `k : ℤ` with `k ∉ {-1, 0, 1}` equals
`{cos((i / k) * π) | i ∈ {1, …, |k| - 1}}`. -/
theorem setOf_eval_U_sub_one_eq_zero {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) :
    {x : ℝ | (U ℝ (k - 1)).eval x = 0} =
      (fun i : ℕ ↦ Real.cos ((i : ℝ) / (k : ℝ) * Real.pi)) '' Set.Icc 1 (k.natAbs - 1) := by
  have hk_abs : 2 ≤ k.natAbs := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  set m : ℕ := k.natAbs - 1
  have hm_ne : (m : ℤ) ≠ -1 := by omega
  have hm_succ : (m : ℝ) + 1 = (k.natAbs : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k.natAbs)
  ext x
  rw [Set.mem_ofPred_eq, eval_U_sub_one_eq_zero_iff_natAbs hk, ← Polynomial.IsRoot.def,
    ← Polynomial.mem_roots (U_ne_zero ℝ m hm_ne), roots_U_real, Finset.mem_val, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    refine ⟨j + 1, ⟨Nat.succ_le_succ (Nat.zero_le j), hj⟩, ?_⟩
    dsimp only
    have hcos := cos_div_intCast_eq_cos_div_natAbs ((↑(j + 1) : ℝ) * Real.pi) k
    rw [div_mul_eq_mul_div, hcos, hm_succ]
    congr 2
    push_cast
    ring
  · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
    refine ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only
    have hcos := cos_div_intCast_eq_cos_div_natAbs ((i : ℝ) * Real.pi) k
    rw [div_mul_eq_mul_div, hcos, hm_succ]
    congr 2
    have hi_cast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
    rw [hi_cast]

/-- For any `k : ℤ` with `k ∉ {-1, 0, 1}`, `cos(π / k)` is the greatest real root of `U_{k - 1}`. -/
theorem isGreatest_setOf_eval_U_sub_one_eq_zero {k : ℤ} (hk : k ∉ ({-1, 0, 1} : Set ℤ)) :
    IsGreatest {x : ℝ | (U ℝ (k - 1)).eval x = 0} (Real.cos (Real.pi / (k : ℝ))) := by
  have hk_abs : 2 ≤ k.natAbs := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  have hm_pos : 1 ≤ k.natAbs - 1 := by omega
  have hn_real : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < k.natAbs)
  rw [setOf_eval_U_sub_one_eq_zero hk]
  refine ⟨⟨1, ⟨le_rfl, hm_pos⟩, ?_⟩, ?_⟩
  · dsimp only
    congr 1
    ring
  · rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩
    dsimp only
    rw [div_mul_eq_mul_div, cos_div_intCast_eq_cos_div_natAbs,
      cos_div_intCast_eq_cos_div_natAbs Real.pi k]
    apply Real.strictAntiOn_cos.antitoneOn
    · refine ⟨by positivity, ?_⟩
      have hle : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.natAbs)
      exact div_le_self Real.pi_pos.le hle
    · refine ⟨by positivity, ?_⟩
      have hi_le : (i : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (by omega : i ≤ k.natAbs)
      rw [div_le_iff₀ hn_real]
      nlinarith [Real.pi_pos]
    · have hi1_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      calc
        Real.pi / (k.natAbs : ℝ) = 1 * Real.pi / (k.natAbs : ℝ) := by ring
        _ ≤ (i : ℝ) * Real.pi / (k.natAbs : ℝ) := by gcongr

/-- For any `d : ℕ` and `q : ℝ` strictly greater than `cos(π / (d + 1))`, `U_d(q) > 0`. -/
theorem eval_U_natCast_pos_of_cos_pi_div_lt {d : ℕ} {q : ℝ}
    (hq : Real.cos (Real.pi / ((d : ℝ) + 1)) < q) :
    0 < (U ℝ d).eval q := by
  rcases lt_trichotomy q 1 with hq1 | rfl | hq1
  · have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have harg_mem : Real.pi / ((d : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, div_le_self Real.pi_pos.le (by linarith)⟩
    have hq_gt_neg_one : -1 < q := by
      have hcos_pi : -1 ≤ Real.cos (Real.pi / ((d : ℝ) + 1)) := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos.antitoneOn harg_mem ⟨Real.pi_pos.le, le_rfl⟩ harg_mem.2
      linarith
    set u := Real.arccos q
    have hu_mem : u ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg q, Real.arccos_le_pi q⟩
    have hcos_u : Real.cos u = q := Real.cos_arccos hq_gt_neg_one.le hq1.le
    have hu_pos : 0 < u := Real.arccos_pos.mpr hq1
    have hu_lt_div : u < Real.pi / ((d : ℝ) + 1) := by
      by_contra! hle
      have hcos_le := Real.strictAntiOn_cos.antitoneOn harg_mem hu_mem hle
      linarith [hcos_u]
    have hu_lt_pi : u < Real.pi := lt_of_lt_of_le hu_lt_div harg_mem.2
    have hsin_u : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt_pi
    have hmul_lt_pi : ((d : ℝ) + 1) * u < Real.pi := by
      rwa [lt_div_iff₀ hd1_pos, mul_comm] at hu_lt_div
    have hsin_du : 0 < Real.sin (((d : ℝ) + 1) * u) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) hmul_lt_pi
    rw [← hcos_u, eval_U_cos_eq_div d hsin_u.ne']
    exact div_pos (by simpa using hsin_du) hsin_u
  · rw [U_eval_one]
    positivity
  · set u := Real.arcosh q
    have hu_pos : 0 < u := Real.arcosh_pos hq1
    have hcosh_u : Real.cosh u = q := Real.cosh_arcosh hq1.le
    rw [← hcosh_u, eval_U_cosh_eq_div d hu_pos.ne']
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.sinh_pos_iff.mpr hu_pos)

/-- For any `j : ℤ` with `1 ≤ j` and `q : ℝ` strictly greater than `cos(π / j)`,
`U_{j - 1}(q) > 0`. -/
theorem eval_U_pos_of_cos_pi_div_lt {j : ℤ} (hj : 1 ≤ j) {q : ℝ}
    (hq : Real.cos (Real.pi / (j : ℝ)) < q) :
    0 < (U ℝ (j - 1)).eval q := by
  lift j - 1 to ℕ using (by omega) with d hd
  have hj_eq : (j : ℝ) = (d : ℝ) + 1 := by
    have hj_int : j = (d : ℤ) + 1 := by omega
    exact_mod_cast hj_int
  rw [hj_eq] at hq
  exact eval_U_natCast_pos_of_cos_pi_div_lt hq

/-- For any `d : ℕ` and `q : ℝ` with `cos(π / (d + 1)) ≤ q`, `0 ≤ U_d(q)`. -/
theorem eval_U_natCast_nonneg_of_cos_pi_div_le {d : ℕ} {q : ℝ}
    (hq : Real.cos (Real.pi / ((d : ℝ) + 1)) ≤ q) :
    0 ≤ (U ℝ d).eval q := by
  rcases hq.lt_or_eq with hlt | rfl
  · exact (eval_U_natCast_pos_of_cos_pi_div_lt hlt).le
  · cases d with
    | zero => simp
    | succ m =>
      have hk : ((m + 2 : ℕ) : ℤ) ∉ ({-1, 0, 1} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      have hroot := (isGreatest_setOf_eval_U_sub_one_eq_zero hk).1
      have hidx : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have hden : ((m + 1 : ℕ) : ℝ) + 1 = (((m + 2 : ℕ) : ℤ) : ℝ) := by push_cast; ring
      rw [hidx] at hroot
      rw [hden, hroot]

/-- For any `j : ℤ` with `1 ≤ j` and `q : ℝ` satisfying `cos(π / j) ≤ q`, `0 ≤ U_{j - 1}(q)`. -/
theorem eval_U_nonneg_of_cos_pi_div_le {j : ℤ} (hj : 1 ≤ j) {q : ℝ}
    (hq : Real.cos (Real.pi / (j : ℝ)) ≤ q) :
    0 ≤ (U ℝ (j - 1)).eval q := by
  lift j - 1 to ℕ using (by omega) with d hd
  have hj_eq : (j : ℝ) = (d : ℝ) + 1 := by
    have hj_int : j = (d : ℤ) + 1 := by omega
    exact_mod_cast hj_int
  rw [hj_eq] at hq
  exact eval_U_natCast_nonneg_of_cos_pi_div_le hq

/-- For any `j : ℤ` with `2 ≤ j` and `q : ℝ` strictly between the two largest roots
`cos(2π / j)` and `cos(π / j)` of `U_{j - 1}`, `U_{j - 1}(q) < 0`. -/
theorem eval_U_neg_of_mem_Ioo_cos {j : ℤ} (hj : 2 ≤ j) {q : ℝ}
    (hq₁ : Real.cos (2 * Real.pi / (j : ℝ)) < q) (hq₂ : q < Real.cos (Real.pi / (j : ℝ))) :
    (U ℝ (j - 1)).eval q < 0 := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have harg1 : Real.pi / (j : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, div_le_self Real.pi_pos.le (by linarith)⟩
  have harg2 : 2 * Real.pi / (j : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hj_pos]
    nlinarith [Real.pi_pos]
  have hq_gt_neg_one : -1 < q := by
    have hcos_pi : -1 ≤ Real.cos (2 * Real.pi / (j : ℝ)) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos.antitoneOn harg2 ⟨Real.pi_pos.le, le_rfl⟩ harg2.2
    linarith
  have hq_lt_one : q < 1 := by
    have hcos_zero : Real.cos (Real.pi / (j : ℝ)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ harg1 (by positivity)
    linarith
  set u := Real.arccos q
  have hu_mem : u ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg q, Real.arccos_le_pi q⟩
  have hcos_u : Real.cos u = q := Real.cos_arccos hq_gt_neg_one.le hq_lt_one.le
  have hu_gt : Real.pi / (j : ℝ) < u := by
    by_contra! hle
    have hcos_le := Real.strictAntiOn_cos.antitoneOn hu_mem harg1 hle
    linarith [hcos_u]
  have hu_lt : u < 2 * Real.pi / (j : ℝ) := by
    by_contra! hle
    have hcos_le := Real.strictAntiOn_cos.antitoneOn harg2 hu_mem hle
    linarith [hcos_u]
  have hu_pos : 0 < u := lt_trans (by positivity) hu_gt
  have hu_lt_pi : u < Real.pi := lt_of_lt_of_le hu_lt harg2.2
  have hsin_u : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt_pi
  have hju_gt_pi : Real.pi < (j : ℝ) * u := by
    rwa [div_lt_iff₀ hj_pos, mul_comm] at hu_gt
  have hju_lt_two_pi : (j : ℝ) * u < 2 * Real.pi := by
    rwa [lt_div_iff₀ hj_pos, mul_comm] at hu_lt
  have hsin_ju : Real.sin ((j : ℝ) * u) < 0 := by
    have hshift : Real.sin ((j : ℝ) * u) = -Real.sin ((j : ℝ) * u - Real.pi) := by
      have := Real.sin_add_pi ((j : ℝ) * u - Real.pi)
      rwa [sub_add_cancel] at this
    rw [hshift, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [← hcos_u, eval_U_cos_eq_div (j - 1) hsin_u.ne']
  have hcoeff : (((j - 1 : ℤ) : ℝ) + 1) * u = (j : ℝ) * u := by push_cast; ring
  rw [hcoeff]
  exact div_neg_of_neg_of_pos hsin_ju hsin_u

/-! ### Monotonicity of Chebyshev Polynomials of the First Kind in the Degree -/

/-- The monotonicity threshold index `τ(x) = ⌊π / arccos x⌋₊` for the sequence `k ↦ T_k(x)`. -/
noncomputable def chebyshevTau (x : ℝ) : ℕ :=
  ⌊Real.pi / Real.arccos x⌋₊

/-- Definitional unfolding of `chebyshevTau`. -/
theorem chebyshevTau_def (x : ℝ) : chebyshevTau x = ⌊Real.pi / Real.arccos x⌋₊ := by
  rfl

@[simp, grind =]
theorem chebyshevTau_zero : chebyshevTau 0 = 2 := by
  rw [chebyshevTau_def, Real.arccos_zero, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ Real.pi_pos.ne']
  norm_num

/-- For `0 ≤ x < 1`, the monotonicity threshold satisfies `2 ≤ chebyshevTau x`. -/
theorem two_le_chebyshevTau {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 2 ≤ chebyshevTau x := by
  rw [chebyshevTau_def, Nat.le_floor_iff (by positivity [Real.arccos_nonneg x])]
  have harc_pos : 0 < Real.arccos x := Real.arccos_pos.mpr hx1
  have harc_le : Real.arccos x ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, hx1.le⟩ hx0
  rw [Nat.cast_ofNat, le_div_iff₀ harc_pos]
  linarith

/-- If `1 ≤ m` and `cos(π / m) ≤ x < 1`, then `m ≤ chebyshevTau x`. -/
theorem le_chebyshevTau_of_cos_pi_div_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : Real.cos (Real.pi / (m : ℝ)) ≤ x) (hx1 : x < 1) :
    m ≤ chebyshevTau x := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have harg : Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, div_le_self Real.pi_pos.le hm_real⟩
  have hx_ge_neg_one : -1 ≤ x := by
    have hcos_pi : -1 ≤ Real.cos (Real.pi / (m : ℝ)) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos.antitoneOn harg ⟨Real.pi_pos.le, le_rfl⟩ harg.2
    linarith
  have harc_pos : 0 < Real.arccos x := Real.arccos_pos.mpr hx1
  have harc_le : Real.arccos x ≤ Real.pi / (m : ℝ) := by
    rw [← Real.arccos_cos harg.1 harg.2]
    exact Real.strictAntiOn_arccos.antitoneOn
      ⟨by linarith [Real.neg_one_le_cos (Real.pi / (m : ℝ))],
        Real.cos_le_one (Real.pi / (m : ℝ))⟩
      ⟨hx_ge_neg_one, hx1.le⟩ hx0
  rw [chebyshevTau_def, Nat.le_floor_iff (by positivity)]
  rw [le_div_iff₀ harc_pos]
  calc
    (m : ℝ) * Real.arccos x ≤ (m : ℝ) * (Real.pi / (m : ℝ)) := by gcongr
    _ = Real.pi := mul_div_cancel₀ _ (by positivity)

/-- For `0 ≤ x < 1`, the sequence `k ↦ T_k(x)` is strictly decreasing on
`{0, …, chebyshevTau x}`. -/
theorem strictAntiOn_eval_T_Icc_zero_chebyshevTau {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    StrictAntiOn (fun k : ℕ ↦ (T ℝ k).eval x) (Set.Icc 0 (chebyshevTau x)) := by
  set u := Real.arccos x
  have hu_pos : 0 < u := Real.arccos_pos.mpr hx1
  have hcos_u : Real.cos u = x := Real.cos_arccos (by linarith) hx1.le
  intro i hi j hj hij
  have hku_le_pi : ∀ k : ℕ, k ≤ chebyshevTau x → (k : ℝ) * u ≤ Real.pi := by
    intro k hk
    rw [chebyshevTau_def] at hk
    have hk' : (k : ℝ) ≤ Real.pi / u := (Nat.le_floor_iff (by positivity)).mp hk
    exact (le_div_iff₀ hu_pos).mp hk'
  dsimp
  rw [← hcos_u, T_real_cos, T_real_cos]
  simp only [Int.cast_natCast]
  apply Real.strictAntiOn_cos
  · exact ⟨by positivity, hku_le_pi i hi.2⟩
  · exact ⟨by positivity, hku_le_pi j hj.2⟩
  · have hij_r : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_right hij_r hu_pos

/-- For `0 ≤ x < 1`, the sequence `k ↦ T_k(x)` is strictly decreasing on
`{1, …, chebyshevTau x}`. -/
theorem strictAntiOn_eval_T_Icc_chebyshevTau {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    StrictAntiOn (fun k : ℕ ↦ (T ℝ k).eval x) (Set.Icc 1 (chebyshevTau x)) :=
  (strictAntiOn_eval_T_Icc_zero_chebyshevTau hx0 hx1).mono
    (Set.Icc_subset_Icc_left (Nat.zero_le 1))

/-- For `1 < x`, the sequence `k ↦ T_k(x)` is strictly increasing on `ℕ`. -/
theorem strictMono_eval_T_of_one_lt {x : ℝ} (hx : 1 < x) :
    StrictMono (fun k : ℕ ↦ (T ℝ k).eval x) := by
  set u := Real.arcosh x
  have hu_pos : 0 < u := Real.arcosh_pos hx
  have hcosh_u : Real.cosh u = x := Real.cosh_arcosh hx.le
  intro i j hij
  dsimp
  rw [← hcosh_u, T_real_cosh, T_real_cosh]
  simp only [Int.cast_natCast]
  have hiu_nonneg : 0 ≤ (i : ℝ) * u := by positivity
  have hju_nonneg : 0 ≤ (j : ℝ) * u := by positivity
  have hij_mul : (i : ℝ) * u < (j : ℝ) * u :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) hu_pos
  have hcosh_i_pos : 0 < Real.cosh ((i : ℝ) * u) := Real.cosh_pos _
  have hcosh_j_pos : 0 < Real.cosh ((j : ℝ) * u) := Real.cosh_pos _
  rw [← Real.arcosh_lt_arcosh hcosh_i_pos hcosh_j_pos,
    Real.arcosh_cosh hiu_nonneg, Real.arcosh_cosh hju_nonneg]
  exact hij_mul


/-! ### Odd-Period Alternating Trigonometric Sum Identities -/

private lemma alternating_shift_sub_eq_add {n : ℕ} (hn : Odd n) {x : ℤ → ℝ}
    (hx : Function.Periodic x n) (i : ℤ) :
    x i - (∑ j ∈ Finset.Icc (1 : ℤ) (n - 1), (-1 : ℝ) ^ j * x (i + j)) =
      x (i + 1) + ∑ j ∈ Finset.Icc (1 : ℤ) (n - 1), (-1 : ℝ) ^ j * x (i + 1 + j) := by
  have hn_pos : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn.pos
  set y : ℤ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), (-1 : ℝ) ^ j * x (k + j)
  set f : ℤ → ℝ := fun j ↦ (-1 : ℝ) ^ j * x (i + j)
  have hsum_left : ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), f j =
      f 1 + ∑ j ∈ Finset.Icc (2 : ℤ) (n : ℤ), f j := by
    have hIcc : Finset.Icc (1 : ℤ) (n : ℤ) = insert (1 : ℤ) (Finset.Icc (2 : ℤ) (n : ℤ)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert]
    simp only [Finset.mem_Icc]
    omega
  have hsum_right : ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), f j = y i + f n := by
    have hIcc : Finset.Icc (1 : ℤ) (n : ℤ) =
        insert (n : ℤ) (Finset.Icc (1 : ℤ) ((n : ℤ) - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert, add_comm]
    simp only [Finset.mem_Icc]
    omega
  have hshift : ∑ j ∈ Finset.Icc (2 : ℤ) (n : ℤ), f j = -y (i + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      dsimp [f]
      have hj_eq : j = (j - 1) + 1 := by omega
      have hpow : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
        conv_lhs => rw [hj_eq]
        rw [zpow_add_one₀ (by norm_num)]
        ring
      have harg : i + j = i + 1 + (j - 1) := by omega
      rw [hpow, harg]
      ring
  have hf1 : f 1 = -x (i + 1) := by
    dsimp [f]; norm_num
  have hfn : f n = -x i := by
    dsimp [f]
    rw [zpow_natCast, hn.neg_one_pow, hx i]
    ring
  have heq : f 1 + (-y (i + 1)) = y i + f n := by
    rw [← hshift, ← hsum_left, hsum_right]
  rw [hf1, hfn] at heq
  linarith

private lemma alternating_aux_periodic {n : ℕ} {x : ℤ → ℝ} (hx : Function.Periodic x n) :
    Function.Periodic
      (fun i : ℤ ↦ x i + ∑ j ∈ Finset.Icc (1 : ℤ) (n - 1), (-1 : ℝ) ^ j * x (i + j)) n := by
  intro i
  dsimp
  rw [hx i]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show i + (n : ℤ) + j = (i + j) + (n : ℤ) by ring, hx (i + j)]

private lemma sum_Icc_int_sub (f : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n, (f (i + 1) - f i) = f ((n : ℤ) + 1) - f 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (m : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert, ih]
    · push_cast; ring
    · simp only [Finset.mem_Icc]; omega

/-- For any odd natural number `n` and `n`-periodic sequence `x : ℤ → ℝ`,
`∑_{i=1}^n sin(∑_{j=1}^{n-1} (-1)^j x_{i+j}) sin(x_i) = 0`. -/
theorem sum_sin_alternating_mul_sin_eq_zero {n : ℕ} (hn : Odd n) {x : ℤ → ℝ}
    (hx : Function.Periodic x n) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n,
      Real.sin (∑ j ∈ Finset.Icc (1 : ℤ) (n - 1), (-1 : ℝ) ^ j * x (i + j)) *
        Real.sin (x i) = 0 := by
  set y : ℤ → ℝ := fun i ↦ ∑ j ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), (-1 : ℝ) ^ j * x (i + j)
  set z : ℤ → ℝ := fun i ↦ x i + y i
  have hterm : ∀ i : ℤ, 2 * (Real.sin (y i) * Real.sin (x i)) =
      Real.cos (z (i + 1)) - Real.cos (z i) := by
    intro i
    have hsub : x i - y i = z (i + 1) := alternating_shift_sub_eq_add hn hx i
    have hprod : 2 * (Real.sin (y i) * Real.sin (x i)) =
        Real.cos (x i - y i) - Real.cos (x i + y i) := by
      rw [Real.cos_sub, Real.cos_add]
      ring
    rw [hprod, hsub]
  have hsum2 : 2 * ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), Real.sin (y i) * Real.sin (x i) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [sum_Icc_int_sub (fun i : ℤ ↦ Real.cos (z i)) n]
    have hz : z ((n : ℤ) + 1) = z 1 := by
      rw [add_comm]
      exact alternating_aux_periodic hx 1
    rw [hz, sub_self]
  linarith

/-- For any odd natural number `n` and `n`-periodic sequence `x : ℤ → ℝ`,
`∑_{i=1}^n sin(∑_{j=1}^{n-1} (-1)^j x_{i+j}) cos(x_i) = 0`. -/
theorem sum_sin_alternating_mul_cos_eq_zero {n : ℕ} (hn : Odd n) {x : ℤ → ℝ}
    (hx : Function.Periodic x n) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n,
      Real.sin (∑ j ∈ Finset.Icc (1 : ℤ) (n - 1), (-1 : ℝ) ^ j * x (i + j)) *
        Real.cos (x i) = 0 := by
  set y : ℤ → ℝ := fun i ↦ ∑ j ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), (-1 : ℝ) ^ j * x (i + j)
  set z : ℤ → ℝ := fun i ↦ x i + y i
  have hterm : ∀ i : ℤ, 2 * (Real.sin (y i) * Real.cos (x i)) =
      Real.sin (z i) - Real.sin (z (i + 1)) := by
    intro i
    have hsub : x i - y i = z (i + 1) := alternating_shift_sub_eq_add hn hx i
    have hprod : 2 * (Real.sin (y i) * Real.cos (x i)) =
        Real.sin (x i + y i) - Real.sin (x i - y i) := by
      rw [Real.sin_add, Real.sin_sub]
      ring
    rw [hprod, hsub]
  have hsum2 : 2 * ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), Real.sin (y i) * Real.cos (x i) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    have hneg : ∀ i : ℤ, Real.sin (z i) - Real.sin (z (i + 1)) =
        (-Real.sin (z (i + 1))) - (-Real.sin (z i)) := fun _ ↦ by ring
    simp_rw [hneg]
    rw [sum_Icc_int_sub (fun i : ℤ ↦ -Real.sin (z i)) n]
    have hz : z ((n : ℤ) + 1) = z 1 := by
      rw [add_comm]
      exact alternating_aux_periodic hx 1
    rw [hz, sub_self]
  linarith

private lemma emod_toNat_lt {n : ℕ} (hn : 0 < n) (k : ℤ) : (k % (n : ℤ)).toNat < n := by
  have hn_z : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  exact (Int.toNat_lt (Int.emod_nonneg k hn_z.ne')).mpr (Int.emod_lt_of_pos k hn_z)

private def finPeriodicExtend {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (k : ℤ) : ℝ :=
  x ⟨(k % (n : ℤ)).toNat, emod_toNat_lt hn k⟩

private lemma periodic_finPeriodicExtend {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Function.Periodic (finPeriodicExtend hn x) n := by
  intro k
  simp only [finPeriodicExtend, Int.add_emod_right]

private lemma finPeriodicExtend_natCast {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (m : ℕ) :
    finPeriodicExtend hn x (m : ℤ) = x ⟨m % n, Nat.mod_lt _ hn⟩ := by
  simp only [finPeriodicExtend, ← Int.natCast_emod, Int.toNat_natCast]

private lemma sum_fin_eq_sum_Icc_finExtend {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n,
        Real.sin (∑ j ∈ Finset.Icc 1 (n - 1),
          (-1 : ℝ) ^ j * x ⟨((i : ℕ) + j) % n, Nat.mod_lt _ hn⟩) * g (x i) =
      ∑ i ∈ Finset.Icc (1 : ℤ) n,
        Real.sin (∑ j ∈ Finset.Icc (1 : ℤ) (n - 1),
          (-1 : ℝ) ^ j * finPeriodicExtend hn x (i + j)) *
          g (finPeriodicExtend hn x i) := by
  set F : ℤ → ℝ := fun i ↦
    Real.sin (∑ j ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1),
      (-1 : ℝ) ^ j * finPeriodicExtend hn x (i + j)) * g (finPeriodicExtend hn x i)
  have hF_per : Function.Periodic F n := by
    have hx'_per : Function.Periodic (finPeriodicExtend hn x) n := periodic_finPeriodicExtend hn x
    intro i
    dsimp [F]
    rw [hx'_per i]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show i + (n : ℤ) + j = (i + j) + (n : ℤ) by ring, hx'_per (i + j)]
  have hshift : ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), F i =
      ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), F i := by
    have h0 : Finset.Ico (0 : ℤ) (n : ℤ) = insert (0 : ℤ) (Finset.Ico (1 : ℤ) (n : ℤ)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h1 : Finset.Icc (1 : ℤ) (n : ℤ) = insert (n : ℤ) (Finset.Ico (1 : ℤ) (n : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h0, h1, Finset.sum_insert, Finset.sum_insert]
    · have hFn : F (n : ℤ) = F 0 := by simpa using hF_per 0
      rw [hFn]
    · simp only [Finset.mem_Ico]; omega
    · simp only [Finset.mem_Ico]; omega
  rw [← hshift]
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ ((i : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast i.isLt⟩
  · intro i₁ _ i₂ _ h
    ext
    exact_mod_cast h
  · intro k hk
    rw [Finset.mem_Ico] at hk
    lift k to ℕ using hk.1
    exact ⟨⟨k, by exact_mod_cast hk.2⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    dsimp [F]
    have hxi : finPeriodicExtend hn x ((i : ℕ) : ℤ) = x i := by
      rw [finPeriodicExtend_natCast]
      congr 1
      ext
      exact Nat.mod_eq_of_lt i.isLt
    rw [hxi]
    congr 2
    refine Finset.sum_bij (fun (j : ℕ) _ ↦ (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      exact_mod_cast h
    · intro k hk
      rw [Finset.mem_Icc] at hk
      lift k to ℕ using (by omega)
      exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · intro j _
      rw [zpow_natCast]
      have hadd : ((i : ℕ) : ℤ) + (j : ℤ) = (((i : ℕ) + j : ℕ) : ℤ) := by push_cast; rfl
      rw [hadd, finPeriodicExtend_natCast]

/-- Finite-tuple form of the odd-period alternating sine-sine sum identity: for odd `n` and
`x : Fin n → ℝ` extended cyclically modulo `n`,
`∑_{i : Fin n} sin(∑_{j=1}^{n-1} (-1)^j x_{(i+j) mod n}) sin(x_i) = 0`. -/
theorem sum_fin_sin_alternating_mul_sin_eq_zero {n : ℕ} (hn : Odd n) (x : Fin n → ℝ) :
    ∑ i : Fin n,
      Real.sin (∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ j * x ⟨((i : ℕ) + j) % n, Nat.mod_lt _ hn.pos⟩) *
          Real.sin (x i) = 0 := by
  rw [sum_fin_eq_sum_Icc_finExtend hn.pos x Real.sin]
  exact sum_sin_alternating_mul_sin_eq_zero hn (periodic_finPeriodicExtend hn.pos x)

/-- Finite-tuple form of the odd-period alternating sine-cosine sum identity: for odd `n` and
`x : Fin n → ℝ` extended cyclically modulo `n`,
`∑_{i : Fin n} sin(∑_{j=1}^{n-1} (-1)^j x_{(i+j) mod n}) cos(x_i) = 0`. -/
theorem sum_fin_sin_alternating_mul_cos_eq_zero {n : ℕ} (hn : Odd n) (x : Fin n → ℝ) :
    ∑ i : Fin n,
      Real.sin (∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ j * x ⟨((i : ℕ) + j) % n, Nat.mod_lt _ hn.pos⟩) *
          Real.cos (x i) = 0 := by
  rw [sum_fin_eq_sum_Icc_finExtend hn.pos x Real.cos]
  exact sum_sin_alternating_mul_cos_eq_zero hn (periodic_finPeriodicExtend hn.pos x)


/-! ### Three-Index and Product-to-Sum/Difference Chebyshev Identities -/

section Identities

private lemma U_casorati_U (R : Type*) [CommRing R] (i m : ℤ) :
    U R m * U R (i + m) - U R (m - 1) * U R (i + m + 1) = U R i := by
  have hstep : ∀ k : ℤ,
      U R (k + 1) * U R (i + (k + 1)) - U R ((k + 1) - 1) * U R (i + (k + 1) + 1) =
        U R k * U R (i + k) - U R (k - 1) * U R (i + k + 1) := by
    intro k
    have h1 := U_add_one R k
    have h2 := U_add_two R (i + k)
    have ha1 : i + (k + 1) = i + k + 1 := by ring
    have ha2 : (k + 1) - 1 = k := by ring
    have ha3 : i + (k + 1) + 1 = i + k + 2 := by ring
    rw [ha3, ha1, ha2]
    linear_combination U R (i + k + 1) * h1 - U R k * h2
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => exact (hstep m).trans ih
  | pred m ih =>
    have hp := hstep (-(m : ℤ) - 1)
    have hm_eq : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
    rw [hm_eq] at hp
    exact hp.symm.trans ih

private lemma U_casorati_T (R : Type*) [CommRing R] (i m : ℤ) :
    U R m * T R (i + m) - U R (m - 1) * T R (i + m + 1) = T R i := by
  have hstep : ∀ k : ℤ,
      U R (k + 1) * T R (i + (k + 1)) - U R ((k + 1) - 1) * T R (i + (k + 1) + 1) =
        U R k * T R (i + k) - U R (k - 1) * T R (i + k + 1) := by
    intro k
    have h1 := U_add_one R k
    have h2 := T_add_two R (i + k)
    have ha1 : i + (k + 1) = i + k + 1 := by ring
    have ha2 : (k + 1) - 1 = k := by ring
    have ha3 : i + (k + 1) + 1 = i + k + 2 := by ring
    rw [ha3, ha1, ha2]
    linear_combination T R (i + k + 1) * h1 - U R k * h2
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => exact (hstep m).trans ih
  | pred m ih =>
    have hp := hstep (-(m : ℤ) - 1)
    have hm_eq : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
    rw [hm_eq] at hp
    exact hp.symm.trans ih

/-- Three-index identity for Chebyshev polynomials of the second kind over any commutative ring:
`U_{k - j - 1} U_i + U_{j - i - 1} U_k = U_{k - i - 1} U_j` for all `i j k : ℤ`. -/
theorem U_sub_one_mul_U_add (R : Type*) [CommRing R] (i j k : ℤ) :
    U R (k - j - 1) * U R i + U R (j - i - 1) * U R k = U R (k - i - 1) * U R j := by
  suffices ∀ d : ℤ,
      U R (d - 1) * U R i + U R (j - i - 1) * U R (j + d) = U R (j + d - i - 1) * U R j by
    simpa [add_sub_cancel] using this (k - j)
  intro d
  induction d using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    have hc := U_casorati_U R i (j - i)
    have hj1 : i + (j - i) = j := by ring
    rw [hj1] at hc
    have hd0 : (1 : ℤ) - 1 = 0 := by ring
    have hd1 : j + 1 - i - 1 = j - i := by ring
    rw [hd0, U_zero, hd1]
    linear_combination -hc
  | add_two d ih1 ih2 =>
    have h1 := U_add_two R ((d : ℤ) - 1)
    have h2 := U_add_two R (j + (d : ℤ))
    have h3 := U_add_two R (j + (d : ℤ) - i - 1)
    linear_combination (norm := ring_nf)
      U R i * h1 + U R (j - i - 1) * h2 - U R j * h3 + 2 * (X : R[X]) * ih1 - ih2
  | neg_add_one d ih1 ih2 =>
    have h1 := U_sub_two R (-(d : ℤ))
    have h2 := U_sub_one R (j - (d : ℤ))
    have h3 := U_sub_one R (j - (d : ℤ) - i - 1)
    linear_combination (norm := ring_nf)
      U R i * h1 + U R (j - i - 1) * h2 - U R j * h3 + 2 * (X : R[X]) * ih1 - ih2

/-- Pointwise evaluation form of `U_sub_one_mul_U_add`:
`U_{k - j - 1}(q) U_i(q) + U_{j - i - 1}(q) U_k(q) = U_{k - i - 1}(q) U_j(q)`. -/
theorem eval_U_sub_one_mul_U_add {R : Type*} [CommRing R] (i j k : ℤ) (q : R) :
    (U R (k - j - 1)).eval q * (U R i).eval q + (U R (j - i - 1)).eval q * (U R k).eval q =
      (U R (k - i - 1)).eval q * (U R j).eval q := by
  simpa using congr_arg (Polynomial.eval q) (U_sub_one_mul_U_add R i j k)

/-- Mixed three-index identity for Chebyshev polynomials of the first and second kinds over any
commutative ring: `U_{k - j - 1} T_i + U_{j - i - 1} T_k = U_{k - i - 1} T_j` for `i j k : ℤ`. -/
theorem U_sub_one_mul_T_add (R : Type*) [CommRing R] (i j k : ℤ) :
    U R (k - j - 1) * T R i + U R (j - i - 1) * T R k = U R (k - i - 1) * T R j := by
  suffices ∀ d : ℤ,
      U R (d - 1) * T R i + U R (j - i - 1) * T R (j + d) = U R (j + d - i - 1) * T R j by
    simpa [add_sub_cancel] using this (k - j)
  intro d
  induction d using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    have hc := U_casorati_T R i (j - i)
    have hj1 : i + (j - i) = j := by ring
    rw [hj1] at hc
    have hd0 : (1 : ℤ) - 1 = 0 := by ring
    have hd1 : j + 1 - i - 1 = j - i := by ring
    rw [hd0, U_zero, hd1]
    linear_combination -hc
  | add_two d ih1 ih2 =>
    have h1 := U_add_two R ((d : ℤ) - 1)
    have h2 := T_add_two R (j + (d : ℤ))
    have h3 := U_add_two R (j + (d : ℤ) - i - 1)
    linear_combination (norm := ring_nf)
      T R i * h1 + U R (j - i - 1) * h2 - T R j * h3 + 2 * (X : R[X]) * ih1 - ih2
  | neg_add_one d ih1 ih2 =>
    have h1 := U_sub_two R (-(d : ℤ))
    have h2 := T_sub_one R (j - (d : ℤ))
    have h3 := U_sub_one R (j - (d : ℤ) - i - 1)
    linear_combination (norm := ring_nf)
      T R i * h1 + U R (j - i - 1) * h2 - T R j * h3 + 2 * (X : R[X]) * ih1 - ih2

/-- Pointwise evaluation form of `U_sub_one_mul_T_add`:
`U_{k - j - 1}(q) T_i(q) + U_{j - i - 1}(q) T_k(q) = U_{k - i - 1}(q) T_j(q)`. -/
theorem eval_U_sub_one_mul_T_add {R : Type*} [CommRing R] (i j k : ℤ) (q : R) :
    (U R (k - j - 1)).eval q * (T R i).eval q + (U R (j - i - 1)).eval q * (T R k).eval q =
      (U R (k - i - 1)).eval q * (T R j).eval q := by
  simpa using congr_arg (Polynomial.eval q) (U_sub_one_mul_T_add R i j k)

/-- Sum-to-product identity for Chebyshev polynomials of the second kind over any commutative ring:
`U_{i - j} + U_{i + j} = 2 T_j U_i` for all `i j : ℤ`. -/
theorem U_sub_add_U_add (R : Type*) [CommRing R] (i j : ℤ) :
    U R (i - j) + U R (i + j) = 2 * T R j * U R i := by
  induction j using Polynomial.Chebyshev.induct' with
  | zero => simp [two_mul]
  | one =>
    rw [T_one]
    linear_combination U_add_one R i
  | add_two j ih1 ih2 =>
    have h1 := U_sub_two R (i - (j : ℤ))
    have h2 := U_add_two R (i + (j : ℤ))
    have h3 := T_add_two R (j : ℤ)
    linear_combination (norm := ring_nf)
      h1 + h2 - 2 * U R i * h3 + 2 * (X : R[X]) * ih1 - ih2
  | neg j ih =>
    rw [sub_neg_eq_add, ← sub_eq_add_neg, T_neg, add_comm]
    exact ih

/-- Pointwise evaluation form of `U_sub_add_U_add`:
`U_{i - j}(q) + U_{i + j}(q) = 2 T_j(q) U_i(q)`. -/
theorem eval_U_sub_add_U_add {R : Type*} [CommRing R] (i j : ℤ) (q : R) :
    (U R (i - j)).eval q + (U R (i + j)).eval q = 2 * (T R j).eval q * (U R i).eval q := by
  simpa using congr_arg (Polynomial.eval q) (U_sub_add_U_add R i j)

/-- Sum-to-product identity for Chebyshev polynomials of the first kind over any commutative ring:
`T_{i - j} + T_{i + j} = 2 T_j T_i` for all `i j : ℤ`. -/
theorem T_sub_add_T_add (R : Type*) [CommRing R] (i j : ℤ) :
    T R (i - j) + T R (i + j) = 2 * T R j * T R i := by
  linear_combination -T_mul_T R i j

/-- Pointwise evaluation form of `T_sub_add_T_add`:
`T_{i - j}(q) + T_{i + j}(q) = 2 T_j(q) T_i(q)`. -/
theorem eval_T_sub_add_T_add {R : Type*} [CommRing R] (i j : ℤ) (q : R) :
    (T R (i - j)).eval q + (T R (i + j)).eval q = 2 * (T R j).eval q * (T R i).eval q := by
  simpa using congr_arg (Polynomial.eval q) (T_sub_add_T_add R i j)

/-- Difference-to-product identity for Chebyshev polynomials of the second kind over any
commutative ring: `U_{i + j} - U_{i - j} = 2 T_{i + 1} U_{j - 1}` for all `i j : ℤ`. -/
theorem U_add_sub_U_sub (R : Type*) [CommRing R] (i j : ℤ) :
    U R (i + j) - U R (i - j) = 2 * T R (i + 1) * U R (j - 1) := by
  have hsum := U_sub_add_U_add R (j - 1) (i + 1)
  have hidx1 : (j - 1) - (i + 1) = -(i - j) - 2 := by ring
  have hidx2 : (j - 1) + (i + 1) = i + j := by ring
  rw [hidx1, U_neg_sub_two, hidx2] at hsum
  linear_combination hsum

/-- Pointwise evaluation form of `U_add_sub_U_sub`:
`U_{i + j}(q) - U_{i - j}(q) = 2 T_{i + 1}(q) U_{j - 1}(q)`. -/
theorem eval_U_add_sub_U_sub {R : Type*} [CommRing R] (i j : ℤ) (q : R) :
    (U R (i + j)).eval q - (U R (i - j)).eval q =
      2 * (T R (i + 1)).eval q * (U R (j - 1)).eval q := by
  simpa using congr_arg (Polynomial.eval q) (U_add_sub_U_sub R i j)

/-- Difference-to-product identity for Chebyshev polynomials of the first kind over any commutative
ring: `T_{j - i} - T_{j + i} = 2 (1 - X ^ 2) U_{j - 1} U_{i - 1}` for all `i j : ℤ`. -/
theorem T_sub_sub_T_add (R : Type*) [CommRing R] (i j : ℤ) :
    T R (j - i) - T R (j + i) = 2 * (1 - X ^ 2) * U R (j - 1) * U R (i - 1) := by
  induction i using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one =>
    have h1 := one_sub_X_sq_mul_U_eq_pol_in_T R (j - 1)
    have h2 := T_add_one R j
    have hj1 : j - 1 + 1 = j := by ring
    have hj2 : j - 1 + 2 = j + 1 := by ring
    rw [hj1, hj2] at h1
    rw [sub_self, U_zero]
    linear_combination -2 * h1 + h2
  | add_two i ih1 ih2 =>
    have h1 := T_sub_two R (j - (i : ℤ))
    have h2 := T_add_two R (j + (i : ℤ))
    have h3 := U_add_two R ((i : ℤ) - 1)
    linear_combination (norm := ring_nf)
      h1 - h2 - 2 * (1 - (X : R[X]) ^ 2) * U R (j - 1) * h3 + 2 * (X : R[X]) * ih1 - ih2
  | neg i ih =>
    have hneg := U_neg_sub_one R i
    rw [sub_neg_eq_add, ← sub_eq_add_neg, hneg]
    linear_combination -ih

/-- Pointwise evaluation form of `T_sub_sub_T_add`:
`T_{j - i}(q) - T_{j + i}(q) = 2 (1 - q ^ 2) U_{j - 1}(q) U_{i - 1}(q)`. -/
theorem eval_T_sub_sub_T_add {R : Type*} [CommRing R] (i j : ℤ) (q : R) :
    (T R (j - i)).eval q - (T R (j + i)).eval q =
      2 * (1 - q ^ 2) * (U R (j - 1)).eval q * (U R (i - 1)).eval q := by
  simpa using congr_arg (Polynomial.eval q) (T_sub_sub_T_add R i j)

end Identities

end Papers.arxiv_2112_10197

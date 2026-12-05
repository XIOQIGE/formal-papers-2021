module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay V. Proskurin, "On Separation
   between the Degree of a Boolean Function and the Block Sensitivity", arXiv:2101.08600,
   https://arxiv.org/abs/2101.08600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08600.Defs

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.IntervalCases

/-!
# Section 5: Unique degree-4 symmetrization polynomial on 10 variables

This module formalizes Section 5 of Nikolay V. Proskurin, *On Separation between the Degree of a
Boolean Function and the Block Sensitivity* (`arXiv:2101.08600`):

* **Section 5.1 (Interpolation)**: For any Boolean function `f : {0, 1}ⁿ → {0, 1}` fully sensitive
  at `0` with `n ≥ 8`, its symmetrization polynomial `p` satisfies
  `sup_{x ∈ [0, n]} |p⁽⁴⁾(x)| ≥ 1 / 6`, and equality holds if and only if `p = symExamplePoly`
  (Equation `\eqref{sym_example}`), proved unconditionally for polynomials of arbitrary degree.
* **Section 5.2 (Linear programming)**: For any Boolean function `f : {0, 1}¹⁰ → {0, 1}` fully
  sensitive at `0` with `deg(f) ≤ 4`, its symmetrization polynomial `p` equals `symExamplePoly`.
  We prove this algebraically via exact rational interpolation identities on `{0, 1, 2, 7, 8}`,
  `{0, 1, 2, 5, 7}`, and `{0, 2, 5, 8, 10}`, replacing the numerical linear-programming solver
  in the source paper by a completely formal proof under standard Lean axioms.
* **Realizability remark**: We also verify the remark in Section 5.1 that `C(10, k) * p̃(k) ∈ ℕ`
  and `0 ≤ p̃(k) ≤ 1` for every `k = 0, …, 10`, and exhibit an explicit Boolean function on `10`
  variables whose symmetrization is `symExamplePoly`, serving as a non-degenerate witness for
  Section 5.1.

## Main results

* `Papers.arxiv_2101_08600.fourth_derivative_lower_bound`: Section 5.1 lower bound
  `1 / 6 ≤ sup_{x ∈ [0, n]} |p⁽⁴⁾(x)|`.
* `Papers.arxiv_2101_08600.fourth_derivative_eq_one_sixth_iff`: Section 5.1 tightness
  characterization (`= 1 / 6 ↔ p = symExamplePoly`).
* `Papers.arxiv_2101_08600.unique_symmetrization_deg_le_four_ten`: Section 5.2 uniqueness
  theorem for `n = 10` and `deg(f) ≤ 4`.
* `Papers.arxiv_2101_08600.exists_fullySensitiveAtZero_ten_symmetrization_eq`: realizability
  witness for `symExamplePoly` on 10 variables.
-/

public section

namespace Papers.arxiv_2101_08600

open Cslib Cslib.BitString Cslib.QueryComplexity Finset Polynomial

/-! ### Explicit degree-4 Lagrange interpolants on 5-point subsets -/

private theorem iterate_derivative_sub (p q : ℝ[X]) (r : ℕ) :
    derivative^[r] (p - q) = derivative^[r] p - derivative^[r] q := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_sub]

/-- The unique degree-`≤ 4` polynomial agreeing with `p` on `{0, 1, 2, 7, 8}` when `p(0) = 0` and
`p(1) = 1`. Its fourth derivative is constant and equals
`-4/7 + (2/5) p(2) - (4/35) p(7) + (1/14) p(8)` (Equation `\eqref{p1}`). -/
private noncomputable def interp01278 (y2 y7 y8 : ℝ) : ℝ[X] :=
  C (-(1 / 42 : ℝ) + y2 / 60 - y7 / 210 + y8 / 336) * X ^ 4 +
  C (17 / 42 - 16 * y2 / 60 + 11 * y7 / 210 - 10 * y8 / 336) * X ^ 3 +
  C (-(86 / 42 : ℝ) + 71 * y2 / 60 - 26 * y7 / 210 + 23 * y8 / 336) * X ^ 2 +
  C (112 / 42 - 56 * y2 / 60 + 16 * y7 / 210 - 14 * y8 / 336) * X

private theorem interp01278_eval (y2 y7 y8 x : ℝ) :
    (interp01278 y2 y7 y8).eval x =
      -(1 / 42 : ℝ) * (x * (x - 2) * (x - 7) * (x - 8)) +
      (y2 / 60) * (x * (x - 1) * (x - 7) * (x - 8)) -
      (y7 / 210) * (x * (x - 1) * (x - 2) * (x - 8)) +
      (y8 / 336) * (x * (x - 1) * (x - 2) * (x - 7)) := by
  simp only [interp01278, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

private theorem interp01278_fourth_deriv (y2 y7 y8 : ℝ) :
    derivative^[4] (interp01278 y2 y7 y8) =
      C (-(4 / 7 : ℝ) + (2 / 5 : ℝ) * y2 - (4 / 35 : ℝ) * y7 + (1 / 14 : ℝ) * y8) := by
  ext n
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  cases n with
  | zero =>
    simp only [zero_add, interp01278, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C_zero]
    norm_num [Nat.descFactorial]
    ring
  | succ m =>
    rw [coeff_C_succ]
    simp [interp01278]

/-- The unique degree-`≤ 4` polynomial agreeing with `p` on `{0, 1, 2, 5, 7}` when `p(0) = 0` and
`p(1) = 1`. Its fourth derivative is constant and equals
`-1 + (4/5) p(2) - (1/5) p(5) + (2/35) p(7)` (Equation `\eqref{p2}`). -/
private noncomputable def interp01257 (y2 y5 y7 : ℝ) : ℝ[X] :=
  C (-(1 / 24 : ℝ) + y2 / 30 - y5 / 120 + y7 / 420) * X ^ 4 +
  C (14 / 24 - 13 * y2 / 30 + 10 * y5 / 120 - 8 * y7 / 420) * X ^ 3 +
  C (-(59 / 24 : ℝ) + 47 * y2 / 30 - 23 * y5 / 120 + 17 * y7 / 420) * X ^ 2 +
  C (70 / 24 - 35 * y2 / 30 + 14 * y5 / 120 - 10 * y7 / 420) * X

private theorem interp01257_eval (y2 y5 y7 x : ℝ) :
    (interp01257 y2 y5 y7).eval x =
      -(1 / 24 : ℝ) * (x * (x - 2) * (x - 5) * (x - 7)) +
      (y2 / 30) * (x * (x - 1) * (x - 5) * (x - 7)) -
      (y5 / 120) * (x * (x - 1) * (x - 2) * (x - 7)) +
      (y7 / 420) * (x * (x - 1) * (x - 2) * (x - 5)) := by
  simp only [interp01257, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

private theorem interp01257_fourth_deriv (y2 y5 y7 : ℝ) :
    derivative^[4] (interp01257 y2 y5 y7) =
      C (-1 + (4 / 5 : ℝ) * y2 - (1 / 5 : ℝ) * y5 + (2 / 35 : ℝ) * y7) := by
  ext n
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  cases n with
  | zero =>
    simp only [zero_add, interp01257, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C_zero]
    norm_num [Nat.descFactorial]
    ring
  | succ m =>
    rw [coeff_C_succ]
    simp [interp01257]

/-- The unique degree-`≤ 4` polynomial agreeing with `p` on `{0, 2, 5, 8, 10}` when `p(0) = 0`.
Its fourth derivative is constant and equals
`-(1/12) p(2) + (8/75) p(5) - (1/12) p(8) + (3/100) p(10)`. -/
private noncomputable def interp025810 (y2 y5 y8 y10 : ℝ) : ℝ[X] :=
  C (-(y2 / 288) + y5 / 225 - y8 / 288 + y10 / 800) * X ^ 4 +
  C (23 * y2 / 288 - 20 * y5 / 225 + 17 * y8 / 288 - 15 * y10 / 800) * X ^ 3 +
  C (-(170 * y2 / 288) + 116 * y5 / 225 - 80 * y8 / 288 + 66 * y10 / 800) * X ^ 2 +
  C (400 * y2 / 288 - 160 * y5 / 225 + 100 * y8 / 288 - 80 * y10 / 800) * X

private theorem interp025810_eval (y2 y5 y8 y10 x : ℝ) :
    (interp025810 y2 y5 y8 y10).eval x =
      -(y2 / 288) * (x * (x - 5) * (x - 8) * (x - 10)) +
      (y5 / 225) * (x * (x - 2) * (x - 8) * (x - 10)) -
      (y8 / 288) * (x * (x - 2) * (x - 5) * (x - 10)) +
      (y10 / 800) * (x * (x - 2) * (x - 5) * (x - 8)) := by
  simp only [interp025810, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

private theorem interp025810_fourth_deriv (y2 y5 y8 y10 : ℝ) :
    derivative^[4] (interp025810 y2 y5 y8 y10) =
      C (-(1 / 12 : ℝ) * y2 + (8 / 75 : ℝ) * y5 - (1 / 12 : ℝ) * y8 + (3 / 100 : ℝ) * y10) := by
  ext n
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  cases n with
  | zero =>
    simp only [zero_add, interp025810, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C_zero]
    norm_num [Nat.descFactorial]
    ring
  | succ m =>
    rw [coeff_C_succ]
    simp [interp025810]

/-! ### Layer-average value constraints for a fully sensitive Boolean function -/

/-- A symmetrization polynomial `p` of a fully sensitive at `0` Boolean function `f` on `n ≥ 1`
variables satisfies `p(0) = 0`, `p(1) = 1`, and `0 ≤ p(k) ≤ 1` for all `k ≤ n`. -/
private theorem symmetrization_values_of_fullySensitive {n : ℕ} (hn : 1 ≤ n)
    {f : BooleanFunction n} (hf : IsFullySensitiveAtZero f) {p : ℝ[X]}
    (hp : ∀ x : BitString n, symmetrization (fun y ↦ bitVal ℝ (f y)) x = p.eval (weight x : ℝ)) :
    p.eval 0 = 0 ∧ p.eval 1 = 1 ∧ ∀ k : ℕ, k ≤ n → p.eval (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hp_layer : ∀ k : ℕ, k ≤ n → p.eval (k : ℝ) = layerAverage (fun y ↦ bitVal ℝ (f y)) k := by
    intro k hk
    obtain ⟨x, hx⟩ := weightLayer_nonempty (n := n) hk
    have hwx : weight x = k := (mem_filter.mp hx).2
    have h1 := hp x
    rw [symmetrization_eq_layerAverage, hwx] at h1
    exact h1.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.cast_zero, hp_layer 0 (Nat.zero_le n), layerAverage]
    have hlayer0 : ({y : BitString n | weight y = 0} : Finset (BitString n)) = {fun _ ↦ false} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hw
        funext i
        by_contra h
        have hi : i ∈ univ.filter (fun j : Fin n ↦ y j = true) := by
          simp [Bool.eq_true_of_not_eq_false h]
        rw [card_eq_zero.mp hw] at hi
        exact notMem_empty i hi
      · rintro rfl; simp [weight]
    rw [hlayer0, Finset.expect_singleton, hf.1, bitVal_false]
    simp
  · rw [← Nat.cast_one, hp_layer 1 hn, layerAverage]
    have hne : ({y : BitString n | weight y = 1} : Finset (BitString n)).Nonempty :=
      weightLayer_nonempty (n := n) hn
    have hconst : ∀ y ∈ ({y : BitString n | weight y = 1} : Finset (BitString n)),
        bitVal ℝ (f y) = 1 := fun y hy ↦ by
      rw [hf.eval_of_weight_eq_one (mem_filter.mp hy).2, bitVal_true]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      mul_one, div_self (Nat.cast_ne_zero.mpr hne.card_ne_zero)]
    simp
  · intro k hk
    rw [hp_layer k hk, layerAverage]
    have hne : ({y : BitString n | weight y = k} : Finset (BitString n)).Nonempty :=
      weightLayer_nonempty (n := n) hk
    exact ⟨Finset.le_expect hne fun y _ ↦ by cases f y <;> simp,
      Finset.expect_le hne fun y _ ↦ by cases f y <;> simp⟩

/-- Helper: fourth-derivative evaluation via Rolle on `{0, 1, 2, 7, 8}`. -/
private theorem exists_fourth_deriv_01278 {p : ℝ[X]} (hp0 : p.eval 0 = 0) (hp1 : p.eval 1 = 1) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 8,
      (derivative^[4] p).eval ξ =
        -(4 / 7 : ℝ) + (2 / 5 : ℝ) * p.eval 2 - (4 / 35 : ℝ) * p.eval 7 +
          (1 / 14 : ℝ) * p.eval 8 := by
  let q := interp01278 (p.eval 2) (p.eval 7) (p.eval 8)
  let pts : Fin 5 → ℝ := ![0, 1, 2, 7, 8]
  have hmono : StrictMono pts :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
  have hmem : ∀ i : Fin 5, pts i ∈ Set.Icc (0 : ℝ) 8 := fun i ↦ by
    fin_cases i <;> norm_num [pts]
  have hroot : ∀ i : Fin 5, (p - q).eval (pts i) = 0 := fun i ↦ by
    fin_cases i <;> simp [pts, q, interp01278_eval, hp0, hp1] <;> norm_num
  obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := 4) (by omega)
    hmono hmem hroot
  rw [iterate_derivative_sub, eval_sub, interp01278_fourth_deriv, eval_C, sub_eq_zero] at hξ_root
  exact ⟨ξ, hξ_mem, hξ_root⟩

/-- Helper: fourth-derivative evaluation via Rolle on `{0, 1, 2, 5, 7}`. -/
private theorem exists_fourth_deriv_01257 {p : ℝ[X]} (hp0 : p.eval 0 = 0) (hp1 : p.eval 1 = 1) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 7,
      (derivative^[4] p).eval ξ =
        -1 + (4 / 5 : ℝ) * p.eval 2 - (1 / 5 : ℝ) * p.eval 5 + (2 / 35 : ℝ) * p.eval 7 := by
  let q := interp01257 (p.eval 2) (p.eval 5) (p.eval 7)
  let pts : Fin 5 → ℝ := ![0, 1, 2, 5, 7]
  have hmono : StrictMono pts :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
  have hmem : ∀ i : Fin 5, pts i ∈ Set.Icc (0 : ℝ) 7 := fun i ↦ by
    fin_cases i <;> norm_num [pts]
  have hroot : ∀ i : Fin 5, (p - q).eval (pts i) = 0 := fun i ↦ by
    fin_cases i <;> simp [pts, q, interp01257_eval, hp0, hp1] <;> norm_num
  obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := 4) (by omega)
    hmono hmem hroot
  rw [iterate_derivative_sub, eval_sub, interp01257_fourth_deriv, eval_C, sub_eq_zero] at hξ_root
  exact ⟨ξ, hξ_mem, hξ_root⟩

/-- Helper: fourth-derivative evaluation via Rolle on `{0, 2, 5, 8, 10}`. -/
private theorem exists_fourth_deriv_025810 {p : ℝ[X]} (hp0 : p.eval 0 = 0) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 10,
      (derivative^[4] p).eval ξ =
        -(1 / 12 : ℝ) * p.eval 2 + (8 / 75 : ℝ) * p.eval 5 - (1 / 12 : ℝ) * p.eval 8 +
          (3 / 100 : ℝ) * p.eval 10 := by
  let q := interp025810 (p.eval 2) (p.eval 5) (p.eval 8) (p.eval 10)
  let pts : Fin 5 → ℝ := ![0, 2, 5, 8, 10]
  have hmono : StrictMono pts :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
  have hmem : ∀ i : Fin 5, pts i ∈ Set.Icc (0 : ℝ) 10 := fun i ↦ by
    fin_cases i <;> norm_num [pts]
  have hroot : ∀ i : Fin 5, (p - q).eval (pts i) = 0 := fun i ↦ by
    fin_cases i <;> simp [pts, q, interp025810_eval, hp0] <;> norm_num
  obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := 4) (by omega)
    hmono hmem hroot
  rw [iterate_derivative_sub, eval_sub, interp025810_fourth_deriv, eval_C, sub_eq_zero] at hξ_root
  exact ⟨ξ, hξ_mem, hξ_root⟩

/-! ### Section 5.1: Interpolation theorem -/

/-- **Section 5.1 Theorem (Part 1 — Lower bound) of `arXiv:2101.08600`**:
let `f : {0, 1}ⁿ → {0, 1}` be fully sensitive at `0` with `n ≥ 8`, and let `p : ℝ[X]` be a
univariate polynomial agreeing with the symmetrization of `f` on `{0, 1}ⁿ`. Then
`sup_{x ∈ [0, n]} |p⁽⁴⁾(x)| ≥ 1 / 6`. -/
theorem fourth_derivative_lower_bound {n : ℕ} (hn : 8 ≤ n) {f : BooleanFunction n}
    (hf : IsFullySensitiveAtZero f) {p : ℝ[X]}
    (hp : ∀ x : BitString n, symmetrization (fun y ↦ bitVal ℝ (f y)) x = p.eval (weight x : ℝ)) :
    (1 / 6 : ℝ) ≤ intervalSupNorm (derivative^[4] p) 0 n := by
  obtain ⟨hp0, hp1, hpI⟩ := symmetrization_values_of_fullySensitive (by omega) hf hp
  have hp2 : p.eval 2 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 2 (by omega)
  have hp5 : p.eval 5 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 5 (by omega)
  have hp8 : p.eval 8 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 8 hn
  have h8n : (8 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_fourth_deriv_01278 hp0 hp1
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_fourth_deriv_01257 hp0 hp1
  have hle1 : |(derivative^[4] p).eval ξ₁| ≤ intervalSupNorm (derivative^[4] p) 0 n :=
    abs_eval_le_intervalSupNorm _ ⟨hξ₁_mem.1.le, hξ₁_mem.2.le.trans h8n⟩
  have hle2 : |(derivative^[4] p).eval ξ₂| ≤ intervalSupNorm (derivative^[4] p) 0 n :=
    abs_eval_le_intervalSupNorm _ ⟨hξ₂_mem.1.le, by linarith [hξ₂_mem.2]⟩
  rcases le_or_gt (7 / 12 : ℝ) (p.eval 7) with h7 | h7
  · have hval : (derivative^[4] p).eval ξ₁ ≤ -(1 / 6 : ℝ) := by
      rw [hξ₁_eq]; linarith [hp2.2, hp8.2]
    have habs : (1 / 6 : ℝ) ≤ |(derivative^[4] p).eval ξ₁| := by
      rw [abs_of_neg (by linarith)]; linarith
    exact habs.trans hle1
  · have hval : (derivative^[4] p).eval ξ₂ ≤ -(1 / 6 : ℝ) := by
      rw [hξ₂_eq]; linarith [hp2.2, hp5.1]
    have habs : (1 / 6 : ℝ) ≤ |(derivative^[4] p).eval ξ₂| := by
      rw [abs_of_neg (by linarith)]; linarith
    exact habs.trans hle2

/-- **Section 5.1 Theorem (Part 2 — Uniqueness of extremal polynomial) of `arXiv:2101.08600`**:
under the hypotheses of `fourth_derivative_lower_bound`, the bound
`sup_{x ∈ [0, n]} |p⁽⁴⁾(x)| = 1 / 6` is attained if and only if `p = symExamplePoly`
(for arbitrary polynomial degree `p.natDegree`). -/
theorem fourth_derivative_eq_one_sixth_iff {n : ℕ} (hn : 8 ≤ n) {f : BooleanFunction n}
    (hf : IsFullySensitiveAtZero f) {p : ℝ[X]}
    (hp : ∀ x : BitString n, symmetrization (fun y ↦ bitVal ℝ (f y)) x = p.eval (weight x : ℝ)) :
    intervalSupNorm (derivative^[4] p) 0 n = 1 / 6 ↔ p = symExamplePoly := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8n : (8 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro heq
    obtain ⟨hp0, hp1, hpI⟩ := symmetrization_values_of_fullySensitive (by omega) hf hp
    have hp2 : p.eval 2 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 2 (by omega)
    have hp5 : p.eval 5 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 5 (by omega)
    have hp8 : p.eval 8 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 8 hn
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) n, |(derivative^[4] p).eval t| ≤ 1 / 6 := fun t ht ↦
      (abs_eval_le_intervalSupNorm _ ht).trans_eq heq
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_fourth_deriv_01278 hp0 hp1
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_fourth_deriv_01257 hp0 hp1
    have hb1 : -(1 / 6 : ℝ) ≤ (derivative^[4] p).eval ξ₁ :=
      (abs_le.mp (hbound ξ₁ ⟨hξ₁_mem.1.le, hξ₁_mem.2.le.trans h8n⟩)).1
    have hb2 : -(1 / 6 : ℝ) ≤ (derivative^[4] p).eval ξ₂ :=
      (abs_le.mp (hbound ξ₂ ⟨hξ₂_mem.1.le, by linarith [hξ₂_mem.2]⟩)).1
    rw [hξ₁_eq] at hb1
    rw [hξ₂_eq] at hb2
    -- Force `p(2) = 1`, `p(5) = 0`, `p(7) = 7/12`, `p(8) = 1`
    have hv2 : p.eval 2 = 1 := by linarith [hp2.2, hp5.1, hp8.2]
    have hv5 : p.eval 5 = 0 := by linarith [hp2.2, hp5.1, hp8.2]
    have hv7 : p.eval 7 = 7 / 12 := by linarith [hp2.2, hp5.1, hp8.2]
    have hv8 : p.eval 8 = 1 := by linarith [hp2.2, hp5.1, hp8.2]
    -- Apply degree-free uniqueness (`eq_zero_of_roots_of_iterate_derivative_nonneg` with `k = 3`)
    have hh0 : p - symExamplePoly = 0 := by
      let pts : Fin 6 → ℝ := ![0, 1, 2, 5, 7, 8]
      have hmono : StrictMono pts :=
        Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
      have hmem : ∀ i : Fin 6, pts i ∈ Set.Icc (0 : ℝ) 8 := fun i ↦ by
        fin_cases i <;> norm_num [pts]
      have hroot : ∀ i : Fin 6, (p - symExamplePoly).eval (pts i) = 0 := fun i ↦ by
        fin_cases i <;> simp [pts, symExamplePoly_eval, hp0, hp1, hv2, hv5, hv7, hv8] <;> norm_num
      have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 8,
          0 ≤ (derivative^[4] (p - symExamplePoly)).eval t := by
        intro t ht
        rw [iterate_derivative_sub, eval_sub, symExamplePoly_fourth_derivative, eval_C]
        have ht_n : t ∈ Set.Icc (0 : ℝ) n := ⟨ht.1, ht.2.trans h8n⟩
        linarith [(abs_le.mp (hbound t ht_n)).1]
      exact eq_zero_of_roots_of_iterate_derivative_nonneg (k := 3) hmono hmem hroot hnn
    exact sub_eq_zero.mp hh0
  · rintro rfl
    rw [symExamplePoly_fourth_derivative]
    have hconst : ∀ t ∈ Set.Icc (0 : ℝ) n, |(C (-(1 / 6 : ℝ))).eval t| = 1 / 6 := fun _ _ ↦ by
      simp [eval_C]
    refine le_antisymm (intervalSupNorm_le _ hnR fun t ht ↦ (hconst t ht).le) ?_
    have h0 := abs_eval_le_intervalSupNorm (C (-(1 / 6 : ℝ))) (Set.left_mem_Icc.mpr hnR)
    rwa [hconst 0 (Set.left_mem_Icc.mpr hnR)] at h0

/-! ### Section 5.2: Linear programming uniqueness theorem (exact rational proof) -/

/-- **Section 5.2 Theorem of `arXiv:2101.08600`**:
let `f : {0, 1}¹⁰ → {0, 1}` be fully sensitive at `0` with `deg(f) ≤ 4`, and let `p : ℝ[X]` be a
univariate polynomial of degree at most `4` agreeing with the symmetrization of `f` on
`{0, 1}¹⁰`. Then `p = symExamplePoly`. -/
theorem unique_symmetrization_deg_le_four_ten {f : BooleanFunction 10}
    (hf : IsFullySensitiveAtZero f) {p : ℝ[X]} (hp_deg : p.natDegree ≤ 4)
    (hp : ∀ x : BitString 10, symmetrization (fun y ↦ bitVal ℝ (f y)) x = p.eval (weight x : ℝ)) :
    p = symExamplePoly := by
  obtain ⟨hp0, hp1, hpI⟩ := symmetrization_values_of_fullySensitive (by omega) hf hp
  have hp2 : p.eval 2 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 2 (by omega)
  have hp5 : p.eval 5 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 5 (by omega)
  have hp8 : p.eval 8 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 8 (by omega)
  have hp10 : p.eval 10 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 10 le_rfl
  -- Since `p.natDegree ≤ 4`, `p^{(4)}` is constant (`24 * p.coeff 4`)
  have hp4_const : ∀ t : ℝ, (derivative^[4] p).eval t = 24 * p.coeff 4 := by
    intro t
    have hdeg0 : (derivative^[4] p).natDegree ≤ 0 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_iterate_derivative,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 4), smul_zero]
    rw [eq_C_of_natDegree_le_zero hdeg0, eval_C, Polynomial.coeff_iterate_derivative, zero_add,
      nsmul_eq_mul]
    norm_num [Nat.descFactorial]
  obtain ⟨ξ₁, -, hξ₁⟩ := exists_fourth_deriv_01278 hp0 hp1
  obtain ⟨ξ₂, -, hξ₂⟩ := exists_fourth_deriv_01257 hp0 hp1
  obtain ⟨ξ₃, -, hξ₃⟩ := exists_fourth_deriv_025810 hp0
  rw [hp4_const] at hξ₁ hξ₂ hξ₃
  -- Combine upper bound `(1/3) * hξ₁ + (2/3) * hξ₂ ≤ -1/6` and lower bound `hξ₃ ≥ -1/6`
  have h24c4 : 24 * p.coeff 4 = -(1 / 6 : ℝ) := by
    linarith [hp2.2, hp5.1, hp8.2, hp10.1]
  have hsup : intervalSupNorm (derivative^[4] p) 0 10 = 1 / 6 := by
    have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 10, |(derivative^[4] p).eval t| = 1 / 6 := fun t _ ↦ by
      rw [hp4_const, h24c4]; norm_num
    refine le_antisymm (intervalSupNorm_le _ (by norm_num) fun t ht ↦ (hconst t ht).le) ?_
    have h0 := abs_eval_le_intervalSupNorm (derivative^[4] p) (a := 0) (b := 10)
      (Set.left_mem_Icc.mpr (by norm_num))
    rwa [hconst 0 (Set.left_mem_Icc.mpr (by norm_num))] at h0
  exact (fourth_derivative_eq_one_sixth_iff (by omega) hf hp).mp hsup

/-! ### Section 5.1 realizability remark & non-degenerate witness -/

/-- Section 5.1 remark (`main.tex:447`): for every `k = 0, …, 10`, `C(10, k) * p̃(k)` is a
natural number in `[0, C(10, k)]`. -/
theorem symExamplePoly_choose_mul_nat (k : ℕ) (hk : k ≤ 10) :
    ∃ m : ℕ, m ≤ Nat.choose 10 k ∧
      (Nat.choose 10 k : ℝ) * symExamplePoly.eval (k : ℝ) = (m : ℝ) := by
  have hc : ∀ j ≤ 10, (Nat.choose 10 j : ℝ) =
      match j with
      | 0 => 1 | 1 => 10 | 2 => 45 | 3 => 120 | 4 => 210
      | 5 => 252 | 6 => 210 | 7 => 120 | 8 => 45 | 9 => 10 | _ => 1 := fun j hj ↦ by
    interval_cases j <;> norm_num [Nat.choose]
  interval_cases k
  · exact ⟨0, by decide, by rw [hc 0 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨10, by decide, by rw [hc 1 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨45, by decide, by rw [hc 2 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨70, by decide, by rw [hc 3 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨35, by decide, by rw [hc 4 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨0, by decide, by rw [hc 5 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨35, by decide, by rw [hc 6 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨70, by decide, by rw [hc 7 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨45, by decide, by rw [hc 8 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨10, by decide, by rw [hc 9 (by omega), symExamplePoly_eval]; norm_num⟩
  · exact ⟨0, by decide, by rw [hc 10 (by omega), symExamplePoly_eval]; norm_num⟩

/-- Non-degenerate witness for Section 5.1: there exists an actual Boolean function
`f : {0, 1}¹⁰ → {0, 1}` that is fully sensitive at `0` whose symmetrization equals
`symExamplePoly`. -/
theorem exists_fullySensitiveAtZero_ten_symmetrization_eq :
    ∃ f : BooleanFunction 10, IsFullySensitiveAtZero f ∧
      ∀ x : BitString 10, symmetrization (fun y ↦ bitVal ℝ (f y)) x =
        symExamplePoly.eval (weight x : ℝ) := by
  classical
  let m : ℕ → ℕ := fun k ↦
    match k with
    | 0 => 0 | 1 => 10 | 2 => 45 | 3 => 70 | 4 => 35
    | 5 => 0 | 6 => 35 | 7 => 70 | 8 => 45 | 9 => 10 | _ => 0
  let L : ℕ → Finset (BitString 10) := fun k ↦ univ.filter fun y : BitString 10 ↦ weight y = k
  have hm_le : ∀ k : ℕ, k ≤ 10 → m k ≤ #(L k) := by
    intro k hk
    have hcard : #(L k) = Nat.choose 10 k := by
      simpa [L, Fintype.card_fin] using card_filter_weight_eq (ι := Fin 10) k
    rw [hcard]
    interval_cases k <;> decide
  have hex_sub : ∀ k : ℕ, ∃ S : Finset (BitString 10), S ⊆ L k ∧ (k ≤ 10 → #S = m k) := by
    intro k
    by_cases hk : k ≤ 10
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hm_le k hk)
      exact ⟨S, hSsub, fun _ ↦ hScard⟩
    · exact ⟨∅, empty_subset _, fun h ↦ (hk h).elim⟩
  choose S hS_sub hS_card using hex_sub
  let f : BooleanFunction 10 := fun x ↦ decide (x ∈ S (weight x))
  have hf_layer : ∀ k : ℕ, k ≤ 10 →
      layerAverage (fun y ↦ bitVal ℝ (f y)) k = symExamplePoly.eval (k : ℝ) := by
    intro k hk
    have hsum : ∑ y ∈ L k, bitVal ℝ (f y) = (m k : ℝ) := by
      have h1 : ∀ y ∈ L k, bitVal ℝ (f y) = if y ∈ S k then (1 : ℝ) else 0 := fun y hy ↦ by
        have hwy : weight y = k := (mem_filter.mp hy).2
        simp only [f, hwy]
        by_cases hmem : y ∈ S k <;> simp [hmem]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (hS_sub k), Finset.sum_const, nsmul_eq_mul, mul_one,
        hS_card k hk]
    have hcard : #(L k) = Nat.choose 10 k := by
      simpa [L, Fintype.card_fin] using card_filter_weight_eq (ι := Fin 10) k
    have hc : ∀ j ≤ 10, (Nat.choose 10 j : ℝ) =
        match j with
        | 0 => 1 | 1 => 10 | 2 => 45 | 3 => 120 | 4 => 210
        | 5 => 252 | 6 => 210 | 7 => 120 | 8 => 45 | 9 => 10 | _ => 1 := fun j hj ↦ by
      interval_cases j <;> norm_num [Nat.choose]
    rw [layerAverage, Finset.expect_eq_sum_div_card]
    change (∑ y ∈ L k, bitVal ℝ (f y)) / (#(L k) : ℝ) = symExamplePoly.eval (k : ℝ)
    rw [hsum, hcard, hc k hk]
    interval_cases k <;> (rw [symExamplePoly_eval]; norm_num [m])
  have hf0 : f (fun _ ↦ false) = false := by
    have hS0 : S 0 = ∅ := card_eq_zero.mp (hS_card 0 (by omega))
    have hw0 : weight (fun _ : Fin 10 ↦ false) = 0 := by simp [weight]
    simp [f, hw0, hS0]
  have hf_sens : IsFullySensitiveAtZero f := by
    refine ⟨hf0, le_antisymm (sensitivityAt_le_card _ _) ?_⟩
    have hS1_eq : S 1 = L 1 := Finset.eq_of_subset_of_card_le (hS_sub 1) (by
      have hcard : #(L 1) = Nat.choose 10 1 := by
        simpa [L, Fintype.card_fin] using card_filter_weight_eq (ι := Fin 10) 1
      rw [hS_card 1 (by omega), hcard]; decide)
    have hge := card_le_sensitivityAt (f := f) (x := fun _ ↦ false) (S := univ) fun i _ ↦ by
      change f (Function.update (fun _ : Fin 10 ↦ false) i (!(false))) ≠ f (fun _ ↦ false)
      have hw1 : weight (Function.update (fun _ : Fin 10 ↦ false) i true) = 1 := by
        have : ({j : Fin 10 | Function.update (fun _ : Fin 10 ↦ false) i true j = true} :
            Finset (Fin 10)) = {i} := by
          ext j; by_cases hji : j = i <;> simp [hji]
        simp [weight, this]
      have hmem : Function.update (fun _ : Fin 10 ↦ false) i true ∈ S 1 := by
        rw [hS1_eq]; simp [L, hw1]
      rw [hf0]
      simp [f, hw1, hmem]
    simpa [card_univ] using hge
  refine ⟨f, hf_sens, fun x ↦ ?_⟩
  rw [symmetrization_eq_layerAverage]
  have hwx : weight x ≤ 10 := by
    simpa [weight, Fintype.card_fin] using
      (card_le_univ ({i : Fin 10 | x i = true} : Finset (Fin 10)))
  exact hf_layer (weight x) hwx

end Papers.arxiv_2101_08600

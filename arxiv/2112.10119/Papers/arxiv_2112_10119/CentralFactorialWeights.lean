module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Amat, David Levin, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Explicit multivariate approximations from cell-average
   data", arXiv:2112.10119v1, https://arxiv.org/abs/2112.10119v1. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10119.Defs

import PaperLib.Combinatorics.Enumerative.DegenerateStirling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Central-Factorial Representation of Speleers Stencil Weights and Table 1

Proves that the repaired central-factorial weight formula `speleersWeightFormula` coincides
with `BSpline.speleersWeight` for every degree `p : ℕ` and integer node `j : ℤ` via central
factorial polynomials $x^{[n]}$, central difference inversion, exponential generating identities
for central factorial numbers of the second kind, and algebraic Lagrange--Bürmann residue
extraction in $\mathbb{Q}\llbracket Y \rrbracket$. Also establishes agreement of the printed
formula on odd degrees, exact counterexamples on even degrees (`p = 2`), and all entries of
Table 1 (`p = 1, ..., 7`) for both stencil weights and $\ell^\infty$ norms, all under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2112_10119.centralFactorialFirst_eq_zero_of_odd_add`: parity vanishing of
  `centralFactorialFirst i j` when `Odd (i + j)`.
* `Papers.arxiv_2112_10119.speleersWeightFormula_neg`: reflection symmetry
  `speleersWeightFormula p (-j) = speleersWeightFormula p j`.
* `Papers.arxiv_2112_10119.speleersWeightFormula_eq_speleersWeight`: exact identity
  `speleersWeightFormula p j = BSpline.speleersWeight p j` for all `p : ℕ` and `j : ℤ`.
* `Papers.arxiv_2112_10119.speleersWeightPaperLiteral_eq_of_odd`: agreement of the literal
  printed upper bound with `BSpline.speleersWeight` for odd `p`.
* `Papers.arxiv_2112_10119.exists_speleersWeightPaperLiteral_ne`,
  `Papers.arxiv_2112_10119.exists_qQuasiInterp_paperLiteral_not_repro`: verifiable
  even-degree counterexamples at `p = 2` for the literal printed upper summation bound.
* `Papers.arxiv_2112_10119.speleersWeight_table_one`,
  `Papers.arxiv_2112_10119.speleersNorm_table_one`: exact rational weights and
  $\ell^\infty$ norms for `p = 1, ..., 7`.

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`): Equation (34), Definition 3.1, and Table 1.

## Formalization notes

In Equation (34) (`main.tex:451`), the printed upper summation limit
`\lfloor (p + 1) / 2 \rfloor - 1` omits the `l = p / 2` term for even `p` (`p = 2` yields
`speleersWeightPaperLiteral 2 0 = 1 ≠ 5 / 4` and `speleersWeightPaperLiteral 2 1 = 0 ≠ -1 / 8`,
breaking quadratic reproduction of `Q_2` at `x = 0` with `1 / 4 ≠ 0`). Replacing the upper
bound with `\lfloor p / 2 \rfloor` (`speleersWeightFormula`) matches `BSpline.speleersWeight`
and Table 1 for all `p : ℕ`.
-/

public section

namespace Papers.arxiv_2112_10119

open Finset

/-! ### 1. Central Factorial Polynomials, Central Differences, and Marsden Coefficients -/

section CentralFactorialPoly

open Polynomial

private lemma qpoly_eq_of_eval {f g : ℚ[X]} (h : ∀ x : ℚ, f.eval x = g.eval x) : f = g :=
  Polynomial.eq_of_infinite_eval_eq f g (Set.infinite_univ.mono fun x _ ↦ h x)

/-- Central factorial polynomial `x^{[n]}` over `ℚ`: `x^{[0]} = 1`, `x^{[1]} = x`,
and `x^{[n+2]} = x^{[n]} (x^2 - (n/2)^2)`. -/
private noncomputable def centralFactorialPoly : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => centralFactorialPoly n * (X ^ 2 - C (((n : ℚ) / 2) ^ 2))

private noncomputable def centralFactorialTail (n : ℕ) : ℚ[X] :=
  ∏ l ∈ Finset.Icc 1 (n - 1), (X + C ((n : ℚ) / 2 - (l : ℚ)))

private lemma prod_Icc_shift (a b : ℕ) (g : ℕ → ℚ[X]) :
    ∏ l ∈ Finset.Icc (a + 1) (b + 1), g l = ∏ l ∈ Finset.Icc a b, g (l + 1) := by
  refine Finset.prod_bij (fun l _ ↦ l - 1)
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega)
    (fun l₁ hl₁ l₂ hl₂ heq ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
    (fun m hm ↦ ⟨m + 1, by rw [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Nat.sub_add_cancel (by omega)])

private lemma centralFactorialTail_step {n : ℕ} (hn : 1 ≤ n) :
    centralFactorialTail (n + 2) =
      (X ^ 2 - C (((n : ℚ) / 2) ^ 2)) * centralFactorialTail n := by
  have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by ext x; simp; omega
  have h2 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by ext x; simp; omega
  have hprod : ∏ l ∈ Finset.Icc 2 n, (X + C (((n + 2 : ℕ) : ℚ) / 2 - (l : ℚ))) =
      centralFactorialTail n := by
    rw [centralFactorialTail, show (2 : ℕ) = 1 + 1 by rfl, show n = (n - 1) + 1 by omega,
      prod_Icc_shift]
    exact Finset.prod_congr rfl fun l _ ↦ by congr 2; push_cast; ring
  rw [centralFactorialTail, show n + 2 - 1 = n + 1 by omega, h1, Finset.prod_insert (by simp),
    h2, Finset.prod_insert (by simp), hprod, ← mul_assoc]
  congr 1
  exact qpoly_eq_of_eval fun x ↦ by simp; ring

private lemma centralFactorialPoly_eq_X_mul_tail {n : ℕ} (hn : 1 ≤ n) :
    centralFactorialPoly n = X * centralFactorialTail n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · simp [centralFactorialPoly, centralFactorialTail]
    · simp [centralFactorialPoly, centralFactorialTail, Finset.Icc_self]; ring
    · rw [centralFactorialPoly, ih (m + 1) (by omega) (by omega),
        centralFactorialTail_step (by omega)]; ring

private lemma monic_centralFactorialPoly (n : ℕ) : (centralFactorialPoly n).Monic := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [centralFactorialPoly]
    · simp [centralFactorialPoly]
    · rw [centralFactorialPoly, sub_eq_add_neg, ← C_neg]
      exact (ih m (by omega)).mul (monic_X_pow_add_C _ (by norm_num))

private lemma natDegree_centralFactorialPoly (n : ℕ) :
    (centralFactorialPoly n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [centralFactorialPoly]
    · simp [centralFactorialPoly]
    · have hf : (X ^ 2 + C (-(((m : ℚ) / 2) ^ 2))).Monic := monic_X_pow_add_C _ (by norm_num)
      have hdeg : (X ^ 2 + C (-(((m : ℚ) / 2) ^ 2)) : ℚ[X]).natDegree = 2 := natDegree_X_pow_add_C
      rw [centralFactorialPoly, sub_eq_add_neg, ← C_neg,
        (monic_centralFactorialPoly m).natDegree_mul hf, ih m (by omega), hdeg]

private lemma coeff_centralFactorialPoly (n j : ℕ) :
    (centralFactorialPoly n).coeff j = centralFactorialFirst n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    rcases n with _ | _ | m
    · cases j with
      | zero => simp [centralFactorialPoly]
      | succ j' =>
        rw [centralFactorialPoly, coeff_one, ite_eq_right_iff.mpr (by omega),
          centralFactorialFirst_eq_zero_of_lt (Nat.succ_pos j')]
    · rcases j with _ | _ | j'
      · simp [centralFactorialPoly, centralFactorialFirst_zero_right 1 one_pos]
      · simp [centralFactorialPoly]
      · rw [centralFactorialPoly, coeff_X, ite_eq_right_iff.mpr (by omega),
          centralFactorialFirst_eq_zero_of_lt (show 1 < j' + 2 by omega)]
    · rcases j with _ | _ | j'
      · rw [centralFactorialPoly_eq_X_mul_tail (by omega), coeff_X_mul_zero,
          centralFactorialFirst_zero_right _ (by omega)]
      · rw [centralFactorialPoly_eq_X_mul_tail (by omega), coeff_X_mul, coeff_zero_eq_eval_zero,
          centralFactorialTail, eval_prod, centralFactorialFirst_one_eq_prod _ (by omega)]
        simp only [eval_add, eval_X, eval_C, zero_add, show m + 2 - 1 = m + 1 by omega]
      · rcases lt_trichotomy (j' + 2) (m + 2) with hlt | heq | hgt
        · rw [centralFactorialPoly, sub_eq_add_neg, mul_add, coeff_add, coeff_mul_X_pow,
            ← neg_mul_eq_mul_neg, coeff_neg, mul_comm _ (C _), coeff_C_mul,
            ih m (by omega) j', ih m (by omega) (j' + 2),
            centralFactorialFirst_rec (m + 2) (j' + 2) (by omega) hlt]
          simp only [Nat.add_sub_cancel]; ring
        · have h1 : (centralFactorialPoly (m + 2)).coeff (m + 2) = 1 := by
            nth_rw 2 [← natDegree_centralFactorialPoly (m + 2)]
            exact (monic_centralFactorialPoly (m + 2)).coeff_natDegree
          rw [heq, h1, centralFactorialFirst_self]
        · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_centralFactorialPoly (m + 2)).symm ▸ hgt),
            centralFactorialFirst_eq_zero_of_lt hgt]

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (P : R[X]) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1 : R) ^ j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp [add_comp, hf, hg, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
      show C a * ((-1 : R[X]) ^ n * X ^ n) = C (a * (-1 : R) ^ n) * X ^ n by
        simp [map_mul, map_pow]; ring]
    simp only [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma centralFactorialPoly_comp_neg (n : ℕ) :
    (centralFactorialPoly n).comp (-X) = (-1 : ℚ[X]) ^ n * centralFactorialPoly n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [centralFactorialPoly]
    · simp [centralFactorialPoly]
    · rw [centralFactorialPoly, mul_comp, sub_comp, pow_comp, X_comp, C_comp, neg_sq,
        ih m (by omega), pow_add]; norm_num; ring

/-- Parity vanishing: `centralFactorialFirst i j = 0` whenever `i + j` is odd. -/
theorem centralFactorialFirst_eq_zero_of_odd_add {i j : ℕ} (h : Odd (i + j)) :
    centralFactorialFirst i j = 0 := by
  rw [← coeff_centralFactorialPoly]
  have hcomp := congrArg (fun g : ℚ[X] ↦ g.coeff j) (centralFactorialPoly_comp_neg i)
  rw [coeff_comp_neg_X, show (-1 : ℚ[X]) ^ i = C ((-1 : ℚ) ^ i) by simp, coeff_C_mul] at hcomp
  have hsign : (-1 : ℚ) ^ j = -(-1 : ℚ) ^ i := by
    have hneg : (-1 : ℚ) ^ (i + j) = -1 := h.neg_one_pow
    rw [pow_add] at hneg
    have hj : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℚ) ^ j * hneg - (-1 : ℚ) ^ i * hj
  rw [hsign] at hcomp
  have hmul : (-1 : ℚ) ^ i * (centralFactorialPoly i).coeff j = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero i (by norm_num))

private lemma centeredMarsdenPoly_coeff (p k : ℕ) :
    (BSpline.centeredMarsdenPoly p).coeff k =
      (-1 : ℝ) ^ p * (centralFactorialFirst (p + 1) (k + 1) : ℝ) := by
  have htail : (centralFactorialTail (p + 1)).map (algebraMap ℚ ℝ) =
      (-1 : ℝ[X]) ^ p * BSpline.centeredMarsdenPoly p := by
    rw [centralFactorialTail, Nat.add_sub_cancel, Polynomial.map_prod,
      BSpline.centeredMarsdenPoly_def]
    have hfac : ∀ r ∈ Finset.Icc 1 p,
        (X + C (((p + 1 : ℕ) : ℚ) / 2 - (r : ℚ))).map (algebraMap ℚ ℝ) =
          -(C ((r : ℝ) - ((p : ℝ) + 1) / 2) - X) := fun r _ ↦ by
      simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_ratCast, neg_sub]
      push_cast
      rw [show ((p : ℝ) + 1) / 2 - (r : ℝ) = -((r : ℝ) - ((p : ℝ) + 1) / 2) by ring,
        C_neg, ← sub_eq_add_neg]
    rw [Finset.prod_congr rfl hfac, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel]
  have hm : BSpline.centeredMarsdenPoly p =
      (-1 : ℝ[X]) ^ p * (centralFactorialTail (p + 1)).map (algebraMap ℚ ℝ) := by
    rw [htail, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hm, show (-1 : ℝ[X]) ^ p = C ((-1 : ℝ) ^ p) by simp, coeff_C_mul, coeff_map,
    ← coeff_X_mul (centralFactorialTail (p + 1)) k,
    ← centralFactorialPoly_eq_X_mul_tail (Nat.succ_pos p), coeff_centralFactorialPoly]; rfl

private noncomputable def centralDiff (P : ℚ[X]) : ℚ[X] :=
  P.comp (X + C (1 / 2 : ℚ)) - P.comp (X - C (1 / 2 : ℚ))

private lemma centralDiff_add (P Q : ℚ[X]) :
    centralDiff (P + Q) = centralDiff P + centralDiff Q := by
  simp only [centralDiff, add_comp]; ring

private lemma centralDiff_smul (c : ℚ) (P : ℚ[X]) :
    centralDiff (c • P) = c • centralDiff P := by
  simp only [centralDiff, smul_eq_C_mul, mul_comp, C_comp]; ring

private lemma iterate_centralDiff_add (m : ℕ) (P Q : ℚ[X]) :
    centralDiff^[m] (P + Q) = centralDiff^[m] P + centralDiff^[m] Q := by
  induction m generalizing P Q with
  | zero => simp
  | succ m ih => simp only [Function.iterate_succ_apply, centralDiff_add, ih]

private lemma iterate_centralDiff_smul (m : ℕ) (c : ℚ) (P : ℚ[X]) :
    centralDiff^[m] (c • P) = c • centralDiff^[m] P := by
  induction m generalizing P with
  | zero => simp
  | succ m ih => simp only [Function.iterate_succ_apply, centralDiff_smul, ih]

private lemma iterate_centralDiff_sum {ι : Type*} (s : Finset ι) (m : ℕ) (g : ι → ℚ[X]) :
    centralDiff^[m] (∑ a ∈ s, g a) = ∑ a ∈ s, centralDiff^[m] (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    induction m with
    | zero => simp
    | succ m ih => simp [Function.iterate_succ_apply', ih, centralDiff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iterate_centralDiff_add, ih, Finset.sum_insert ha]

private lemma centralDiff_eval (P : ℚ[X]) (x : ℚ) :
    (centralDiff P).eval x = P.eval (x + 1 / 2) - P.eval (x - 1 / 2) := by simp [centralDiff]

private lemma iterate_centralDiff_eval (m : ℕ) (P : ℚ[X]) (x : ℚ) :
    (centralDiff^[m] P).eval x =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ i * (m.choose i : ℚ) * P.eval (x + (m : ℚ) / 2 - i) := by
  induction m generalizing P x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', centralDiff_eval, ih _ (x + 1 / 2), ih _ (x - 1 / 2),
      Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
    have hargL : ∀ i, x + 1 / 2 + (m : ℚ) / 2 - i = x + ((m + 1 : ℕ) : ℚ) / 2 - i := fun i ↦ by
      push_cast; ring
    have hargR : ∀ i : ℕ, x - 1 / 2 + (m : ℚ) / 2 - i =
        x + ((m + 1 : ℕ) : ℚ) / 2 - ((i + 1 : ℕ) : ℚ) := fun i ↦ by push_cast; ring
    simp_rw [hargL, hargR]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, one_mul,
      Nat.cast_zero, sub_zero]
    have hmid :
        (∑ i ∈ Finset.range m, (-1 : ℚ) ^ (i + 1) * (m.choose (i + 1) : ℚ) *
            P.eval (x + ((m + 1 : ℕ) : ℚ) / 2 - ((i + 1 : ℕ) : ℚ))) -
          (∑ i ∈ Finset.range m, (-1 : ℚ) ^ i * (m.choose i : ℚ) *
            P.eval (x + ((m + 1 : ℕ) : ℚ) / 2 - ((i + 1 : ℕ) : ℚ))) =
          ∑ i ∈ Finset.range m, (-1 : ℚ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℚ) *
            P.eval (x + ((m + 1 : ℕ) : ℚ) / 2 - ((i + 1 : ℕ) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : ((m + 1).choose (i + 1) : ℚ) = (m.choose i : ℚ) + (m.choose (i + 1) : ℚ) := by
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add]
      rw [pow_succ, hc]; ring
    rw [← hmid, pow_succ]; ring

private lemma iterate_centralDiff_X_pow_eval_zero (m k : ℕ) :
    (centralDiff^[m] (X ^ k)).eval 0 = (m.factorial : ℚ) * centralFactorialSecond k m := by
  rw [iterate_centralDiff_eval, centralFactorialSecond_def, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
  refine Finset.sum_bij (fun i _ ↦ m - i)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
    (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun i hi ↦ ?_)
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [eval_pow, eval_X, zero_add]
  rw [Nat.sub_sub_self him, Nat.choose_symm him, Nat.cast_sub him]; congr 1; ring_nf

private lemma centralDiff_centralFactorialPoly_zero :
    centralDiff (centralFactorialPoly 0) = 0 := by
  simp [centralFactorialPoly, centralDiff]

private lemma centralDiff_centralFactorialPoly_succ (n : ℕ) :
    centralDiff (centralFactorialPoly (n + 1)) = C ((n : ℚ) + 1) * centralFactorialPoly n := by
  rcases n with _ | m
  · exact qpoly_eq_of_eval fun x ↦ by simp [centralFactorialPoly, centralDiff]; ring
  · have hplus : (centralFactorialTail (m + 2)).comp (X + C (1 / 2 : ℚ)) =
        (X + C (((m + 1 : ℕ) : ℚ) / 2)) * centralFactorialTail (m + 1) := by
      rw [centralFactorialTail, show m + 2 - 1 = m + 1 by omega, Polynomial.prod_comp]
      have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
        ext x; simp; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      congr 1
      · exact qpoly_eq_of_eval fun x ↦ by simp; ring
      · rw [centralFactorialTail, Nat.add_sub_cancel, show (2 : ℕ) = 1 + 1 by rfl, prod_Icc_shift]
        exact Finset.prod_congr rfl fun l _ ↦ qpoly_eq_of_eval fun x ↦ by simp; ring
    have hminus : (centralFactorialTail (m + 2)).comp (X - C (1 / 2 : ℚ)) =
        (X - C (((m + 1 : ℕ) : ℚ) / 2)) * centralFactorialTail (m + 1) := by
      rw [centralFactorialTail, show m + 2 - 1 = m + 1 by omega, Polynomial.prod_comp]
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      congr 1
      · exact qpoly_eq_of_eval fun x ↦ by simp; ring
      · rw [centralFactorialTail, Nat.add_sub_cancel]
        exact Finset.prod_congr rfl fun l _ ↦ qpoly_eq_of_eval fun x ↦ by simp; ring
    rw [centralFactorialPoly_eq_X_mul_tail (by omega), centralDiff, mul_comp, mul_comp,
      X_comp, X_comp, hplus, hminus, centralFactorialPoly_eq_X_mul_tail (by omega),
      ← mul_assoc, ← mul_assoc, ← sub_mul,
      show (X + C (1 / 2 : ℚ)) * (X + C (((m + 1 : ℕ) : ℚ) / 2)) -
        (X - C (1 / 2 : ℚ)) * (X - C (((m + 1 : ℕ) : ℚ) / 2)) =
        C (((m + 1 : ℕ) : ℚ) + 1) * X from qpoly_eq_of_eval fun x ↦ by simp; ring]
    push_cast; ring

private lemma iterate_centralDiff_centralFactorialPoly_eval_zero (m n : ℕ) :
    (centralDiff^[m] (centralFactorialPoly n)).eval 0 =
      if m = n then (n.factorial : ℚ) else 0 := by
  induction m generalizing n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    cases n with
    | zero => simp [centralFactorialPoly]
    | succ k =>
      rw [centralFactorialPoly_eq_X_mul_tail (Nat.succ_pos k), eval_mul, eval_X, zero_mul]
      simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero =>
      have h0 : centralDiff^[m] (0 : ℚ[X]) = 0 := by
        simpa using iterate_centralDiff_sum (∅ : Finset ℕ) m (fun _ ↦ 0)
      rw [centralDiff_centralFactorialPoly_zero, h0, eval_zero]; simp
    | succ k =>
      rw [centralDiff_centralFactorialPoly_succ, ← smul_eq_C_mul, iterate_centralDiff_smul,
        eval_smul, smul_eq_mul, ih k]
      split_ifs with h1 h2 h2
      · rw [Nat.factorial_succ]; push_cast; ring
      · exact absurd (congrArg Nat.succ h1) h2
      · exact absurd (Nat.succ.inj h2) h1
      · ring

private lemma poly_eq_sum_centralFactorialPoly (d : ℕ) {P : ℚ[X]} (hP : P.natDegree ≤ d) :
    P = ∑ n ∈ Finset.range (d + 1),
      ((n.factorial : ℚ)⁻¹ * (centralDiff^[n] P).eval 0) • centralFactorialPoly n := by
  induction d generalizing P with
  | zero =>
    rw [Nat.le_zero] at hP
    rw [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      Function.iterate_zero, id_eq, centralFactorialPoly, smul_eq_C_mul, mul_one,
      ← coeff_zero_eq_eval_zero]
    exact eq_C_of_natDegree_eq_zero hP
  | succ d ih =>
    let a : ℚ := P.coeff (d + 1)
    let Q : ℚ[X] := P - C a * centralFactorialPoly (d + 1)
    have hQdeg : Q.natDegree ≤ d := by
      have hle : Q.natDegree ≤ d + 1 := (natDegree_sub_le _ _).trans
        (max_le hP ((natDegree_C_mul_le _ _).trans (natDegree_centralFactorialPoly (d + 1)).le))
      by_cases hQ0 : Q = 0
      · rw [hQ0, natDegree_zero]; exact Nat.zero_le d
      · refine Nat.lt_succ_iff.mp (lt_of_le_of_ne hle fun heq ↦ ?_)
        have hlc : Q.coeff (d + 1) ≠ 0 := by
          rw [← Nat.succ_eq_add_one, ← heq]; exact leadingCoeff_ne_zero.mpr hQ0
        have hlc1 : (centralFactorialPoly (d + 1)).coeff (d + 1) = 1 := by
          simpa [natDegree_centralFactorialPoly] using
            (monic_centralFactorialPoly (d + 1)).coeff_natDegree
        exact hlc (by dsimp [Q, a]; rw [coeff_C_mul, hlc1, mul_one, sub_self])
    have hQ := ih hQdeg
    have hPeq : P = Q + a • centralFactorialPoly (d + 1) := by dsimp [Q]; rw [smul_eq_C_mul]; ring
    have hQd1 : (centralDiff^[d + 1] Q).eval 0 = 0 := by
      conv_lhs => rw [hQ, iterate_centralDiff_sum, eval_finsetSum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [iterate_centralDiff_smul, eval_smul, smul_eq_mul,
        iterate_centralDiff_centralFactorialPoly_eval_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hn).ne'), mul_zero]
    have hPd1 : (centralDiff^[d + 1] P).eval 0 = a * ((d + 1).factorial : ℚ) := by
      conv_lhs => rw [hPeq]
      rw [iterate_centralDiff_add, iterate_centralDiff_smul, eval_add, eval_smul, smul_eq_mul,
        hQd1, zero_add, iterate_centralDiff_centralFactorialPoly_eval_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have ha_eq : ((d + 1).factorial : ℚ)⁻¹ * (centralDiff^[d + 1] P).eval 0 = a := by
      rw [hPd1]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))]
    rw [Finset.sum_range_succ, ha_eq]
    have hsum_eq : ∑ n ∈ Finset.range (d + 1),
        ((n.factorial : ℚ)⁻¹ * (centralDiff^[n] P).eval 0) • centralFactorialPoly n = Q := by
      rw [hQ]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      congr 2
      conv_lhs => rw [hPeq]
      rw [iterate_centralDiff_add, iterate_centralDiff_smul, eval_add, eval_smul, smul_eq_mul,
        iterate_centralDiff_centralFactorialPoly_eval_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hn).ne), mul_zero, add_zero]
    rw [hsum_eq]; exact hPeq

private lemma centralFactorial_orthog (m k : ℕ) :
    ∑ n ∈ Finset.range (m + 1), centralFactorialSecond m n * centralFactorialFirst n k =
      if m = k then 1 else 0 := by
  have hpoly := poly_eq_sum_centralFactorialPoly m (P := X ^ m) (natDegree_X_pow_le m)
  have hterm : ∀ n, ((n.factorial : ℚ)⁻¹ * (centralDiff^[n] (X ^ m)).eval 0) •
      centralFactorialPoly n = centralFactorialSecond m n • centralFactorialPoly n := fun n ↦ by
    rw [iterate_centralDiff_X_pow_eval_zero, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  simp_rw [hterm] at hpoly
  have hc := congrArg (fun g : ℚ[X] ↦ g.coeff k) hpoly
  rw [coeff_X_pow, finsetSum_coeff] at hc
  simp_rw [smul_eq_C_mul, coeff_C_mul, coeff_centralFactorialPoly] at hc
  simpa [eq_comm] using hc.symm

end CentralFactorialPoly

/-! ### 2. Power Series Bridge and Algebraic Lagrange--Bürmann Residue -/

section PowerSeriesBridge

open PowerSeries

private noncomputable def centralSinh : ℚ⟦X⟧ :=
  rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ)

private noncomputable def centralSinhDivX : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff (n + 1) centralSinh

private noncomputable def centralSinhInv : ℚ⟦X⟧ :=
  centralSinhDivX⁻¹

private lemma coeff_centralSinh_zero : coeff 0 centralSinh = 0 := by
  rw [centralSinh, map_sub, coeff_rescale, coeff_rescale]
  simp

private lemma coeff_centralSinh_one : coeff 1 centralSinh = 1 := by
  simp [centralSinh]; norm_num

private lemma constantCoeff_centralSinhDivX : constantCoeff centralSinhDivX = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, centralSinhDivX, coeff_mk, zero_add,
    coeff_centralSinh_one]

private lemma centralSinh_eq_X_mul_div : centralSinh = X * centralSinhDivX := by
  ext n
  cases n with
  | zero => rw [coeff_centralSinh_zero, coeff_zero_X_mul]
  | succ n => rw [coeff_succ_X_mul, centralSinhDivX, coeff_mk]

private lemma centralSinhDivX_mul_inv : centralSinhDivX * centralSinhInv = 1 :=
  PowerSeries.mul_inv_cancel centralSinhDivX (by simp [constantCoeff_centralSinhDivX])

private lemma centralSinhInv_mul_div : centralSinhInv * centralSinhDivX = 1 := by
  rw [mul_comm, centralSinhDivX_mul_inv]

private lemma constantCoeff_centralSinhInv : constantCoeff centralSinhInv = 1 := by
  simp [centralSinhInv, constantCoeff_centralSinhDivX]

private lemma constantCoeff_derivative_centralSinh :
    constantCoeff (derivative centralSinh) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, zero_add, Nat.cast_zero, zero_add,
    mul_one, coeff_centralSinh_one]

private lemma derivative_smul_rat (c : ℚ) (f : ℚ⟦X⟧) :
    derivative (c • f) = c • derivative f := by
  rw [smul_eq_C_mul, derivative.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero,
    add_zero, ← smul_eq_C_mul]

private lemma derivative_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℚ⟦X⟧) :
    derivative (∑ a ∈ s, g a) = ∑ a ∈ s, derivative (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, derivative.map_add, ih, Finset.sum_insert ha]

private lemma coeff_centralSinh_pow (r m : ℕ) :
    coeff m (centralSinh ^ r) =
      (r.factorial : ℚ) * (centralFactorialSecond m r / (m.factorial : ℚ)) := by
  have hgen := PowerSeries.exp_half_sub_exp_neg_half_pow ℚ r
  simp only [eq_ratCast, Rat.cast_eq_id, id_eq] at hgen
  change centralSinh ^ r = (r.factorial : ℚ) • centralFactorialSecondSeries ℚ r at hgen
  rw [hgen, coeff_smul, coeff_centralFactorialSecondSeries, eq_ratCast, Rat.cast_eq_id, id_eq,
    smul_eq_mul]

private lemma coeff_mul_congr_le {N : ℕ} {A B : ℚ⟦X⟧} (C₀ : ℚ⟦X⟧)
    (h : ∀ j ≤ N, coeff j A = coeff j B) {m : ℕ} (hm : m ≤ N) :
    coeff m (C₀ * A) = coeff m (C₀ * B) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : p.2 ≤ N := by
    have hsum := Finset.mem_antidiagonal.mp hp
    omega
  rw [h p.2 hp2]

private lemma coeff_trunc_centralSinh_sum (k N : ℕ) (hkN : k ≤ N) {j : ℕ} (hjN : j ≤ N) :
    coeff j (∑ r ∈ Finset.Icc k N,
        (centralFactorialFirst r k / (r.factorial : ℚ)) • centralSinh ^ r) =
      if j = k then (k.factorial : ℚ)⁻¹ else 0 := by
  rw [map_sum]
  simp_rw [coeff_smul, smul_eq_mul, coeff_centralSinh_pow]
  have hterm : ∀ r, (centralFactorialFirst r k / (r.factorial : ℚ)) *
      ((r.factorial : ℚ) * (centralFactorialSecond j r / (j.factorial : ℚ))) =
      (j.factorial : ℚ)⁻¹ * (centralFactorialSecond j r * centralFactorialFirst r k) := by
    intro r
    have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    field_simp [hr0]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsub1 : Finset.Icc k N ∩ Finset.range (j + 1) ⊆ Finset.Icc k N := Finset.inter_subset_left
  have hsub2 : Finset.Icc k N ∩ Finset.range (j + 1) ⊆ Finset.range (j + 1) :=
    Finset.inter_subset_right
  have h1 :
      ∑ r ∈ Finset.Icc k N ∩ Finset.range (j + 1),
          centralFactorialSecond j r * centralFactorialFirst r k =
        ∑ r ∈ Finset.Icc k N, centralFactorialSecond j r * centralFactorialFirst r k := by
    refine Finset.sum_subset_zero_on_sdiff hsub1 ?_ (fun _ _ ↦ rfl)
    intro r hr
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_inter, not_and] at hr
    have hjr : j < r := by
      by_contra hjge
      exact hr.2 (Finset.mem_Icc.mpr hr.1) (Finset.mem_range.mpr (by omega))
    rw [centralFactorialSecond_eq_zero_of_lt hjr, zero_mul]
  have h2 :
      ∑ r ∈ Finset.Icc k N ∩ Finset.range (j + 1),
          centralFactorialSecond j r * centralFactorialFirst r k =
        ∑ r ∈ Finset.range (j + 1), centralFactorialSecond j r * centralFactorialFirst r k := by
    refine Finset.sum_subset_zero_on_sdiff hsub2 ?_ (fun _ _ ↦ rfl)
    intro r hr
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_inter, not_and] at hr
    have hrlt : r < k := by
      by_contra hrge
      have hge : k ≤ r := not_lt.mp hrge
      exact hr.2 (Finset.mem_Icc.mpr ⟨hge, by omega⟩) (Finset.mem_range.mpr hr.1)
    rw [centralFactorialFirst_eq_zero_of_lt hrlt, mul_zero]
  rw [← h1, h2, centralFactorial_orthog]
  split_ifs with heq
  · subst heq; ring
  · ring

private lemma coeff_centralSinhInv_pow_mul_deriv (q : ℕ) (hq : 1 ≤ q) :
    coeff q (centralSinhInv ^ (q + 1) * derivative centralSinh) = 0 := by
  have hmul_deriv : derivative (centralSinhDivX * centralSinhInv) = 0 := by
    rw [centralSinhDivX_mul_inv, derivative_one]
  rw [derivative.leibniz, smul_eq_mul, smul_eq_mul] at hmul_deriv
  have hinv_deriv :
      centralSinhInv ^ 2 * derivative centralSinhDivX = -derivative centralSinhInv := by
    have h0 := congrArg (centralSinhInv * ·) hmul_deriv
    rw [mul_zero, mul_add, ← mul_assoc, centralSinhInv_mul_div, one_mul, ← mul_assoc,
      ← sq] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hU_deriv : derivative centralSinh =
      centralSinhDivX + X * derivative centralSinhDivX := by
    rw [centralSinh_eq_X_mul_div, derivative.leibniz, smul_eq_mul, smul_eq_mul, derivative_X,
      mul_one, add_comm]
  have hpow_expr :
      (q : ℚ) • (centralSinhInv ^ (q + 1) * derivative centralSinh) =
        (q : ℚ) • centralSinhInv ^ q - X * derivative (centralSinhInv ^ q) := by
    have hq1 : q + 1 = (q - 1) + 2 := by omega
    rw [hU_deriv, mul_add]
    have h1 : centralSinhInv ^ (q + 1) * centralSinhDivX = centralSinhInv ^ q := by
      rw [pow_succ, mul_assoc, centralSinhInv_mul_div, mul_one]
    have h2 : centralSinhInv ^ (q + 1) * (X * derivative centralSinhDivX) =
        -(X * (centralSinhInv ^ (q - 1) * derivative centralSinhInv)) := by
      rw [hq1, pow_add]
      calc
        centralSinhInv ^ (q - 1) * centralSinhInv ^ 2 * (X * derivative centralSinhDivX)
          = X * (centralSinhInv ^ (q - 1) *
              (centralSinhInv ^ 2 * derivative centralSinhDivX)) := by ring
        _ = X * (centralSinhInv ^ (q - 1) * (-derivative centralSinhInv)) := by rw [hinv_deriv]
        _ = -(X * (centralSinhInv ^ (q - 1) * derivative centralSinhInv)) := by ring
    rw [h1, h2, smul_add, smul_neg, derivative_pow, smul_eq_C_mul, smul_eq_C_mul,
      show (q : ℚ⟦X⟧) = C (q : ℚ) by simp, sub_eq_add_neg]
    congr 1; ring
  have hc := congrArg (coeff q) hpow_expr
  have hq_eq : q - 1 + 1 = q := by omega
  rw [map_sub, coeff_smul, smul_eq_mul] at hc
  conv_rhs at hc => arg 2; arg 1; rw [← hq_eq]
  rw [coeff_succ_X_mul, coeff_derivative, hq_eq, mul_comm (coeff _ _), coeff_smul, smul_eq_mul,
    show ((q - 1 : ℕ) : ℚ) + 1 = (q : ℚ) by exact_mod_cast hq_eq, sub_self] at hc
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hc).resolve_left hq0

private lemma coeff_centralSinhInv_pow (p m : ℕ) (hm : m ≤ p) :
    coeff m (centralSinhInv ^ (p + 1)) =
      (((p - m).factorial : ℚ) / (p.factorial : ℚ)) *
        centralFactorialFirst (p + 1) (p + 1 - m) := by
  let k : ℕ := p + 1 - m
  have hk1 : 1 ≤ k := by omega
  have hkp : k ≤ p + 1 := by omega
  have hkm : k - 1 = p - m := by omega
  let A : ℚ⟦X⟧ := ((k.factorial : ℚ)⁻¹) • (X : ℚ⟦X⟧) ^ k
  let B : ℚ⟦X⟧ := ∑ r ∈ Finset.Icc k (p + 1),
    (centralFactorialFirst r k / (r.factorial : ℚ)) • centralSinh ^ r
  have hAB : ∀ j ≤ p + 1, coeff j A = coeff j B := fun j hj ↦ by
    rw [coeff_trunc_centralSinh_sum k (p + 1) hkp hj]
    simp only [A, coeff_smul, coeff_X_pow, smul_eq_mul]
    split_ifs <;> simp
  have hdAB : ∀ j ≤ p, coeff j (derivative A) = coeff j (derivative B) := fun j hj ↦ by
    rw [coeff_derivative, coeff_derivative, hAB (j + 1) (by omega)]
  have hmul_eq : coeff p (centralSinhInv ^ (p + 1) * derivative A) =
      coeff p (centralSinhInv ^ (p + 1) * derivative B) :=
    coeff_mul_congr_le _ hdAB le_rfl
  have hdA : derivative A = ((k - 1).factorial : ℚ)⁻¹ • (X : ℚ⟦X⟧) ^ (k - 1) := by
    dsimp [A]
    rw [derivative_smul_rat, derivative_pow, derivative_X, mul_one, smul_eq_C_mul, smul_eq_C_mul,
      show (k : ℚ⟦X⟧) = C (k : ℚ) by simp, ← mul_assoc, ← map_mul]
    congr 2
    rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
    have hk0 : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf0 : ((k - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    push_cast [show k - 1 + 1 = k by omega]; field_simp [hk0, hf0]
  have hLHS : coeff p (centralSinhInv ^ (p + 1) * derivative A) =
      ((p - m).factorial : ℚ)⁻¹ * coeff m (centralSinhInv ^ (p + 1)) := by
    have hpm_eq : m + (k - 1) = p := by omega
    rw [hdA, smul_eq_C_mul, ← mul_assoc, mul_comm _ (C _), mul_assoc, coeff_C_mul,
      show coeff p (centralSinhInv ^ (p + 1) * X ^ (k - 1)) =
        coeff (m + (k - 1)) (centralSinhInv ^ (p + 1) * X ^ (k - 1)) by rw [hpm_eq],
      coeff_mul_X_pow, hkm]
  have hdB : derivative B = ∑ r ∈ Finset.Icc k (p + 1),
      (centralFactorialFirst r k / ((r - 1).factorial : ℚ)) •
        (centralSinh ^ (r - 1) * derivative centralSinh) := by
    dsimp [B]
    rw [derivative_sum_finset]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := hk1.trans (Finset.mem_Icc.mp hr).1
    rw [derivative_smul_rat, derivative_pow, smul_eq_C_mul, smul_eq_C_mul,
      show (r : ℚ⟦X⟧) = C (r : ℚ) by simp]
    have hc : C (centralFactorialFirst r k / (r.factorial : ℚ)) * C (r : ℚ) =
        C (centralFactorialFirst r k / ((r - 1).factorial : ℚ)) := by
      rw [← map_mul]; congr 1
      rw [show r = (r - 1) + 1 by omega, Nat.factorial_succ]
      have hr0 : ((r - 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf0 : ((r - 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
      push_cast [show r - 1 + 1 = r by omega]; field_simp [hr0, hf0]
    rw [show C (centralFactorialFirst r k / (r.factorial : ℚ)) *
        (C (r : ℚ) * centralSinh ^ (r - 1) * derivative centralSinh) =
        (C (centralFactorialFirst r k / (r.factorial : ℚ)) * C (r : ℚ)) *
          (centralSinh ^ (r - 1) * derivative centralSinh) by ring, hc]
  have hRHS : coeff p (centralSinhInv ^ (p + 1) * derivative B) =
      centralFactorialFirst (p + 1) k / (p.factorial : ℚ) := by
    rw [hdB, Finset.mul_sum, map_sum]
    have hterm : ∀ r ∈ Finset.Icc k (p + 1),
        coeff p (centralSinhInv ^ (p + 1) *
          ((centralFactorialFirst r k / ((r - 1).factorial : ℚ)) •
            (centralSinh ^ (r - 1) * derivative centralSinh))) =
          if r = p + 1 then centralFactorialFirst (p + 1) k / (p.factorial : ℚ) else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := hk1.trans (Finset.mem_Icc.mp hr).1
      have hrp : r ≤ p + 1 := (Finset.mem_Icc.mp hr).2
      rw [smul_eq_C_mul, ← mul_assoc, mul_comm _ (C _), mul_assoc, coeff_C_mul]
      have hpow : centralSinhInv ^ (p + 1) * (centralSinh ^ (r - 1) * derivative centralSinh) =
          X ^ (r - 1) * (centralSinhInv ^ (p + 2 - r) * derivative centralSinh) := by
        nth_rw 1 [centralSinh_eq_X_mul_div]
        rw [mul_pow]
        have hcancel : centralSinhInv ^ (p + 1) * centralSinhDivX ^ (r - 1) =
            centralSinhInv ^ (p + 2 - r) := by
          rw [show p + 1 = (p + 2 - r) + (r - 1) by omega, pow_add, mul_assoc, ← mul_pow,
            centralSinhInv_mul_div, one_pow, mul_one]
        rw [show centralSinhInv ^ (p + 1) *
            (X ^ (r - 1) * centralSinhDivX ^ (r - 1) * derivative centralSinh) =
            X ^ (r - 1) * ((centralSinhInv ^ (p + 1) * centralSinhDivX ^ (r - 1)) *
              derivative centralSinh) by ring, hcancel]
      rw [hpow]
      rcases eq_or_lt_of_le hrp with rfl | hlt
      · simp only [Nat.add_sub_cancel, show p + 1 + 1 - (p + 1) = 1 by omega, pow_one, ↓reduceIte]
        have hc0 : coeff p (X ^ p * (centralSinhInv * derivative centralSinh)) = 1 := by
          have h := coeff_X_pow_mul (n := p) (d := 0) (centralSinhInv * derivative centralSinh)
          rw [zero_add] at h
          rw [h, coeff_zero_eq_constantCoeff_apply, map_mul,
            constantCoeff_centralSinhInv, constantCoeff_derivative_centralSinh, mul_one]
        rw [hc0, mul_one]
      · have hcz : coeff p (X ^ (r - 1) *
            (centralSinhInv ^ (p + 2 - r) * derivative centralSinh)) = 0 := by
          have h := coeff_X_pow_mul (n := r - 1) (d := p + 1 - r)
            (centralSinhInv ^ (p + 1 - r + 1) * derivative centralSinh)
          rw [show p + 1 - r + (r - 1) = p by omega,
            coeff_centralSinhInv_pow_mul_deriv (p + 1 - r) (by omega)] at h
          rwa [show p + 2 - r = p + 1 - r + 1 by omega]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), hcz, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hkp]
  rw [hLHS, hRHS] at hmul_eq
  have hpm0 : ((p - m).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - m))
  calc
    coeff m (centralSinhInv ^ (p + 1))
      = ((p - m).factorial : ℚ) *
          (((p - m).factorial : ℚ)⁻¹ * coeff m (centralSinhInv ^ (p + 1))) := by
        field_simp [hpm0]
    _ = ((p - m).factorial : ℚ) * (centralFactorialFirst (p + 1) k / (p.factorial : ℚ)) := by
        rw [hmul_eq]
    _ = (((p - m).factorial : ℚ) / (p.factorial : ℚ)) *
          centralFactorialFirst (p + 1) (p + 1 - m) := by
        dsimp [k]; ring

private lemma sum_centralFactorialFirst_mul_centralFactorialSecond (p k : ℕ) (hk : k ≤ p / 2) :
    ∑ l ∈ Finset.range (p / 2 + 1),
        (centralFactorialFirst (2 * l + p + 1) (p + 1) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ)) *
          centralFactorialSecond (2 * k) (2 * l) =
      centralFactorialFirst (p + 1) (p + 1 - 2 * k) / ((p.choose (2 * k) : ℕ) : ℚ) := by
  let Gw : ℚ⟦X⟧ := ∑ l ∈ Finset.range (p / 2 + 1),
    (centralFactorialFirst (2 * l + p + 1) (p + 1) /
      (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ) / ((2 * l).factorial : ℚ)) •
        centralSinh ^ (2 * l)
  have hprod : ∀ m ≤ 2 * (p / 2),
      coeff m (centralSinhDivX ^ (p + 1) * Gw) = coeff m (1 : ℚ⟦X⟧) := fun m hm ↦ by
    have hshift : ((p + 1).factorial : ℚ)⁻¹ * coeff m (centralSinhDivX ^ (p + 1) * Gw) =
        coeff (m + (p + 1)) (((p + 1).factorial : ℚ)⁻¹ • (centralSinh ^ (p + 1) * Gw)) := by
      rw [centralSinh_eq_X_mul_div, mul_pow, mul_assoc, smul_eq_C_mul, coeff_C_mul,
        coeff_X_pow_mul]
    have hsum_Gw : ((p + 1).factorial : ℚ)⁻¹ • (centralSinh ^ (p + 1) * Gw) =
        ∑ l ∈ Finset.range (p / 2 + 1),
          (centralFactorialFirst (2 * l + p + 1) (p + 1) /
            ((2 * l + p + 1).factorial : ℚ)) • centralSinh ^ (2 * l + p + 1) := by
      dsimp [Gw]
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_smul_comm, smul_smul, ← pow_add, show p + 1 + 2 * l = 2 * l + p + 1 by omega]
      congr 1
      have hfac : (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ) * ((p + 1).factorial : ℚ) *
          ((2 * l).factorial : ℚ) = ((2 * l + p + 1).factorial : ℚ) := by
        exact_mod_cast (by
          simpa [Nat.add_sub_cancel] using
            Nat.choose_mul_factorial_mul_factorial (show p + 1 ≤ 2 * l + p + 1 by omega))
      have h1 : (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have h2 : ((p + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1))
      have h3 : ((2 * l).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * l))
      rw [← hfac]; field_simp [h1, h2, h3]
    let N := 2 * (p / 2) + p + 1
    have hsum_Icc :
        ∑ l ∈ Finset.range (p / 2 + 1),
            (centralFactorialFirst (2 * l + p + 1) (p + 1) /
              ((2 * l + p + 1).factorial : ℚ)) • centralSinh ^ (2 * l + p + 1) =
          ∑ r ∈ Finset.Icc (p + 1) N,
            (centralFactorialFirst r (p + 1) / (r.factorial : ℚ)) • centralSinh ^ r := by
      refine Finset.sum_bij_ne_zero (fun l _ _ ↦ 2 * l + p + 1)
        (fun l hl _ ↦ Finset.mem_Icc.mpr (by
          have := Finset.mem_range.mp hl; dsimp [N]; omega))
        (fun _ _ _ _ _ _ heq ↦ by omega)
        (fun r hr hne ↦ by
          rw [Finset.mem_Icc] at hr
          have heven : Even (r - (p + 1)) := by
            by_contra hodd
            rw [Nat.not_even_iff_odd] at hodd
            have hodd' : Odd (r + (p + 1)) := by
              obtain ⟨t, ht⟩ := hodd
              refine ⟨t + p + 1, by omega⟩
            simp [centralFactorialFirst_eq_zero_of_odd_add hodd'] at hne
          obtain ⟨l, hl⟩ := heven
          refine ⟨l, Finset.mem_range.mpr (by dsimp [N] at hr; omega), ?_, by omega⟩
          intro h0; exact hne (by simpa [show 2 * l + p + 1 = r by omega] using h0))
        (fun _ _ _ ↦ rfl)
    rw [hsum_Gw, hsum_Icc] at hshift
    rw [coeff_trunc_centralSinh_sum (p + 1) N (by dsimp [N]; omega)
      (by dsimp [N]; omega)] at hshift
    have hp1_ne : ((p + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1))
    rw [coeff_one]
    split_ifs with hm0
    · subst hm0
      rw [zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hshift
      exact (mul_left_cancel₀ (inv_ne_zero hp1_ne) (by simpa using hshift))
    · rw [ite_eq_right_iff.mpr (by omega)] at hshift
      exact (mul_eq_zero.mp hshift).resolve_left (inv_ne_zero hp1_ne)
  have hGw_eq : ∀ m ≤ 2 * (p / 2), coeff m Gw = coeff m (centralSinhInv ^ (p + 1)) := by
    intro m hm
    have hc := coeff_mul_congr_le (centralSinhInv ^ (p + 1)) hprod hm
    rw [← mul_assoc, ← mul_pow, centralSinhInv_mul_div, one_pow, one_mul, mul_one] at hc
    exact hc
  have h2k_le : 2 * k ≤ 2 * (p / 2) := by omega
  have h2k_lep : 2 * k ≤ p := by omega
  have hcoeff := hGw_eq (2 * k) h2k_le
  rw [coeff_centralSinhInv_pow p (2 * k) h2k_lep] at hcoeff
  dsimp [Gw] at hcoeff
  rw [map_sum] at hcoeff
  simp_rw [coeff_smul, smul_eq_mul, coeff_centralSinh_pow] at hcoeff
  have hLHS : ∀ l, (centralFactorialFirst (2 * l + p + 1) (p + 1) /
        (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ) / ((2 * l).factorial : ℚ)) *
      (((2 * l).factorial : ℚ) * (centralFactorialSecond (2 * k) (2 * l) /
        ((2 * k).factorial : ℚ))) =
      ((2 * k).factorial : ℚ)⁻¹ *
        ((centralFactorialFirst (2 * l + p + 1) (p + 1) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ)) *
          centralFactorialSecond (2 * k) (2 * l)) := fun l ↦ by
    have h2l : ((2 * l).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * l))
    field_simp [h2l]
  have hRHS : (((p - 2 * k).factorial : ℚ) / (p.factorial : ℚ)) *
        centralFactorialFirst (p + 1) (p + 1 - 2 * k) =
      ((2 * k).factorial : ℚ)⁻¹ *
        (centralFactorialFirst (p + 1) (p + 1 - 2 * k) / ((p.choose (2 * k) : ℕ) : ℚ)) := by
    have hfac : ((p.choose (2 * k) : ℕ) : ℚ) * ((2 * k).factorial : ℚ) *
        ((p - 2 * k).factorial : ℚ) = (p.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h2k_lep
    have hc0 : ((p.choose (2 * k) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos h2k_lep).ne'
    have h2k0 : ((2 * k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have hp0 : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    rw [← hfac]; field_simp [hc0, h2k0, hp0]
  simp_rw [hLHS, ← Finset.mul_sum] at hcoeff
  rw [hRHS] at hcoeff
  have h2k_inv : (((2 * k).factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)))
  exact mul_left_cancel₀ h2k_inv hcoeff

end PowerSeriesBridge

/-! ### 3. Symmetry and Equivalence with `BSpline.speleersWeight` -/

open scoped Polynomial

/-- Reflection symmetry `speleersWeightFormula p (-j) = speleersWeightFormula p j`. -/
theorem speleersWeightFormula_neg (p : ℕ) (j : ℤ) :
    speleersWeightFormula p (-j) = speleersWeightFormula p j := by
  rw [speleersWeightFormula_apply, speleersWeightFormula_apply]
  by_cases hj : j ∈ BSpline.speleersNodes p
  · have hnj : -j ∈ BSpline.speleersNodes p := (BSpline.neg_mem_speleersNodes_iff p j).mpr hj
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnj h), ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    refine Finset.sum_bij (fun i _ ↦ 2 * l - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have := Finset.mem_range.mp hi₁
        have := Finset.mem_range.mp hi₂
        omega)
      (fun i hi ↦ ⟨2 * l - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun i hi ↦ ?_)
    have hil : i ≤ 2 * l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdiv : ((p + 2) / 2 : ℕ) = p / 2 + 1 := by omega
    have hcond : ((l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) =
          -j + 1 + ((p / 2 : ℕ) : ℤ)) ↔
        ((l : ℤ) - ((2 * l - i : ℕ) : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) =
          j + 1 + ((p / 2 : ℕ) : ℤ)) := by
      rw [hdiv]; push_cast; omega
    by_cases h1 :
        (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = -j + 1 + ((p / 2 : ℕ) : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mp h1) h),
        show 2 * l - (2 * l - i) = i by omega, mul_comm (i.factorial : ℝ)]
      have hsign : (-1 : ℝ) ^ (2 * l - i) = (-1 : ℝ) ^ i := by
        have hev : (-1 : ℝ) ^ (2 * l - i) * (-1 : ℝ) ^ i = 1 := by
          rw [← pow_add, show 2 * l - i + i = 2 * l by omega, pow_mul]; norm_num
        have hisq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination (-1 : ℝ) ^ i * hev - (-1 : ℝ) ^ (2 * l - i) * hisq
      rw [hsign]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mpr h) h1)]
  · have hnj : -j ∉ BSpline.speleersNodes p := fun h ↦
      hj ((BSpline.neg_mem_speleersNodes_iff p j).mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnj), ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]

private lemma sum_speleersWeightFormula_mul_X_pow (p n : ℕ) (hn : n ≤ 2 * (p / 2)) :
    ∑ j ∈ BSpline.speleersNodes p, speleersWeightFormula p j * (j : ℝ) ^ n =
      BSpline.centeredDeBoorFix p ((Polynomial.X : ℝ[X]) ^ n) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul] at hn ⊢
    have hk : k ≤ p / 2 := by omega
    have h2k : 2 * k ≤ p := by omega
    let term : ℕ → ℕ → ℤ → ℝ := fun l i j ↦
      if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = j + 1 + ((p / 2 : ℕ) : ℤ) then
        ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((2 * l - i).factorial : ℝ))) *
          (j : ℝ) ^ (2 * k)
      else 0
    have hLHS :
        ∑ j ∈ BSpline.speleersNodes p, speleersWeightFormula p j * (j : ℝ) ^ (2 * k) =
          ∑ l ∈ Finset.range (p / 2 + 1),
            ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
              (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
              (centralFactorialSecond (2 * k) (2 * l) : ℝ) := by
      have hterm : ∀ j ∈ BSpline.speleersNodes p,
          speleersWeightFormula p j * (j : ℝ) ^ (2 * k) =
            ∑ l ∈ Finset.range (p / 2 + 1), ∑ i ∈ Finset.range (2 * l + 1), term l i j :=
        fun j hj ↦ by
          rw [speleersWeightFormula_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [term]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlp : l ≤ p / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [Finset.sum_comm]
      have hj_eval : ∀ i ∈ Finset.range (2 * l + 1),
          ∑ j ∈ BSpline.speleersNodes p, term l i j =
            ((centralFactorialFirst (2 * l + p + 1) (p + 1) : ℝ) /
              (((2 * l + p + 1).choose (p + 1) : ℕ) : ℝ)) *
              (((-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((2 * l - i).factorial : ℝ))) *
                (((l : ℤ) - (i : ℤ) : ℤ) : ℝ) ^ (2 * k)) := fun i hi ↦ by
        have hi2l : i ≤ 2 * l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hmem : (l : ℤ) - (i : ℤ) ∈ BSpline.speleersNodes p :=
          (BSpline.mem_speleersNodes p _).mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single ((l : ℤ) - (i : ℤ))]
        · dsimp [term]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; ring
        · intro j _ hjne
          dsimp [term]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hjne)
        · intro habs; exact absurd hmem habs
      rw [Finset.sum_congr rfl hj_eval, ← Finset.mul_sum]
      congr 1
      rw [centralFactorialSecond_def, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast,
        Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ 2 * l - i)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
        (fun m hm ↦ ⟨2 * l - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
          by have := Finset.mem_range.mp hm; omega⟩)
        (fun i hi ↦ ?_)
      have hi2l : i ≤ 2 * l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      push_cast
      have hch : (((2 * l).choose (2 * l - i) : ℕ) : ℝ) *
          (((2 * l - i).factorial : ℝ) * (i.factorial : ℝ)) = ((2 * l).factorial : ℝ) := by
        exact_mod_cast (by
          simpa [Nat.sub_sub_self hi2l, mul_assoc] using
            Nat.choose_mul_factorial_mul_factorial (show 2 * l - i ≤ 2 * l by omega))
      have hsub : ((2 * l - i : ℕ) : ℝ) - 2 * (l : ℝ) / 2 = (l : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub hi2l]; push_cast; ring
      have hfac1 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfac2 : ((2 * l - i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * l - i))
      have hch0 : (((2 * l).choose (2 * l - i) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [Nat.sub_sub_self hi2l, hsub, ← hch]
      field_simp [hfac1, hfac2, hch0]
    have hRHS : BSpline.centeredDeBoorFix p ((Polynomial.X : ℝ[X]) ^ (2 * k)) =
        (centralFactorialFirst (p + 1) (p + 1 - 2 * k) : ℝ) / ((p.choose (2 * k) : ℕ) : ℝ) := by
      rw [BSpline.centeredDeBoorFix_eq_coeff_sum, Finset.sum_eq_single (2 * k)]
      · rw [Polynomial.coeff_X_pow_self, mul_one, centeredMarsdenPoly_coeff,
          show p - 2 * k + 1 = p + 1 - 2 * k by omega]
        have hsign : (-1 : ℝ) ^ (p - 2 * k) * (-1 : ℝ) ^ p = 1 := by
          rw [← pow_add, show p - 2 * k + p = 2 * (p - k) by omega, pow_mul]; norm_num
        rw [show (-1 : ℝ) ^ (p - 2 * k) / ((p.choose (2 * k) : ℕ) : ℝ) *
            ((-1 : ℝ) ^ p * (centralFactorialFirst (p + 1) (p + 1 - 2 * k) : ℝ)) =
            ((-1 : ℝ) ^ (p - 2 * k) * (-1 : ℝ) ^ p) *
              ((centralFactorialFirst (p + 1) (p + 1 - 2 * k) : ℝ) /
                ((p.choose (2 * k) : ℕ) : ℝ)) by ring, hsign, one_mul]
      · intro ν _ hν; simp [Polynomial.coeff_X_pow, hν]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    have hQ := congrArg (Rat.cast : ℚ → ℝ)
      (sum_centralFactorialFirst_mul_centralFactorialSecond p k hk)
    push_cast at hQ
    rw [hLHS, hRHS, hQ]
  · have hneg_sum :
        ∑ j ∈ BSpline.speleersNodes p, speleersWeightFormula p j * (j : ℝ) ^ (2 * k + 1) =
          -(∑ j ∈ BSpline.speleersNodes p,
            speleersWeightFormula p j * (j : ℝ) ^ (2 * k + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ -j)
        (fun j hj ↦ (BSpline.neg_mem_speleersNodes_iff p j).mpr hj)
        (fun _ _ _ _ heq ↦ by omega)
        (fun j hj ↦ ⟨-j, (BSpline.neg_mem_speleersNodes_iff p j).mpr hj, neg_neg j⟩)
        (fun j _ ↦ ?_)
      rw [speleersWeightFormula_neg, Int.cast_neg,
        (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_pow]; ring
    have hLHS0 :
        ∑ j ∈ BSpline.speleersNodes p, speleersWeightFormula p j * (j : ℝ) ^ (2 * k + 1) = 0 := by
      linarith
    have hRHS0 : BSpline.centeredDeBoorFix p ((Polynomial.X : ℝ[X]) ^ (2 * k + 1)) = 0 := by
      refine BSpline.centeredDeBoorFix_eq_zero_of_odd p ?_
      rw [Polynomial.pow_comp, Polynomial.X_comp, (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_pow]
    rw [hLHS0, hRHS0]

private lemma sum_speleersWeightFormula_mul_eval_eq (p : ℕ) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * (p / 2)) :
    ∑ j ∈ BSpline.speleersNodes p, speleersWeightFormula p j * P.eval (j : ℝ) =
      BSpline.centeredDeBoorFix p P := by
  have hsumP : P = ∑ n ∈ Finset.range (2 * (p / 2) + 1),
      (P.coeff n) • (Polynomial.X : ℝ[X]) ^ n := by
    nth_rw 1 [Polynomial.as_sum_range' P (2 * (p / 2) + 1) (Nat.lt_succ_of_le hP)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
  conv_lhs =>
    arg 2; ext j
    rw [hsumP, Polynomial.eval_finsetSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [hsumP, BSpline.centeredDeBoorFix_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X,
    BSpline.centeredDeBoorFix_smul]
  rw [show ∑ j ∈ BSpline.speleersNodes p, speleersWeightFormula p j * (P.coeff n * (j : ℝ) ^ n) =
      P.coeff n * ∑ j ∈ BSpline.speleersNodes p, speleersWeightFormula p j * (j : ℝ) ^ n by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [sum_speleersWeightFormula_mul_X_pow p n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]

/-- Exact equality between the repaired central-factorial formula and `BSpline.speleersWeight`
for all degrees `p : ℕ` and integer nodes `j : ℤ`. -/
theorem speleersWeightFormula_eq_speleersWeight (p : ℕ) (j : ℤ) :
    speleersWeightFormula p j = BSpline.speleersWeight p j := by
  by_cases hj : j ∈ BSpline.speleersNodes p
  · let L : ℝ[X] := Lagrange.basis (BSpline.speleersNodes p) (Int.cast : ℤ → ℝ) j
    have hinj : Set.InjOn (Int.cast : ℤ → ℝ) (BSpline.speleersNodes p) :=
      Int.cast_injective.injOn
    have hLdeg : L.natDegree ≤ 2 * (p / 2) := by
      dsimp [L]
      rw [Lagrange.natDegree_basis hinj hj, BSpline.card_speleersNodes]; omega
    have hsum := sum_speleersWeightFormula_mul_eval_eq p hLdeg
    have hLHS : ∑ i ∈ BSpline.speleersNodes p, speleersWeightFormula p i * L.eval (i : ℝ) =
        speleersWeightFormula p j := by
      rw [Finset.sum_eq_single j]
      · dsimp [L]; rw [Lagrange.eval_basis_self hinj hj, mul_one]
      · intro i hi hij
        dsimp [L]; rw [Lagrange.eval_basis_of_ne hij.symm hi, mul_zero]
      · intro habs; exact absurd hj habs
    rw [hLHS] at hsum
    rw [hsum, BSpline.speleersWeight_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  · rw [speleersWeightFormula_apply, BSpline.speleersWeight_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]

/-! ### 4. Odd-Degree Literal Formula, Discrepancy Counterexamples, and Table 1 -/

/-- For odd degrees `p`, the literal printed upper summation limit agrees with
`BSpline.speleersWeight`. -/
theorem speleersWeightPaperLiteral_eq_of_odd {p : ℕ} (hp : Odd p) (j : ℤ) :
    speleersWeightPaperLiteral p j = BSpline.speleersWeight p j := by
  have hlim : (p + 1) / 2 = p / 2 + 1 := by obtain ⟨k, rfl⟩ := hp; omega
  rw [← speleersWeightFormula_eq_speleersWeight, speleersWeightPaperLiteral_apply,
    speleersWeightFormula_apply, hlim]

/-- Counterexample showing the literal printed formula fails at even degree `p = 2`. -/
theorem exists_speleersWeightPaperLiteral_ne :
    speleersWeightPaperLiteral 2 1 = 0 ∧
      BSpline.speleersWeight 2 1 = -1 / 8 ∧
      speleersWeightPaperLiteral 2 1 ≠ BSpline.speleersWeight 2 1 ∧
      speleersWeightPaperLiteral 2 0 = 1 ∧
      BSpline.speleersWeight 2 0 = 5 / 4 ∧
      speleersWeightPaperLiteral 2 0 ≠ BSpline.speleersWeight 2 0 := by
  have hS2 : BSpline.speleersNodes 2 = {-1, 0, 1} := by decide
  have h33 : centralFactorialFirst 3 3 = 1 := centralFactorialFirst_self 3
  have hlit1 : speleersWeightPaperLiteral 2 1 = 0 := by
    rw [speleersWeightPaperLiteral_apply, hS2]; norm_num [Finset.sum_range_one, h33]
  have hlit0 : speleersWeightPaperLiteral 2 0 = 1 := by
    rw [speleersWeightPaperLiteral_apply, hS2]; norm_num [Finset.sum_range_one, h33]
  have hw1 : BSpline.speleersWeight 2 1 = -1 / 8 := BSpline.speleersWeight_low_deg.2.2.1
  have hw0 : BSpline.speleersWeight 2 0 = 5 / 4 := BSpline.speleersWeight_low_deg.2.1
  refine ⟨hlit1, hw1, ?_, hlit0, hw0, ?_⟩ <;> [rw [hlit1, hw1]; rw [hlit0, hw0]] <;> norm_num

/-- Quadratic reproduction failure of the literal printed `Q_2` on `P = X^2` at `h = 1, x = 0`. -/
theorem exists_qQuasiInterp_paperLiteral_not_repro :
    (∑' n : ℤ,
      (∑ j ∈ BSpline.speleersNodes 2,
        speleersWeightPaperLiteral 2 j *
          (Polynomial.X ^ 2 : ℝ[X]).eval (((n + j : ℤ) : ℝ) * 1)) *
        BSpline.cardinalBasis 2 (0 / 1 - (n : ℝ))) = 1 / 4 ∧
    (∑' n : ℤ,
      (∑ j ∈ BSpline.speleersNodes 2,
        speleersWeightPaperLiteral 2 j *
          (Polynomial.X ^ 2 : ℝ[X]).eval (((n + j : ℤ) : ℝ) * 1)) *
        BSpline.cardinalBasis 2 (0 / 1 - (n : ℝ))) ≠
      (Polynomial.X ^ 2 : ℝ[X]).eval 0 := by
  have hS2 : BSpline.speleersNodes 2 = {-1, 0, 1} := by decide
  have h33 : centralFactorialFirst 3 3 = 1 := centralFactorialFirst_self 3
  have hlitm1 : speleersWeightPaperLiteral 2 (-1) = 0 := by
    rw [speleersWeightPaperLiteral_apply, hS2]; norm_num [Finset.sum_range_one, h33]
  have hlit0 : speleersWeightPaperLiteral 2 0 = 1 := exists_speleersWeightPaperLiteral_ne.2.2.2.1
  have hlit1 : speleersWeightPaperLiteral 2 1 = 0 := exists_speleersWeightPaperLiteral_ne.1
  have hinner : ∀ n : ℤ,
      (∑ j ∈ BSpline.speleersNodes 2,
        speleersWeightPaperLiteral 2 j *
          (Polynomial.X ^ 2 : ℝ[X]).eval (((n + j : ℤ) : ℝ) * 1)) = (n : ℝ) ^ 2 := fun n ↦ by
    rw [hS2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hlitm1, hlit0, hlit1]; simp
  have hsupp : ∀ n : ℤ, n ∉ ({-1, 0, 1} : Finset ℤ) →
      (∑ j ∈ BSpline.speleersNodes 2,
        speleersWeightPaperLiteral 2 j *
          (Polynomial.X ^ 2 : ℝ[X]).eval (((n + j : ℤ) : ℝ) * 1)) *
        BSpline.cardinalBasis 2 (0 / 1 - (n : ℝ)) = 0 := fun n hn ↦ by
    rw [BSpline.cardinalBasis_eq_zero_of_not_mem_Ico 2 (fun hmem ↦ by
      simp only [Set.mem_Ico, zero_div, zero_sub, Nat.cast_ofNat] at hmem
      have h1 : (-1 : ℤ) ≤ n := by
        by_contra hlt; have : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
        linarith [hmem.2]
      have h2 : n ≤ (1 : ℤ) := by
        by_contra hgt; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith [hmem.1]
      exact hn (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)), mul_zero]
  have hb0 : BSpline.cardinalBasis 2 (0 : ℝ) = 3 / 4 := by
    rw [BSpline.cardinalBasis_succ_apply, BSpline.cardinalBasis_one_apply,
      BSpline.cardinalBasis_one_apply]; norm_num
  have hb1 : BSpline.cardinalBasis 2 (1 : ℝ) = 1 / 8 := by
    rw [BSpline.cardinalBasis_succ_apply, BSpline.cardinalBasis_one_apply,
      BSpline.cardinalBasis_one_apply]; norm_num
  have hval :
      (∑' n : ℤ,
        (∑ j ∈ BSpline.speleersNodes 2,
          speleersWeightPaperLiteral 2 j *
            (Polynomial.X ^ 2 : ℝ[X]).eval (((n + j : ℤ) : ℝ) * 1)) *
          BSpline.cardinalBasis 2 (0 / 1 - (n : ℝ))) = 1 / 4 := by
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hinner, hinner, hinner]
    simp only [zero_div, zero_sub, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_neg, neg_zero]
    rw [BSpline.cardinalBasis_neg_of_one_le (by norm_num), hb1, hb0]; norm_num
  exact ⟨hval, by rw [hval]; simp⟩

private def speleersWeightFormulaQ (p : ℕ) (j : ℤ) : ℚ :=
  if j ∈ BSpline.speleersNodes p then
    ∑ l ∈ Finset.range (p / 2 + 1),
      (centralFactorialFirst (2 * l + p + 1) (p + 1) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ)) *
        ∑ i ∈ Finset.range (2 * l + 1),
          if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = j + 1 + ((p / 2 : ℕ) : ℤ) then
            (-1 : ℚ) ^ i / ((i.factorial : ℚ) * ((2 * l - i).factorial : ℚ))
          else 0
  else 0

private lemma speleersWeight_eq_cast (p : ℕ) (j : ℤ) :
    BSpline.speleersWeight p j = (speleersWeightFormulaQ p j : ℝ) := by
  rw [← speleersWeightFormula_eq_speleersWeight, speleersWeightFormula_apply,
    speleersWeightFormulaQ]
  split_ifs
  · push_cast; refine Finset.sum_congr rfl fun l _ ↦ congrArg _
      (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp)
  · simp

private lemma speleersWeightFormulaQ_nat (p k : ℕ) (hk : k ≤ p / 2) :
    speleersWeightFormulaQ p (k : ℤ) =
      ∑ l ∈ Finset.Icc k (p / 2),
        (centralFactorialFirst (2 * l + p + 1) (p + 1) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ (l - k) / (((l - k).factorial : ℚ) * ((l + k).factorial : ℚ))) := by
  rw [speleersWeightFormulaQ, ite_eq_left_iff.mpr (fun h ↦
    absurd ((BSpline.mem_speleersNodes p _).mpr ⟨by omega, by omega⟩) h)]
  have hdiv : ((p + 2) / 2 : ℕ) = p / 2 + 1 := by omega
  have hterm : ∀ l ∈ Finset.range (p / 2 + 1),
      (centralFactorialFirst (2 * l + p + 1) (p + 1) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ)) *
        (∑ i ∈ Finset.range (2 * l + 1),
          if (l : ℤ) - (i : ℤ) + (((p + 2) / 2 : ℕ) : ℤ) = (k : ℤ) + 1 + ((p / 2 : ℕ) : ℤ) then
            (-1 : ℚ) ^ i / ((i.factorial : ℚ) * ((2 * l - i).factorial : ℚ))
          else 0) =
      if k ≤ l then
        (centralFactorialFirst (2 * l + p + 1) (p + 1) /
            (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ (l - k) / (((l - k).factorial : ℚ) * ((l + k).factorial : ℚ)))
      else 0 := fun l _ ↦ by
    by_cases hkl : k ≤ l
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkl h)]; congr 1
      rw [Finset.sum_eq_single (l - k)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hdiv]; push_cast; omega) h),
          show 2 * l - (l - k) = l + k by omega]
      · exact fun i _ hne ↦ ite_eq_right_iff.mpr fun h ↦ by
          exfalso; apply hne; rw [hdiv] at h; omega
      · exact fun habs ↦ absurd (Finset.mem_range.mpr (by omega)) habs
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkl), Finset.sum_eq_zero (fun i _ ↦
        ite_eq_right_iff.mpr (fun h ↦ by exfalso; rw [hdiv] at h; omega)), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext l; simp [Finset.mem_filter, Finset.mem_Icc]; omega) fun _ _ ↦ rfl

private lemma speleersWeight_of_Q (p k : ℕ) {j : ℤ} {r : ℝ} (hj : j = k) (hk : k ≤ p / 2)
    (q : ℚ) (hr : (q : ℝ) = r)
    (h :
      (∑ l ∈ Finset.Icc k (p / 2),
        (centralFactorialFirst (2 * l + p + 1) (p + 1) /
          (((2 * l + p + 1).choose (p + 1) : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ (l - k) / (((l - k).factorial : ℚ) * ((l + k).factorial : ℚ)))) = q) :
    BSpline.speleersWeight p j = r := by
  rw [hj, speleersWeight_eq_cast, speleersWeightFormulaQ_nat p k hk, h, hr]

private lemma cff_r (i j : ℕ) (r : ℚ) {a b : ℚ} (hj : 2 ≤ j) (hji : j < i)
    (ha : centralFactorialFirst (i - 2) (j - 2) = a)
    (hb : centralFactorialFirst (i - 2) j = b)
    (hr : a - (((i - 2 : ℕ) : ℚ) / 2) ^ 2 * b = r) :
    centralFactorialFirst i j = r := by
  rw [centralFactorialFirst_rec i j hj hji, ha, hb, hr]

private lemma centralFactorialFirst_vals_six :
    centralFactorialFirst 7 7 = 1 ∧ centralFactorialFirst 9 7 = -21 ∧
      centralFactorialFirst 11 7 = 4389 / 8 ∧ centralFactorialFirst 13 7 = -308737 / 16 := by
  have h31 : centralFactorialFirst 3 1 = -1 / 4 := by
    rw [centralFactorialFirst_one_eq_prod 3 (by decide),
      show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.prod_pair (by decide)]; norm_num
  have h51 : centralFactorialFirst 5 1 = 9 / 16 := by
    rw [centralFactorialFirst_one_eq_prod 5 (by decide),
      show Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} by decide, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; norm_num
  have h71 : centralFactorialFirst 7 1 = -225 / 64 := by
    rw [centralFactorialFirst_one_eq_prod 7 (by decide),
      show Finset.Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by decide, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; norm_num
  have h33 := centralFactorialFirst_self 3
  have h55 := centralFactorialFirst_self 5
  have h77 := centralFactorialFirst_self 7
  have h53 := cff_r 5 3 (-5 / 2) (by decide) (by decide) h31 h33 (by norm_num)
  have h73 := cff_r 7 3 (259 / 16) (by decide) (by decide) h51 h53 (by norm_num)
  have h93 := cff_r 9 3 (-3229 / 16) (by decide) (by decide) h71 h73 (by norm_num)
  have h75 := cff_r 7 5 (-35 / 4) (by decide) (by decide) h53 h55 (by norm_num)
  have h95 := cff_r 9 5 (987 / 8) (by decide) (by decide) h73 h75 (by norm_num)
  have h115 := cff_r 11 5 (-86405 / 32) (by decide) (by decide) h93 h95 (by norm_num)
  have h97 := cff_r 9 7 (-21) (by decide) (by decide) h75 h77 (by norm_num)
  have h117 := cff_r 11 7 (4389 / 8) (by decide) (by decide) h95 h97 (by norm_num)
  have h137 := cff_r 13 7 (-308737 / 16) (by decide) (by decide) h115 h117 (by norm_num)
  exact ⟨h77, h97, h117, h137⟩

private lemma centralFactorialFirst_vals_seven :
    centralFactorialFirst 8 8 = 1 ∧ centralFactorialFirst 10 8 = -30 ∧
      centralFactorialFirst 12 8 = 1023 ∧ centralFactorialFirst 14 8 = -44473 := by
  have h20 := centralFactorialFirst_zero_right 2 (by decide)
  have h40 := centralFactorialFirst_zero_right 4 (by decide)
  have h60 := centralFactorialFirst_zero_right 6 (by decide)
  have h22 := centralFactorialFirst_self 2
  have h44 := centralFactorialFirst_self 4
  have h66 := centralFactorialFirst_self 6
  have h88 := centralFactorialFirst_self 8
  have h42 := cff_r 4 2 (-1) (by decide) (by decide) h20 h22 (by norm_num)
  have h62 := cff_r 6 2 4 (by decide) (by decide) h40 h42 (by norm_num)
  have h82 := cff_r 8 2 (-36) (by decide) (by decide) h60 h62 (by norm_num)
  have h64 := cff_r 6 4 (-5) (by decide) (by decide) h42 h44 (by norm_num)
  have h84 := cff_r 8 4 49 (by decide) (by decide) h62 h64 (by norm_num)
  have h104 := cff_r 10 4 (-820) (by decide) (by decide) h82 h84 (by norm_num)
  have h86 := cff_r 8 6 (-14) (by decide) (by decide) h64 h66 (by norm_num)
  have h106 := cff_r 10 6 273 (by decide) (by decide) h84 h86 (by norm_num)
  have h126 := cff_r 12 6 (-7645) (by decide) (by decide) h104 h106 (by norm_num)
  have h108 := cff_r 10 8 (-30) (by decide) (by decide) h86 h88 (by norm_num)
  have h128 := cff_r 12 8 1023 (by decide) (by decide) h106 h108 (by norm_num)
  have h148 := cff_r 14 8 (-44473) (by decide) (by decide) h126 h128 (by norm_num)
  exact ⟨h88, h108, h128, h148⟩

/-- Exact Speleers stencil weights `c_{p, j}` for degrees `1 ≤ p ≤ 7` and `0 ≤ j ≤ ⌊p / 2⌋`. -/
theorem speleersWeight_table_one :
    BSpline.speleersWeight 1 0 = 1 ∧
      BSpline.speleersWeight 2 0 = 5 / 4 ∧ BSpline.speleersWeight 2 1 = -1 / 8 ∧
      BSpline.speleersWeight 3 0 = 4 / 3 ∧ BSpline.speleersWeight 3 1 = -1 / 6 ∧
      BSpline.speleersWeight 4 0 = 319 / 192 ∧ BSpline.speleersWeight 4 1 = -107 / 288 ∧
      BSpline.speleersWeight 4 2 = 47 / 1152 ∧
      BSpline.speleersWeight 5 0 = 73 / 40 ∧ BSpline.speleersWeight 5 1 = -7 / 15 ∧
      BSpline.speleersWeight 5 2 = 13 / 240 ∧
      BSpline.speleersWeight 6 0 = 79879 / 34560 ∧
      BSpline.speleersWeight 6 1 = -37003 / 46080 ∧
      BSpline.speleersWeight 6 2 = 751 / 4608 ∧
      BSpline.speleersWeight 6 3 = -2159 / 138240 ∧
      BSpline.speleersWeight 7 0 = 2452 / 945 ∧
      BSpline.speleersWeight 7 1 = -1657 / 1680 ∧
      BSpline.speleersWeight 7 2 = 22 / 105 ∧
      BSpline.speleersWeight 7 3 = -311 / 15120 := by
  obtain ⟨h77, h97, h117, h137⟩ := centralFactorialFirst_vals_six
  obtain ⟨h88, h108, h128, h148⟩ := centralFactorialFirst_vals_seven
  obtain ⟨c60, c61, c62, c63⟩ : Nat.choose 7 7 = 1 ∧ Nat.choose 9 7 = 36 ∧
      Nat.choose 11 7 = 330 ∧ Nat.choose 13 7 = 1716 := by decide
  obtain ⟨c70, c71, c72, c73⟩ : Nat.choose 8 8 = 1 ∧ Nat.choose 10 8 = 45 ∧
      Nat.choose 12 8 = 495 ∧ Nat.choose 14 8 = 3003 := by decide
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ : Nat.factorial 0 = 1 ∧ Nat.factorial 1 = 1 ∧
      Nat.factorial 2 = 2 ∧ Nat.factorial 3 = 6 ∧ Nat.factorial 4 = 24 ∧
      Nat.factorial 5 = 120 ∧ Nat.factorial 6 = 720 := by decide
  refine ⟨BSpline.speleersWeight_low_deg.1, BSpline.speleersWeight_low_deg.2.1,
    BSpline.speleersWeight_low_deg.2.2.1, BSpline.speleersWeight_low_deg.2.2.2.1,
    BSpline.speleersWeight_low_deg.2.2.2.2, BSpline.speleersWeight_deg_four_five.1,
    BSpline.speleersWeight_deg_four_five.2.1, BSpline.speleersWeight_deg_four_five.2.2.1,
    BSpline.speleersWeight_deg_four_five.2.2.2.1, BSpline.speleersWeight_deg_four_five.2.2.2.2.1,
    BSpline.speleersWeight_deg_four_five.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine speleersWeight_of_Q 6 0 (by decide) (by decide) (79879 / 34560) (by norm_num) ?_
    rw [show Finset.Icc 0 (6 / 2) = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [h77, h97, h117, h137, c60, c61, c62, c63, f0, f1, f2, f3]
  · refine speleersWeight_of_Q 6 1 (by decide) (by decide) (-37003 / 46080) (by norm_num) ?_
    rw [show Finset.Icc 1 (6 / 2) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    norm_num [h97, h117, h137, c61, c62, c63, f0, f1, f2, f3, f4]
  · refine speleersWeight_of_Q 6 2 (by decide) (by decide) (751 / 4608) (by norm_num) ?_
    rw [show Finset.Icc 2 (6 / 2) = {2, 3} by decide, Finset.sum_pair (by decide)]
    norm_num [h117, h137, c62, c63, f0, f1, f4, f5]
  · refine speleersWeight_of_Q 6 3 (by decide) (by decide) (-2159 / 138240) (by norm_num) ?_
    rw [show Finset.Icc 3 (6 / 2) = {3} by decide, Finset.sum_singleton]
    norm_num [h137, c63, f0, f6]
  · refine speleersWeight_of_Q 7 0 (by decide) (by decide) (2452 / 945) (by norm_num) ?_
    rw [show Finset.Icc 0 (7 / 2) = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [h88, h108, h128, h148, c70, c71, c72, c73, f0, f1, f2, f3]
  · refine speleersWeight_of_Q 7 1 (by decide) (by decide) (-1657 / 1680) (by norm_num) ?_
    rw [show Finset.Icc 1 (7 / 2) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    norm_num [h108, h128, h148, c71, c72, c73, f0, f1, f2, f3, f4]
  · refine speleersWeight_of_Q 7 2 (by decide) (by decide) (22 / 105) (by norm_num) ?_
    rw [show Finset.Icc 2 (7 / 2) = {2, 3} by decide, Finset.sum_pair (by decide)]
    norm_num [h128, h148, c72, c73, f0, f1, f4, f5]
  · refine speleersWeight_of_Q 7 3 (by decide) (by decide) (-311 / 15120) (by norm_num) ?_
    rw [show Finset.Icc 3 (7 / 2) = {3} by decide, Finset.sum_singleton]
    norm_num [h148, c73, f0, f6]

/-- Exact $\ell^\infty$ operator norms `||L_p||_\infty` for degrees `1 ≤ p ≤ 7`. -/
theorem speleersNorm_table_one :
    speleersNorm 1 = 1 ∧ speleersNorm 2 = 3 / 2 ∧ speleersNorm 3 = 5 / 3 ∧
      speleersNorm 4 = 179 / 72 ∧ speleersNorm 5 = 43 / 15 ∧
      speleersNorm 6 = 9233 / 2160 ∧ speleersNorm 7 = 4751 / 945 := by
  obtain ⟨h10, h20, h21, h30, h31, h40, h41, h42, h50, h51, h52,
    h60, h61, h62, h63, h70, h71, h72, h73⟩ := speleersWeight_table_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [speleersNorm_def, show BSpline.speleersNodes 1 = {0} by decide,
      Finset.sum_singleton, h10]; norm_num
  · rw [speleersNorm_def, show BSpline.speleersNodes 2 = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, BSpline.speleersWeight_neg, h20, h21]; norm_num
  · rw [speleersNorm_def, show BSpline.speleersNodes 3 = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, BSpline.speleersWeight_neg, h30, h31]; norm_num
  · rw [speleersNorm_def, show BSpline.speleersNodes 4 = {-2, -1, 0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      BSpline.speleersWeight_neg, BSpline.speleersWeight_neg, h40, h41, h42]; norm_num
  · rw [speleersNorm_def, show BSpline.speleersNodes 5 = {-2, -1, 0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      BSpline.speleersWeight_neg, BSpline.speleersWeight_neg, h50, h51, h52]; norm_num
  · rw [speleersNorm_def, show BSpline.speleersNodes 6 = {-3, -2, -1, 0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, BSpline.speleersWeight_neg,
      BSpline.speleersWeight_neg, BSpline.speleersWeight_neg, h60, h61, h62, h63]; norm_num
  · rw [speleersNorm_def, show BSpline.speleersNodes 7 = {-3, -2, -1, 0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, BSpline.speleersWeight_neg,
      BSpline.speleersWeight_neg, BSpline.speleersWeight_neg, h70, h71, h72, h73]; norm_num

end Papers.arxiv_2112_10119

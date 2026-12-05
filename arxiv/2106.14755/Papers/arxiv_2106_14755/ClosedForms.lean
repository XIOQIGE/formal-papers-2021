module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Brown, "Counting Divisions of a
   $2\times n$ Rectangular Grid", arXiv:2106.14755, https://arxiv.org/abs/2106.14755. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14755.Recursion
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Polynomial Solutions for $k = 3, 4, 5$ Pieces

This module formalizes Section 2 (``) and Tables 1 and 2
(``, ``) of Jacob Brown, *Counting Divisions of a
$2\times n$ Rectangular Grid* (`arXiv:2106.14755`), under standard Lean axioms.

## Main declarations
- `sepPoly3`, `divPoly3`, `sepPoly4`, `divPoly4`: explicit polynomials in $\mathbb{Q}[X]$ matching
  Tables 1 and 2 for $k = 3, 4$.
- `sepPoly5`, `divPoly5`: exact repaired polynomials in $\mathbb{Q}[X]$ for $s_5(n)$ and $d_5(n)$.
- `paperSepPoly5`, `paperDivPoly5`: the printed $k = 5$ formulas from `formula_tables.tex`.
- `sepDivisionCount_three`, `divisionCount_three`, `sepDivisionCount_four`, `divisionCount_four`,
  `sepDivisionCount_five`, `divisionCount_five`: exact closed forms proved for all $n \ge 1$ by
  induction from Theorems 1 and 2.
- `example_two_step`, `example_three_step_sep`, `example_three_step_div`: the worked algebraic
  checks in `main.tex:149–154` and `main.tex:173–185`.
- `paperSepPoly5_eq_sepDivisionCount_of_le_seven`, `paperSepPoly5_ne_sepDivisionCount_eight`,
  `paperDivPoly5_ne_divisionCount_two`, `paperDivPoly5_eq_divisionCount_succ`: counterexamples and
  exact shift characterization for the $k = 5$ table entries.

## Source correspondence
- `main.tex` (`arXiv:2106.14755`), lines 148–188.
- `formula_tables.tex`, Tables 1 and 2 (``,
  ``).

## Formalization Notes
- `formula_tables.tex:7` (``, $k = 5$): the printed degree-$7$ polynomial
  interpolates $(0, 0)$ along with $n = 1, \dots, 7$, so it evaluates to $20642$ at $n = 8$ whereas
  $s_5(8) = 20645$ (`paperSepPoly5_ne_sepDivisionCount_eight`); repaired in `sepDivisionCount_five`.
- `formula_tables.tex:19` (``, $k = 5$): the printed degree-$8$ polynomial
  equals $d_5(n + 1)$ rather than $d_5(n)$ (`paperDivPoly5_eq_divisionCount_succ`), giving $7$
  instead of $0$ at $n = 2$ (`paperDivPoly5_ne_divisionCount_two`); repaired in
  `divisionCount_five`.
-/

public section

namespace Papers.arxiv_2106_14755

open Polynomial

section PolynomialDefs

/-- Closed-form polynomial $\frac{4}{3}X^3 - 3X^2 + \frac{8}{3}X - 1$ for $s_3(n)$ ($n \ge 1$). -/
noncomputable def sepPoly3 : ℚ[X] :=
  C (4 / 3) * X ^ 3 - C 3 * X ^ 2 + C (8 / 3) * X - C 1

/-- Definitional unfolding of `sepPoly3`. -/
lemma sepPoly3_def :
    sepPoly3 = C (4 / 3) * X ^ 3 - C 3 * X ^ 2 + C (8 / 3) * X - C 1 := by rfl

/-- Evaluation of `sepPoly3`. -/
@[simp] lemma eval_sepPoly3 (x : ℚ) :
    sepPoly3.eval x = (4 / 3) * x ^ 3 - 3 * x ^ 2 + (8 / 3) * x - 1 := by
  simp [sepPoly3_def]

/-- Closed-form polynomial $\frac{2}{3}X^4 - \frac{4}{3}X^3 + \frac{11}{6}X^2 - \frac{13}{6}X + 1$
for $d_3(n)$ ($n \ge 1$). -/
noncomputable def divPoly3 : ℚ[X] :=
  C (2 / 3) * X ^ 4 - C (4 / 3) * X ^ 3 + C (11 / 6) * X ^ 2 - C (13 / 6) * X + C 1

/-- Definitional unfolding of `divPoly3`. -/
lemma divPoly3_def :
    divPoly3 =
      C (2 / 3) * X ^ 4 - C (4 / 3) * X ^ 3 + C (11 / 6) * X ^ 2 - C (13 / 6) * X + C 1 := by rfl

/-- Evaluation of `divPoly3`. -/
@[simp] lemma eval_divPoly3 (x : ℚ) :
    divPoly3.eval x =
      (2 / 3) * x ^ 4 - (4 / 3) * x ^ 3 + (11 / 6) * x ^ 2 - (13 / 6) * x + 1 := by
  simp [divPoly3_def]

/-- Closed-form polynomial
$\frac{4}{15}X^5 - \frac{4}{3}X^4 + \frac{11}{3}X^3 - \frac{37}{6}X^2 + \frac{167}{30}X - 2$
for $s_4(n)$ ($n \ge 1$). -/
noncomputable def sepPoly4 : ℚ[X] :=
  C (4 / 15) * X ^ 5 - C (4 / 3) * X ^ 4 + C (11 / 3) * X ^ 3 -
    C (37 / 6) * X ^ 2 + C (167 / 30) * X - C 2

/-- Definitional unfolding of `sepPoly4`. -/
lemma sepPoly4_def :
    sepPoly4 =
      C (4 / 15) * X ^ 5 - C (4 / 3) * X ^ 4 + C (11 / 3) * X ^ 3 -
        C (37 / 6) * X ^ 2 + C (167 / 30) * X - C 2 := by rfl

/-- Evaluation of `sepPoly4`. -/
@[simp] lemma eval_sepPoly4 (x : ℚ) :
    sepPoly4.eval x =
      (4 / 15) * x ^ 5 - (4 / 3) * x ^ 4 + (11 / 3) * x ^ 3 -
        (37 / 6) * x ^ 2 + (167 / 30) * x - 2 := by
  simp [sepPoly4_def]

/-- Closed-form polynomial
$\frac{4}{45}X^6 - \frac{2}{5}X^5 + \frac{25}{18}X^4 - \frac{7}{2}X^3 + \frac{226}{45}X^2
- \frac{18}{5}X + 1$ for $d_4(n)$ ($n \ge 1$). -/
noncomputable def divPoly4 : ℚ[X] :=
  C (4 / 45) * X ^ 6 - C (2 / 5) * X ^ 5 + C (25 / 18) * X ^ 4 -
    C (7 / 2) * X ^ 3 + C (226 / 45) * X ^ 2 - C (18 / 5) * X + C 1

/-- Definitional unfolding of `divPoly4`. -/
lemma divPoly4_def :
    divPoly4 =
      C (4 / 45) * X ^ 6 - C (2 / 5) * X ^ 5 + C (25 / 18) * X ^ 4 -
        C (7 / 2) * X ^ 3 + C (226 / 45) * X ^ 2 - C (18 / 5) * X + C 1 := by rfl

/-- Evaluation of `divPoly4`. -/
@[simp] lemma eval_divPoly4 (x : ℚ) :
    divPoly4.eval x =
      (4 / 45) * x ^ 6 - (2 / 5) * x ^ 5 + (25 / 18) * x ^ 4 -
        (7 / 2) * x ^ 3 + (226 / 45) * x ^ 2 - (18 / 5) * x + 1 := by
  simp [divPoly4_def]

/-- Exact repaired polynomial for $s_5(n)$ ($n \ge 1$):
$\frac{8}{315}X^7 - \frac{2}{9}X^6 + \frac{53}{45}X^5 - \frac{149}{36}X^4 + \frac{416}{45}X^3
- \frac{455}{36}X^2 + \frac{1003}{105}X - 3$. -/
noncomputable def sepPoly5 : ℚ[X] :=
  C (8 / 315) * X ^ 7 - C (2 / 9) * X ^ 6 + C (53 / 45) * X ^ 5 -
    C (149 / 36) * X ^ 4 + C (416 / 45) * X ^ 3 - C (455 / 36) * X ^ 2 +
    C (1003 / 105) * X - C 3

/-- Definitional unfolding of `sepPoly5`. -/
lemma sepPoly5_def :
    sepPoly5 =
      C (8 / 315) * X ^ 7 - C (2 / 9) * X ^ 6 + C (53 / 45) * X ^ 5 -
        C (149 / 36) * X ^ 4 + C (416 / 45) * X ^ 3 - C (455 / 36) * X ^ 2 +
        C (1003 / 105) * X - C 3 := by rfl

/-- Evaluation of `sepPoly5`. -/
@[simp] lemma eval_sepPoly5 (x : ℚ) :
    sepPoly5.eval x =
      (8 / 315) * x ^ 7 - (2 / 9) * x ^ 6 + (53 / 45) * x ^ 5 -
        (149 / 36) * x ^ 4 + (416 / 45) * x ^ 3 - (455 / 36) * x ^ 2 +
        (1003 / 105) * x - 3 := by
  simp [sepPoly5_def]

/-- Exact repaired polynomial for $d_5(n)$ ($n \ge 1$):
$\frac{2}{315}X^8 - \frac{16}{315}X^7 + \frac{14}{45}X^6 - \frac{61}{45}X^5
+ \frac{1387}{360}X^4 - \frac{1303}{180}X^3 + \frac{7417}{840}X^2 - \frac{2669}{420}X + 2$. -/
noncomputable def divPoly5 : ℚ[X] :=
  C (2 / 315) * X ^ 8 - C (16 / 315) * X ^ 7 + C (14 / 45) * X ^ 6 -
    C (61 / 45) * X ^ 5 + C (1387 / 360) * X ^ 4 - C (1303 / 180) * X ^ 3 +
    C (7417 / 840) * X ^ 2 - C (2669 / 420) * X + C 2

/-- Definitional unfolding of `divPoly5`. -/
lemma divPoly5_def :
    divPoly5 =
      C (2 / 315) * X ^ 8 - C (16 / 315) * X ^ 7 + C (14 / 45) * X ^ 6 -
        C (61 / 45) * X ^ 5 + C (1387 / 360) * X ^ 4 - C (1303 / 180) * X ^ 3 +
        C (7417 / 840) * X ^ 2 - C (2669 / 420) * X + C 2 := by rfl

/-- Evaluation of `divPoly5`. -/
@[simp] lemma eval_divPoly5 (x : ℚ) :
    divPoly5.eval x =
      (2 / 315) * x ^ 8 - (16 / 315) * x ^ 7 + (14 / 45) * x ^ 6 -
        (61 / 45) * x ^ 5 + (1387 / 360) * x ^ 4 - (1303 / 180) * x ^ 3 +
        (7417 / 840) * x ^ 2 - (2669 / 420) * x + 2 := by
  simp [divPoly5_def]

/-- Degree-$7$ polynomial with zero constant term
$\frac{25}{1008}X^7 - \frac{37}{180}X^6 + \frac{71}{72}X^5 - \frac{107}{36}X^4 + \frac{751}{144}X^3
- \frac{217}{45}X^2 + \frac{149}{84}X$ interpolating $(0, 0)$ and $(n, s_5(n))$ for
$1 \le n \le 7$. -/
noncomputable def paperSepPoly5 : ℚ[X] :=
  C (25 / 1008) * X ^ 7 - C (37 / 180) * X ^ 6 + C (71 / 72) * X ^ 5 -
    C (107 / 36) * X ^ 4 + C (751 / 144) * X ^ 3 - C (217 / 45) * X ^ 2 +
    C (149 / 84) * X

/-- Definitional unfolding of `paperSepPoly5`. -/
lemma paperSepPoly5_def :
    paperSepPoly5 =
      C (25 / 1008) * X ^ 7 - C (37 / 180) * X ^ 6 + C (71 / 72) * X ^ 5 -
        C (107 / 36) * X ^ 4 + C (751 / 144) * X ^ 3 - C (217 / 45) * X ^ 2 +
        C (149 / 84) * X := by rfl

/-- Evaluation of `paperSepPoly5`. -/
@[simp] lemma eval_paperSepPoly5 (x : ℚ) :
    paperSepPoly5.eval x =
      (25 / 1008) * x ^ 7 - (37 / 180) * x ^ 6 + (71 / 72) * x ^ 5 -
        (107 / 36) * x ^ 4 + (751 / 144) * x ^ 3 - (217 / 45) * x ^ 2 +
        (149 / 84) * x := by
  simp [paperSepPoly5_def]

/-- Shifted degree-$8$ polynomial
$\frac{2}{315}X^8 + \frac{2}{15}X^6 - \frac{1}{5}X^5 + \frac{49}{120}X^4 - \frac{7}{12}X^3
+ \frac{1139}{2520}X^2 - \frac{13}{60}X$ evaluating to $d_5(n + 1)$ for $n \ge 1$. -/
noncomputable def paperDivPoly5 : ℚ[X] :=
  C (2 / 315) * X ^ 8 + C (2 / 15) * X ^ 6 - C (1 / 5) * X ^ 5 +
    C (49 / 120) * X ^ 4 - C (7 / 12) * X ^ 3 + C (1139 / 2520) * X ^ 2 -
    C (13 / 60) * X

/-- Definitional unfolding of `paperDivPoly5`. -/
lemma paperDivPoly5_def :
    paperDivPoly5 =
      C (2 / 315) * X ^ 8 + C (2 / 15) * X ^ 6 - C (1 / 5) * X ^ 5 +
        C (49 / 120) * X ^ 4 - C (7 / 12) * X ^ 3 + C (1139 / 2520) * X ^ 2 -
        C (13 / 60) * X := by rfl

/-- Evaluation of `paperDivPoly5`. -/
@[simp] lemma eval_paperDivPoly5 (x : ℚ) :
    paperDivPoly5.eval x =
      (2 / 315) * x ^ 8 + (2 / 15) * x ^ 6 - (1 / 5) * x ^ 5 +
        (49 / 120) * x ^ 4 - (7 / 12) * x ^ 3 + (1139 / 2520) * x ^ 2 -
        (13 / 60) * x := by
  simp [paperDivPoly5_def]

end PolynomialDefs

section ClosedFormProofs

private lemma cast_sepDivisionCount_two {n : ℕ} (hn : 1 ≤ n) :
    (sepDivisionCount 2 n : ℚ) = 2 * (n : ℚ) - 1 := by
  rw [sepDivisionCount_two hn, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

private lemma cast_divisionCount_two {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 2 n : ℚ) = 2 * (n : ℚ) ^ 2 - (n : ℚ) := by
  have hle : n ≤ 2 * n ^ 2 := by nlinarith
  rw [divisionCount_two hn, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Closed-form formula for $s_3(n)$: for all $n \ge 1$,
$s_3(n) = \frac{4}{3}n^3 - 3n^2 + \frac{8}{3}n - 1$. -/
theorem sepDivisionCount_three {n : ℕ} (hn : 1 ≤ n) :
    (sepDivisionCount 3 n : ℚ) =
      (4 / 3) * (n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + (8 / 3) * (n : ℚ) - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sepDivisionCount_eq_zero_of_gt (by omega)]
    norm_num
  | succ m hm ih =>
    rw [sepDivisionCount_succ hm (by omega)]
    push_cast
    rw [divisionCount_one hm, cast_divisionCount_two hm, ih]
    push_cast
    ring

/-- Polynomial evaluation form of `sepDivisionCount_three`. -/
theorem sepDivisionCount_three_eq_eval {n : ℕ} (hn : 1 ≤ n) :
    (sepDivisionCount 3 n : ℚ) = sepPoly3.eval (n : ℚ) := by
  rw [sepDivisionCount_three hn, eval_sepPoly3]

/-- Closed-form formula for $d_3(n)$: for all $n \ge 1$,
$d_3(n) = \frac{2}{3}n^4 - \frac{4}{3}n^3 + \frac{11}{6}n^2 - \frac{13}{6}n + 1$. -/
theorem divisionCount_three {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 3 n : ℚ) =
      (2 / 3) * (n : ℚ) ^ 4 - (4 / 3) * (n : ℚ) ^ 3 + (11 / 6) * (n : ℚ) ^ 2 -
        (13 / 6) * (n : ℚ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [divisionCount_eq_zero_of_gt (by omega)]
    norm_num
  | succ m hm ih =>
    rw [divisionCount_succ hm (by omega)]
    push_cast
    rw [divisionCount_one hm, cast_divisionCount_two hm, ih, sepDivisionCount_three hm]
    push_cast
    ring

/-- Polynomial evaluation form of `divisionCount_three`. -/
theorem divisionCount_three_eq_eval {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 3 n : ℚ) = divPoly3.eval (n : ℚ) := by
  rw [divisionCount_three hn, eval_divPoly3]

/-- Closed-form formula for $s_4(n)$: for all $n \ge 1$,
$s_4(n) = \frac{4}{15}n^5 - \frac{4}{3}n^4 + \frac{11}{3}n^3 - \frac{37}{6}n^2
+ \frac{167}{30}n - 2$. -/
theorem sepDivisionCount_four {n : ℕ} (hn : 1 ≤ n) :
    (sepDivisionCount 4 n : ℚ) =
      (4 / 15) * (n : ℚ) ^ 5 - (4 / 3) * (n : ℚ) ^ 4 + (11 / 3) * (n : ℚ) ^ 3 -
        (37 / 6) * (n : ℚ) ^ 2 + (167 / 30) * (n : ℚ) - 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sepDivisionCount_eq_zero_of_gt (by omega)]
    norm_num
  | succ m hm ih =>
    rw [sepDivisionCount_succ hm (by omega)]
    push_cast
    rw [cast_divisionCount_two hm, divisionCount_three hm, ih]
    ring

/-- Polynomial evaluation form of `sepDivisionCount_four`. -/
theorem sepDivisionCount_four_eq_eval {n : ℕ} (hn : 1 ≤ n) :
    (sepDivisionCount 4 n : ℚ) = sepPoly4.eval (n : ℚ) := by
  rw [sepDivisionCount_four hn, eval_sepPoly4]

/-- Closed-form formula for $d_4(n)$: for all $n \ge 1$,
$d_4(n) = \frac{4}{45}n^6 - \frac{2}{5}n^5 + \frac{25}{18}n^4 - \frac{7}{2}n^3
+ \frac{226}{45}n^2 - \frac{18}{5}n + 1$. -/
theorem divisionCount_four {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 4 n : ℚ) =
      (4 / 45) * (n : ℚ) ^ 6 - (2 / 5) * (n : ℚ) ^ 5 + (25 / 18) * (n : ℚ) ^ 4 -
        (7 / 2) * (n : ℚ) ^ 3 + (226 / 45) * (n : ℚ) ^ 2 - (18 / 5) * (n : ℚ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [divisionCount_eq_zero_of_gt (by omega)]
    norm_num
  | succ m hm ih =>
    rw [divisionCount_succ hm (by omega)]
    push_cast
    rw [cast_divisionCount_two hm, divisionCount_three hm, ih, sepDivisionCount_four hm]
    ring

/-- Polynomial evaluation form of `divisionCount_four`. -/
theorem divisionCount_four_eq_eval {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 4 n : ℚ) = divPoly4.eval (n : ℚ) := by
  rw [divisionCount_four hn, eval_divPoly4]

/-- Repaired closed-form formula for $s_5(n)$: for all $n \ge 1$,
$s_5(n) = \frac{8}{315}n^7 - \frac{2}{9}n^6 + \frac{53}{45}n^5 - \frac{149}{36}n^4
+ \frac{416}{45}n^3 - \frac{455}{36}n^2 + \frac{1003}{105}n - 3$. -/
theorem sepDivisionCount_five {n : ℕ} (hn : 1 ≤ n) :
    (sepDivisionCount 5 n : ℚ) =
      (8 / 315) * (n : ℚ) ^ 7 - (2 / 9) * (n : ℚ) ^ 6 + (53 / 45) * (n : ℚ) ^ 5 -
        (149 / 36) * (n : ℚ) ^ 4 + (416 / 45) * (n : ℚ) ^ 3 - (455 / 36) * (n : ℚ) ^ 2 +
        (1003 / 105) * (n : ℚ) - 3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sepDivisionCount_eq_zero_of_gt (by omega)]
    norm_num
  | succ m hm ih =>
    rw [sepDivisionCount_succ hm (by omega)]
    push_cast
    rw [divisionCount_three hm, divisionCount_four hm, ih]
    ring

/-- Polynomial evaluation form of `sepDivisionCount_five`. -/
theorem sepDivisionCount_five_eq_eval {n : ℕ} (hn : 1 ≤ n) :
    (sepDivisionCount 5 n : ℚ) = sepPoly5.eval (n : ℚ) := by
  rw [sepDivisionCount_five hn, eval_sepPoly5]

/-- Repaired closed-form formula for $d_5(n)$: for all $n \ge 1$,
$d_5(n) = \frac{2}{315}n^8 - \frac{16}{315}n^7 + \frac{14}{45}n^6 - \frac{61}{45}n^5
+ \frac{1387}{360}n^4 - \frac{1303}{180}n^3 + \frac{7417}{840}n^2 - \frac{2669}{420}n + 2$. -/
theorem divisionCount_five {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 5 n : ℚ) =
      (2 / 315) * (n : ℚ) ^ 8 - (16 / 315) * (n : ℚ) ^ 7 + (14 / 45) * (n : ℚ) ^ 6 -
        (61 / 45) * (n : ℚ) ^ 5 + (1387 / 360) * (n : ℚ) ^ 4 - (1303 / 180) * (n : ℚ) ^ 3 +
        (7417 / 840) * (n : ℚ) ^ 2 - (2669 / 420) * (n : ℚ) + 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [divisionCount_eq_zero_of_gt (by omega)]
    norm_num
  | succ m hm ih =>
    rw [divisionCount_succ hm (by omega)]
    push_cast
    rw [divisionCount_three hm, divisionCount_four hm, ih, sepDivisionCount_five hm]
    ring

/-- Polynomial evaluation form of `divisionCount_five`. -/
theorem divisionCount_five_eq_eval {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 5 n : ℚ) = divPoly5.eval (n : ℚ) := by
  rw [divisionCount_five hn, eval_divPoly5]

end ClosedFormProofs

section ExamplesAndErrata

/-- Inductive step identity $d_2(n + 1) = 2(n + 1)^2 - (n + 1)$ for $n \ge 1$. -/
theorem example_two_step {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 2 (n + 1) : ℚ) = 2 * ((n : ℚ) + 1) ^ 2 - ((n : ℚ) + 1) := by
  rw [divisionCount_succ hn (by omega)]
  push_cast
  rw [divisionCount_zero hn, divisionCount_one hn, cast_divisionCount_two hn,
    cast_sepDivisionCount_two hn]
  push_cast
  ring

/-- Expanded form $s_3(n + 1) = \frac{4}{3}n^3 + n^2 + \frac{2}{3}n$ for $n \ge 1$. -/
theorem example_three_step_sep {n : ℕ} (hn : 1 ≤ n) :
    (sepDivisionCount 3 (n + 1) : ℚ) =
      (4 / 3) * (n : ℚ) ^ 3 + (n : ℚ) ^ 2 + (2 / 3) * (n : ℚ) := by
  rw [sepDivisionCount_three (by omega : 1 ≤ n + 1)]
  push_cast
  ring

/-- Expanded form $d_3(n + 1) = \frac{2}{3}n^4 + \frac{4}{3}n^3 + \frac{11}{6}n^2 + \frac{1}{6}n$
for $n \ge 1$. -/
theorem example_three_step_div {n : ℕ} (hn : 1 ≤ n) :
    (divisionCount 3 (n + 1) : ℚ) =
      (2 / 3) * (n : ℚ) ^ 4 + (4 / 3) * (n : ℚ) ^ 3 + (11 / 6) * (n : ℚ) ^ 2 +
        (1 / 6) * (n : ℚ) := by
  rw [divisionCount_three (by omega : 1 ≤ n + 1)]
  push_cast
  ring

/-- `paperSepPoly5` has zero constant term (`paperSepPoly5.eval 0 = 0`). -/
theorem paperSepPoly5_eval_zero : paperSepPoly5.eval 0 = 0 := by
  norm_num [eval_paperSepPoly5]

/-- `paperSepPoly5` agrees with $s_5(n)$ for every $1 \le n \le 7$. -/
theorem paperSepPoly5_eq_sepDivisionCount_of_le_seven {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    paperSepPoly5.eval (n : ℚ) = (sepDivisionCount 5 n : ℚ) := by
  rw [sepDivisionCount_five hn1, eval_paperSepPoly5]
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- At $n = 8$, $s_5(8) = 20645$, whereas `paperSepPoly5` evaluates to $20642$. -/
theorem paperSepPoly5_ne_sepDivisionCount_eight :
    sepDivisionCount 5 8 = 20645 ∧
      paperSepPoly5.eval 8 = 20642 ∧
      paperSepPoly5.eval 8 ≠ (sepDivisionCount 5 8 : ℚ) := by
  have htrue : (sepDivisionCount 5 8 : ℚ) = 20645 := by
    rw [sepDivisionCount_five (by omega : 1 ≤ 8)]
    norm_num
  have hnat : sepDivisionCount 5 8 = 20645 := by exact_mod_cast htrue
  have hpap : paperSepPoly5.eval 8 = 20642 := by norm_num [eval_paperSepPoly5]
  exact ⟨hnat, hpap, by rw [hpap, htrue]; norm_num⟩

/-- At $n = 2$, $d_5(2) = 0$ (a $2 \times 2$ board has only $4$ squares), whereas `paperDivPoly5`
evaluates to $7$. -/
theorem paperDivPoly5_ne_divisionCount_two :
    divisionCount 5 2 = 0 ∧
      paperDivPoly5.eval 2 = 7 ∧
      paperDivPoly5.eval 2 ≠ (divisionCount 5 2 : ℚ) := by
  have htrue : divisionCount 5 2 = 0 := divisionCount_eq_zero_of_gt (by omega)
  have hpap : paperDivPoly5.eval 2 = 7 := by norm_num [eval_paperDivPoly5]
  exact ⟨htrue, hpap, by rw [hpap, htrue]; norm_num⟩

/-- For every $n \ge 1$, `paperDivPoly5` evaluates to the shifted count $d_5(n + 1)$. -/
theorem paperDivPoly5_eq_divisionCount_succ {n : ℕ} (hn : 1 ≤ n) :
    paperDivPoly5.eval (n : ℚ) = (divisionCount 5 (n + 1) : ℚ) := by
  rw [divisionCount_five (by omega : 1 ≤ n + 1), eval_paperDivPoly5]
  push_cast
  ring

end ExamplesAndErrata

end Papers.arxiv_2106_14755

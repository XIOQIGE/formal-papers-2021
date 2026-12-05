module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. P. Glasby and G. R. Paseman, "On the maximum of the weighted binomial sum
2^{-r} \sum_{i=0}^r \binom{m}{i}", arXiv:2109.11396, https://arxiv.org/abs/2109.11396
(published in The Electronic Journal of Combinatorics, 2022-04-01,
https://doi.org/10.37236/10751). Original paper copyright (c) 2021-2022 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.BigOperators

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Auxiliary Polynomial Recurrences and Coefficient Sign Bounds

This file formalizes the integer polynomials $B_i(r) = \prod_{\ell=1}^i (r - \ell)$ and
$A_i(r)$ defined by $A_2(r) = r^2 - 15r - 10$ and
$A_i(r) = (2r + i) A_{i-1}(r) - B_i(r)$ for $i \ge 3$, together with their coefficient
recurrences, the sign-bound lemma showing all non-leading coefficients of $A_i(r)$ are negative,
and the resulting polynomial evaluation bounds used in the decreasing-tail analysis.

## Main declarations

- `Papers.arxiv_2109_11396.polyB`: the monic polynomial
  $B_i(X) = \prod_{\ell=1}^i (X - \ell) \in \mathbb{Z}[X]$.
- `Papers.arxiv_2109_11396.polyA`: the monic polynomial $A_i(X) \in \mathbb{Z}[X]$ satisfying
  $A_2(X) = X^2 - 15 X - 10$ and
  $A_{i+1}(X) = (2 X + (i + 1)) A_i(X) - B_{i+1}(X)$ for $i \ge 2$.
- `Papers.arxiv_2109_11396.polyB_coeff_pred`,
  `Papers.arxiv_2109_11396.polyA_coeff_pred`: exact formulas
  $b_{i,i-1} = -\binom{i+1}{2}$ and $a_{i,i-1} = -\binom{i+4}{2}$ for $i \ge 2$.
- `Papers.arxiv_2109_11396.polyA_coeff_le_of_even`,
  `Papers.arxiv_2109_11396.polyA_coeff_le_of_odd`: comparison inequalities
  $a_{i,k} \le -2 b_{i,k} < 0$ for even $i - k$ and $a_{i,k} \le b_{i,k} < 0$ for odd $i - k$.
- `Papers.arxiv_2109_11396.polyA_coeff_neg`: negativity $a_{i,k} < 0$ for $0 \le k < i$.
- `Papers.arxiv_2109_11396.polyA_eval_lt`,
  `Papers.arxiv_2109_11396.polyA_eval_neg`: evaluation bounds for $A_i(r)$ on
  $0 \le r \le \binom{i+4}{2}$.

## Source correspondence

Formalizes Section 4 auxiliary polynomials and Lemma 9 of S. P. Glasby and G. R. Paseman,
arXiv:2109.11396v2 (2022-04-01 EJC source):
- Eq. (6): `polyA`, `polyA_two`, `polyA_succ`.
- (Ra): `polyA_coeff_two_zero`, `polyA_coeff_two_one`,
  `polyA_coeff_succ_zero`, `polyA_coeff_succ_succ`.
- (Rb): `polyB_coeff_two_zero`, `polyB_coeff_two_one`,
  `polyB_coeff_succ_zero`, `polyB_coeff_succ_succ`.
- Alternating signs of $b_{i,k}$: `polyB_coeff_pos_of_even`, `polyB_coeff_neg_of_odd`.
- Lemma 9(a): `polyB_coeff_pred`, `polyA_coeff_pred`.
- Lemma 9(b): `polyA_coeff_le_of_even`, `polyA_coeff_le_of_odd`.
- Lemma 9(c): `polyA_coeff_neg`.
- Evaluation bounds used in the proof of Lemma 10: `polyB_eval_nat_pos`,
  `polyA_eval_lt`, `polyA_eval_neg`.

## Formalization notes

In the proof of Lemma 9(b) of `main.tex` (line 731), the case $k = i - 1$ is printed as
"$a_{i-1,i} = -\binom{i+4}{2} < -\binom{i+2}{2} = b_{i,i-1} < 0$"; the intended indices and
binomial coefficient are $a_{i,i-1} = -\binom{i+4}{2} < -\binom{i+1}{2} = b_{i,i-1} < 0$, which
holds for all $i \ge 2$ and is verified in `polyA_coeff_le_of_odd`.
-/

public section

namespace Papers.arxiv_2109_11396

open Polynomial

/-! ### The polynomial $B_i(r) = \prod_{\ell=1}^i (r - \ell)$ -/

/-- The monic integer polynomial $B_i(X) = \prod_{\ell=1}^i (X - \ell) \in \mathbb{Z}[X]$. -/
noncomputable def polyB (i : ℕ) : Polynomial ℤ :=
  ∏ l ∈ Finset.Icc 1 i, (X - C (l : ℤ))

/-- Definitional unfolding lemma for `polyB`. -/
theorem polyB_def (i : ℕ) :
    polyB i = ∏ l ∈ Finset.Icc 1 i, (X - C (l : ℤ)) := by
  rfl

@[simp, grind =]
theorem polyB_zero : polyB 0 = 1 := by
  simp [polyB]

/-- Multiplicative recurrence $B_{i+1}(X) = (X - (i + 1)) B_i(X)$. -/
theorem polyB_succ (i : ℕ) :
    polyB (i + 1) = (X - C ((i + 1 : ℕ) : ℤ)) * polyB i := by
  have hins : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [polyB, polyB, hins, Finset.prod_insert (by simp)]

/-- Explicit form $B_2(X) = X^2 - 3X + 2$. -/
theorem polyB_two : polyB 2 = X ^ 2 - 3 * X + 2 := by
  rw [polyB_succ 1, polyB_succ 0, polyB_zero]
  change (X - C (2 : ℤ)) * ((X - C (1 : ℤ)) * 1) = X ^ 2 - 3 * X + 2
  rw [map_ofNat, map_one]
  ring

/-- Every polynomial $B_i(X)$ is monic. -/
theorem polyB_monic (i : ℕ) : (polyB i).Monic := by
  induction i with
  | zero =>
    rw [polyB_zero]
    exact monic_one
  | succ i ih =>
    rw [polyB_succ]
    exact (monic_X_sub_C ((i + 1 : ℕ) : ℤ)).mul ih

/-- The polynomial $B_i(X)$ has degree $i$. -/
@[simp, grind =]
theorem polyB_natDegree (i : ℕ) : (polyB i).natDegree = i := by
  induction i with
  | zero => simp [polyB_zero]
  | succ i ih =>
    rw [polyB_succ, (monic_X_sub_C ((i + 1 : ℕ) : ℤ)).natDegree_mul (polyB_monic i),
      natDegree_X_sub_C, ih]
    omega

/-- The leading coefficient of $B_i(X)$ is $1$. -/
@[simp, grind =]
theorem polyB_coeff_self (i : ℕ) : (polyB i).coeff i = 1 := by
  have h := (polyB_monic i).leadingCoeff
  rw [leadingCoeff, polyB_natDegree] at h
  exact h

/-- Coefficients of $B_i(X)$ above degree $i$ vanish. -/
theorem polyB_coeff_of_gt {i k : ℕ} (hk : i < k) : (polyB i).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [polyB_natDegree]; exact hk)

/-- Evaluation of $B_i$ at an integer $x$: $B_i(x) = \prod_{\ell=1}^i (x - \ell)$. -/
theorem polyB_eval (i : ℕ) (x : ℤ) :
    (polyB i).eval x = ∏ l ∈ Finset.Icc 1 i, (x - (l : ℤ)) := by
  rw [polyB, eval_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp

/-- Evaluation of $B_2$ at an integer $x$: $B_2(x) = x^2 - 3 x + 2$. -/
theorem polyB_eval_two (x : ℤ) : (polyB 2).eval x = x ^ 2 - 3 * x + 2 := by
  rw [polyB_two]
  simp [eval_pow, eval_ofNat]

/-- Evaluation recurrence for $B_{i+1}$: $B_{i+1}(x) = (x - (i + 1)) B_i(x)$. -/
theorem polyB_eval_succ (i : ℕ) (x : ℤ) :
    (polyB (i + 1)).eval x = (x - ((i + 1 : ℕ) : ℤ)) * (polyB i).eval x := by
  rw [polyB_succ, eval_mul, eval_sub, eval_X, eval_C]

/-- Positivity of $B_i(x)$ for every integer $x \ge i + 1$. -/
theorem polyB_eval_pos {i : ℕ} {x : ℤ} (hx : (i : ℤ) + 1 ≤ x) :
    0 < (polyB i).eval x := by
  rw [polyB_eval]
  refine Finset.prod_pos fun l hl ↦ ?_
  have hli : l ≤ i := (Finset.mem_Icc.mp hl).2
  have hli' : (l : ℤ) ≤ i := Int.ofNat_le.mpr hli
  linarith

/-- Positivity of $B_i(r)$ for every natural number $r \ge i + 1$. -/
theorem polyB_eval_nat_pos {i r : ℕ} (hr : i + 1 ≤ r) :
    0 < (polyB i).eval (r : ℤ) :=
  polyB_eval_pos (by exact_mod_cast hr)

/-- Constant term of $B_2(X)$: $b_{2,0} = 2$. -/
theorem polyB_coeff_two_zero : (polyB 2).coeff 0 = 2 := by
  rw [polyB_two]
  simp [coeff_X_pow]

/-- Linear coefficient of $B_2(X)$: $b_{2,1} = -3$. -/
theorem polyB_coeff_two_one : (polyB 2).coeff 1 = -3 := by
  rw [polyB_two]
  simp [coeff_X_pow]

/-- Recurrence for the constant term of $B_{i+1}(X)$: $b_{i+1,0} = -(i + 1) b_{i,0}$. -/
theorem polyB_coeff_succ_zero (i : ℕ) :
    (polyB (i + 1)).coeff 0 = -((i + 1 : ℕ) : ℤ) * (polyB i).coeff 0 := by
  rw [polyB_succ, sub_mul, coeff_sub, mul_coeff_zero, coeff_X_zero, zero_mul, zero_sub,
    coeff_C_mul]
  ring

/-- Coefficient recurrence for $B_{i+1}(X)$: $b_{i+1,k+1} = -(i + 1) b_{i,k+1} + b_{i,k}$. -/
theorem polyB_coeff_succ_succ (i k : ℕ) :
    (polyB (i + 1)).coeff (k + 1) =
      -((i + 1 : ℕ) : ℤ) * (polyB i).coeff (k + 1) + (polyB i).coeff k := by
  rw [polyB_succ, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  ring

private theorem polyB_coeff_sign (i : ℕ) :
    ∀ k ≤ i, (Even (i - k) → 0 < (polyB i).coeff k) ∧
      (Odd (i - k) → (polyB i).coeff k < 0) := by
  induction i with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    constructor
    · intro _
      simp
    · intro hodd
      exact absurd hodd (by simp)
  | succ i ih =>
    intro k hk
    cases k with
    | zero =>
      rw [polyB_coeff_succ_zero]
      have hpos : (0 : ℤ) < ((i + 1 : ℕ) : ℤ) := by positivity
      constructor
      · intro heven
        have hodd : Odd i := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (by simpa using heven))
        have hneg : (polyB i).coeff 0 < 0 := (ih 0 (Nat.zero_le i)).2 (by simpa using hodd)
        nlinarith
      · intro hodd
        have heven : Even i := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (by simpa using hodd))
        have hposB : 0 < (polyB i).coeff 0 := (ih 0 (Nat.zero_le i)).1 (by simpa using heven)
        nlinarith
    | succ k =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hki : k = i := Nat.succ.inj heq
        subst hki
        constructor
        · intro _
          simp
        · intro hodd
          exact absurd hodd (by simp)
      · have hki : k + 1 ≤ i := Nat.lt_succ_iff.mp hlt
        have hki0 : k ≤ i := Nat.le_of_succ_le hki
        have hpos : (0 : ℤ) < ((i + 1 : ℕ) : ℤ) := by positivity
        rw [polyB_coeff_succ_succ]
        have hsub1 : i + 1 - (k + 1) = i - k := Nat.succ_sub_succ i k
        have hsub2 : i - k = (i - (k + 1)) + 1 := by omega
        constructor
        · intro heven
          rw [hsub1] at heven
          have hodd2 : Odd (i - (k + 1)) := by
            rw [hsub2] at heven
            exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
          have h1 : (polyB i).coeff (k + 1) < 0 := (ih (k + 1) hki).2 hodd2
          have h2 : 0 < (polyB i).coeff k := (ih k hki0).1 heven
          nlinarith
        · intro hodd
          rw [hsub1] at hodd
          have heven2 : Even (i - (k + 1)) := by
            rw [hsub2] at hodd
            exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
          have h1 : 0 < (polyB i).coeff (k + 1) := (ih (k + 1) hki).1 heven2
          have h2 : (polyB i).coeff k < 0 := (ih k hki0).2 hodd
          nlinarith

/-- For $0 \le k \le i$ with $i - k$ even, the coefficient $b_{i,k}$ of $B_i(X)$ is positive. -/
theorem polyB_coeff_pos_of_even {i k : ℕ} (hk : k ≤ i) (heven : Even (i - k)) :
    0 < (polyB i).coeff k :=
  (polyB_coeff_sign i k hk).1 heven

/-- For $0 \le k \le i$ with $i - k$ odd, the coefficient $b_{i,k}$ of $B_i(X)$ is negative. -/
theorem polyB_coeff_neg_of_odd {i k : ℕ} (hk : k ≤ i) (hodd : Odd (i - k)) :
    (polyB i).coeff k < 0 :=
  (polyB_coeff_sign i k hk).2 hodd

/-! ### The polynomial $A_i(r)$ -/

/-- Auxiliary integer polynomials $A_i(X) \in \mathbb{Z}[X]$ defined for $i \ge 2$ by
$A_2(X) = X^2 - 15 X - 10$ and $A_{i+1}(X) = (2 X + (i + 1)) A_i(X) - B_{i+1}(X)$.
Values for $i < 2$ are set to `0` by convention. -/
noncomputable def polyA : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 0
  | 2 => X ^ 2 - 15 * X - 10
  | n + 3 => (2 * X + C ((n + 3 : ℕ) : ℤ)) * polyA (n + 2) - polyB (n + 3)

/-- Explicit formula $A_2(X) = X^2 - 15 X - 10$. -/
@[simp, grind =]
theorem polyA_two : polyA 2 = X ^ 2 - 15 * X - 10 := by
  rfl

/-- Polynomial recurrence $A_{i+1}(X) = (2 X + (i + 1)) A_i(X) - B_{i+1}(X)$ for $i \ge 2$. -/
theorem polyA_succ {i : ℕ} (hi : 2 ≤ i) :
    polyA (i + 1) = (2 * X + C ((i + 1 : ℕ) : ℤ)) * polyA i - polyB (i + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

/-- Constant term of $A_2(X)$: $a_{2,0} = -10$. -/
theorem polyA_coeff_two_zero : (polyA 2).coeff 0 = -10 := by
  rw [polyA_two]
  simp [coeff_X_pow]

/-- Linear coefficient of $A_2(X)$: $a_{2,1} = -15$. -/
theorem polyA_coeff_two_one : (polyA 2).coeff 1 = -15 := by
  rw [polyA_two]
  simp [coeff_X_pow]

/-- Recurrence for the constant term of $A_{i+1}(X)$ for $i \ge 2$:
$a_{i+1,0} = (i + 1) a_{i,0} - b_{i+1,0}$. -/
theorem polyA_coeff_succ_zero {i : ℕ} (hi : 2 ≤ i) :
    (polyA (i + 1)).coeff 0 =
      ((i + 1 : ℕ) : ℤ) * (polyA i).coeff 0 - (polyB (i + 1)).coeff 0 := by
  rw [polyA_succ hi, add_mul, coeff_sub, coeff_add, mul_assoc,
    show (2 : Polynomial ℤ) = C 2 from rfl, coeff_C_mul, mul_coeff_zero, coeff_X_zero, zero_mul,
    mul_zero, zero_add, coeff_C_mul]

/-- Coefficient recurrence for $A_{i+1}(X)$ for $i \ge 2$:
$a_{i+1,k+1} = (i + 1) a_{i,k+1} + 2 a_{i,k} - b_{i+1,k+1}$. -/
theorem polyA_coeff_succ_succ {i : ℕ} (hi : 2 ≤ i) (k : ℕ) :
    (polyA (i + 1)).coeff (k + 1) =
      ((i + 1 : ℕ) : ℤ) * (polyA i).coeff (k + 1) + 2 * (polyA i).coeff k -
        (polyB (i + 1)).coeff (k + 1) := by
  rw [polyA_succ hi, add_mul, coeff_sub, coeff_add, mul_assoc,
    show (2 : Polynomial ℤ) = C 2 from rfl, coeff_C_mul, coeff_X_mul, coeff_C_mul]
  ring

private theorem polyA_coeff_self_and_gt {i : ℕ} (hi : 2 ≤ i) :
    (polyA i).coeff i = 1 ∧ ∀ k, i < k → (polyA i).coeff k = 0 := by
  induction i, hi using Nat.le_induction with
  | base =>
    constructor
    · rw [polyA_two, coeff_sub, coeff_sub, coeff_X_pow,
        show (15 : Polynomial ℤ) = C 15 from rfl, coeff_C_mul, coeff_X,
        show (10 : Polynomial ℤ) = C 10 from rfl, coeff_C]
      norm_num
    · intro k hk
      rw [polyA_two, coeff_sub, coeff_sub, coeff_X_pow,
        show (15 : Polynomial ℤ) = C 15 from rfl, coeff_C_mul, coeff_X,
        show (10 : Polynomial ℤ) = C 10 from rfl, coeff_C]
      have h1 : k ≠ 2 := by omega
      have h2 : 1 ≠ k := by omega
      have h3 : k ≠ 0 := by omega
      simp [h1, h2, h3]
  | succ i hi ih =>
    constructor
    · rw [polyA_coeff_succ_succ hi i, ih.2 (i + 1) (Nat.lt_succ_self i), ih.1,
        polyB_coeff_self (i + 1)]
      ring
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
        have hk1 : i < k + 1 := by omega
        have hk0 : i < k := by omega
        rw [polyA_coeff_succ_succ hi k, ih.2 (k + 1) hk1, ih.2 k hk0,
          polyB_coeff_of_gt hk]
        ring

/-- For $i \ge 2$, the degree-$i$ coefficient of $A_i(X)$ is $1$. -/
theorem polyA_coeff_self {i : ℕ} (hi : 2 ≤ i) : (polyA i).coeff i = 1 :=
  (polyA_coeff_self_and_gt hi).1

/-- For $i \ge 2$, all coefficients of $A_i(X)$ of degree strictly greater than $i$ vanish. -/
theorem polyA_coeff_of_gt {i k : ℕ} (hi : 2 ≤ i) (hk : i < k) : (polyA i).coeff k = 0 :=
  (polyA_coeff_self_and_gt hi).2 k hk

/-- For $i \ge 2$, the polynomial $A_i(X)$ has degree $i$. -/
theorem polyA_natDegree {i : ℕ} (hi : 2 ≤ i) : (polyA i).natDegree = i := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact polyA_coeff_of_gt hi hk
  · exact le_natDegree_of_ne_zero (by rw [polyA_coeff_self hi]; norm_num)

/-- For $i \ge 2$, the polynomial $A_i(X)$ is monic. -/
theorem polyA_monic {i : ℕ} (hi : 2 ≤ i) : (polyA i).Monic := by
  rw [Monic, leadingCoeff, polyA_natDegree hi, polyA_coeff_self hi]

/-! ### Coefficient formulas and sign bounds -/

/-- Exact formula for the subleading coefficient of $B_i(X)$:
for $i \ge 2$, $b_{i,i-1} = -\binom{i+1}{2}$. -/
theorem polyB_coeff_pred {i : ℕ} (hi : 2 ≤ i) :
    (polyB i).coeff (i - 1) = -((i + 1).choose 2 : ℤ) := by
  induction i, hi using Nat.le_induction with
  | base =>
    change (polyB 2).coeff 1 = -((3 : ℕ).choose 2 : ℤ)
    rw [polyB_coeff_two_one]
    decide
  | succ i hi ih =>
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    have hcoeff : (polyB (i + 1)).coeff i =
        -((i + 1 : ℕ) : ℤ) * (polyB i).coeff i + (polyB i).coeff (i - 1) := by
      have hi1 : (i - 1) + 1 = i := by omega
      have h := polyB_coeff_succ_succ i (i - 1)
      rwa [hi1] at h
    rw [hcoeff, polyB_coeff_self i, ih]
    have hchoose : (i + 2).choose 2 = (i + 1).choose 2 + (i + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    push_cast [hchoose]
    ring

/-- Exact formula for the subleading coefficient of $A_i(X)$:
for $i \ge 2$, $a_{i,i-1} = -\binom{i+4}{2}$. -/
theorem polyA_coeff_pred {i : ℕ} (hi : 2 ≤ i) :
    (polyA i).coeff (i - 1) = -((i + 4).choose 2 : ℤ) := by
  induction i, hi using Nat.le_induction with
  | base =>
    change (polyA 2).coeff 1 = -((6 : ℕ).choose 2 : ℤ)
    rw [polyA_coeff_two_one]
    decide
  | succ i hi ih =>
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    have hcoeff : (polyA (i + 1)).coeff i =
        ((i + 1 : ℕ) : ℤ) * (polyA i).coeff i + 2 * (polyA i).coeff (i - 1) -
          (polyB (i + 1)).coeff i := by
      have hi1 : (i - 1) + 1 = i := by omega
      have h := polyA_coeff_succ_succ hi (i - 1)
      rwa [hi1] at h
    have hB : (polyB (i + 1)).coeff i = -((i + 2).choose 2 : ℤ) := by
      simpa using polyB_coeff_pred (i := i + 1) (by omega)
    rw [hcoeff, polyA_coeff_self hi, ih, hB]
    have hmul : ∀ n : ℕ, 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      intro n
      have hnat : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      cases n with
      | zero => simp
      | succ m =>
        have hnat' : ((m + 1).choose 2 : ℤ) * 2 = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
          exact_mod_cast hnat
        push_cast at hnat' ⊢
        linarith
    have h1 := hmul (i + 4)
    have h2 := hmul (i + 2)
    have h3 := hmul (i + 5)
    push_cast at h1 h2 h3 ⊢
    linarith

private theorem polyA_coeff_bounds {i : ℕ} (hi : 2 ≤ i) :
    ∀ k < i, (Even (i - k) → (polyA i).coeff k ≤ -2 * (polyB i).coeff k ∧
        -2 * (polyB i).coeff k < 0) ∧
      (Odd (i - k) → (polyA i).coeff k ≤ (polyB i).coeff k ∧ (polyB i).coeff k < 0) := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro k hk
    match k with
    | 0 =>
      constructor
      · intro _
        rw [polyA_coeff_two_zero, polyB_coeff_two_zero]
        omega
      · intro hodd
        exact absurd hodd (by decide)
    | 1 =>
      constructor
      · intro heven
        exact absurd heven (by decide)
      · intro _
        rw [polyA_coeff_two_one, polyB_coeff_two_one]
        omega
    | k + 2 => omega
  | succ m hm ih =>
    intro k hk
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with hkm | hkm
    · rw [hkm]
      constructor
      · intro heven
        have hsub : m + 1 - m = 1 := by omega
        rw [hsub] at heven
        exact absurd heven (by decide)
      · intro _
        have hA : (polyA (m + 1)).coeff m = -((m + 5).choose 2 : ℤ) := by
          simpa using polyA_coeff_pred (i := m + 1) (by omega)
        have hB : (polyB (m + 1)).coeff m = -((m + 2).choose 2 : ℤ) := by
          simpa using polyB_coeff_pred (i := m + 1) (by omega)
        rw [hA, hB]
        have hle : (m + 2).choose 2 ≤ (m + 5).choose 2 :=
          Nat.choose_le_choose 2 (by omega)
        have hpos : 0 < (m + 2).choose 2 := Nat.choose_pos (by omega)
        constructor <;> omega
    · have hm_pos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
      cases k with
      | zero =>
        rw [polyA_coeff_succ_zero hm, polyB_coeff_succ_zero m]
        constructor
        · intro heven
          have hodd : Odd (m - 0) := by
            rw [Nat.sub_zero] at heven ⊢
            exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
          have ⟨hA0, hB0⟩ := (ih 0 (by omega)).2 hodd
          constructor <;> nlinarith
        · intro hodd
          have heven : Even (m - 0) := by
            rw [Nat.sub_zero] at hodd ⊢
            exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
          have ⟨hA0, hB0⟩ := (ih 0 (by omega)).1 heven
          constructor <;> nlinarith
      | succ k =>
        rw [polyA_coeff_succ_succ hm k, polyB_coeff_succ_succ m k]
        have hsub1 : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
        have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
        constructor
        · intro heven
          rw [hsub1] at heven
          have hodd2 : Odd (m - (k + 1)) := by
            rw [hsub2] at heven
            exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
          have ⟨hA1, hB1⟩ := (ih (k + 1) hkm).2 hodd2
          have ⟨hA0, hB0⟩ := (ih k (by omega)).1 heven
          constructor <;> nlinarith
        · intro hodd
          rw [hsub1] at hodd
          have heven2 : Even (m - (k + 1)) := by
            rw [hsub2] at hodd
            exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
          have ⟨hA1, hB1⟩ := (ih (k + 1) hkm).1 heven2
          have ⟨hA0, hB0⟩ := (ih k (by omega)).2 hodd
          constructor <;> nlinarith

/-- Comparison bound for even parity: for $i \ge 2$ and $0 \le k < i$ with $i - k$ even,
$a_{i,k} \le -2 b_{i,k} < 0$. -/
theorem polyA_coeff_le_of_even {i k : ℕ} (hi : 2 ≤ i) (hk : k < i) (heven : Even (i - k)) :
    (polyA i).coeff k ≤ -2 * (polyB i).coeff k ∧ -2 * (polyB i).coeff k < 0 :=
  (polyA_coeff_bounds hi k hk).1 heven

/-- Comparison bound for odd parity: for $i \ge 2$ and $0 \le k < i$ with $i - k$ odd,
$a_{i,k} \le b_{i,k} < 0$. -/
theorem polyA_coeff_le_of_odd {i k : ℕ} (hi : 2 ≤ i) (hk : k < i) (hodd : Odd (i - k)) :
    (polyA i).coeff k ≤ (polyB i).coeff k ∧ (polyB i).coeff k < 0 :=
  (polyA_coeff_bounds hi k hk).2 hodd

/-- All non-leading coefficients of $A_i(X)$ are strictly negative for $i \ge 2$. -/
theorem polyA_coeff_neg {i k : ℕ} (hi : 2 ≤ i) (hk : k < i) : (polyA i).coeff k < 0 := by
  rcases Nat.even_or_odd (i - k) with heven | hodd
  · have ⟨h1, h2⟩ := polyA_coeff_le_of_even hi hk heven
    linarith
  · have ⟨h1, h2⟩ := polyA_coeff_le_of_odd hi hk hodd
    linarith

/-! ### Evaluation bounds for $A_i(r)$ -/

/-- Evaluation of $A_2$ at an integer $x$: $A_2(x) = x^2 - 15 x - 10$. -/
theorem polyA_eval_two (x : ℤ) : (polyA 2).eval x = x ^ 2 - 15 * x - 10 := by
  rw [polyA_two]
  simp [eval_pow, eval_ofNat]

/-- Evaluation recurrence for $A_{i+1}$ for $i \ge 2$:
$A_{i+1}(x) = (2 x + (i + 1)) A_i(x) - B_{i+1}(x)$. -/
theorem polyA_eval_succ {i : ℕ} (hi : 2 ≤ i) (x : ℤ) :
    (polyA (i + 1)).eval x =
      (2 * x + ((i + 1 : ℕ) : ℤ)) * (polyA i).eval x - (polyB (i + 1)).eval x := by
  rw [polyA_succ hi, eval_sub, eval_mul, eval_add, eval_mul, eval_ofNat, eval_X, eval_C]

/-- Upper bound for $A_i(r)$ at any non-negative integer $r$:
for $i \ge 2$ and $r \ge 0$, $A_i(r) < r^i - \binom{i+4}{2} r^{i-1}$. -/
theorem polyA_eval_lt {i : ℕ} (hi : 2 ≤ i) {r : ℤ} (hr : 0 ≤ r) :
    (polyA i).eval r < r ^ i - ((i + 4).choose 2 : ℤ) * r ^ (i - 1) := by
  rw [eval_eq_sum_range, polyA_natDegree hi]
  have hsplit1 : ∑ k ∈ Finset.range (i + 1), (polyA i).coeff k * r ^ k =
      (∑ k ∈ Finset.range i, (polyA i).coeff k * r ^ k) + (polyA i).coeff i * r ^ i :=
    Finset.sum_range_succ (fun k ↦ (polyA i).coeff k * r ^ k) i
  have hi_eq : (i - 1) + 1 = i := by omega
  have hsplit2 : ∑ k ∈ Finset.range i, (polyA i).coeff k * r ^ k =
      (∑ k ∈ Finset.range (i - 1), (polyA i).coeff k * r ^ k) +
        (polyA i).coeff (i - 1) * r ^ (i - 1) := by
    have h := Finset.sum_range_succ (fun k ↦ (polyA i).coeff k * r ^ k) (i - 1)
    rwa [hi_eq] at h
  rw [hsplit1, hsplit2, polyA_coeff_self hi, polyA_coeff_pred hi]
  have hlow_lt : ∑ k ∈ Finset.range (i - 1), (polyA i).coeff k * r ^ k < 0 := by
    have h0mem : 0 ∈ Finset.range (i - 1) := Finset.mem_range.mpr (by omega)
    have h0neg : (polyA i).coeff 0 * r ^ 0 < 0 := by
      simpa using polyA_coeff_neg hi (by omega : 0 < i)
    have hle : ∀ k ∈ Finset.range (i - 1), (polyA i).coeff k * r ^ k ≤ 0 := by
      intro k hk
      have hki : k < i := by
        have := Finset.mem_range.mp hk
        omega
      have hneg : (polyA i).coeff k < 0 := polyA_coeff_neg hi hki
      have hpow : 0 ≤ r ^ k := pow_nonneg hr k
      nlinarith
    have hsum_neg :
        ∑ k ∈ Finset.range (i - 1), (polyA i).coeff k * r ^ k <
          ∑ _k ∈ Finset.range (i - 1), (0 : ℤ) :=
      Finset.sum_lt_sum hle ⟨0, h0mem, h0neg⟩
    simpa using hsum_neg
  linarith

/-- Negativity of $A_i(r)$ on the interval $0 \le r \le \binom{i+4}{2}$ for $i \ge 2$. -/
theorem polyA_eval_neg {i : ℕ} (hi : 2 ≤ i) {r : ℤ} (hr0 : 0 ≤ r)
    (hr : r ≤ ((i + 4).choose 2 : ℤ)) : (polyA i).eval r < 0 := by
  have hlt := polyA_eval_lt hi hr0
  have hpow_eq : r ^ i = r * r ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega]
    rw [pow_succ']
  have hpow_nonneg : 0 ≤ r ^ (i - 1) := pow_nonneg hr0 (i - 1)
  have hdiff : r ^ i - ((i + 4).choose 2 : ℤ) * r ^ (i - 1) ≤ 0 := by
    rw [hpow_eq, ← sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpow_nonneg
  linarith

/-- Negativity of $A_i(r)$ for natural numbers $r \le \binom{i+4}{2}$ with $i \ge 2$. -/
theorem polyA_eval_nat_neg {i r : ℕ} (hi : 2 ≤ i) (hr : r ≤ (i + 4).choose 2) :
    (polyA i).eval (r : ℤ) < 0 :=
  polyA_eval_neg hi (Int.natCast_nonneg r) (by exact_mod_cast hr)

end Papers.arxiv_2109_11396

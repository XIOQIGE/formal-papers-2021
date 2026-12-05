module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Shuai Mao, Zhi-Wei Sun, "Proof of a
   conjectural supercongruence modulo $p^5$", arXiv:2109.09877,
   https://arxiv.org/abs/2109.09877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Binomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wilf–Zeilberger Pair Identities and Product Decomposition for `arXiv:2109.09877`

Formalizes the Wilf–Zeilberger pair $(F(n, k), G(n, k))$ and all exact rational, telescoping,
diagonal, Pochhammer, and finite-product identities from Section 3 of Guo-Shuai Mao and Zhi-Wei
Sun, *Proof of a conjectural supercongruence modulo $p^5$* (`arXiv:2109.09877v1`), in Lean with
standard axioms:

1. **Integer-argument binomial coefficients and WZ pair (`intBinom`, `wzF`, `wzG`)**:
   defines $\binom{m}{r}$ for $m, r \in \mathbb{Z}$ via `Ring.choose` for $r \ge 0$ and $0$ for
   $r < 0$, and defines $F(n, k)$ and $G(n, k)$ verbatim over $\mathbb{Q}$ using integer-exponent
   powers of $2$ and `intBinom` with no domain truncation or conditional case splits, proving
   natural-number formulas for $k \le n$ and vanishing for $n < k$.
2. **WZ recurrence and telescoping summation (`wzF_sub_eq_wzG_sub`,
   `sum_wzF_zero_eq_diag_add_sum_wzG`, `sum_wzF_zero_half_odd`)**:
   proves $F(n, k - 1) - F(n, k) = G(n + 1, k) - G(n, k)$ for all $n \in \mathbb{N}$ and
   $k \ge 1$, together with the summed identities over $0 \le n \le N$ and the odd-integer
   specialization at $N = (p - 1) / 2$.
3. **Diagonal formula, Pochhammer reduction, and product decomposition (`wzF_half_pred_diag`,
   `wzG_eq_pochhammer`, `wzG_prefactor_eq`, `wzG_half_succ_eq_prod`,
   `half_pred_choose_mul_neg_four_pow_div_centralBinom`)**:
   establishes the closed form of $F((p - 1)/2, (p - 1)/2)$, the Pochhammer rewriting of
   $G(n, k)$, the central-binomial prefactor identity, and the exact finite-product factorization
   of $G((p + 1)/2, k)$ for odd $p \ge 3$ and $1 \le k \le (p - 1) / 2$.

## Main declarations

* `Papers.arxiv_2109_09877.intBinom`, `Papers.arxiv_2109_09877.wzF`,
  `Papers.arxiv_2109_09877.wzG`
* `Papers.arxiv_2109_09877.wzF_sub_eq_wzG_sub`,
  `Papers.arxiv_2109_09877.sum_wzF_sub_eq_wzG`,
  `Papers.arxiv_2109_09877.sum_wzF_zero_eq_diag_add_sum_wzG`,
  `Papers.arxiv_2109_09877.sum_wzF_zero_half_odd`
* `Papers.arxiv_2109_09877.wzF_half_pred_diag`,
  `Papers.arxiv_2109_09877.wzG_eq_pochhammer_half`,
  `Papers.arxiv_2109_09877.not_wzG_eq_pochhammer_div_factorial_sq`,
  `Papers.arxiv_2109_09877.wzG_eq_pochhammer`
* `Papers.arxiv_2109_09877.wzG_prefactor_eq`,
  `Papers.arxiv_2109_09877.wzG_half_succ_eq_prod`,
  `Papers.arxiv_2109_09877.half_pred_choose_mul_neg_four_pow_div_centralBinom`

## Source correspondence

* Section 3, definitions of $F(n, k)$ and $G(n, k)$ (`main.tex` lines 246–254):
  `intBinom`, `wzF`, `wzG`, `wzF_of_le`, `wzG_of_le`, `wzF_eq_zero_of_lt`, `wzG_eq_zero_of_lt`,
  `wzG_zero_left`, `wzF_zero_right`.
* Section 3, equations `(3.1)` and `(3.2)` (`\label{FG}`, `main.tex`
  lines 255–267): `wzF_sub_eq_wzG_sub`, `sum_wzF_sub_eq_wzG`, `sum_wzF_zero_eq_diag_add_sum_wzG`,
  `sum_wzF_zero_half_odd`.
* Section 3, proof of Lemma 3.1 (`\label{Fp12p12}`, `main.tex` line 276): `wzF_half_pred_diag`.
* Section 3, proof of Lemma 3.9, equation `(3.14)` and product decomposition
  (`main.tex` lines 493–529): `wzG_eq_pochhammer_half`, `not_wzG_eq_pochhammer_div_factorial_sq`,
  `wzG_eq_pochhammer`, `wzG_prefactor_eq`, `wzG_half_succ_eq_prod`,
  `half_pred_choose_mul_neg_four_pow_div_centralBinom`.

## Formalization Notes

* In `arXiv:2109.09877v1`, Section 3, proof of Lemma 3.9, the final display of
  equation `(3.14)` (`\label{Gpk1}`, `main.tex` line 496) retains an extraneous factor $n!^2$ in
  the denominator when simplifying the preceding line (`main.tex` line 495) via
  $(\frac{1}{2})_n / n! = \binom{2n}{n} / 4^n$ and
  $(\frac{1}{2})_{n-1} / (n - 1)! = \binom{2n-2}{n-1} / 4^{n-1}$: the $n! (n - 1)! \cdot n = n!^2$
  factor from the numerator cancels $n!^2$ in the denominator. For $p = 5$, $n = (p + 1) / 2 = 3$,
  and $k = 1$, $G(3, 1) = 675 / 8192$ whereas the printed right-hand side of `(3.14)` evaluates to
  $75 / 32768$ (`not_wzG_eq_pochhammer_div_factorial_sq`). Both the exact preceding identity
  (`wzG_eq_pochhammer_half`) and the repaired `(3.14)` identity omitting $n!^2$
  (`wzG_eq_pochhammer`) hold for all $1 \le k \le n$; the paper's subsequent expansion on line 522
  uses the repaired expression, so Lemma 3.9 and Theorem 1.1 are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Integer-Argument Binomial Coefficient and WZ Pair Definitions -/

/-- Standard integer-argument binomial coefficient $\binom{m}{r}$ for $m, r \in \mathbb{Z}$,
agreeing with `Ring.choose m k` for $r = k \ge 0$ and vanishing for $r < 0$. -/
def intBinom (m r : ℤ) : ℤ :=
  match r with
  | .ofNat k => Ring.choose m k
  | .negSucc _ => 0

/-- Definitional unfolding of `intBinom` by integer sign cases. -/
theorem intBinom_def (m r : ℤ) :
    intBinom m r =
      match r with
      | .ofNat k => Ring.choose m k
      | .negSucc _ => 0 := by
  cases r <;> rfl

/-- `intBinom m r` vanishes whenever $r < 0$. -/
@[simp, grind =]
theorem intBinom_of_neg {m r : ℤ} (hr : r < 0) : intBinom m r = 0 := by
  cases r with
  | ofNat k => exact absurd hr (not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

/-- On nonnegative integer casts, `intBinom (m : ℤ) (k : ℤ)` agrees with `Nat.choose m k`. -/
@[simp, grind =]
theorem intBinom_natCast_natCast (m k : ℕ) :
    intBinom (m : ℤ) (k : ℤ) = (m.choose k : ℤ) :=
  Ring.choose_natCast m k

/-- First component $F(n, k)$ of the Wilf–Zeilberger pair over $\mathbb{Q}$,
$$F(n, k) = \frac{6n - 2k + 1}{2^{8n - 2k}}
  \frac{\binom{2n}{n} \binom{2n + 2k}{n + k} \binom{2n - 2k}{n - k} \binom{n + k}{n}}
       {\binom{2k}{k}}.$$ -/
def wzF (n k : ℕ) : ℚ :=
  ((6 * (n : ℚ) - 2 * (k : ℚ) + 1) / (2 : ℚ) ^ (8 * (n : ℤ) - 2 * (k : ℤ))) *
    ((((2 * n).choose n : ℕ) : ℚ) * (((2 * n + 2 * k).choose (n + k) : ℕ) : ℚ) *
      (intBinom (2 * (n : ℤ) - 2 * (k : ℤ)) ((n : ℤ) - (k : ℤ)) : ℚ) *
      (((n + k).choose n : ℕ) : ℚ) / (((2 * k).choose k : ℕ) : ℚ))

/-- Companion component $G(n, k)$ of the Wilf–Zeilberger pair over $\mathbb{Q}$,
$$G(n, k) = \frac{n^2 \binom{2n}{n} \binom{2n + 2k}{n + k} \binom{2n - 2k}{n - k} \binom{n + k}{n}}
                 {2^{8n - 2k - 4} (2n + 2k - 1) \binom{2k}{k}}.$$ -/
def wzG (n k : ℕ) : ℚ :=
  ((n : ℚ) ^ 2 * (((2 * n).choose n : ℕ) : ℚ) * (((2 * n + 2 * k).choose (n + k) : ℕ) : ℚ) *
    (intBinom (2 * (n : ℤ) - 2 * (k : ℤ)) ((n : ℤ) - (k : ℤ)) : ℚ) *
    (((n + k).choose n : ℕ) : ℚ)) /
  ((2 : ℚ) ^ (8 * (n : ℤ) - 2 * (k : ℤ) - 4) * (2 * (n : ℚ) + 2 * (k : ℚ) - 1) *
    (((2 * k).choose k : ℕ) : ℚ))

/-- Definitional unfolding of `wzF`. -/
theorem wzF_def (n k : ℕ) :
    wzF n k =
      ((6 * (n : ℚ) - 2 * (k : ℚ) + 1) / (2 : ℚ) ^ (8 * (n : ℤ) - 2 * (k : ℤ))) *
        ((((2 * n).choose n : ℕ) : ℚ) * (((2 * n + 2 * k).choose (n + k) : ℕ) : ℚ) *
          (intBinom (2 * (n : ℤ) - 2 * (k : ℤ)) ((n : ℤ) - (k : ℤ)) : ℚ) *
          (((n + k).choose n : ℕ) : ℚ) / (((2 * k).choose k : ℕ) : ℚ)) :=
  rfl

/-- Definitional unfolding of `wzG`. -/
theorem wzG_def (n k : ℕ) :
    wzG n k =
      ((n : ℚ) ^ 2 * (((2 * n).choose n : ℕ) : ℚ) * (((2 * n + 2 * k).choose (n + k) : ℕ) : ℚ) *
        (intBinom (2 * (n : ℤ) - 2 * (k : ℤ)) ((n : ℤ) - (k : ℤ)) : ℚ) *
        (((n + k).choose n : ℕ) : ℚ)) /
      ((2 : ℚ) ^ (8 * (n : ℤ) - 2 * (k : ℤ) - 4) * (2 * (n : ℚ) + 2 * (k : ℚ) - 1) *
        (((2 * k).choose k : ℕ) : ℚ)) :=
  rfl

/-- Natural-number binomial and power expression for `wzF n k` when $k \le n$. -/
theorem wzF_of_le {n k : ℕ} (hkn : k ≤ n) :
    wzF n k =
      ((6 * (n : ℚ) - 2 * (k : ℚ) + 1) / (2 : ℚ) ^ (8 * n - 2 * k)) *
        ((((2 * n).choose n : ℕ) : ℚ) * (((2 * n + 2 * k).choose (n + k) : ℕ) : ℚ) *
          (((2 * n - 2 * k).choose (n - k) : ℕ) : ℚ) *
          (((n + k).choose n : ℕ) : ℚ) / (((2 * k).choose k : ℕ) : ℚ)) := by
  rw [wzF_def]
  have hExp : 8 * (n : ℤ) - 2 * (k : ℤ) = ((8 * n - 2 * k : ℕ) : ℤ) := by omega
  have hSub2 : 2 * (n : ℤ) - 2 * (k : ℤ) = ((2 * n - 2 * k : ℕ) : ℤ) := by omega
  have hSub1 : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
  rw [hExp, zpow_natCast, hSub2, hSub1, intBinom_natCast_natCast, Int.cast_natCast]

/-- Natural-number binomial and power expression for `wzG n k` when $1 \le k \le n$. -/
theorem wzG_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    wzG n k =
      ((n : ℚ) ^ 2 * (((2 * n).choose n : ℕ) : ℚ) * (((2 * n + 2 * k).choose (n + k) : ℕ) : ℚ) *
        (((2 * n - 2 * k).choose (n - k) : ℕ) : ℚ) *
        (((n + k).choose n : ℕ) : ℚ)) /
      ((2 : ℚ) ^ (8 * n - 2 * k - 4) * (2 * (n : ℚ) + 2 * (k : ℚ) - 1) *
        (((2 * k).choose k : ℕ) : ℚ)) := by
  rw [wzG_def]
  have hExp : 8 * (n : ℤ) - 2 * (k : ℤ) - 4 = ((8 * n - 2 * k - 4 : ℕ) : ℤ) := by omega
  have hSub2 : 2 * (n : ℤ) - 2 * (k : ℤ) = ((2 * n - 2 * k : ℕ) : ℤ) := by omega
  have hSub1 : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
  rw [hExp, zpow_natCast, hSub2, hSub1, intBinom_natCast_natCast, Int.cast_natCast]

/-- `wzF n k` vanishes whenever $n < k$. -/
theorem wzF_eq_zero_of_lt {n k : ℕ} (h : n < k) : wzF n k = 0 := by
  rw [wzF_def, intBinom_of_neg (by omega : (n : ℤ) - (k : ℤ) < 0)]
  simp

/-- `wzG n k` vanishes whenever $n < k$. -/
theorem wzG_eq_zero_of_lt {n k : ℕ} (h : n < k) : wzG n k = 0 := by
  rw [wzG_def, intBinom_of_neg (by omega : (n : ℤ) - (k : ℤ) < 0)]
  simp

/-- `wzG 0 k` vanishes for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem wzG_zero_left (k : ℕ) : wzG 0 k = 0 := by
  simp [wzG_def]

/-- At $k = 0$, $F(n, 0) = \frac{6n + 1}{256^n} \binom{2n}{n}^3$, matching the summand of the main
supercongruence. -/
@[simp, grind =]
theorem wzF_zero_right (n : ℕ) :
    wzF n 0 = ((6 * (n : ℚ) + 1) / (256 : ℚ) ^ n) * (((2 * n).choose n : ℕ) : ℚ) ^ 3 := by
  rw [wzF_of_le (Nat.zero_le n)]
  have hPow : (2 : ℚ) ^ (8 * n) = (256 : ℚ) ^ n := by
    rw [pow_mul]
    norm_num
  simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero, add_zero, Nat.choose_self,
    Nat.cast_one, mul_one, div_one, hPow]
  ring

/-! ### Helper Binomial Recurrences in $\mathbb{Q}$ -/

private lemma centralBinom_cast_ne_zero (m : ℕ) : (((2 * m).choose m : ℕ) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left m two_pos)).ne'

private lemma centralBinom_succ_cast (m : ℕ) :
    (((2 * m + 2).choose (m + 1) : ℕ) : ℚ) =
      (2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1)) * (((2 * m).choose m : ℕ) : ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial
    (show m + 1 ≤ 2 * m + 2 by omega)
  rw [show 2 * m + 2 - (m + 1) = m + 1 by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial
    (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at h2
  have hFac2 : (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hCancel : (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    have hMul : ((m + 1) * (2 * m + 2).choose (m + 1)) * ((m + 1) * m.factorial * m.factorial) =
        (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1) * m.factorial * m.factorial) := by
      calc ((m + 1) * (2 * m + 2).choose (m + 1)) * ((m + 1) * m.factorial * m.factorial)
          = (2 * m + 2).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
            rw [Nat.factorial_succ]; ring
        _ = (2 * m + 2).factorial := h1
        _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := hFac2
        _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by
            rw [← h2]
        _ = (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1) * m.factorial * m.factorial) := by
            ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hMul
  have hQ : (((m : ℚ) + 1)) * (((2 * m + 2).choose (m + 1) : ℕ) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (((2 * m).choose m : ℕ) : ℚ) := by
    exact_mod_cast hCancel
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hm1]
  linarith

private lemma choose_succ_top_cast {a b : ℕ} (hba : b ≤ a) :
    (((a + 1).choose b : ℕ) : ℚ) =
      (((a : ℚ) + 1) / ((a : ℚ) - (b : ℚ) + 1)) * ((a.choose b : ℕ) : ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hba)
  rw [show a + 1 - b = a - b + 1 by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hba
  have hCancel : (a - b + 1) * (a + 1).choose b = (a + 1) * a.choose b := by
    have hMul : ((a - b + 1) * (a + 1).choose b) * (b.factorial * (a - b).factorial) =
        ((a + 1) * a.choose b) * (b.factorial * (a - b).factorial) := by
      calc ((a - b + 1) * (a + 1).choose b) * (b.factorial * (a - b).factorial)
          = (a + 1).choose b * b.factorial * (a - b + 1).factorial := by
            rw [Nat.factorial_succ]; ring
        _ = (a + 1).factorial := h1
        _ = (a + 1) * a.factorial := Nat.factorial_succ a
        _ = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by rw [← h2]
        _ = ((a + 1) * a.choose b) * (b.factorial * (a - b).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hMul
  have hQ : (((a - b : ℕ) : ℚ) + 1) * (((a + 1).choose b : ℕ) : ℚ) =
      ((a : ℚ) + 1) * ((a.choose b : ℕ) : ℚ) := by
    exact_mod_cast hCancel
  rw [Nat.cast_sub hba] at hQ
  have hDen : (a : ℚ) - (b : ℚ) + 1 ≠ 0 := by
    have hle : (b : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr hba
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff hDen]
  linarith

private lemma choose_succ_succ_cast (a b : ℕ) :
    (((a + 1).choose (b + 1) : ℕ) : ℚ) =
      (((a : ℚ) + 1) / ((b : ℚ) + 1)) * ((a.choose b : ℕ) : ℚ) := by
  have hNat : (a + 1) * a.choose b = (a + 1).choose (b + 1) * (b + 1) := by
    rcases le_or_gt b a with hba | hab
    · have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right hba 1)
      rw [Nat.add_sub_add_right] at h1
      have h2 := Nat.choose_mul_factorial_mul_factorial hba
      have hMul : ((a + 1) * a.choose b) * (b.factorial * (a - b).factorial) =
          ((a + 1).choose (b + 1) * (b + 1)) * (b.factorial * (a - b).factorial) := by
        calc ((a + 1) * a.choose b) * (b.factorial * (a - b).factorial)
            = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by ring
          _ = (a + 1) * a.factorial := by rw [h2]
          _ = (a + 1).factorial := (Nat.factorial_succ a).symm
          _ = (a + 1).choose (b + 1) * (b + 1).factorial * (a - b).factorial := h1.symm
          _ = ((a + 1).choose (b + 1) * (b + 1)) * (b.factorial * (a - b).factorial) := by
              rw [Nat.factorial_succ]; ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hMul
    · rw [Nat.choose_eq_zero_of_lt hab, Nat.choose_eq_zero_of_lt (by omega), mul_zero, zero_mul]
  have hQ : ((a : ℚ) + 1) * ((a.choose b : ℕ) : ℚ) =
      (((a + 1).choose (b + 1) : ℕ) : ℚ) * ((b : ℚ) + 1) := by
    exact_mod_cast hNat
  have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hb1]
  linarith

/-! ### WZ Recurrence and Telescoping Summation -/

private lemma wzF_diag_eq_wzG_succ_diag (n : ℕ) : wzF n n = wzG (n + 1) (n + 1) := by
  rw [wzF_of_le (le_refl n), wzG_of_le (by omega) (le_refl (n + 1))]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [show 2 * n + 2 * n = 2 * (2 * n) by omega,
    show n + n = 2 * n by omega,
    show 2 * (n + 1) + 2 * (n + 1) = 2 * (2 * n + 1) + 2 by omega,
    show (n + 1) + (n + 1) = (2 * n + 1) + 1 by omega,
    show 2 * (n + 1) = 2 * n + 2 by omega,
    show 8 * n - 2 * n = 6 * n by omega,
    show 8 * (n + 1) - (2 * n + 2) - 4 = 6 * n + 2 by omega]
  rw [centralBinom_succ_cast (2 * n + 1),
    show 2 * (2 * n + 1) = 2 * (2 * n) + 2 by omega,
    centralBinom_succ_cast (2 * n), centralBinom_succ_cast n]
  have hc1 : (((2 * n).choose n : ℕ) : ℚ) ≠ 0 := centralBinom_cast_ne_zero n
  push_cast
  rw [show 2 * ((n : ℚ) + 1) + 2 * ((n : ℚ) + 1) - 1 = 4 * (n : ℚ) + 3 by ring, pow_add]
  field_simp [hc1]
  ring

/-- Wilf–Zeilberger recurrence $F(n, k - 1) - F(n, k) = G(n + 1, k) - G(n, k)$ for all
$n \in \mathbb{N}$ and $k \ge 1$. -/
theorem wzF_sub_eq_wzG_sub (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    wzF n (k - 1) - wzF n k = wzG (n + 1) k - wzG n k := by
  rcases lt_trichotomy (n + 1) k with hlt | rfl | hgt
  · rw [wzF_eq_zero_of_lt (by omega), wzF_eq_zero_of_lt (by omega),
      wzG_eq_zero_of_lt hlt, wzG_eq_zero_of_lt (by omega)]
  · rw [Nat.add_sub_cancel, wzF_eq_zero_of_lt (Nat.lt_succ_self n),
      wzG_eq_zero_of_lt (Nat.lt_succ_self n), sub_zero, sub_zero]
    exact wzF_diag_eq_wzG_succ_diag n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + m + 1 := ⟨n - (m + 1), by omega⟩
    rw [Nat.add_sub_cancel, wzF_of_le (by omega), wzF_of_le (by omega),
      wzG_of_le (by omega) (by omega), wzG_of_le (by omega) (by omega)]
    set n₀ : ℕ := d + m + 1
    set s : ℕ := d + 2 * m + 1
    rw [show 2 * n₀ + 2 * m = 2 * s by omega, show n₀ + m = s by omega,
      show 2 * n₀ - 2 * m = 2 * d + 2 by omega, show n₀ - m = d + 1 by omega,
      show 2 * n₀ + 2 * (m + 1) = 2 * s + 2 by omega, show n₀ + (m + 1) = s + 1 by omega,
      show 2 * n₀ - 2 * (m + 1) = 2 * d by omega, show n₀ - (m + 1) = d by omega,
      show 2 * (n₀ + 1) + 2 * (m + 1) = 2 * (s + 1) + 2 by omega,
      show (n₀ + 1) + (m + 1) = (s + 1) + 1 by omega,
      show 2 * (n₀ + 1) - 2 * (m + 1) = 2 * d + 2 by omega,
      show (n₀ + 1) - (m + 1) = d + 1 by omega,
      show 2 * (n₀ + 1) = 2 * n₀ + 2 by omega,
      show 8 * n₀ - 2 * m = (8 * d + 6 * m + 2) + 6 by omega,
      show 8 * n₀ - 2 * (m + 1) - 4 = 8 * d + 6 * m + 2 by omega,
      show 8 * n₀ - 2 * (m + 1) = (8 * d + 6 * m + 2) + 4 by omega,
      show 8 * (n₀ + 1) - 2 * (m + 1) - 4 = (8 * d + 6 * m + 2) + 8 by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    rw [centralBinom_succ_cast (s + 1), show 2 * (s + 1) = 2 * s + 2 by omega,
      centralBinom_succ_cast s, centralBinom_succ_cast n₀, centralBinom_succ_cast d,
      centralBinom_succ_cast m, choose_succ_succ_cast (s + 1) n₀,
      choose_succ_top_cast (show n₀ ≤ s by omega)]
    have hcm : (((2 * m).choose m : ℕ) : ℚ) ≠ 0 := centralBinom_cast_ne_zero m
    have hsn : (s : ℚ) - (n₀ : ℚ) + 1 = (m : ℚ) + 1 := by dsimp only [s, n₀]; push_cast; ring
    have hdenG1 : 2 * (((n₀ + 1 : ℕ) : ℚ)) + 2 * (((m + 1 : ℕ) : ℚ)) - 1 =
        2 * (d : ℚ) + 4 * (m : ℚ) + 5 := by dsimp only [n₀]; push_cast; ring
    have hdenG0 : 2 * (n₀ : ℚ) + 2 * (((m + 1 : ℕ) : ℚ)) - 1 =
        2 * (d : ℚ) + 4 * (m : ℚ) + 3 := by dsimp only [n₀]; push_cast; ring
    rw [hsn, hdenG1, hdenG0, pow_add, pow_add, pow_add]
    field_simp [hcm]
    dsimp only [n₀, s]
    push_cast
    ring

/-- Summing the WZ recurrence over $0 \le n \le N$ yields
$\sum_{n=0}^N F(n, k - 1) - \sum_{n=0}^N F(n, k) = G(N + 1, k)$ for every $k \ge 1$. -/
theorem sum_wzF_sub_eq_wzG (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ n ∈ Finset.Icc 0 N, wzF n (k - 1)) - (∑ n ∈ Finset.Icc 0 N, wzF n k) = wzG (N + 1) k := by
  have hRange : Finset.Icc 0 N = Finset.range (N + 1) := by ext x; simp
  rw [← Finset.sum_sub_distrib, hRange]
  have hCon : ∑ n ∈ Finset.range (N + 1), (wzF n (k - 1) - wzF n k) =
      ∑ n ∈ Finset.range (N + 1), (wzG (n + 1) k - wzG n k) :=
    Finset.sum_congr rfl fun n _ ↦ wzF_sub_eq_wzG_sub n hk
  rw [hCon, Finset.sum_range_sub (fun n ↦ wzG n k) (N + 1), wzG_zero_left, sub_zero]

/-- Double-telescoping WZ summation identity over $0 \le n \le N$:
$\sum_{n=0}^N F(n, 0) = F(N, N) + \sum_{k=1}^N G(N + 1, k)$. -/
theorem sum_wzF_zero_eq_diag_add_sum_wzG (N : ℕ) :
    (∑ n ∈ Finset.Icc 0 N, wzF n 0) = wzF N N + ∑ k ∈ Finset.Icc 1 N, wzG (N + 1) k := by
  let S : ℕ → ℚ := fun k ↦ ∑ n ∈ Finset.Icc 0 N, wzF n k
  have hTele : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, wzG (N + 1) k = S 0 - S M := by
    intro M
    induction M with
    | zero => simp [S]
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), ih,
        ← sum_wzF_sub_eq_wzG N (Nat.le_add_left 1 M), Nat.add_sub_cancel]
      dsimp only [S]
      ring
  have hDiag : S N = wzF N N := by
    dsimp only [S]
    refine Finset.sum_eq_single N (fun n hn hne ↦ ?_) (fun hN ↦ ?_)
    · rw [Finset.mem_Icc] at hn
      exact wzF_eq_zero_of_lt (by omega)
    · exfalso; exact hN (Finset.mem_Icc.mpr ⟨Nat.zero_le N, le_refl N⟩)
  have hN := hTele N
  rw [hDiag] at hN
  dsimp only [S] at hN
  linarith

private lemma exists_two_mul_add_three_of_odd {p : ℕ} (hOdd : Odd p) (hp3 : 3 ≤ p) :
    ∃ m : ℕ, p = 2 * m + 3 := by
  obtain ⟨k, rfl⟩ := hOdd
  exact ⟨k - 1, by omega⟩

/-- Odd-integer specialization of the telescoped WZ identity for odd $p \ge 3$:
$\sum_{n=0}^{(p-1)/2} F(n, 0) = F(\frac{p-1}{2}, \frac{p-1}{2}) +
\sum_{k=1}^{(p-1)/2} G(\frac{p+1}{2}, k)$. -/
theorem sum_wzF_zero_half_odd {p : ℕ} (hOdd : Odd p) (hp3 : 3 ≤ p) :
    (∑ n ∈ Finset.Icc 0 ((p - 1) / 2), wzF n 0) =
      wzF ((p - 1) / 2) ((p - 1) / 2) + ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), wzG ((p + 1) / 2) k := by
  obtain ⟨m, rfl⟩ := exists_two_mul_add_three_of_odd hOdd hp3
  have h1 : (2 * m + 3 - 1) / 2 + 1 = (2 * m + 3 + 1) / 2 := by omega
  rw [sum_wzF_zero_eq_diag_add_sum_wzG ((2 * m + 3 - 1) / 2), h1]

/-! ### Diagonal Formula, Pochhammer Representation, and Product Decomposition -/

/-- Closed form of the diagonal WZ term for odd $p \ge 3$:
$$F\left(\frac{p - 1}{2}, \frac{p - 1}{2}\right)
  = \frac{p \binom{2p - 1}{p - 1} \binom{p - 1}{(p - 1)/2}}{2^{3p - 3}}.$$ -/
theorem wzF_half_pred_diag {p : ℕ} (hOdd : Odd p) (hp3 : 3 ≤ p) :
    wzF ((p - 1) / 2) ((p - 1) / 2) =
      (p : ℚ) * (((2 * p - 1).choose (p - 1) : ℕ) : ℚ) *
        (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) / (2 : ℚ) ^ (3 * p - 3) := by
  obtain ⟨m, rfl⟩ := exists_two_mul_add_three_of_odd hOdd hp3
  set M : ℕ := m + 1
  have hpM : 2 * m + 3 = 2 * M + 1 := by omega
  rw [hpM, show (2 * M + 1 - 1) / 2 = M by omega,
    show 2 * M + 1 - 1 = 2 * M by omega,
    show 2 * (2 * M + 1) - 1 = 4 * M + 1 by omega,
    show 3 * (2 * M + 1) - 3 = 6 * M by omega,
    wzF_of_le (le_refl M)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [show 2 * M + 2 * M = 4 * M by omega, show M + M = 2 * M by omega,
    show 8 * M - 2 * M = 6 * M by omega,
    choose_succ_top_cast (show 2 * M ≤ 4 * M by omega),
    show ((4 * M : ℕ) : ℚ) - ((2 * M : ℕ) : ℚ) + 1 = 2 * (M : ℚ) + 1 by push_cast; ring]
  have hcM : (((2 * M).choose M : ℕ) : ℚ) ≠ 0 := centralBinom_cast_ne_zero M
  push_cast
  field_simp [hcM]
  ring

private lemma ratPochhammer_half_add_intCast_ne_zero (z : ℤ) (m : ℕ) :
    NumberTheory.ratPochhammer (1 / 2 + (z : ℚ)) m ≠ 0 := by
  rw [NumberTheory.ratPochhammer_eq_prod_range]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  have hShift : (1 / 2 : ℚ) + (z : ℚ) + (j : ℚ) = (1 / 2 : ℚ) + ((z + (j : ℤ) : ℤ) : ℚ) := by
    push_cast; ring
  rw [hShift]
  exact NumberTheory.half_add_intCast_ne_zero (z + (j : ℤ))

private lemma centralBinom_eq_four_pow_mul_ratPochhammer_div_factorial (m : ℕ) :
    (((2 * m).choose m : ℕ) : ℚ) =
      4 ^ m * NumberTheory.ratPochhammer (1 / 2) m / (m.factorial : ℚ) := by
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h40 : (4 : ℚ) ^ m ≠ 0 := by positivity
  have h := NumberTheory.ratPochhammer_half_div_factorial_eq_choose m
  field_simp [hm0, h40] at h ⊢
  linarith

/-- Intermediate rising-Pochhammer representation of $G(n, k)$ for $1 \le k \le n$, retaining
$n!^2$ in the denominator alongside $(\frac{1}{2})_n (\frac{1}{2})_{n - 1}$ in the numerator. -/
theorem wzG_eq_pochhammer_half {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    wzG n k =
      ((n : ℚ) ^ 2 * (((2 * n).choose n : ℕ) : ℚ) *
        NumberTheory.ratPochhammer (1 / 2) n * NumberTheory.ratPochhammer (1 / 2) (n - 1) *
        NumberTheory.ratPochhammer (1 / 2 + (n : ℚ)) k * ((n.choose k : ℕ) : ℚ)) /
      ((2 : ℚ) ^ (4 * (n : ℤ) - 4 - 2 * (k : ℤ)) * (n.factorial : ℚ) ^ 2 *
        NumberTheory.ratPochhammer (1 / 2 + (n : ℚ) - (k : ℚ)) (k - 1) *
        (2 * (n : ℚ) + 2 * (k : ℚ) - 1) * (((2 * k).choose k : ℕ) : ℚ)) := by
  rw [wzG_of_le hk hkn,
    show 2 * n + 2 * k = 2 * (n + k) by omega,
    show 2 * n - 2 * k = 2 * (n - k) by omega,
    centralBinom_eq_four_pow_mul_ratPochhammer_div_factorial (n + k),
    centralBinom_eq_four_pow_mul_ratPochhammer_div_factorial (n - k),
    NumberTheory.ratPochhammer_add (1 / 2) n k]
  have hSplitSub : NumberTheory.ratPochhammer (1 / 2) (n - 1) =
      NumberTheory.ratPochhammer (1 / 2) (n - k) *
        NumberTheory.ratPochhammer (1 / 2 + (n : ℚ) - (k : ℚ)) (k - 1) := by
    have hIdx : n - 1 = (n - k) + (k - 1) := by omega
    rw [hIdx, NumberTheory.ratPochhammer_add (1 / 2) (n - k) (k - 1), Nat.cast_sub hkn]
    ring_nf
  have hChooseRel : (((n + k).choose n : ℕ) : ℚ) * (n.factorial : ℚ) ^ 2 =
      ((n.choose k : ℕ) : ℚ) * ((n + k).factorial : ℚ) * ((n - k).factorial : ℚ) := by
    have hA := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
    rw [Nat.add_sub_cancel_left] at hA
    have hB := Nat.choose_mul_factorial_mul_factorial hkn
    have hNat : (n + k).choose n * (n.factorial * n.factorial) * k.factorial =
        n.choose k * (n + k).factorial * (n - k).factorial * k.factorial := by
      calc (n + k).choose n * (n.factorial * n.factorial) * k.factorial
          = ((n + k).choose n * n.factorial * k.factorial) * n.factorial := by ring
        _ = (n + k).factorial * n.factorial := by rw [hA]
        _ = (n + k).factorial * (n.choose k * k.factorial * (n - k).factorial) := by rw [← hB]
        _ = n.choose k * (n + k).factorial * (n - k).factorial * k.factorial := by ring
    have hCancel := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) hNat
    calc (((n + k).choose n : ℕ) : ℚ) * (n.factorial : ℚ) ^ 2
        = ((((n + k).choose n * (n.factorial * n.factorial) : ℕ)) : ℚ) := by push_cast; ring
      _ = (((n.choose k * (n + k).factorial * (n - k).factorial : ℕ)) : ℚ) := by
          exact_mod_cast hCancel
      _ = ((n.choose k : ℕ) : ℚ) * ((n + k).factorial : ℚ) * ((n - k).factorial : ℚ) := by
          push_cast; ring
  have hPow4 : (4 : ℚ) ^ (n + k) * (4 : ℚ) ^ (n - k) *
      (2 : ℚ) ^ (4 * (n : ℤ) - 4 - 2 * (k : ℤ)) = (2 : ℚ) ^ (8 * n - 2 * k - 4) := by
    rw [← pow_add, show (n + k) + (n - k) = 2 * n by omega,
      show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul,
      ← zpow_natCast (2 : ℚ) (2 * (2 * n)), ← zpow_add₀ (by norm_num),
      ← zpow_natCast (2 : ℚ) (8 * n - 2 * k - 4)]
    congr 1
    omega
  rw [hSplitSub, ← hPow4]
  set P1 : ℚ := NumberTheory.ratPochhammer (1 / 2 + (n : ℚ)) k
  set P2 : ℚ := NumberTheory.ratPochhammer (1 / 2 + (n : ℚ) - (k : ℚ)) (k - 1)
  set Z : ℚ := (2 : ℚ) ^ (4 * (n : ℤ) - 4 - 2 * (k : ℤ))
  set L : ℚ := 2 * (n : ℚ) + 2 * (k : ℚ) - 1
  have hFacNK : ((n + k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hFacSub : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hFacN : (n.factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hP2 : P2 ≠ 0 := by
    dsimp only [P2]
    have hShift : (1 / 2 : ℚ) + (n : ℚ) - (k : ℚ) =
        (1 / 2 : ℚ) + (((n : ℤ) - (k : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hShift]
    exact ratPochhammer_half_add_intCast_ne_zero ((n : ℤ) - (k : ℤ)) (k - 1)
  have hZ : Z ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hL : L ≠ 0 := by
    dsimp only [L]
    have : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk
    linarith
  have hcK : (((2 * k).choose k : ℕ) : ℚ) ≠ 0 := centralBinom_cast_ne_zero k
  field_simp [hFacNK, hFacSub, hFacN, hP2, hZ, hL, hcK]
  linear_combination (n : ℚ) ^ 2 * (((2 * n).choose n : ℕ) : ℚ) *
    NumberTheory.ratPochhammer (1 / 2) n * P1 * NumberTheory.ratPochhammer (1 / 2) (n - k) *
    hChooseRel

/-- Counterexample on the intended prime domain ($p = 5 > 3$, $n = (p + 1) / 2 = 3$, and
$k = 1 \le (p - 1) / 2$) showing that retaining `(n.factorial : ℚ) ^ 2` in the denominator after
rewriting $(\frac{1}{2})_n (\frac{1}{2})_{n - 1}$ in terms of central binomials does not equal
`wzG n k` ($675 / 8192 \ne 75 / 32768$). -/
theorem not_wzG_eq_pochhammer_div_factorial_sq :
    wzG 3 1 ≠
      ((3 : ℚ) * (((2 * 3).choose 3 : ℕ) : ℚ) ^ 2 * (((2 * 3 - 2).choose (3 - 1) : ℕ) : ℚ) *
        NumberTheory.ratPochhammer (1 / 2 + (3 : ℚ)) 1 * ((Nat.choose 3 1 : ℕ) : ℚ)) /
      ((2 : ℚ) ^ (8 * 3 - 6 - 2 * 1) * (Nat.factorial 3 : ℚ) ^ 2 *
        NumberTheory.ratPochhammer (1 / 2 + (3 : ℚ) - (1 : ℚ)) (1 - 1) *
        (2 * (3 : ℚ) + 2 * (1 : ℚ) - 1) * (((2 * 1).choose 1 : ℕ) : ℚ)) := by
  have hL : wzG 3 1 = 675 / 8192 := by
    rw [wzG_of_le (by decide) (by decide), show Nat.choose (2 * 3) 3 = 20 by decide,
      show Nat.choose (2 * 3 + 2 * 1) (3 + 1) = 70 by decide,
      show Nat.choose (2 * 3 - 2 * 1) (3 - 1) = 6 by decide,
      show Nat.choose (3 + 1) 3 = 4 by decide, show Nat.choose (2 * 1) 1 = 2 by decide]
    norm_num
  have hP1 : NumberTheory.ratPochhammer (1 / 2 + (3 : ℚ)) 1 = 7 / 2 := by
    rw [NumberTheory.ratPochhammer_succ, NumberTheory.ratPochhammer_zero]; norm_num
  rw [hL, hP1, show 1 - 1 = 0 by rfl, NumberTheory.ratPochhammer_zero,
    show Nat.choose (2 * 3) 3 = 20 by decide, show Nat.choose (2 * 3 - 2) (3 - 1) = 6 by decide,
    show Nat.choose 3 1 = 3 by decide, show Nat.factorial 3 = 6 by decide,
    show Nat.choose (2 * 1) 1 = 2 by decide]
  norm_num

/-- Repaired Pochhammer representation of $G(n, k)$ for $1 \le k \le n$:
$$G(n, k) = \frac{n \binom{2n}{n}^2 \binom{2n - 2}{n - 1} (\frac{1}{2} + n)_k \binom{n}{k}}
                 {2^{8n - 6 - 2k} (\frac{1}{2} + n - k)_{k - 1} (2n + 2k - 1) \binom{2k}{k}}.$$ -/
theorem wzG_eq_pochhammer {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    wzG n k =
      ((n : ℚ) * (((2 * n).choose n : ℕ) : ℚ) ^ 2 * (((2 * n - 2).choose (n - 1) : ℕ) : ℚ) *
        NumberTheory.ratPochhammer (1 / 2 + (n : ℚ)) k * ((n.choose k : ℕ) : ℚ)) /
      ((2 : ℚ) ^ (8 * n - 6 - 2 * k) *
        NumberTheory.ratPochhammer (1 / 2 + (n : ℚ) - (k : ℚ)) (k - 1) *
        (2 * (n : ℚ) + 2 * (k : ℚ) - 1) * (((2 * k).choose k : ℕ) : ℚ)) := by
  rw [wzG_eq_pochhammer_half hk hkn]
  have hn1 : 1 ≤ n := le_trans hk hkn
  have hPn : NumberTheory.ratPochhammer (1 / 2) n =
      (((2 * n).choose n : ℕ) : ℚ) * (n.factorial : ℚ) / 4 ^ n := by
    rw [centralBinom_eq_four_pow_mul_ratPochhammer_div_factorial n]
    have hFac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hFac]
  have hPn1 : (n : ℚ) * NumberTheory.ratPochhammer (1 / 2) (n - 1) =
      (((2 * n - 2).choose (n - 1) : ℕ) : ℚ) * (n.factorial : ℚ) / 4 ^ (n - 1) := by
    have hFacStep : (n : ℚ) * ((n - 1).factorial : ℚ) = (n.factorial : ℚ) := by
      have hNat : n * (n - 1).factorial = n.factorial := by
        conv_rhs => rw [← Nat.sub_add_cancel hn1, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hn1]
      exact_mod_cast hNat
    rw [show 2 * n - 2 = 2 * (n - 1) by omega,
      centralBinom_eq_four_pow_mul_ratPochhammer_div_factorial (n - 1), ← hFacStep]
    have hFacSub : ((n - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    field_simp [hFacSub]
  have hProdP : (n : ℚ) ^ 2 * (((2 * n).choose n : ℕ) : ℚ) *
      NumberTheory.ratPochhammer (1 / 2) n * NumberTheory.ratPochhammer (1 / 2) (n - 1) =
      (n : ℚ) * (((2 * n).choose n : ℕ) : ℚ) ^ 2 * (((2 * n - 2).choose (n - 1) : ℕ) : ℚ) *
        (n.factorial : ℚ) ^ 2 / ((4 : ℚ) ^ n * (4 : ℚ) ^ (n - 1)) := by
    calc (n : ℚ) ^ 2 * (((2 * n).choose n : ℕ) : ℚ) *
          NumberTheory.ratPochhammer (1 / 2) n * NumberTheory.ratPochhammer (1 / 2) (n - 1)
        = (n : ℚ) * (((2 * n).choose n : ℕ) : ℚ) * NumberTheory.ratPochhammer (1 / 2) n *
            ((n : ℚ) * NumberTheory.ratPochhammer (1 / 2) (n - 1)) := by ring
      _ = (n : ℚ) * (((2 * n).choose n : ℕ) : ℚ) *
            ((((2 * n).choose n : ℕ) : ℚ) * (n.factorial : ℚ) / 4 ^ n) *
            ((((2 * n - 2).choose (n - 1) : ℕ) : ℚ) * (n.factorial : ℚ) / 4 ^ (n - 1)) := by
            rw [hPn, hPn1]
      _ = _ := by ring
  have hPow : (2 : ℚ) ^ (4 * (n : ℤ) - 4 - 2 * (k : ℤ)) * ((4 : ℚ) ^ n * (4 : ℚ) ^ (n - 1)) =
      (2 : ℚ) ^ (8 * n - 6 - 2 * k) := by
    rw [← pow_add, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul,
      ← zpow_natCast (2 : ℚ) (2 * (n + (n - 1))), ← zpow_add₀ (by norm_num),
      ← zpow_natCast (2 : ℚ) (8 * n - 6 - 2 * k)]
    congr 1; omega
  rw [hProdP, ← hPow]
  set P1 : ℚ := NumberTheory.ratPochhammer (1 / 2 + (n : ℚ)) k
  set P2 : ℚ := NumberTheory.ratPochhammer (1 / 2 + (n : ℚ) - (k : ℚ)) (k - 1)
  set Z : ℚ := (2 : ℚ) ^ (4 * (n : ℤ) - 4 - 2 * (k : ℤ))
  set L : ℚ := 2 * (n : ℚ) + 2 * (k : ℚ) - 1
  have hFacN : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hP2 : P2 ≠ 0 := by
    dsimp only [P2]
    rw [show (1 / 2 : ℚ) + (n : ℚ) - (k : ℚ) =
      (1 / 2 : ℚ) + (((n : ℤ) - (k : ℤ) : ℤ) : ℚ) by push_cast; ring]
    exact ratPochhammer_half_add_intCast_ne_zero ((n : ℤ) - (k : ℤ)) (k - 1)
  have hZ : Z ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hL : L ≠ 0 := by
    dsimp only [L]; linarith [Nat.one_le_cast (α := ℚ) |>.mpr hk]
  have hcK : (((2 * k).choose k : ℕ) : ℚ) ≠ 0 := centralBinom_cast_ne_zero k
  field_simp [hFacN, hP2, hZ, hL, hcK]

/-- Exact central-binomial prefactor simplification for odd $p \ge 3$:
$$\frac{(p + 1)^2 \binom{p + 1}{(p + 1)/2}^2 \binom{p - 1}{(p - 1)/2}}{2^{4p - 1}}
  = \frac{2 p^2 \binom{p - 1}{(p - 1)/2}^3}{2^{4p - 4}}.$$ -/
theorem wzG_prefactor_eq {p : ℕ} (hOdd : Odd p) (hp3 : 3 ≤ p) :
    (((p + 1 : ℕ) : ℚ) ^ 2 * (((p + 1).choose ((p + 1) / 2) : ℕ) : ℚ) ^ 2 *
      (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ)) / (2 : ℚ) ^ (4 * p - 1) =
    (2 * (p : ℚ) ^ 2 * (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) ^ 3) / (2 : ℚ) ^ (4 * p - 4) := by
  obtain ⟨m, rfl⟩ := exists_two_mul_add_three_of_odd hOdd hp3
  set M : ℕ := m + 1
  rw [show 2 * m + 3 = 2 * M + 1 by omega, show (2 * M + 1 + 1) / 2 = M + 1 by omega,
    show 2 * M + 1 + 1 = 2 * M + 2 by omega, show (2 * M + 1 - 1) / 2 = M by omega,
    show 2 * M + 1 - 1 = 2 * M by omega, show 4 * (2 * M + 1) - 1 = (8 * M) + 3 by omega,
    show 4 * (2 * M + 1) - 4 = 8 * M by omega, centralBinom_succ_cast M, pow_add]
  push_cast
  field_simp

private lemma ratPochhammer_add_one_eq_factorial_mul_prod (a : ℚ) (k : ℕ) :
    NumberTheory.ratPochhammer (a + 1) k =
      (k.factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, (1 + a / (j : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [NumberTheory.ratPochhammer_succ, ih, Nat.factorial_succ,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]
    push_cast; field_simp; ring

private lemma ratPochhammer_sub_natCast_eq_neg_one_pow_mul_factorial_mul_prod (a : ℚ) (k : ℕ) :
    NumberTheory.ratPochhammer (a - (k : ℚ)) k =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, (1 - a / (j : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [NumberTheory.ratPochhammer_succ_left,
      show a - ((k + 1 : ℕ) : ℚ) + 1 = a - (k : ℚ) by push_cast; ring,
      ih, Nat.factorial_succ, pow_succ, Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]
    push_cast; field_simp; ring

/-- Exact finite-product decomposition of $G((p + 1)/2, k)$ for odd $p \ge 3$ and
$1 \le k \le (p - 1)/2$. -/
theorem wzG_half_succ_eq_prod {p k : ℕ} (hOdd : Odd p) (hp3 : 3 ≤ p) (hk1 : 1 ≤ k)
    (hkm : k ≤ (p - 1) / 2) :
    wzG ((p + 1) / 2) k =
      ((2 * (p : ℚ) ^ 2 * (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ) ^ 3) / (2 : ℚ) ^ (4 * p - 4)) *
        (((p : ℚ) / 2 - (k : ℚ)) / (((p + 1 - 2 * k : ℕ) : ℚ) * ((p + 2 * k : ℕ) : ℚ))) *
        ((∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ)))) /
          (∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ))))) *
        (((((p - 1) / 2).choose k : ℕ) : ℚ) * (-4 : ℚ) ^ k / (((2 * k).choose k : ℕ) : ℚ)) := by
  obtain ⟨m, hm⟩ := exists_two_mul_add_three_of_odd hOdd hp3
  rw [wzG_eq_pochhammer hk1 (by omega), ← wzG_prefactor_eq hOdd hp3]
  have hnCast : (((p + 1) / 2 : ℕ) : ℚ) = ((p : ℚ) + 1) / 2 := by
    rw [hm, show (2 * m + 3 + 1) / 2 = m + 2 by omega]; push_cast; ring
  have hChooseSucc : ((((p + 1) / 2).choose k : ℕ) : ℚ) =
      (((p + 1 : ℕ) : ℚ) / ((p + 1 - 2 * k : ℕ) : ℚ)) *
        (((((p - 1) / 2).choose k : ℕ) : ℚ)) := by
    rw [show (p + 1) / 2 = (p - 1) / 2 + 1 by omega, choose_succ_top_cast hkm]
    congr 1
    have hNum : ((((p - 1) / 2 : ℕ) : ℚ) + 1) * 2 = ((p + 1 : ℕ) : ℚ) := by
      rw [hm, show (2 * m + 3 - 1) / 2 = m + 1 by omega]; push_cast; ring
    have hDen : ((((p - 1) / 2 : ℕ) : ℚ) - (k : ℚ) + 1) * 2 = ((p + 1 - 2 * k : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), hm, show (2 * m + 3 - 1) / 2 = m + 1 by omega]; push_cast; ring
    have hDenNe : ((p + 1 - 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDenHalfNe : (((p - 1) / 2 : ℕ) : ℚ) - (k : ℚ) + 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hDen; exact hDenNe hDen.symm
    rw [div_eq_div_iff hDenHalfNe hDenNe, ← hNum, ← hDen]
    ring
  have hPochTop : NumberTheory.ratPochhammer (1 / 2 + (((p + 1) / 2 : ℕ) : ℚ)) k =
      (k.factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ))) := by
    rw [hnCast, show (1 / 2 : ℚ) + ((p : ℚ) + 1) / 2 = (p : ℚ) / 2 + 1 by ring,
      ratPochhammer_add_one_eq_factorial_mul_prod ((p : ℚ) / 2) k]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hPochBot : ((p : ℚ) / 2 - (k : ℚ)) *
      NumberTheory.ratPochhammer (1 / 2 + (((p + 1) / 2 : ℕ) : ℚ) - (k : ℚ)) (k - 1) =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ))) := by
    rw [hnCast,
      show (1 / 2 : ℚ) + ((p : ℚ) + 1) / 2 - (k : ℚ) = ((p : ℚ) / 2 - (k : ℚ)) + 1 by ring,
      ← NumberTheory.ratPochhammer_succ_left ((p : ℚ) / 2 - (k : ℚ)) (k - 1),
      Nat.sub_add_cancel hk1,
      ratPochhammer_sub_natCast_eq_neg_one_pow_mul_factorial_mul_prod ((p : ℚ) / 2) k]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hpkNe : (p : ℚ) / 2 - (k : ℚ) ≠ 0 := by
    intro h0
    have h2 : (p : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (by linarith : (p : ℚ) = 2 * (k : ℚ))
    omega
  have hProdBotNe : (∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ)))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj0 : 2 * (j : ℚ) ≠ 0 := by
      linarith [Nat.one_le_cast (α := ℚ) |>.mpr (Finset.mem_Icc.mp hj).1]
    intro h0
    have hEqQ : (p : ℚ) = 2 * (j : ℚ) := by
      have := (eq_div_iff hj0).mp (sub_eq_zero.mp h0); linarith
    have hEqZ : (p : ℤ) = 2 * (j : ℤ) := by exact_mod_cast hEqQ
    omega
  have hPow2 : (2 : ℚ) ^ (4 * p - 1) = (2 : ℚ) ^ (4 * p - 2 - 2 * k) * 2 * (4 : ℚ) ^ k := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, ← pow_succ, ← pow_add]; congr 1; omega
  rw [show 2 * ((p + 1) / 2) - 2 = p - 1 by omega, show 2 * ((p + 1) / 2) = p + 1 by omega,
    show (p + 1) / 2 - 1 = (p - 1) / 2 by omega,
    show 8 * ((p + 1) / 2) - 6 - 2 * k = 4 * p - 2 - 2 * k by omega,
    hChooseSucc, hPochTop,
    show 2 * (((p + 1) / 2 : ℕ) : ℚ) + 2 * (k : ℚ) - 1 = ((p + 2 * k : ℕ) : ℚ) by
      rw [hnCast]; push_cast; ring,
    hnCast, hPow2, show (-4 : ℚ) ^ k = (-1 : ℚ) ^ k * (4 : ℚ) ^ k by rw [← mul_pow]; norm_num]
  rw [hnCast] at hPochBot
  rw [show NumberTheory.ratPochhammer (1 / 2 + ((p : ℚ) + 1) / 2 - (k : ℚ)) (k - 1) =
    ((-1 : ℚ) ^ k * (k.factorial : ℚ) *
      ∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ)))) / ((p : ℚ) / 2 - (k : ℚ)) by
    rw [eq_div_iff hpkNe, mul_comm]; exact hPochBot]
  set ProdTop : ℚ := ∏ j ∈ Finset.Icc 1 k, (1 + (p : ℚ) / (2 * (j : ℚ)))
  set ProdBot : ℚ := ∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ)))
  set pk : ℚ := (p : ℚ) / 2 - (k : ℚ)
  set neg1k : ℚ := (-1 : ℚ) ^ k
  have hpk : pk ≠ 0 := hpkNe
  have hPB : ProdBot ≠ 0 := hProdBotNe
  have hNeg1 : neg1k ≠ 0 := pow_ne_zero k (by norm_num)
  have hNeg1Sq : neg1k ^ 2 = 1 := by
    dsimp only [neg1k]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hFacK : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hSub2k : ((p + 1 - 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAdd2k : ((p + 2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcK : (((2 * k).choose k : ℕ) : ℚ) ≠ 0 := centralBinom_cast_ne_zero k
  field_simp [hpk, hPB, hNeg1, hFacK, hSub2k, hAdd2k, hcK]
  rw [hNeg1Sq]
  push_cast
  ring

/-- Binomial-to-odd-product identity for odd $p \ge 3$ and $k \le (p - 1) / 2$:
$$\frac{\binom{(p - 1)/2}{k} (-4)^k}{\binom{2k}{k}}
  = \prod_{j=1}^k \left(1 - \frac{p}{2j - 1}\right).$$ -/
theorem half_pred_choose_mul_neg_four_pow_div_centralBinom {p k : ℕ} (hOdd : Odd p) (hp3 : 3 ≤ p)
    (hkm : k ≤ (p - 1) / 2) :
    (((((p - 1) / 2).choose k : ℕ) : ℚ) * (-4 : ℚ) ^ k) / (((2 * k).choose k : ℕ) : ℚ) =
      ∏ j ∈ Finset.Icc 1 k, (1 - (p : ℚ) / (2 * (j : ℚ) - 1)) := by
  obtain ⟨m, rfl⟩ := exists_two_mul_add_three_of_odd hOdd hp3
  set M : ℕ := m + 1
  have hHalf : (2 * m + 3 - 1) / 2 = M := by omega
  rw [hHalf] at hkm ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    have hkLe : k ≤ M := by omega
    have hStepChoose : (((M.choose (k + 1) : ℕ)) : ℚ) =
        (((M : ℚ) - (k : ℚ)) / ((k : ℚ) + 1)) * ((M.choose k : ℕ) : ℚ) := by
      have hNat : (k + 1) * M.choose (k + 1) = (M - k) * M.choose k := by
        rw [mul_comm (k + 1), Nat.choose_succ_right_eq M k, mul_comm]
      have hQ : ((k : ℚ) + 1) * ((M.choose (k + 1) : ℕ) : ℚ) =
          (((M - k : ℕ) : ℚ)) * ((M.choose k : ℕ) : ℚ) := by
        exact_mod_cast hNat
      rw [Nat.cast_sub hkLe] at hQ
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, eq_div_iff hk1]
      linarith
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 k), ← ih hkLe,
      show 2 * (k + 1) = 2 * k + 2 by omega, centralBinom_succ_cast k, hStepChoose, pow_succ,
      show 2 * (((k + 1 : ℕ) : ℚ)) - 1 = 2 * (k : ℚ) + 1 by push_cast; ring]
    have hcK : (((2 * k).choose k : ℕ) : ℚ) ≠ 0 := centralBinom_cast_ne_zero k
    dsimp only [M]
    push_cast
    field_simp [hcK]
    ring

end Papers.arxiv_2109_09877

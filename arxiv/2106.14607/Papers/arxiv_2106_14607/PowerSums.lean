module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Zielinski, "Faulhaber's Formula, Odd
   Bernoulli Numbers, and the Method of Partial Sums", arXiv:2106.14607 (v1),
   https://arxiv.org/abs/2106.14607. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power Sums, Bernoulli Expansions, and the Method of Partial Sums

This module defines the rational power sums $S_m(n) = \sum_{k=1}^n k^m$ and their polynomial
counterparts $S_m(X) \in \mathbb{Q}[X]$, establishes the Bernoulli-number and Bernoulli-polynomial
formulas for $S_m$, verifies the small-exponent Faulhaber identities ($1 \le m \le 5$), and proves
the partial-sum recurrence identity and quadratic degree-reduction identities.

## Main declarations

* `Papers.arxiv_2106_14607.powerSum`: the rational sum of $m$-th powers $\sum_{k=1}^n k^m$.
* `Papers.arxiv_2106_14607.powerSumPoly`: the Bernoulli-number polynomial
  $S_m(X) \in \mathbb{Q}[X]$.
* `Papers.arxiv_2106_14607.powerSum_eq_bernoulli_sum`: the Bernoulli-number expansion of
  $S_m(n)$.
* `Papers.arxiv_2106_14607.powerSum_eq_bernoulliPoly_sub`: the Bernoulli-polynomial difference
  formula $(m+1) S_m(n) = B_{m+1}(n+1) - B_{m+1}$.
* `Papers.arxiv_2106_14607.powerSum_add_sum_powerSum`: the method of partial sums identity
  $S_{m+1}(n) + \sum_{k=1}^n S_m(k) = (n+1) S_m(n)$.
* `Papers.arxiv_2106_14607.add_half_mul_powerSum_one_sq` and
  `Papers.arxiv_2106_14607.add_half_mul_powerSum_two`: the quadratic coupling identities linking
  $(n + 1/2)$, $S_1(n)$, and $S_2(n)$.
* `Papers.arxiv_2106_14607.powerSum_two_sq_eq_poly` and
  `Papers.arxiv_2106_14607.powerSum_even_sq_eq_poly`: polynomial expressions for $(S_2(n))^2$
  and $(S_{2m}(n))^2$ in terms of $S_1(n)$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2106.14607v1`):
* Small-exponent formulas: displays `(1)` and `(2)` (`main.tex:71-86`).
* Bernoulli-number and Bernoulli-polynomial formulas: displays `(3)` (`main.tex:110`) and
  `(7-1)` (`main.tex:166`).
* Method of partial sums: `Proposition` `` (`main.tex:207-246`).
* Quadratic coupling identities and squares of even power sums: unlabelled `Lemma`
  (`main.tex:249-256`) and display `(7)` (`main.tex:263`).

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2106_14607

/-- Two rational polynomials that agree on all natural numbers are equal. -/
theorem poly_eq_of_eval_natCast_eq {p q : ℚ[X]}
    (h : ∀ n : ℕ, p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  by_contra hpq
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  let S : Finset ℕ := (p - q).roots.toFinset.preimage Nat.cast Nat.cast_injective.injOn
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset S
  have hroot : (p - q).eval (n : ℚ) = 0 := by
    simp [eval_sub, h n]
  exact hn (Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hroot)))

/-- The sum of the $m$-th powers of the first $n$ positive integers,
$S_m(n) = \sum_{k=1}^n k^m \in \mathbb{Q}$. -/
@[expose] def powerSum (m n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, (k : ℚ) ^ m

theorem powerSum_def (m n : ℕ) :
    powerSum m n = ∑ k ∈ Icc 1 n, (k : ℚ) ^ m := rfl

@[simp]
theorem powerSum_zero_right (m : ℕ) : powerSum m 0 = 0 := by
  simp [powerSum_def]

@[simp]
theorem powerSum_succ_right (m n : ℕ) :
    powerSum m (n + 1) = powerSum m n + ((n + 1 : ℕ) : ℚ) ^ m := by
  rw [powerSum_def, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
  rfl

theorem powerSum_eq_sum_Ico (m n : ℕ) :
    powerSum m n = ∑ k ∈ Ico 1 (n + 1), (k : ℚ) ^ m := by
  rw [powerSum_def]
  congr 1

/-- The polynomial $S_m(X) \in \mathbb{Q}[X]$ of degree $m + 1$ extending the power sum $S_m(n)$
via Bernoulli numbers:
$$S_m(X) = \frac{1}{m+1} \sum_{j=0}^m (-1)^j \binom{m+1}{j} B_j X^{m+1-j}.$$ -/
@[expose] noncomputable def powerSumPoly (m : ℕ) : ℚ[X] :=
  C ((1 : ℚ) / (m + 1)) *
    ∑ j ∈ range (m + 1),
      C ((-1 : ℚ) ^ j * ((m + 1).choose j : ℚ) * _root_.bernoulli j) * X ^ (m + 1 - j)

theorem powerSumPoly_def (m : ℕ) :
    powerSumPoly m = C ((1 : ℚ) / (m + 1)) *
      ∑ j ∈ range (m + 1),
        C ((-1 : ℚ) ^ j * ((m + 1).choose j : ℚ) * _root_.bernoulli j) * X ^ (m + 1 - j) := rfl

/-- Evaluation of `powerSumPoly m` at any rational point $x \in \mathbb{Q}$. -/
@[simp]
theorem eval_powerSumPoly (m : ℕ) (x : ℚ) :
    (powerSumPoly m).eval x =
      (1 / ((m : ℚ) + 1)) *
        ∑ j ∈ range (m + 1),
          (-1 : ℚ) ^ j * ((m + 1).choose j : ℚ) * _root_.bernoulli j * x ^ (m + 1 - j) := by
  simp [powerSumPoly_def, eval_finsetSum]

/-- The Bernoulli-number expansion of the power sum $S_m(n)$ for all $m, n \in \mathbb{N}$. -/
theorem powerSum_eq_bernoulli_sum (m n : ℕ) :
    powerSum m n =
      (1 / ((m : ℚ) + 1)) *
        ∑ j ∈ range (m + 1),
          (-1 : ℚ) ^ j * ((m + 1).choose j : ℚ) * _root_.bernoulli j * (n : ℚ) ^ (m + 1 - j) := by
  rw [powerSum_eq_sum_Ico, sum_Ico_pow, one_div, inv_mul_eq_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bernoulli'_eq_bernoulli]
  ring

/-- Evaluating `powerSumPoly m` at a natural number $n$ recovers `powerSum m n`. -/
theorem eval_natCast_powerSumPoly (m n : ℕ) :
    (powerSumPoly m).eval (n : ℚ) = powerSum m n := by
  rw [eval_powerSumPoly, powerSum_eq_bernoulli_sum]

/-- Explicit polynomial expression for $S_0(n) = n$. -/
@[simp]
theorem powerSum_zero_left (n : ℕ) : powerSum 0 n = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Expression for $S_m(n)$ ($m \ge 1$) as a difference of Bernoulli polynomial values:
$$S_m(n) = \frac{1}{m+1}\left(B_{m+1}(n+1) - B_{m+1}\right).$$ -/
theorem powerSum_eq_bernoulliPoly_sub {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    powerSum m n =
      (1 / ((m : ℚ) + 1)) *
        ((Polynomial.bernoulli (m + 1)).eval ((n : ℚ) + 1) - _root_.bernoulli (m + 1)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hrange : (∑ k ∈ range (n + 1), (k : ℚ) ^ (m' + 1)) =
      (0 : ℚ) ^ (m' + 1) + ∑ k ∈ Ico 1 (n + 1), (k : ℚ) ^ (m' + 1) := by
    simpa using Finset.sum_range_eq_add_Ico (fun k : ℕ ↦ (k : ℚ) ^ (m' + 1)) (Nat.succ_pos n)
  have hsub := Polynomial.sum_range_pow_eq_bernoulli_sub (n + 1) (m' + 1)
  have hzero : (0 : ℚ) ^ (m' + 1) = 0 := zero_pow (Nat.succ_ne_zero m')
  rw [hrange, hzero, zero_add] at hsub
  push_cast at hsub
  rw [powerSum_eq_sum_Ico]
  push_cast
  have hm_ne : ((m' : ℚ) + 1 + 1) ≠ 0 := by positivity
  calc
    ∑ k ∈ Ico 1 (n + 1), (k : ℚ) ^ (m' + 1)
      = (1 / ((m' : ℚ) + 1 + 1)) *
          (((m' : ℚ) + 1 + 1) * ∑ k ∈ Ico 1 (n + 1), (k : ℚ) ^ (m' + 1)) := by
          field_simp
    _ = (1 / ((m' : ℚ) + 1 + 1)) *
          ((Polynomial.bernoulli (m' + 1 + 1)).eval ((n : ℚ) + 1) -
            _root_.bernoulli (m' + 1 + 1)) := by
          rw [hsub]

/-- Polynomial identity relating `powerSumPoly m` ($m \ge 1$) to the shifted Bernoulli polynomial
$B_{m+1}(X + 1) - B_{m+1}$. -/
theorem powerSumPoly_eq_bernoulliPoly_sub {m : ℕ} (hm : 1 ≤ m) :
    powerSumPoly m =
      C ((1 : ℚ) / (m + 1)) *
        ((Polynomial.bernoulli (m + 1)).comp (X + 1) - C (_root_.bernoulli (m + 1))) := by
  apply poly_eq_of_eval_natCast_eq
  intro n
  rw [eval_natCast_powerSumPoly, powerSum_eq_bernoulliPoly_sub hm]
  simp

/-- Explicit polynomial expression for $S_1(n) = \frac{n(n+1)}{2} = \frac{1}{2}n^2 + \frac{1}{2}n$.
-/
theorem powerSum_one_left (n : ℕ) :
    powerSum 1 n = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ_right, ih]
    push_cast
    ring

/-- Explicit polynomial expression for $S_2(n) = \frac{2n+1}{3} \cdot \frac{n(n+1)}{2}$. -/
theorem powerSum_two_left (n : ℕ) :
    powerSum 2 n = (2 * (n : ℚ) + 1) / 3 * ((n : ℚ) * ((n : ℚ) + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ_right, ih]
    push_cast
    ring

/-- Explicit polynomial expression for $S_3(n) = \left(\frac{n(n+1)}{2}\right)^2$. -/
theorem powerSum_three_left (n : ℕ) :
    powerSum 3 n = ((n : ℚ) * ((n : ℚ) + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ_right, ih]
    push_cast
    ring

/-- Explicit Faulhaber expression for $S_4(n) = \frac{1}{5}\left(6 S_1(n) - 1\right) S_2(n)$. -/
theorem powerSum_four_left (n : ℕ) :
    powerSum 4 n = (1 / 5 : ℚ) * (6 * powerSum 1 n - 1) * powerSum 2 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ_right, ih, powerSum_one_left, powerSum_two_left,
      powerSum_one_left, powerSum_two_left]
    push_cast
    ring

/-- Explicit Faulhaber expression for $S_5(n) = \frac{1}{3}\left(4 S_1(n) - 1\right) (S_1(n))^2$. -/
theorem powerSum_five_left (n : ℕ) :
    powerSum 5 n = (1 / 3 : ℚ) * (4 * powerSum 1 n - 1) * (powerSum 1 n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ_right, ih, powerSum_one_left, powerSum_one_left]
    push_cast
    ring

/-- **Method of partial sums**: for all $n, m \in \mathbb{N}$,
$$\sum_{k=1}^n k^{m+1} + \sum_{k=1}^n \sum_{l=1}^k l^m = (n + 1) \sum_{k=1}^n k^m.$$ -/
theorem powerSum_add_sum_powerSum (n m : ℕ) :
    powerSum (m + 1) n + ∑ k ∈ Icc 1 n, powerSum m k = ((n : ℚ) + 1) * powerSum m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ_right, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)),
      powerSum_succ_right]
    simp only [Nat.succ_eq_add_one, zero_add]
    calc
      powerSum (m + 1) n + ((n + 1 : ℕ) : ℚ) ^ (m + 1) +
          ((∑ k ∈ Icc 1 n, powerSum m k) + (powerSum m n + ((n + 1 : ℕ) : ℚ) ^ m))
        = (powerSum (m + 1) n + ∑ k ∈ Icc 1 n, powerSum m k) + powerSum m n +
            (((n + 1 : ℕ) : ℚ) ^ (m + 1) + ((n + 1 : ℕ) : ℚ) ^ m) := by ring
      _ = ((n : ℚ) + 1) * powerSum m n + powerSum m n +
            (((n + 1 : ℕ) : ℚ) ^ (m + 1) + ((n + 1 : ℕ) : ℚ) ^ m) := by rw [ih]
      _ = (((n + 1 : ℕ) : ℚ) + 1) * (powerSum m n + ((n + 1 : ℕ) : ℚ) ^ m) := by
            push_cast
            ring

/-- First quadratic coupling identity between $(n + 1/2)$, $S_1(n)$, and $S_2(n)$:
$$\left(n + \frac{1}{2}\right) (S_1(n))^2 = \frac{3}{2} \cdot \frac{n(n+1)}{2} \cdot S_2(n).$$ -/
theorem add_half_mul_powerSum_one_sq (n : ℕ) :
    ((n : ℚ) + 1 / 2) * (powerSum 1 n) ^ 2 =
      (3 / 2 : ℚ) * ((n : ℚ) * ((n : ℚ) + 1) / 2) * powerSum 2 n := by
  rw [powerSum_one_left, powerSum_two_left]
  ring

/-- Second quadratic coupling identity between $(n + 1/2)$, $S_1(n)$, and $S_2(n)$:
$$(n + 1/2) S_2(n) = ((4/3) \cdot n(n+1)/2 + 1/6) S_1(n).$$ -/
theorem add_half_mul_powerSum_two (n : ℕ) :
    ((n : ℚ) + 1 / 2) * powerSum 2 n =
      ((4 / 3 : ℚ) * ((n : ℚ) * ((n : ℚ) + 1) / 2) + 1 / 6) * powerSum 1 n := by
  rw [powerSum_one_left, powerSum_two_left]
  ring

/-- The square of $S_2(k)$ is a cubic polynomial in $S_1(k)$:
$(S_2(k))^2 = \frac{8}{9} (S_1(k))^3 + \frac{1}{9} (S_1(k))^2$. -/
theorem powerSum_two_sq_eq_poly :
    ∃ G : ℚ[X], G.natDegree = 3 ∧ ∀ k : ℕ, (powerSum 2 k) ^ 2 = G.eval (powerSum 1 k) := by
  refine ⟨C (8 / 9 : ℚ) * X ^ 3 + C (1 / 9 : ℚ) * X ^ 2, ?_, ?_⟩
  · compute_degree!
  · intro k
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X,
      powerSum_one_left, powerSum_two_left]
    ring

/-- Whenever $S_{2m}(k) = S_2(k) \cdot F(S_1(k))$ for a polynomial $F \in \mathbb{Q}[X]$,
the square $(S_{2m}(k))^2$ is also a polynomial in $S_1(k)$. -/
theorem powerSum_even_sq_eq_poly (m : ℕ) (F : ℚ[X])
    (hF : ∀ k : ℕ, powerSum (2 * m) k = powerSum 2 k * F.eval (powerSum 1 k)) :
    ∃ H : ℚ[X], ∀ k : ℕ, (powerSum (2 * m) k) ^ 2 = H.eval (powerSum 1 k) := by
  obtain ⟨G, _, hG⟩ := powerSum_two_sq_eq_poly
  refine ⟨G * F ^ 2, fun k ↦ ?_⟩
  rw [hF k, mul_pow, hG k]
  simp

end Papers.arxiv_2106_14607
